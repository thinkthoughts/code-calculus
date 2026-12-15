"""Checkpoints for `machine.frontier_search.FrontierSearch`: stop a run and
continue it later, in a new process.

A checkpoint holds what the search has learned and where each source stands:
the per-source counters, the fingerprints of every state evaluated, the finds,
the candidates a round deadline deferred (a checkpoint written before they
existed restores with none pending), the kept states, the random generator,
the allocation policy's arms, and each source's own position. It does not
hold the board, the sources' inputs or the verifiers: `load_checkpoint`
restores into a search **built the same
way** (same board snapshot, same sources by name, same search settings), and
refuses one that was not (`CheckpointMismatch`). One setting is exempt by
design: `patience` is not in the signature, and a source stopped only by
patience is re-derived against the resuming search's patience (its saved
dry-round count), so a larger patience continues it. A moved board is
likewise handled only on request: `restore_search(..., rebind=True)`
exempts the board from the signature, drops finds the new board
dominates, and lets each source rebind its position (sources with a
`rebind_state` map by identity, e.g. parent slug; others restart).

**Source state.** A source says what its position is in one of two ways:

- ``checkpoint_attrs``, a tuple of attribute names whose values pickle (a
  queue, a set of tried keys); or
- ``checkpoint_state()`` and ``restore_state(state)``, for a source whose
  position is not a plain attribute (a generator, say).

A source with neither is restored to nothing: it starts over. That is safe,
because the search's restored fingerprints make it count what it already
evaluated as ``duplicate``, but it repeats the source's own work, so
`load_checkpoint` names those sources in what it returns. An allocation
policy uses the same two forms.

**Format.** One `pickle` file, written to a temporary name and renamed, so a
run killed while writing leaves the previous checkpoint intact. Unpickling
runs code: load only a checkpoint this machine wrote. Search control only: a
checkpoint stores ledgers as the search left them and changes none.
"""

import hashlib
import json
import os
import pickle

from machine.board import point_dominated
from machine.state import Malformed

FORMAT = 1


class CheckpointMismatch(Malformed):
    """The checkpoint was written by a search built differently."""


def _stable(value):
    """``value`` as JSON-serializable data that is equal across processes."""
    if callable(value):
        return getattr(value, "name", getattr(value, "__name__", "callable"))
    if isinstance(value, dict):
        return {str(key): _stable(item) for key, item in sorted(value.items())}
    if isinstance(value, (list, tuple)):
        return [_stable(item) for item in value]
    return value


def search_signature(search):
    """What must agree between the search that wrote a checkpoint and the
    one that reads it: the board snapshot, the source names, and the
    settings that decide a candidate's status."""
    board = hashlib.sha256(
        json.dumps(sorted(list(entry) for entry in search.board)).encode()).hexdigest()
    signature = {
        "board": board,
        "sources": sorted(search.sources),
        "beam": search.beam_size,
        "search": _stable(search.search),
        "confirm": _stable(search.confirm),
        "witness_backend": _stable(getattr(search, "witness_backend", None)),
        "confirm_backend_cap": getattr(search, "confirm_backend_cap", None),
        "min_distance": search.min_distance,
        "board_limits": _stable(search.board_limits),
        "stages": list(search.ladder_stages),
        "deep_mode": search.deep_mode if search.deep_verifier is not None else None,
        "allocation": getattr(search.allocation, "name", None),
        "targets": None if search.targets is None else search.targets.signature(),
        "lineage": search.lineage is not None,
        "max_depth": search.max_depth,
    }
    stabilizer_board = getattr(search, "stabilizer_board", None)
    if stabilizer_board is not None:
        # Only when given, so a CSS search's signature is unchanged.
        signature["stabilizer_board"] = hashlib.sha256(json.dumps(
            sorted(list(e) for e in stabilizer_board)).encode()).hexdigest()
    return signature


def component_state(component):
    """The resumable state of a source or policy: ``(known, state)``.

    ``known`` is false when the component declares neither form."""
    getter = getattr(component, "checkpoint_state", None)
    if getter is not None:
        return True, getter()
    attrs = getattr(component, "checkpoint_attrs", None)
    if attrs is not None:
        return True, {name: getattr(component, name) for name in attrs}
    return False, None


def restore_component(component, state):
    setter = getattr(component, "restore_state", None)
    if setter is not None:
        setter(state)
        return
    for name in getattr(component, "checkpoint_attrs", ()):
        if name in state:
            setattr(component, name, state[name])


def search_state(search, log=()):
    """A picklable snapshot of ``search`` and of the round ``log`` so far."""
    sources, unsaved = {}, []
    for name, source in search.sources.items():
        known, state = component_state(source)
        if known:
            sources[name] = state
        else:
            unsaved.append(name)
    allocation = None
    if search.allocation is not None:
        allocation = component_state(search.allocation)
    return {
        "format": FORMAT,
        "signature": search_signature(search),
        "stats": search.stats,
        "seen": search.seen,
        "found": search.found,
        "beam": search.beam,
        "deep_refuted": search.deep_refuted,
        "deadline_pending": getattr(search, "deadline_pending", []),
        "evicted": search.evicted,
        "contradicted": search.contradicted,
        "target_stats": search.target_stats,
        "lineages": None if search.lineage is None else search.lineage.known,
        "contradicted_inputs": search.contradicted_inputs,
        "rng": search.rng.getstate(),
        "sources": sources,
        "unsaved_sources": unsaved,
        "allocation": allocation,
        "log": list(log),
    }


def save_checkpoint(search, path, log=()):
    """Write the checkpoint of ``search`` to ``path``, replacing it whole."""
    temporary = "%s.tmp.%d" % (path, os.getpid())
    with open(temporary, "wb") as fh:
        # One dump, so objects shared between the finds, the kept states and
        # the displaced finds stay shared after a load.
        pickle.dump(search_state(search, log), fh, protocol=pickle.HIGHEST_PROTOCOL)
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(temporary, path)


def _difference(saved, current):
    return sorted(key for key in set(saved) | set(current)
                  if saved.get(key) != current.get(key))


def _still_advances(candidate, occupied, board):
    point = candidate.get("point") if isinstance(candidate, dict) else None
    if point is None:
        return True
    return point[:3] not in occupied and not point_dominated(point, board)


def restore_search(search, snapshot, *, rebind=False):
    """Put ``snapshot`` (from `search_state`) back into ``search``.

    Returns ``{"log": rounds so far, "restarted_sources": names}``; the
    named sources had no saved position and start over.

    With ``rebind=True`` the board snapshot may differ (the usual case
    after entries merge): every other signature key must still agree,
    finds/beam/pending candidates the new board now dominates are
    dropped, and each source restores by its own `rebind_state` when
    it has one (a source whose state refuses to rebind restarts and
    is named). Without ``rebind`` the signature must match exactly.
    """
    if snapshot.get("format") != FORMAT:
        raise CheckpointMismatch("checkpoint format %r, expected %r"
                                 % (snapshot.get("format"), FORMAT))
    current = search_signature(search)
    saved = snapshot["signature"]
    if rebind:
        differ = [key for key in set(saved) | set(current)
                  if key != "board" and saved.get(key) != current.get(key)]
        if differ:
            raise CheckpointMismatch(
                "the checkpoint was written by a search built differently: %s differ "
                "(board exempt under rebind)" % ", ".join(sorted(differ)))
    elif saved != current:
        raise CheckpointMismatch(
            "the checkpoint was written by a search built differently: %s differ"
            % ", ".join(_difference(saved, current)))
    search.stats = snapshot["stats"]
    # A patience stop is not a property of the checkpoint: it is the
    # saved dry-round count measured against the *saved* search's
    # patience, which the signature does not pin. Re-derive it under
    # this search's patience, so resuming with a larger patience
    # actually continues a source that stopped only for patience.
    for stats in search.stats.values():
        if stats.get("stop_reason") == "patience":
            if stats.get("dry_rounds", 0) < search.patience:
                stats["stopped"] = False
                stats["stop_reason"] = None
            else:
                stats["stopped"] = True
    # The union: fingerprints the search was built with (a store it skips,
    # ``skip_stored``) stay seen alongside the checkpoint's.
    search.seen = snapshot["seen"] | search.seen
    search.found = snapshot["found"]
    search.beam = snapshot["beam"]
    search.deep_refuted = snapshot["deep_refuted"]
    search.deadline_pending = snapshot.get("deadline_pending", [])
    search.evicted = snapshot["evicted"]
    search.contradicted = snapshot["contradicted"]
    dropped = {}
    if rebind:
        board_of = getattr(search, "_board_of",
                           lambda state: (search.board, search.occupied))

        def _filter(items, label):
            # Each item against its own sort's leaderboard.
            kept = [c for c in items
                    if _still_advances(c, board_of(c.get("state"))[1],
                                       board_of(c.get("state"))[0])]
            dropped[label] = len(items) - len(kept)
            return kept

        search.found = _filter(search.found, "found")
        search.beam = _filter(search.beam, "beam")
        search.deep_refuted = _filter(search.deep_refuted, "deep_refuted")
        search.deadline_pending = _filter(search.deadline_pending, "deadline_pending")
        search.contradicted = _filter(search.contradicted, "contradicted")
        before = len(search.evicted)
        search.evicted = [(c, old) for c, old in search.evicted
                          if _still_advances(c, occupied, board)]
        dropped["evicted"] = before - len(search.evicted)
    search.target_stats = snapshot["target_stats"]
    if search.lineage is not None:
        search.lineage.known = snapshot["lineages"]
    search.contradicted_inputs = snapshot.get("contradicted_inputs", {})
    search.rng.setstate(snapshot["rng"])
    restarted = list(snapshot["unsaved_sources"])
    for name, state in snapshot["sources"].items():
        source = search.sources[name]
        if rebind and hasattr(source, "rebind_state"):
            try:
                source.rebind_state(state)
                continue
            except Malformed:
                restarted.append(name)
                continue
        try:
            restore_component(source, state)
        except Malformed:
            if not rebind:
                raise
            restarted.append(name)
    if search.allocation is not None and snapshot["allocation"] is not None:
        known, state = snapshot["allocation"]
        if known:
            restore_component(search.allocation, state)
    return {"log": list(snapshot["log"]),
            "restarted_sources": restarted,
            "rebound": ({"dropped": dropped, "restarted_sources": list(restarted)}
                        if rebind else None)}


def load_checkpoint(search, path, *, rebind=False):
    """Restore ``search`` from the checkpoint at ``path``; see `restore_search`.

    Only for a file this machine wrote: unpickling runs code."""
    with open(path, "rb") as fh:
        snapshot = pickle.load(fh)
    if not isinstance(snapshot, dict):
        raise CheckpointMismatch("not a frontier-search checkpoint: %s" % (path,))
    return restore_search(search, snapshot, rebind=rebind)
