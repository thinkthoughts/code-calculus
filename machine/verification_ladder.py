"""The verification ladder of the frontier search.

`machine.frontier_search.FrontierSearch` puts a candidate through up to four
stages, each more expensive than the last:

1. ``search``: the first witness search (a short enumeration and a few
   information-set trials);
2. ``confirm``: a heavier witness search of a candidate that looks promising;
3. ``gate``: the ``verifier`` (the challenge's own gate through
   `machine.challenge_gate.challenge_gate_verifier`);
4. ``deep``: the ``deep_verifier``, a much longer refutation search
   (`machine.challenge_gate.challenge_deep_verifier`).

A flat confirmation of 2,000 trials is too shallow above about 250 qubits:
in a run on board neighbourhoods with ``250 <= n <= 310``, a 200,000-trial
refutation search found a logical 2 to 4 lighter than the claimed distance
in 8 of the first 12 candidates that had passed the gate. This module holds
what the search needs to climb further before it counts a find:

- `scaled_confirm`: a confirmation whose trial count grows with ``n`` and
  with the board threshold ``d*`` of the candidate
  (`neighbourhood_source.reach_threshold`, `screening_trials`).
- `deep_check`: the deep stage. The deep verifier is called as
  ``deep_verifier(state, ledger, d)`` and answers ``None`` (no answer), an
  integer, or a dict with ``d`` (the lightest logical weight it found) and
  optionally ``witnesses`` (``{side: support}``) and ``trials``. Each
  witness goes into the candidate's ledger through the consumer's transport,
  which validates it; one the transport refuses, and a number that comes
  with no witness, never touch the ledger. A ``d`` below the candidate's
  lowers its point, and the candidate is ``refuted on deep check`` when the
  lowered point no longer qualifies (the test the confirmation and the gate
  use). An answer above the candidate's ``d`` changes nothing.
- `deep_check_pending`: the same stage run later, on the finds a search has
  already recorded, for a deep check too slow to run on every find as it
  appears.
- `LadderRecorder`: the ordered record each candidate carries
  (``candidate["ladder"]``: stage, outcome, ``d`` after the stage, trials,
  seconds) and the deepest stage it survived (``candidate["highest_stage"]``).

A stage's ``outcome`` is ``passed``, ``lowered`` (the stage lowered ``d``
and the candidate still qualifies), ``no answer`` (the verifier of that
stage returned nothing), ``deferred`` (the round deadline cut the
candidate before or during the stage; see `past_deadline`), or the status
the stage ended the candidate with.

**Deadlines.** `FrontierSearch.evaluate` (and `step`'s rounds) take a
``deadline`` (a `time.monotonic` value, the convention a source with
``takes_deadline`` already uses). Between stages inside a candidate the
search checks it and defers the candidate (`DEFERRED`, recorded in
`FrontierSearch.deadline_pending` with the stage it resumes from) rather
than starting a stage past it. A verifier or deep verifier with
``takes_deadline`` is called with ``deadline=`` and answers an expiry by
raising `TimeoutError` (the challenge verifiers thread it to their
subprocess timeout), which the search converts to the same deferral,
never to a verdict. A stage that cannot be interrupted (the pure-Python
witness searches) is bounded only by the checks around it. With no
deadline nothing changes.

Search control only. Every stage can lower an upper bound or drop a
candidate and nothing else: no ledger lower endpoint is raised, no ``d`` is
raised, and surviving every stage is not evidence that a candidate's
distance equals its ``d``, which stays a witness upper bound and the
candidate a prediction.
"""

import time

from machine.board import point_dominated
from machine.intervals import NoDerivation
from machine.search_lower_bounds import (
    contradiction_record, mark_inputs, witness_clashes)
from machine.state import Malformed

STAGES = ("search", "confirm", "gate", "deep")
"""The stages in ladder order; a search runs the ones it is configured with."""

PASSED = ("passed", "lowered")
"""Stage outcomes that leave the candidate standing."""

DEEP_MODES = ("inline", "deferred")
"""``inline``: the deep check runs in `FrontierSearch.evaluate`;
``deferred``: only in `FrontierSearch.deep_check_pending`."""

DEEP_REFUTED = "refuted on deep check"
"""The status of a candidate whose deep check found a logical light enough
that its point no longer qualifies."""

DEFERRED = "deferred"
"""The status of a candidate a round deadline cut before it finished: not
evaluated, not rejected, and recorded pending its resume stage."""


def past_deadline(deadline):
    """Whether a `time.monotonic` deadline has been reached (``None`` never)."""
    return deadline is not None and time.monotonic() >= deadline


DEEP_STATS = ("deep_checked", "lowered_on_deep_check", "refuted_on_deep_check")
"""Per-source counters a search with a deep verifier adds to its stats."""

# Where each verifier stage leaves its answer on the candidate: a missing
# one makes the stage's outcome ``no answer``; an integer one is recorded as
# the weight the stage ``found``.
_ANSWER = {"gate": "verifier", "deep": "deep_distance"}
_FOUND = {"gate": "verified_distance", "deep": "deep_distance"}


def _is_int(value):
    return isinstance(value, int) and not isinstance(value, bool)


def _distance(candidate):
    point = candidate.get("point")
    return None if point is None else point[2]


# -- the record ---------------------------------------------------------------


class LadderRecorder:
    """Writes the stages one candidate goes through into ``candidate["ladder"]``.

    `enter` opens a stage, which closes the one before it as passed;
    `finish` closes the last stage with the candidate's status. ``resume``
    appends to the record the candidate already carries (a deferred deep
    check) instead of starting a new one.
    """

    def __init__(self, candidate, *, resume=False, clock=time.perf_counter):
        self.candidate = candidate
        if not resume or "ladder" not in candidate:
            candidate["ladder"] = []
            candidate["highest_stage"] = None
        self.clock = clock
        self._open = None

    def enter(self, stage, *, trials=None):
        self._close("passed")
        self._open = {"stage": stage, "trials": trials, "started": self.clock(),
                      "d_before": _distance(self.candidate)}

    def finish(self, status):
        self._close("passed" if status == "promising" else status)

    def _close(self, outcome):
        if self._open is None:
            return
        opened, self._open = self._open, None
        candidate, stage = self.candidate, opened["stage"]
        d = _distance(candidate)
        if outcome == "passed":
            if stage in _ANSWER and candidate.get(_ANSWER[stage]) is None:
                outcome = "no answer"
            elif None not in (d, opened["d_before"]) and d < opened["d_before"]:
                outcome = "lowered"
        record = {"stage": stage, "outcome": outcome, "d": d, "trials": opened["trials"],
                  "seconds": round(self.clock() - opened["started"], 3)}
        found = candidate.get(_FOUND.get(stage))
        if _is_int(found):
            record["found"] = found
        if stage == "deep" and record["trials"] is None:
            answer = candidate.get("deep")
            if isinstance(answer, dict):
                record["trials"] = answer.get("trials")
        candidate["ladder"].append(record)
        if outcome in PASSED:
            candidate["highest_stage"] = stage


# -- confirmation -------------------------------------------------------------


def scaled_confirm(*, base=2000, cap=80000, seed=1, **schedule):
    """A confirmation whose information-set trials grow with ``n`` and ``d*``.

    Returns a callable ``(n, k, w, d_upper, board) -> search arguments`` for
    ``FrontierSearch(confirm=...)``. ``d*`` is the candidate's board
    threshold (`neighbourhood_source.reach_threshold`) and the trial count
    is `neighbourhood_source.screening_trials` with ``base`` trials at the
    reference size: 2,000, the flat default, up to ``n = 100`` and
    ``d* = 10``, growing as ``(n / 100) ** 2`` (the recalibrated exponent;
    ``schedule`` may override it) and linearly in ``d* / 10``, at most
    ``cap``. A search-control schedule, not a guarantee.

    The cap is where the deep check takes over: the trial count grows with
    ``n`` and ``d*``, so at large ``n`` it saturates (``n = 252``,
    ``d* = 24`` asks for about 30,000 trials). Measured 2026-12-14
    (`machine/experiments/screening_calibration.py`): even the previous
    20,000 cap overstated the reference witness on 37% of sectors at
    n=300-449. Do not run scaled confirmation without a deep check
    (``--deep-trials``) at large ``n`` and expect it to be enough; with
    the pure sampler these counts are minutes per candidate there —
    the accelerated backend is what makes them cheap.
    """
    schedule.setdefault("exponent", 2.0)

    def confirm(n, k, w, d_upper, board):
        from machine.neighbourhood_source import reach_threshold, screening_trials
        trials = screening_trials(n, reach_threshold(n, k, w, board), base=base,
                                  cap=cap, **schedule)
        return {"budget": 1, "max_weight": 1, "information_set_trials": trials,
                "information_set_seed": seed}
    confirm.name = "scaled"
    return confirm


def resolve_confirm(confirm, default):
    """The ``confirm`` argument of `FrontierSearch` in the form it keeps:
    ``None`` (``confirm=False``: no confirmation), a dict of search
    arguments (``None``: a copy of ``default``), or a callable
    (``"scaled"``: `scaled_confirm` with its defaults)."""
    if confirm is False:
        return None
    if confirm is None:
        return dict(default)
    if confirm == "scaled":
        return scaled_confirm()
    if isinstance(confirm, str):
        raise Malformed("unknown confirmation %r (a dict, a callable or 'scaled')"
                        % (confirm,))
    return confirm if callable(confirm) else dict(confirm)


def confirm_kwargs(confirm, point, board):
    """The search arguments of the confirmation of a candidate at ``point``."""
    if callable(confirm):
        n, k, d, w = point
        return dict(confirm(n, k, w, d, board))
    return confirm


def _confirm_name(confirm):
    if confirm is None:
        return "off"
    return getattr(confirm, "name", "custom") if callable(confirm) else "flat"


# -- the deep check -----------------------------------------------------------


def _witness_weight(support, stabilizer):
    """A witness's weight: its support size on the CSS sort, its Pauli
    weight ``|x | z|`` on the stabilizer sort."""
    if stabilizer:
        from machine.pauli_search import pauli_pair
        x, z = pauli_pair(support)
        return len(set(x) | set(z))
    return len(support)


def deep_check(search, candidate, found_points, deadline=None):
    """Run ``search.deep_verifier`` on a candidate that passed every other
    stage; returns ``"promising"``, `DEEP_REFUTED` or `DEFERRED`.

    ``found_points`` are the points of the search's other finds. The answer
    is kept in ``candidate["deep"]`` and the lightest weight it gave in
    ``candidate["deep_distance"]``. See the module docstring for the rule.
    With a ``deadline`` (a `time.monotonic` value) a deep verifier with
    ``takes_deadline`` is called with ``deadline=``; its `TimeoutError` on
    expiry returns `DEFERRED` with the check uncounted and
    ``candidate["deep_checked"]`` unset, so the stage can run again.
    """
    stats = search.stats[candidate["source"]]
    state, ledger, point = candidate["state"], candidate["ledger"], candidate["point"]
    if deadline is not None and getattr(search.deep_verifier, "takes_deadline", False):
        try:
            answer = search.deep_verifier(state, ledger, point[2], deadline=deadline)
        except TimeoutError:
            return DEFERRED
    else:
        answer = search.deep_verifier(state, ledger, point[2])
    stats["deep_checked"] += 1
    candidate["deep"] = answer
    candidate["deep_checked"] = True
    found = answer.get("d") if isinstance(answer, dict) else answer
    weights = [found] if _is_int(found) else []
    witnesses = answer.get("witnesses") if isinstance(answer, dict) else None
    for side, support in sorted((witnesses or {}).items()):
        # The consumer's transport validates the witness; a refused one
        # leaves the ledger as it was.
        stabilizer = getattr(ledger, "sector", None) is None
        try:
            if stabilizer:
                # Stabilizer sort: a Pauli witness under "P", validated by
                # the stabilizer ledger (`machine.pauli_search`).
                from machine.pauli_search import observe_pauli_witness, pauli_pair
                support = pauli_pair(support)
                ledger = observe_pauli_witness(state, ledger, support, "deep check")
            else:
                ledger = ledger.propagate({"op": "C-SKIP"}, state,
                                          observations={side: tuple(support)})
        except (NoDerivation, Malformed):
            # Refused because it is lighter than a carried lower endpoint:
            # the witness is valid, so its weight counts and the candidate
            # is listed as contradicted (`machine.search_lower_bounds`).
            clashes = witness_clashes(state, ledger, {side: tuple(support)})
            if clashes:
                weights.append(_witness_weight(support, stabilizer))
                candidate["contradiction"] = contradiction_record("deep", clashes, ledger)
                if all(c is not candidate for c in search.contradicted):
                    search.contradicted.append(candidate)
                    registry = getattr(search, "contradicted_inputs", None)
                    if registry is not None:
                        mark_inputs(registry, ledger, "deep")
            continue
        weights.append(_witness_weight(support, stabilizer))
    backed = ledger.full.upper if ledger is not None else None
    if ledger is not candidate["ledger"]:
        candidate.update({"ledger": ledger, "d_upper": backed})
    candidate["deep_distance"] = min(weights, default=None)
    lowest = min([d for d in (candidate["deep_distance"], backed) if d is not None],
                 default=None)
    if lowest is None or lowest >= point[2]:
        # Nothing lighter was found. An answer above the candidate's d
        # raises nothing: the d is a witness's weight.
        return "promising"
    lowered = point[:2] + (lowest, point[3])
    in_ledger = backed is not None and backed <= lowest
    candidate["point"] = lowered
    board_of = getattr(search, "_board_of", None)
    board, occupied = (board_of(state) if board_of is not None
                       else (search.board, search.occupied))
    if (lowest < search.min_distance or point_dominated(lowered, board)
            or lowered[:3] in occupied
            or point_dominated(lowered, found_points) or lowered in found_points):
        candidate["d_status"] = "refuted by deep check"
        stats["refuted_on_deep_check"] += 1
        search.deep_refuted.append(candidate)
        return DEEP_REFUTED
    candidate["d_status"] = ("lowered by deep check" if in_ledger
                             else "lowered by deep check (no witness in ledger)")
    stats["lowered_on_deep_check"] += 1
    return "promising"


def deep_check_pending(search, limit=None, deadline=None):
    """Deep-check the finds of ``search`` that have not been, oldest first.

    Returns one record per find checked: its source, ``n``, ``k``, ``w``,
    ``d_before`` and ``d``, ``status`` (``promising`` or `DEEP_REFUTED`),
    the deep stage's ``outcome`` and ``found`` weight, and ``restored`` (the
    points of earlier finds that return because the find that displaced
    them was refuted or lowered). A refuted find leaves ``search.found``,
    its source's ``promising`` count is taken back, its kept state is no
    longer flagged promising, and an allocation policy with a ``revise``
    method is told. A find that was dropped as ``superseded`` when it was
    evaluated is not brought back. With a ``deadline`` the checks stop when
    it passes (between finds, and inside a find through `deep_check`); the
    rest stay pending, a find cut mid-check keeps its place and its
    ``status`` is `DEFERRED`.
    """
    changes = []
    if search.deep_verifier is None:
        return changes
    while limit is None or len(changes) < limit:
        if past_deadline(deadline):
            break
        candidate = next((c for c in search.found if not c.get("deep_checked")), None)
        if candidate is None:
            break
        change = _deep_check_find(search, candidate, deadline)
        changes.append(change)
        if change["status"] == DEFERRED:
            break    # still the first pending find; do not retry it here
    return changes


def _deep_check_find(search, candidate, deadline=None):
    before = candidate["point"]
    def stabilizer(c):
        state = c.get("state")
        return state is not None and not hasattr(state, "sector_rows")

    others = [c["point"] for c in search.found if c is not candidate
              and stabilizer(c) == stabilizer(candidate)]
    ladder = LadderRecorder(candidate, resume=True)
    ladder.enter("deep", trials=getattr(search.deep_verifier, "trials", None))
    status = deep_check(search, candidate, others, deadline=deadline)
    ladder.finish(status)
    candidate["status"] = status
    if status == DEFERRED:
        return {"source": candidate["source"], "n": before[0], "k": before[1],
                "w": before[3], "d_before": before[2], "d": candidate["point"][2],
                "status": status, "outcome": candidate["ladder"][-1]["outcome"],
                "found": candidate.get("deep_distance"), "restored": []}
    refuted = status != "promising"
    restored = []
    if refuted:
        search.stats[candidate["source"]]["promising"] -= 1
        search.found = [c for c in search.found if c is not candidate]
    if refuted or candidate["point"] != before:
        search._revise_beam(candidate, promising=not refuted)
        restored = _restore_evicted(search, candidate, gone=refuted)
    revise = getattr(search.allocation, "revise", None)
    if revise is not None:
        revise(search, candidate, status)
    return {"source": candidate["source"], "n": before[0], "k": before[1], "w": before[3],
            "d_before": before[2], "d": candidate["point"][2], "status": status,
            "outcome": candidate["ladder"][-1]["outcome"],
            "found": candidate.get("deep_distance"),
            "restored": [list(c["point"]) for c in restored]}


def _restore_evicted(search, candidate, *, gone):
    """Bring back the finds ``candidate`` displaced and no longer dominates."""
    pairs, search.evicted = search.evicted, []
    restored = []
    for evictor, old in pairs:
        if evictor is not candidate or (
                not gone and point_dominated(old["point"], [candidate["point"]])):
            search.evicted.append((evictor, old))
            continue
        blocker = next((c for c in search.found if c["point"] == old["point"]
                        or point_dominated(old["point"], [c["point"]])), None)
        if blocker is not None:
            # Still displaced, now by another find.
            search.evicted.append((blocker, old))
            continue
        search._record_find(old)
        restored.append(old)
    return restored


# -- report -------------------------------------------------------------------


def ladder_report(search, out, jsonable):
    """Add the ladder records to a `FrontierSearch.report` dict, in place.

    Each ``promising`` entry gains ``ladder`` and ``highest_stage`` (and,
    with a deep verifier, ``deep_checked`` and ``deep``, the verifier's
    answer); the report gains ``ladder`` (the configured stages, the
    confirmation rule, the deep mode and how many finds await a deep check)
    and, with a deep verifier, ``deep_refuted``.
    """
    deep = search.deep_verifier is not None
    for entry, candidate in zip(out["promising"], search.found):
        entry["ladder"] = [dict(stage) for stage in candidate.get("ladder", ())]
        entry["highest_stage"] = candidate.get("highest_stage")
        if deep:
            entry["deep_checked"] = bool(candidate.get("deep_checked"))
            entry["deep"] = jsonable(candidate.get("deep"))
    out["ladder"] = {
        "stages": list(search.ladder_stages),
        "confirm": _confirm_name(search.confirm),
        "deep_mode": search.deep_mode if deep else None,
        "deep_pending": (sum(1 for c in search.found if not c.get("deep_checked"))
                         if deep else 0),
        "note": ("every stage can only lower d or drop a candidate; a candidate "
                 "that survived every stage is still a prediction"),
    }
    if deep:
        out["deep_refuted"] = [{
            "source": c["source"], "n": c["point"][0], "k": c["point"][1],
            "d": c["point"][2], "w": c["point"][3], "d_status": c["d_status"],
            "found": c.get("deep_distance"),
            "provenance": jsonable(c.get("provenance")),
            "ladder": [dict(stage) for stage in c.get("ladder", ())],
        } for c in search.deep_refuted]


__all__ = ["DEEP_MODES", "DEEP_REFUTED", "DEEP_STATS", "DEFERRED", "PASSED", "STAGES",
           "LadderRecorder", "confirm_kwargs", "deep_check", "deep_check_pending",
           "ladder_report", "past_deadline", "resolve_confirm", "scaled_confirm"]
