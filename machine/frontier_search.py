"""Frontier search: several candidate sources, a kept set of states, and a
budget that follows observed yield.

`run_campaign` descends greedily from one parent through unary moves. The
default moves mostly remove a qubit or a check, so from a code that is
already good each one trades distance for qubits or logicals: once the
board's entries are local optima under those moves, the campaign finds
nothing. This search differs in three ways:

1. Candidates come from several sources (`machine.discovery_sources`):
   unary moves, binary constructors on a factor library, and sampled
   two-block codes.
2. It keeps the best ``beam`` states seen, not one, and the unary source
   works on them, so a sampled code can be refined by unary moves.
3. Each round picks a source by UCB1, the upper-confidence-bound rule of
   Auer, Cesa-Bianchi and Fischer (2002), applied to each source's yield:
   the share of its evaluated candidates that were promising. A source
   that yields nothing for ``patience`` rounds in a row, proposes no
   candidate in a round, or reports itself exhausted is stopped; the
   report names which (``stop_reason``) and, for a source with a
   ``diagnostics()`` method, why its parents yielded what they did.
   With ``allocation=`` (`machine.yield_allocation.YieldAllocation`), the
   round's source and the order of the beam parents it is fed follow a
   bandit over ``(source, move, parent family)`` arms rewarded by measured
   gate passes that strictly advance the board snapshot; it never changes
   an evaluated candidate.

Every candidate is screened (the board's size and weight limits, board
connectivity, duplicates) and searched
for witnesses (`planner.tighten_ledger_with_search` with the information-set
stage), so ``d_upper`` is an upper bound, never a lower one.  A candidate
that looks promising is searched again, much harder (``confirm``), before it
counts and before any verifier sees it. A candidate is
**promising** when its point ``(n, k, d_upper, w)`` is not dominated on the
board and its ``(n, k, d_upper)`` is not already there. That is a
prediction used to order and keep candidates: the true distance may be
lower. A candidate that one of the search's own earlier finds dominates
is ``superseded``. When a later find dominates an earlier one, the earlier
one is removed, so the report lists only the frontier of what was found. ``min_distance`` (default 2)
leaves out the distance-1 codes that crowd the board. With a ``verifier`` (as in `run_campaign`) a promising candidate is
checked, and one whose verified distance falls back below the board is
recorded as ``refuted``; `machine.challenge_gate.challenge_gate_verifier`
runs the challenge's own verifier, and a candidate it rejects for another
reason is ``rejected``. Search control only: no ledger lower endpoint is
raised and no obligation is discharged.

The stages a candidate goes through (witness search, confirmation, gate,
deep check) are its **verification ladder** (`machine.verification_ladder`).
``confirm="scaled"`` makes the confirmation's trial count grow with ``n``
and the board threshold; ``deep_verifier=`` adds a deep check after the
gate, run inline or deferred to `FrontierSearch.deep_check_pending`. A deep
check can only lower a ``d`` or refute a candidate (``refuted on deep
check``); every candidate records the stages it went through.

**Long runs.** `FrontierSearch.run` takes a time budget (``seconds``), a
cap on one round (``round_seconds``: a source with ``takes_deadline``
returns what it has, the ladder's stages are checked between them and
called with the deadline when they accept one, and a candidate a stage
would start past the deadline is `deferred` to `deadline_pending`, to be
resumed by `evaluate_pending`), and a ``checkpoint`` path it rewrites as
it goes; with a deadline the round record also carries the deferred count
and the seconds spent in each stage, so an overrun is attributable from
the record alone;
`FrontierSearch.resume` continues from one in a new process
(`machine.search_checkpoint`). ``store=`` appends every evaluated candidate
to a `machine.candidate_store.CandidateStore`, so finds outlive the run and
later runs can skip what was evaluated. `refine_search` is the same engine
on one code with the unary moves only: the greedy campaign's refining role,
with this search's ladder, store and checkpoints.

**Lower endpoints.** A candidate's ledger may carry a lower endpoint that
the consumer's transport took from a seed parent's supplied bound
(`machine.search_lower_bounds`). The search does not use it to decide a
status. The report shows it with the inputs it rests on (``d_lower``,
``d_lower_basis``), and a candidate whose witness search finds a validated
witness lighter than a carried lower endpoint is ``contradicted``: one of
those inputs is false, and the report lists the candidate under
``contradicted`` instead of dropping it as ``refused``. The inputs behind
the clash are then contradicted for the rest of the run (and across a
checkpoint): a later candidate whose lower endpoint rests on one is
searched with every lower endpoint withdrawn (set to 0), and counted
per input. ``contradicted_inputs`` groups the contradictions by input.

**Targets.** ``targets=`` (`machine.search_targets`) names the board cells
the search is asked to reach. A candidate whose ``(n, k, w)`` is in no
target is ``off target`` before its witness search; one in a target whose
``d`` upper bound is below the target's threshold is ``below target``.
Sources with ``set_targets`` aim at the targets, the kept states are
ordered by headroom over the threshold, and the report lists, per target,
what reached it.

**Lineage.** With ``lineage=True`` every candidate records the chain of
moves from its root (a board entry, seed or factor) through the states the
search kept (`machine.search_lineage`), and the report gives each find its
``lineage`` and ``depth``. ``max_depth`` makes a candidate with more steps
``too deep`` before its witness search. Sources that read the beam already
chain moves; `NeighbourhoodSource(adopt_finds=True)` and
`FactorSource(grow=True)` let the two board-seeded sources build on the
search's own finds too.
"""

import hashlib
import json
import math
import random
import time

from machine.board import point_dominated
from machine.connectivity import board_connected
from machine.pauli_search import (
    is_stabilizer_sort, lightest_witness, pauli_board_connected,
    tighten_pauli_ledger_with_search)
from machine.intervals import NoDerivation
from machine.search_lower_bounds import (
    contradiction_record, group_by_input, ledger_clashes, lower_fields, mark_inputs,
    withdraw_lower)
from machine.search_lineage import Lineage, depth
from machine.search_targets import TargetSet, headroom_order, note_off_target
from machine.state import Malformed
from machine.witness_search import witness_backend_name
from machine.verification_ladder import (
    DEEP_MODES, DEEP_REFUTED, DEEP_STATS, DEFERRED, STAGES, LadderRecorder,
    confirm_kwargs, deep_check, deep_check_pending, ladder_report,
    past_deadline, resolve_confirm)

# The board's blocklength contract (``admissible`` in the qldpc-challenge
# verifier, verify/qldpc_verify.py): any code up to BASE_MAX_N qubits, and up
# to MAX_N only with checks of weight at most EXT_MAX_CHECK_WEIGHT and a
# distance of at most EXT_MAX_D; no check heavier than MAX_CHECK_WEIGHT.
BOARD_LIMITS = {"BASE_MAX_N": 700, "MAX_N": 1000, "EXT_MAX_CHECK_WEIGHT": 8,
                "EXT_MAX_D": 40, "MAX_CHECK_WEIGHT": 32}


def board_admissible(n, w, d=None, limits=BOARD_LIMITS):
    """Whether the board could accept a code with these parameters.

    ``d`` may be ``None`` before a distance is known; then only ``n`` and
    ``w`` are checked.  `FrontierSearch` screens with ``d = None``, so the
    ``d <= EXT_MAX_D`` rule above ``BASE_MAX_N`` qubits is left to the
    challenge's verifier when one is given.
    """
    if w > limits["MAX_CHECK_WEIGHT"]:
        return False
    if n <= limits["BASE_MAX_N"]:
        return True
    return (n <= limits["MAX_N"] and w <= limits["EXT_MAX_CHECK_WEIGHT"]
            and (d is None or d <= limits["EXT_MAX_D"]))


DEFAULT_SEARCH = {"budget": 256, "max_weight": 2, "information_set_trials": 32}
"""Witness search per candidate: a short enumeration, then information-set
sampling (`planner.bounded_support_search`)."""

DEFAULT_CONFIRM = {"budget": 1, "max_weight": 1, "information_set_trials": 2000,
                   "information_set_seed": 1}
"""A second, heavier witness search for a candidate that looks promising.

The first search uses 32 trials, which can miss the lightest logicals of a
code of a few hundred qubits: on a sampled [[396, 4, 30]] two-block code
the first search and the challenge verifier's own randomized search both
stopped at 30, and 2,000 trials found weight 26, which the board dominates."""


def state_fingerprint(state):
    """A digest of the rows up to row order (not up to qubit relabeling).

    CSS states keep the historical digest (sorted ``Q``, ``(sector, support)``
    rows), so existing checkpoint/store digests are unchanged. A
    stabilizer-sort state (rows carrying ``x``/``z`` Pauli supports instead of
    a sector/support pair; detected by shape, without importing the
    experimental symplectic module) is digested over its ``(x, z)`` rows with
    ``Q`` in written order: `X-SYMPLECTIC-DOUBLE` reads that order and
    equality is not a congruence for it (`spec/STATE_MODEL.md` §7.3), so
    sorting ``Q`` away would dedup states that double differently. The
    ``"stabilizer"`` tag keeps the two sorts' digests disjoint, including for
    empty displays (a CSS state exposes ``sector_rows``; a stabilizer-sort
    state does not).
    """
    rows = list(state.rows)
    if (rows and hasattr(rows[0], "x")) or (not rows and not hasattr(state, "sector_rows")):
        stab_rows = sorted((tuple(sorted(row.x)), tuple(sorted(row.z)))
                           for row in rows)
        blob = json.dumps(["stabilizer", list(state.Q), stab_rows]).encode()
        return hashlib.sha256(blob).hexdigest()
    css_rows = sorted((row.sector, tuple(sorted(row.support))) for row in rows)
    blob = json.dumps([sorted(state.Q), css_rows]).encode()
    return hashlib.sha256(blob).hexdigest()


def _tighten(state, ledger, config):
    """The witness search for one candidate, by the state's sort.

    A CSS state goes through `planner.tighten_ledger_with_search`
    unchanged; a stabilizer-sort state (line ``stdStab-1``) through
    `pauli_search.tighten_pauli_ledger_with_search`, whose witness is a
    Pauli logical validated by the stabilizer ledger."""
    if is_stabilizer_sort(state):
        return tighten_pauli_ledger_with_search(state, ledger, **config)
    from machine.planner import tighten_ledger_with_search
    return tighten_ledger_with_search(state, ledger, **config)


def _connected(state):
    """The board's connected-code screen, by the state's sort. On the
    stabilizer sort it is `pauli_search.pauli_board_connected`, a search
    control over Pauli supports, not the calculus property ``kappa``."""
    if is_stabilizer_sort(state):
        return pauli_board_connected(state)
    return board_connected(state)


def _stabilizer_find(candidate):
    """Whether a candidate or find holds a stabilizer-sort state; one
    recorded without a state (a point only) counts as CSS."""
    state = candidate.get("state")
    return state is not None and is_stabilizer_sort(state)


def merit(point):
    """``k d^2 / n``, the usual figure of merit; 0 when ``d`` is unknown."""
    n, k, d, _ = point
    return 0.0 if not d or not n else k * d * d / n


def _new_stats():
    return {"rounds": 0, "proposed": 0, "disconnected": 0, "duplicate": 0,
            "refused": 0, "inadmissible": 0,
            "evaluated": 0, "unmeasured": 0, "below_min_distance": 0, "dominated": 0,
            "occupied": 0, "superseded": 0, "lowered_on_confirm": 0,
            "refuted_on_confirm": 0, "rejected": 0, "promising": 0,
            "verified": 0, "refuted": 0, "seconds": 0.0, "stopped": False,
            "stop_reason": None, "dry_rounds": 0}


class FrontierSearch:
    """A frontier search over ``sources`` against a board snapshot.

    ``board_entries`` is a list of ``(n, k, d, w)`` points; ``parents`` seed
    the kept states (each a dict with ``state`` and ``ledger``).  `run` does
    ``rounds`` rounds and returns `report`; the counters, kept states and
    finds stay on the object between calls.
    """

    def __init__(self, board_entries, sources, *, parents=(), beam=8,
                 search=None, confirm=None, verifier=None, patience=4,
                 exploration=1.0, min_distance=2, board_limits=None, seed=0,
                 allocation=None, deep_verifier=None, deep_mode="inline",
                 ladder=None, store=None, skip_stored=False, targets=None,
                 lineage=False, max_depth=None, witness_backend=None,
                 confirm_backend_cap=None, stabilizer_board=None):
        if not board_entries:
            raise Malformed("frontier search needs a board snapshot")
        if not sources:
            raise Malformed("frontier search needs at least one source")
        names = [source.name for source in sources]
        if len(set(names)) != len(names):
            raise Malformed("source names must be distinct")
        self.board = list(board_entries)
        self.occupied = {entry[:3] for entry in self.board}
        # The stabilizer leaderboard (line stdStab-1): the
        # board ranks stabilizer entries apart from CSS ones, so a
        # stabilizer-sort candidate is judged against this snapshot and a
        # CSS candidate against ``board``. ``None`` judges both sorts
        # against ``board`` (a single-sort campaign).
        self.stabilizer_board = (None if stabilizer_board is None
                                 else list(stabilizer_board))
        self.stabilizer_occupied = (None if stabilizer_board is None
                                    else {e[:3] for e in self.stabilizer_board})
        self.sources = {source.name: source for source in sources}
        self.beam_size = beam
        self.search = dict(DEFAULT_SEARCH if search is None else search)
        # ``None``, a dict of search arguments, or a callable
        # ``(n, k, w, d_upper, board) -> search arguments`` (``"scaled"``).
        self.confirm = resolve_confirm(confirm, DEFAULT_CONFIRM)
        # Injected witness backend for the search and confirm stages
        # (`machine.witness_search.information_set_witness` contract);
        # ``None`` keeps the built-in sampler. A config that already
        # carries ``information_set_backend`` wins over this.
        self.witness_backend = witness_backend
        # Opt-in cap on confirmation trials when a backend is injected
        # (``None``: no cap — the configured confirmation depth stands,
        # including scaled_confirm's recalibrated counts). At 2,000
        # trials/sector the DEM kernel reaches the same lightest
        # weights as the pure sampler (measured 2026-12-14 on
        # [[252,22,24]]/[[196,22,19]]/[[126,16,14]]) at ~100x less
        # time; deeper, it finds lighter logicals the pure sampler
        # misses at the same counts, which changes claim generation.
        # Confirmation exists to lower inflated claims, so the cap is
        # deliberately opt-in, and when it applies it is recorded on
        # the candidate, the round record, and the report.
        self.confirm_backend_cap = confirm_backend_cap
        self.verifier = verifier
        if deep_mode not in DEEP_MODES:
            raise Malformed("deep_mode must be one of %s" % (DEEP_MODES,))
        # The stage after the gate: ``deep_verifier(state, ledger, d)``.
        self.deep_verifier = deep_verifier
        self.deep_mode = deep_mode
        # Whether `report` carries the ladder records; by default only when
        # a ladder option is in use, so a default report is unchanged.
        self.report_ladder = ((deep_verifier is not None or callable(self.confirm))
                              if ladder is None else bool(ladder))
        self.patience = patience
        self.min_distance = min_distance
        self.board_limits = dict(BOARD_LIMITS if board_limits is None else board_limits)
        self.exploration = exploration
        self.rng = random.Random(seed)
        # Search control only: orders sources and beam parents, never edits
        # a candidate. ``None`` keeps the per-source UCB1 rule below.
        self.allocation = allocation
        self.stats = {name: _new_stats() for name in self.sources}
        if deep_verifier is not None:
            for stats in self.stats.values():
                stats.update(dict.fromkeys(DEEP_STATS, 0))
        self.seen = set()
        # Candidates a round deadline cut short, oldest first, each with
        # ``pending_stage`` naming the stage `evaluate_pending` resumes it
        # from. Neither evaluated nor rejected: finished by
        # `evaluate_pending`, kept in a checkpoint, listed in `report`.
        self.deadline_pending = []
        self.found = []
        self.deep_refuted = []   # candidates a deep check refuted
        self.contradicted = []   # candidates whose lower endpoint a witness broke
        if max_depth is not None and not lineage:
            raise Malformed("max_depth needs lineage=True")
        self.lineage = Lineage() if lineage else None
        self.max_depth = max_depth
        if targets is not None and not isinstance(targets, TargetSet):
            targets = TargetSet(targets)
        self.targets = targets
        self.target_stats = ({t.name: {"in_target": 0, "below_target": 0, "reached": 0,
                                       "best": None} for t in targets}
                             if targets is not None else None)
        if targets is not None:
            for source in self.sources.values():
                aim = getattr(source, "set_targets", None)
                if aim is not None:
                    aim(targets)
        # Inputs behind a contradiction, keyed by `search_lower_bounds.input_key`:
        # their lower endpoints are withdrawn from later candidates.
        self.contradicted_inputs = {}
        self.evicted = []        # (find, earlier find it displaced), deferred mode
        self.beam = []
        for index, parent in enumerate(parents):
            entry = dict(parent)
            entry.setdefault("label", "parent-%d" % index)
            entry.setdefault("point", self._point(entry["state"], entry["ledger"]))
            self.beam.append(entry)
            self.seen.add(state_fingerprint(entry["state"]))
            if self.lineage is not None:
                self.lineage.add_root(entry["label"])
        # A `machine.candidate_store.CandidateStore`: every evaluated
        # candidate is appended to it. With ``skip_stored``, what an earlier
        # run stored counts as ``duplicate`` here.
        self.store = store
        if store is not None and skip_stored:
            self.seen |= store.digests()

    # -- evaluation ---------------------------------------------------------

    def _board_of(self, state):
        """``(board, occupied)`` that judge ``state``: the stabilizer
        snapshot for a stabilizer-sort state when one is given, else the
        board."""
        if (self.stabilizer_board is not None and state is not None
                and is_stabilizer_sort(state)):
            return self.stabilizer_board, self.stabilizer_occupied
        return self.board, self.occupied

    def _found_points(self, state):
        """The points of the finds of ``state``'s sort (finds of the other
        sort rank on the other leaderboard and supersede nothing here)."""
        sort = is_stabilizer_sort(state)
        return [c["point"] for c in self.found if _stabilizer_find(c) == sort]

    @staticmethod
    def _point(state, ledger):
        return (state.n(), state.k(), ledger.full.upper, state.w())

    @property
    def ladder_stages(self):
        """The configured stages of the verification ladder, in order."""
        return ("search",) + tuple(
            stage for stage, on in (("confirm", self.confirm), ("gate", self.verifier),
                                    ("deep", self.deep_verifier)) if on is not None)

    def _deep_deferred(self):
        return self.deep_verifier is not None and self.deep_mode == "deferred"

    def _search_config(self, config, *, stage=None):
        """``config`` with this search's witness backend injected (copy)."""
        config = dict(config)
        if self.witness_backend is not None:
            config.setdefault("information_set_backend", self.witness_backend)
            if (stage == "confirm" and self.confirm_backend_cap is not None
                    and isinstance(config.get("information_set_trials"), int)):
                config["information_set_trials"] = min(
                    config["information_set_trials"], self.confirm_backend_cap)
        return config

    def _clashes(self, state, ledger, config):
        """After the transport refused a search's witnesses: the carried
        lower endpoints of ``ledger`` they fall below, if that is why.

        The search is run again into a ledger with no lower endpoint (same
        settings, so the same witnesses); it costs a second search only for
        a candidate whose transport already failed."""
        from machine.intervals import DistanceLedger
        try:
            if is_stabilizer_sort(state):
                from machine.pauli_search import fresh_ledger
                fresh = fresh_ledger(ledger)
            else:
                fresh = DistanceLedger.for_constructed(state)
            probe, _ = _tighten(state, fresh, config)
        except (NoDerivation, Malformed):
            return []
        return ledger_clashes(ledger, probe)

    def _contradicted(self, candidate, stats, digest, stage, clashes, ledger):
        stats["contradicted"] = stats.get("contradicted", 0) + 1
        candidate.update({"digest": digest,
                          "contradiction": contradiction_record(stage, clashes, ledger)})
        self.contradicted.append(candidate)
        mark_inputs(self.contradicted_inputs, ledger, stage)
        return "contradicted"

    def _below_target(self, candidate, point):
        """Whether ``point`` reaches none of its targets; records headroom."""
        headroom = self.targets.headroom(point, self._board_of(candidate["state"])[0])
        candidate["headroom"] = headroom
        if headroom is not None and headroom >= 0:
            return False
        for target in self.targets.matching(point[0], point[1], point[3]):
            self.target_stats[target.name]["below_target"] += 1
        return True

    def _note_reached(self, candidate):
        point = candidate["point"]
        for target in self.targets.matching(point[0], point[1], point[3]):
            if point[2] is None or point[2] < target.threshold(
                    point[0], point[1], point[3], self._board_of(candidate["state"])[0]):
                continue
            stats = self.target_stats[target.name]
            stats["reached"] += 1
            if stats["best"] is None or merit(point) > merit(tuple(stats["best"])):
                stats["best"] = list(point)

    def _withdraw(self, candidate, stats):
        """Withdraw the lower endpoints a contradicted input supplied."""
        ledger, keys = withdraw_lower(candidate["ledger"], self.contradicted_inputs)
        if not keys:
            return
        candidate["ledger"] = ledger
        candidate["lower_withdrawn"] = [self.contradicted_inputs[key]["input"]
                                        for key in keys]
        stats["lower_withdrawn"] = stats.get("lower_withdrawn", 0) + 1
        for key in keys:
            self.contradicted_inputs[key]["children_withdrawn"] += 1

    def evaluate(self, candidate, deadline=None):
        """Screen and search one candidate; returns its status.

        The stages it went through are left in ``candidate["ladder"]``.
        With a ``deadline`` (a `time.monotonic` value) a stage that would
        start past it defers the candidate (`DEFERRED`, in
        ``deadline_pending``) instead of running; without one nothing
        changes."""
        ladder = LadderRecorder(candidate)
        # An override of `_evaluate` written before deadlines exist keeps
        # its two-argument call when no deadline is in play.
        status = (self._evaluate(candidate, ladder) if deadline is None
                  else self._evaluate(candidate, ladder, deadline))
        ladder.finish(status)
        return status

    def _defer(self, candidate, stage):
        """Record ``candidate`` pending the stage ``stage`` under the round
        deadline; it is neither counted evaluated nor rejected."""
        stats = self.stats[candidate["source"]]
        stats["deferred"] = stats.get("deferred", 0) + 1
        candidate["pending_stage"] = stage
        if all(c is not candidate for c in self.deadline_pending):
            self.deadline_pending.append(candidate)
        return DEFERRED

    def _evaluate(self, candidate, ladder, deadline=None):
        if past_deadline(deadline):
            return self._defer(candidate, "search")
        stats = self.stats[candidate["source"]]
        state = candidate["state"]
        if not board_admissible(state.n(), state.w(), limits=self.board_limits):
            stats["inadmissible"] += 1
            return "inadmissible"
        if not _connected(state):
            stats["disconnected"] += 1
            return "disconnected"
        digest = state_fingerprint(state)
        if digest in self.seen:
            stats["duplicate"] += 1
            return "duplicate"
        self.seen.add(digest)
        if self.targets is not None:
            # Before the witness search: n, k and w do not depend on it.
            matching = self.targets.matching(state.n(), state.k(), state.w())
            if not matching:
                stats["off_target"] = stats.get("off_target", 0) + 1
                note_off_target(stats.setdefault("off_target_points", {}),
                                state.n(), state.k(), state.w())
                return "off target"
            for target in matching:
                self.target_stats[target.name]["in_target"] += 1
        if self.max_depth is not None and depth(candidate.get("lineage")) > self.max_depth:
            stats["too_deep"] = stats.get("too_deep", 0) + 1
            return "too deep"
        self._withdraw(candidate, stats)
        search_config = self._search_config(self.search)
        ladder.enter("search", trials=search_config.get("information_set_trials"))
        try:
            ledger, record = _tighten(state, candidate["ledger"], search_config)
        except (NoDerivation, Malformed):
            clashes = self._clashes(state, candidate["ledger"], search_config)
            if clashes:
                return self._contradicted(candidate, stats, digest, "search", clashes,
                                          candidate["ledger"])
            stats["refused"] += 1
            return "refused"
        stats["evaluated"] += 1
        point = self._point(state, ledger)
        candidate.update({"ledger": ledger, "point": point,
                          "d_upper": ledger.full.upper,
                          "d_status": "upper bound", "digest": digest})
        if point[2] is None:
            # No witness: nothing to place on the board yet.  Counted apart,
            # since it says whether the witness search is large enough.
            stats["unmeasured"] += 1
            return "unmeasured"
        if point[2] < self.min_distance:
            stats["below_min_distance"] += 1
            return "below min distance"
        board, occupied = self._board_of(state)
        if point_dominated(point, board):
            stats["dominated"] += 1
            return "dominated"
        if point[:3] in occupied:
            stats["occupied"] += 1
            return "occupied"
        if self.targets is not None and self._below_target(candidate, point):
            stats["below_target"] = stats.get("below_target", 0) + 1
            return "below target"
        found_points = self._found_points(state)
        if point_dominated(point, found_points) or point in found_points:
            stats["superseded"] += 1
            return "superseded"
        return self._evaluate_tail(candidate, ladder, deadline, "confirm",
                                   found_points)

    def _evaluate_tail(self, candidate, ladder, deadline, start, found_points):
        """The confirm, gate and deep stages from ``start`` on, then the
        promising verdict. `_evaluate` calls it after the witness search;
        `evaluate_pending` resumes a deferred candidate in it, so neither
        the search nor its counters run twice."""
        stats = self.stats[candidate["source"]]
        state, ledger, point = (candidate["state"], candidate["ledger"],
                                candidate["point"])
        board, occupied = self._board_of(state)
        at = STAGES.index(start)
        if self.confirm is not None and at <= STAGES.index("confirm"):
            if past_deadline(deadline):
                return self._defer(candidate, "confirm")
            raw_confirm = confirm_kwargs(self.confirm, point, board)
            confirm = self._search_config(raw_confirm, stage="confirm")
            if (self.confirm_backend_cap is not None
                    and isinstance(raw_confirm.get("information_set_trials"), int)
                    and raw_confirm["information_set_trials"]
                    > self.confirm_backend_cap):
                candidate["confirm_capped"] = self.confirm_backend_cap
            ladder.enter("confirm", trials=confirm.get("information_set_trials"))
            try:
                ledger, _ = _tighten(state, ledger, confirm)
            except (NoDerivation, Malformed):
                # A witness below a carried lower endpoint must not leave the
                # candidate promising at its earlier d.
                clashes = self._clashes(state, ledger, confirm)
                if clashes:
                    return self._contradicted(candidate, stats, candidate["digest"],
                                              "confirm", clashes, ledger)
            confirmed = self._point(state, ledger)
            candidate.update({"ledger": ledger, "point": confirmed,
                              "d_upper": ledger.full.upper})
            if confirmed[2] < point[2]:
                stats["lowered_on_confirm"] += 1
                point = confirmed
                if (point[2] < self.min_distance or point_dominated(point, board)
                        or point[:3] in occupied
                        or point_dominated(point, found_points) or point in found_points):
                    stats["refuted_on_confirm"] += 1
                    return "refuted on confirmation"
        if self.verifier is not None and at <= STAGES.index("gate"):
            if past_deadline(deadline):
                return self._defer(candidate, "gate")
            ladder.enter("gate")
            try:
                if getattr(self.verifier, "takes_ledger", False):
                    verified = (self.verifier(state, ledger, deadline=deadline)
                                if deadline is not None and getattr(
                                    self.verifier, "takes_deadline", False)
                                else self.verifier(state, ledger))
                elif deadline is not None and getattr(
                        self.verifier, "takes_deadline", False):
                    verified = self.verifier(state, deadline=deadline)
                else:
                    verified = self.verifier(state)
            except TimeoutError:
                if deadline is None:
                    raise
                return self._defer(candidate, "gate")
            stats["verified"] += 1
            candidate["verifier"] = verified
            gate = isinstance(verified, dict) and "passes" in verified
            d = verified.get("d") if isinstance(verified, dict) else verified
            candidate["verified_distance"] = d
            if gate and not verified["passes"]:
                # A failed gate never yields a promising candidate: the
                # verifier either found a lighter logical (refuted) or failed
                # another check (rejected).  Its lighter logical is not in the
                # candidate's ledger, so nothing here could back a lowered d.
                if isinstance(d, int) and d < point[2]:
                    candidate["d_status"] = "refuted by gate"
                    stats["refuted"] += 1
                    return "refuted"
                stats["rejected"] += 1
                return "rejected"
            if isinstance(d, int) and not isinstance(d, bool):
                if d > point[2]:
                    # A validated witness of weight point[2] exists, so an
                    # answer above it contradicts the witness; keep the bound.
                    candidate["d_status"] = "verifier disagrees with witness"
                else:
                    vpoint = point[:2] + (d, point[3])
                    if (vpoint[2] < self.min_distance
                            or point_dominated(vpoint, board)
                            or vpoint[:3] in occupied
                            or point_dominated(vpoint, found_points)
                            or vpoint in found_points):
                        stats["refuted"] += 1
                        return "refuted"
                    candidate["point"] = vpoint
                    candidate["d_status"] = (
                        "gate passed (%s)" % verified.get("tier") if gate else "verified")
        if (self.deep_verifier is not None and self.deep_mode == "inline"
                and at <= STAGES.index("deep")):
            if past_deadline(deadline):
                return self._defer(candidate, "deep")
            ladder.enter("deep", trials=getattr(self.deep_verifier, "trials", None))
            checked = deep_check(self, candidate, found_points, deadline=deadline)
            if checked == DEEP_REFUTED:
                return DEEP_REFUTED
            if checked == DEFERRED:
                return self._defer(candidate, "deep")
        if self.targets is not None and self._below_target(candidate, candidate["point"]):
            # A later stage lowered d below every matching target.
            stats["below_target"] = stats.get("below_target", 0) + 1
            return "below target"
        stats["promising"] += 1
        return "promising"

    def _finish_candidate(self, candidate, status):
        """What a finished evaluation does next: tell the allocation policy
        and the store, keep a promising find and offer the beam what the
        round loop offers it. Returns whether the candidate is promising."""
        if self.allocation is not None:
            self.allocation.observe(self, candidate, status)
        if self.store is not None:
            self.store.record(candidate, status)
        promising = status == "promising"
        if promising:
            self._record_find(candidate)
            if self.targets is not None:
                self._note_reached(candidate)
        if candidate.get("point") is not None and status in ("promising", "dominated",
                                                             "occupied"):
            self._offer_to_beam(candidate, promising=promising)
        return promising

    def _resume(self, candidate, deadline):
        """Finish a deferred candidate from its ``pending_stage``: a full
        `evaluate` when the deadline cut it before the witness search,
        otherwise the ladder tail, with the earlier stages' record kept."""
        stage = candidate.get("pending_stage", "search")
        if stage == "search":
            return (self.evaluate(candidate) if deadline is None
                    else self.evaluate(candidate, deadline=deadline))
        ladder = LadderRecorder(candidate, resume=True)
        status = self._evaluate_tail(
            candidate, ladder, deadline, stage,
            self._found_points(candidate["state"]))
        ladder.finish(status)
        return status

    def evaluate_pending(self, limit=None, deadline=None):
        """Resume the candidates a round deadline deferred, oldest first.

        Each resumes at its ``pending_stage`` under ``deadline`` (a
        `time.monotonic` value; ``None`` runs them all out). A candidate
        cut again stays pending, at the stage that cut it. Returns one
        record per candidate resumed: its source, the stage it resumed
        from and its ``status``. A resumed candidate is finished exactly
        as `step` finishes one (allocation, store, find, beam); a deferred
        one was not, so the store never holds it as evaluated."""
        records = []
        attempted = set()
        while self.deadline_pending and (limit is None or len(records) < limit):
            if past_deadline(deadline):
                break
            candidate = self.deadline_pending.pop(0)
            if id(candidate) in attempted:
                # Cut again before the deadline (a verifier expiring
                # early): one attempt per candidate per call.
                self.deadline_pending.insert(0, candidate)
                break
            attempted.add(id(candidate))
            stage = candidate.get("pending_stage", "search")
            try:
                status = self._resume(candidate, deadline)
            except Exception:
                self.deadline_pending.insert(0, candidate)
                raise
            candidate["status"] = status
            records.append({"source": candidate["source"], "stage": stage,
                            "status": status})
            if status == DEFERRED:
                continue
            candidate.pop("pending_stage", None)
            self._finish_candidate(candidate, status)
        return records

    def deep_check_pending(self, limit=None, deadline=None):
        """Deep-check the finds not yet deep-checked (at most ``limit``).

        For ``deep_mode="deferred"``, between rounds or at the end. A find
        the deep check refutes leaves ``found`` (its source's ``promising``
        count is taken back, and the finds it had displaced return); one it
        lowers stays at the lower ``d``. Returns one record per find checked
        (`machine.verification_ladder.deep_check_pending`). ``deadline``
        (a `time.monotonic` value) stops the checks when it passes; the
        rest stay pending."""
        pending = [c for c in self.found if not c.get("deep_checked")]
        changes = deep_check_pending(self, limit, deadline=deadline)
        if self.targets is not None:
            # A lowered find keeps its place in ``found`` (the deep check's
            # rule is the board's); its headroom shows whether it still
            # reaches a target.
            for candidate in pending:
                candidate["headroom"] = self.targets.headroom(
                    candidate["point"], self._board_of(candidate["state"])[0])
        if self.store is not None:
            for candidate in pending:
                if candidate.get("deep_checked"):
                    self.store.revise(candidate, candidate["status"])
        return changes

    # -- source choice ------------------------------------------------------

    def _active(self):
        return [name for name, stats in self.stats.items() if not stats["stopped"]]

    def choose_source(self):
        """UCB1 over active sources; an untried source goes first.

        With an ``allocation`` policy, the policy chooses instead."""
        if self.allocation is not None:
            return self.allocation.choose_source(self)
        active = self._active()
        if not active:
            return None
        untried = [name for name in active if self.stats[name]["rounds"] == 0]
        if untried:
            return untried[0]
        total = sum(self.stats[name]["rounds"] for name in active)

        def ucb(name):
            stats = self.stats[name]
            mean = stats["promising"] / max(1, stats["evaluated"])
            return mean + self.exploration * math.sqrt(2 * math.log(total) / stats["rounds"])
        return max(active, key=ucb)

    # -- loop -----------------------------------------------------------------

    def step(self, per_round, *, deadline=None, progress=False):
        """One round: choose a source, evaluate what it proposes.

        ``deadline`` (a `time.monotonic` value) is passed to a source with
        ``takes_deadline``, which returns what it has when the time is up
        and sets ``timed_out``; it is also threaded through evaluation:
        checked between candidates and between ladder stages, and passed
        to a verifier or deep verifier with ``takes_deadline``. A candidate
        a stage would start past it is `deferred` to `deadline_pending`
        (resumed by `evaluate_pending`), not evaluated. A round cut short
        this way neither stops the source nor counts toward ``patience``.
        A stage that cannot be interrupted (a pure-Python witness search)
        can overrun by its own length; the checks around it are the bound.

        Returns ``None`` when every source has stopped, else the round's
        record: the ``source`` chosen, what it ``proposed``, how many of
        those were ``promising``, and ``timed_out`` when cut short. With a
        ``deadline`` the record also carries ``deferred`` (how many of the
        round's candidates the deadline deferred) and ``stage_seconds``;
        with ``progress`` it also carries the round's own ``seconds`` and
        the `progress` keys (``round``, ``elapsed``, ``per_source``), and
        ``stage_seconds`` is accumulated per source in ``stats``, so a
        caller driving `step` in its own loop can log progress from the
        record alone. ``stage_seconds`` (propose/search/confirm/gate/
        deep) appears under either flag, so an overrun is attributable
        from the record alone. Without either the record is unchanged,
        so a default round log stays free of wall-clock readings and
        reproducible."""
        name = self.choose_source()
        if name is None:
            return None
        stats = self.stats[name]
        started = time.perf_counter()
        beam = self.beam if self.allocation is None else self.allocation.feed(self, name)
        source = self.sources[name]
        timed_out = False
        prop_started = time.perf_counter()
        if deadline is not None and getattr(source, "takes_deadline", False):
            candidates = source.propose(per_round, beam=beam, rng=self.rng,
                                        deadline=deadline)
            timed_out = bool(getattr(source, "timed_out", False))
        else:
            candidates = source.propose(per_round, beam=beam, rng=self.rng)
        propose_seconds = time.perf_counter() - prop_started
        stage_seconds = None
        if progress or deadline is not None:
            stage_seconds = {"propose": propose_seconds, "search": 0.0,
                             "confirm": 0.0, "gate": 0.0, "deep": 0.0}
        stats["rounds"] += 1
        stats["proposed"] += len(candidates)
        promising = []
        deferred = 0
        for candidate in candidates:
            if self.lineage is not None:
                candidate["lineage"] = self.lineage.of(candidate)
            if past_deadline(deadline):
                self._defer(candidate, "search")
                candidate["status"] = DEFERRED
                deferred += 1
                timed_out = True
                continue
            # Likewise, an `evaluate` override from before deadlines
            # keeps its one-argument call when no deadline is in play.
            status = (self.evaluate(candidate) if deadline is None
                      else self.evaluate(candidate, deadline=deadline))
            candidate["status"] = status
            if stage_seconds is not None:
                for entry in candidate.get("ladder", ()):
                    stage_seconds[entry["stage"]] = (
                        stage_seconds.get(entry["stage"], 0.0) + entry["seconds"])
            if status == DEFERRED:
                deferred += 1
                timed_out = True
                continue
            if self._finish_candidate(candidate, status):
                promising.append(candidate)
        if promising:
            stats["dry_rounds"] = 0
        elif not timed_out:
            stats["dry_rounds"] += 1
        exhausted = getattr(source, "exhausted", lambda: False)()
        if timed_out:
            stats["timed_out_rounds"] = stats.get("timed_out_rounds", 0) + 1
        elif not candidates:
            stats["stop_reason"] = "proposed nothing"
        if stats["stop_reason"] is None:
            if exhausted:
                stats["stop_reason"] = "exhausted"
            elif stats["dry_rounds"] >= self.patience:
                stats["stop_reason"] = "patience"
        stats["stopped"] = stats["stop_reason"] is not None
        spent = time.perf_counter() - started
        stats["seconds"] += spent
        # Per-stage seconds for this round were accumulated above (the
        # proposal, plus each evaluated candidate's ladder stage times)
        # and are reported under progress or a deadline; without either
        # flag the record and stats stay free of wall-clock readings
        # (pinned by test_verification_ladder's default-report tests).
        record = {"source": name, "proposed": len(candidates),
                  "promising": len(promising)}
        if timed_out:
            record["timed_out"] = True
        if any(c.get("confirm_capped") is not None for c in candidates):
            record["confirm_backend_cap"] = self.confirm_backend_cap
        if stage_seconds is not None:
            stage_seconds = {stage: round(value, 3)
                             for stage, value in stage_seconds.items()}
            record["stage_seconds"] = stage_seconds
            if deadline is not None:
                record["deferred"] = deferred
        if progress:
            totals = stats.setdefault(
                "stage_seconds",
                {"propose": 0.0, "search": 0.0, "confirm": 0.0, "gate": 0.0, "deep": 0.0})
            for stage, value in stage_seconds.items():
                totals[stage] = round(totals.get(stage, 0.0) + value, 3)
            record.update(self.progress())
            record["seconds"] = round(spent, 3)
        return record

    def progress(self):
        """Where the search stands, from the per-source counters alone.

        ``round`` is the number of rounds done so far (so the 1-based index
        of the round just done), ``elapsed`` the seconds spent in `step`
        summed over the sources, and ``per_source`` each source's
        cumulative ``rounds``, ``proposed`` and ``promising`` counts and
        whether it has ``stopped``. The counters are part of a checkpoint,
        so after `resume` these continue from the saved run.
        ``step(..., progress=True)`` adds these keys (and the round's own
        ``seconds``) to its record. ``elapsed`` is a wall-clock reading and
        differs between otherwise identical runs."""
        return {
            "round": sum(stats["rounds"] for stats in self.stats.values()),
            "elapsed": round(sum(stats["seconds"] for stats in self.stats.values()), 3),
            "per_source": {name: {"rounds": stats["rounds"],
                                  "proposed": stats["proposed"],
                                  "promising": stats["promising"],
                                  "stopped": stats["stopped"]}
                           for name, stats in self.stats.items()},
        }

    def _record_find(self, candidate):
        """Add a find; drop earlier finds it dominates (keep the frontier)."""
        if self._deep_deferred():
            # A deferred deep check may refute this find; what it displaces
            # is kept aside so it can return.
            self.evicted.extend((candidate, c) for c in self.found
                                if self._displaces(candidate, c))
        self.found = [c for c in self.found if not self._displaces(candidate, c)]
        self.found.append(candidate)

    @staticmethod
    def _displaces(candidate, earlier):
        """Whether ``candidate`` dominates the earlier find ``earlier`` of
        its own sort (the two sorts rank on separate leaderboards)."""
        return (_stabilizer_find(candidate) == _stabilizer_find(earlier)
                and point_dominated(earlier["point"], [candidate["point"]]))

    def _offer_to_beam(self, candidate, *, promising):
        """Keep the best ``beam`` states: promising finds first, then by merit.

        Seed parents enter as not promising, so once the beam is full the
        first promising finds evict them and `UnarySource` moves on from the
        seeds to the finds.  That is intended: the seeds are board entries,
        already local optima under the unary moves.
        """
        entry = {"state": candidate["state"], "ledger": candidate["ledger"],
                 "point": candidate["point"], "label": candidate.get("digest", "")[:12],
                 "promising": promising, "symmetry": candidate.get("symmetry"),
                 "provenance": candidate.get("provenance")}
        if self.targets is not None:
            entry["headroom"] = self.targets.headroom(
                candidate["point"], self._board_of(candidate["state"])[0])
        if self.lineage is not None:
            self.lineage.keep(entry["label"], candidate.get("lineage"))
        self.beam.append(entry)
        self.beam.sort(key=_beam_order)
        del self.beam[self.beam_size:]

    def _revise_beam(self, candidate, *, promising):
        """Bring the kept state of a re-checked find up to date."""
        label = candidate.get("digest", "")[:12]
        for entry in self.beam:
            if label and entry.get("label") == label:
                entry.update(ledger=candidate["ledger"], point=candidate["point"],
                             promising=promising)
        self.beam.sort(key=_beam_order)

    def run(self, *, rounds, per_round=16, seconds=None, round_seconds=None,
            checkpoint=None, checkpoint_every=1, log=None, progress=False):
        """Run up to ``rounds`` more rounds (``None``: until the time is up
        or every source has stopped) and return `report`.

        ``seconds`` bounds this call; ``round_seconds`` caps one round
        (see `step`: the deadline is read between rounds, between the
        round's candidates and ladder stages, and by sources and verifiers
        that take one, so a call overruns by at most one stage that cannot
        be interrupted; candidates a deadline defers stay in
        `deadline_pending`, for `evaluate_pending` after the call).
        ``checkpoint`` is a path rewritten
        every ``checkpoint_every`` rounds and when the call ends. ``log`` is
        the round log of an earlier call or of `resume`, to continue it.
        ``progress`` is passed to `step`, so each logged record carries the
        same progress keys a step-loop caller gets."""
        if rounds is None and seconds is None:
            raise Malformed("run needs rounds or seconds")
        log = [] if log is None else list(log)
        end = None if seconds is None else time.monotonic() + seconds
        done = 0
        while rounds is None or done < rounds:
            now = time.monotonic()
            if end is not None and now >= end:
                break
            deadline = None if round_seconds is None else now + round_seconds
            if end is not None:
                deadline = end if deadline is None else min(deadline, end)
            record = self.step(per_round, deadline=deadline, progress=progress)
            if record is None:
                break
            log.append(record)
            done += 1
            if checkpoint is not None and done % checkpoint_every == 0:
                self.save_checkpoint(checkpoint, log)
        if checkpoint is not None:
            self.save_checkpoint(checkpoint, log)
        return self.report(log)

    def save_checkpoint(self, path, log=()):
        """Write this search's state and round ``log`` to ``path``
        (`machine.search_checkpoint`)."""
        from machine.search_checkpoint import save_checkpoint
        save_checkpoint(self, path, log)

    def resume(self, path, *, rebind=False):
        """Restore the state a search built the same way saved at ``path``.

        Returns ``{"log": its rounds, "restarted_sources": names}``; pass
        the log to `run` to continue it. Only for a checkpoint this machine
        wrote. With ``rebind=True`` the board snapshot may have moved:
        finds the new board dominates are dropped and sources restore
        by parent slug (see `machine.search_checkpoint.restore_search`)."""
        from machine.search_checkpoint import load_checkpoint
        result = load_checkpoint(self, path, rebind=rebind)
        self._rebound = result.get("rebound")
        return result

    def report(self, log=()):
        """Per-source yield and the promising candidates, JSON-serializable."""
        sources = {}
        for name, stats in self.stats.items():
            hours = stats["seconds"] / 3600.0
            sources[name] = dict(stats, seconds=round(stats["seconds"], 3),
                                 promising_per_hour=(None if hours == 0
                                                     else round(stats["promising"] / hours, 2)))
            diagnostics = getattr(self.sources[name], "diagnostics", None)
            if diagnostics is not None:
                # Why a source proposed what it did (parents considered and
                # skipped, by reason); search control only.
                sources[name]["diagnostics"] = _jsonable(diagnostics())
        out = {
            "sources": sources,
            "rounds": list(log),
            "promising": [dict({
                "source": c["source"], "n": c["point"][0], "k": c["point"][1],
                "d": c["point"][2], "w": c["point"][3], "d_status": c["d_status"],
                "provenance": _jsonable(c.get("provenance")),
                "verifier": _jsonable(c.get("verifier")),
            }, **lower_fields(c.get("ledger"), c["point"][2], self.contradicted_inputs),
                **_stabilizer_fields(c))
                for c in self.found],
            "note": ("d is an upper bound from witness search unless d_status "
                     "is 'verified'; a promising candidate is a prediction"),
        }
        if self.witness_backend is not None:
            out["witness_backend"] = witness_backend_name(self.witness_backend)
        if self.confirm_backend_cap is not None:
            out["confirm_backend_cap"] = self.confirm_backend_cap
        if getattr(self, "_rebound", None) is not None:
            out["rebound"] = self._rebound
        if self.allocation is not None:
            out["allocation"] = self.allocation.report()
        if self.report_ladder:
            ladder_report(self, out, _jsonable)
        if self.deadline_pending:
            out["deadline_pending"] = [{
                "source": c["source"],
                "pending_stage": c.get("pending_stage", "search"),
                "point": list(c["point"]) if c.get("point") is not None else None,
                "provenance": _jsonable(c.get("provenance")),
            } for c in self.deadline_pending]
        if self.store is not None:
            out["store"] = self.store.report()
        if self.targets is not None:
            out["targets"] = [dict(t.as_dict(), **self.target_stats[t.name])
                              for t in self.targets]
            for entry, c in zip(out["promising"], self.found):
                entry["headroom"] = c.get("headroom")
        if self.lineage is not None:
            for entry, c in zip(out["promising"], self.found):
                entry["lineage"] = _jsonable(c.get("lineage"))
                entry["depth"] = depth(c.get("lineage"))
        if self.contradicted:
            out["contradicted"] = [{
                "source": c["source"], "n": c["state"].n(), "k": c["state"].k(),
                "w": c["state"].w(), "contradiction": c["contradiction"],
                "provenance": _jsonable(c.get("provenance")),
            } for c in self.contradicted]
            # What a maintainer corrects: the contradictions per input.
            out["contradicted_inputs"] = group_by_input(self.contradicted,
                                                        self.contradicted_inputs)
        return out


def _stabilizer_fields(candidate):
    """Report fields of a stabilizer-sort find, else ``{}`` (so a CSS
    report is unchanged): the sort, the transported Pauli interval, and
    the lightest validated witness behind ``d``."""
    state, ledger = candidate["state"], candidate.get("ledger")
    if not is_stabilizer_sort(state) or ledger is None:
        return {}
    witness = lightest_witness(state, ledger)
    return {"sort": "stabilizer", "pauli_interval": ledger.full.as_json(),
            "witness": None if witness is None else {
                "x": witness["x"], "z": witness["z"], "value": witness["value"],
                "source": witness.get("source")}}


def _beam_order(entry):
    """Promising finds first, then by headroom over a target's threshold
    (with targets; the same for every entry without), then by merit."""
    return (not entry.get("promising", False),
            headroom_order(entry["headroom"]) if "headroom" in entry else 0,
            -merit(entry["point"]))


def _jsonable(value):
    try:
        json.dumps(value)
        return value
    except TypeError:
        return json.loads(json.dumps(value, default=str))


def refine_search(board_entries, parent, *, families=None, max_n=None, **kwargs):
    """A `FrontierSearch` that refines one code with the unary moves.

    ``parent`` is a dict with ``state`` and ``ledger``. The search keeps one
    state (``beam=1``) and its only source is
    `machine.discovery_sources.UnarySource` (``families``, ``max_n``), so
    each round moves from the best state seen: the greedy descent of
    `machine.planner.run_campaign`, run by this engine, with its
    confirmation, ladder, store and checkpoints. `run_campaign` keeps what
    this does not do: a distance target, staged depths and priced moves.
    ``kwargs`` go to `FrontierSearch`."""
    from machine.discovery_sources import UnarySource
    kwargs.setdefault("beam", 1)
    return FrontierSearch(board_entries, [UnarySource(families, max_n=max_n)],
                          parents=[parent], **kwargs)


def run_frontier_search(board, sources, *, rounds=20, per_round=16, **kwargs):
    """Load a board snapshot (as `planner.load_board` reads one) and run."""
    from machine.board import board_entries
    entries = board_entries(board) if not (
        isinstance(board, list) and board and isinstance(board[0], tuple)) else board
    search = FrontierSearch(entries, sources, **kwargs)
    return search.run(rounds=rounds, per_round=per_round)
