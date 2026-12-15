"""Consumer-side planner for the priced CSS construction calculus.

This module is a *consumer* of the priced calculus, not part of it.  It
proposes operation applications by enumerating the moves the consumer already
admits (`apply_operation`), transporting the interval ledger through each one,
and classifying the result as ``certify`` / ``prune`` / ``re-measure`` against
a target.  It never applies a move, never recomputes a distance, price, or
witness, and never discharges an obligation: those remain the consumer's and
the calculus's respectively.  In particular the
planner never imports an exact-distance oracle.  An opt-in ``deep_verify``
callable supplied by the caller may screen candidates, but it is external to
the planner, never writes a distance into a ledger, and never changes a
verdict or an obligation.

The core moves are check deletion, the move that produced results in the
deletion campaigns, and the other single-qubit-removing moves (peel,
puncture).  Search control (beam
width, depth, memoisation) is consumer configuration and lives in the
caller.

Issue #121 adds the two cheap screens that a deletion campaign on the
qLDPC challenge board used before its witness search (in that campaign,
28,913 of 88,592
essential single-check deletions -- 33% -- discarded as freeing a bare
qubit, "a structural filter on column weights"; 40 gate-passing candidates
reduced to 18 by domination before filing):

- the **bare-qubit screen** drops a candidate whose child keeps a qubit no
  displayed check touches: that child's distance is exactly 1 by
  construction, so witness search on it can never pay;
- the **domination reduction** drops a candidate that is strictly dominated
  on every axis the ledger exports by another survivor.

Both are consumer configuration, not calculus data; the calculus's
transport rules are untouched.

The bounded search over supports runs after the two screens:
``bounded_support_search`` enumerates the supports of a child in increasing
weight, under a recorded budget (``budget`` evaluated
supports, ``max_weight``), and reports the lightest logical operator it
finds in each sector together with how much of the search space it
covered.  A found witness enters the ledger only through the consumer's
own transport (``DistanceLedger.propagate`` with the witness supplied as a
post-step observation, so ``validate_witness`` checks it and the upper
endpoint tightens as for any supplied witness).  A sector where nothing is
found is recorded as "no survivor found up to weight ``w``" and licenses
nothing: lower endpoints are never raised by the search, however much of
the space it covered (`spec/CLAIMS.md`, *Admission*: heuristic search
outcomes).  ``plan`` runs
the search on every surviving child when ``support_search`` is set.

Sector-swap exploitation: when a consumer targets one
sector and the carried ledger says the other sector is the stronger one,
``E-LOCAL-HADAMARD`` at ``T = Q`` exchanges them exactly and leaves the
full distance unchanged (§4.27), so ``plan`` offers the swap as a candidate
under ``sector_swap=True`` and ``bounded_sector_search`` applies it once,
at the start, before searching.  The record of
``priced_calculus.sector_swap_exploitation`` states the reason and the
full-distance invariance; the swap is a presentation symmetry exploited
for a sector-specific target, never a distance move
(`DERIVED_RELATIONS.md` §2b).
"""


import copy
import itertools
import json
import math
import os
import random
import re
import warnings
from fractions import Fraction

from machine.layout import (
    LOCALITY_CLASS_ORDER,
    PlacedLayout,
    layout_verdict,
    place_layout,
    restrict_layout,
)
from machine.state import identifier_rank as _identifier_rank
from machine.priced_calculus import (
    heuristic_outcome,
    CodeState,
    DistanceLedger,
    Interval,
    NoDerivation,
    Malformed,
    apply_operation,
    commutes,
    in_span,
    sector_swap_exploitation,
    support_mask,
    tanner_components,
)
from machine.board import (
    _SLUG,
    board_entries as _board_entries,
    board_items as _board_items,
    entry_axes as _entry_axes,
    point_dominated,
    points_advanced,
)
from machine.connectivity import board_connected


# Applicability diagnostics.  These are
# consumer search-control records, not calculus data: they say *why* an
# enumerated move did not reach the candidate list, and never move a ledger
# endpoint or discharge an obligation (spec/CLAIMS.md, Admission).
from machine.move_families import (  # noqa: E402
    BY_ID as _REGISTRY_BY_ID,
    FAMILIES as _REGISTRY,
    CROSS_SORT_FAMILIES,
    enumerate_moves,
    resolve_families,
)

ENUMERATED_FAMILIES = frozenset(f.id for f in _REGISTRY if f.stage == "enumerate")

MOVE_FAMILIES = ("C-DELETE-CHECK", "C-ADD-CHECK", "E-PEEL", "E-PUNCTURE",
                 "E-EXTEND", "E-GRAFT", "E-SPLIT", "E-LOCAL-HADAMARD",
                 "P-REBASE")
OPT_IN_FAMILIES = ("C-ADD-CHECK", "E-SPLIT", "P-REBASE")
# Default bounds of the two opt-in families with large domains.
ADD_CHECK_DEFAULTS = dict(_REGISTRY_BY_ID["C-ADD-CHECK"].config)
SPLIT_DEFAULTS = dict(_REGISTRY_BY_ID["E-SPLIT"].config)
BOARD_OBJECTIVE = "board"
DROP_REASONS = ("enumerated", "apply_fail", "bare_qubit", "k_zero",
                "disconnected",
                "locality", "derive_fail", "min_upper", "min_lower",
                "max_lower_drop", "deep_refuted", "screened", "dominated",
                "over_budget", "survived", "improving")


def new_family_record(enabled=True, **extra):
    """One family's fresh counters: every drop reason, refusals, verifier counts.

    Every family record, whether built by `new_applicability_record` or
    created on demand for a family outside ``MOVE_FAMILIES`` (C-COLUMN-CNOT,
    A-QUOTIENT, C-DIRECT-SUM, E-GLUE, the pool moves), starts from this, so
    `_note_drop` finds every ``DROP_REASONS`` key.  ``extra`` adds
    family-specific counters (``over_weight_cap``, say).
    """
    record = {"enabled": bool(enabled)}
    for reason in DROP_REASONS:
        record[reason] = 0
    # The failed premise behind each ``apply_fail``, by name.
    record["refusals"] = {}
    # Most frequent blocking reason once no candidate survives.
    record["blocking"] = None
    # What the verifier said about the children it was asked about:
    # counts, not drop reasons.
    record["verifier_answered"] = 0
    record["verifier_unanswered"] = 0
    record["verifier_errors"] = 0
    # How many of the answers above came from the verifier cache
    # rather than a call (`plan`'s ``verifier_cache``).
    record["verifier_cached"] = 0
    record.update(extra)
    return record


def new_applicability_record(enabled=None):
    """Fresh per-family counters; ``enabled`` marks families asked to run."""
    enabled = enabled or {}
    record = {}
    for family in MOVE_FAMILIES:
        # The opt-in families: a default record says they were not asked
        # for, which is different from "asked and failed".
        # E-LOCAL-HADAMARD (T=Q) is default-on.
        default_enabled = family not in OPT_IN_FAMILIES
        record[family] = new_family_record(
            enabled.get(family, default_enabled))
    return record


# The drop stages that can block a family.  ``enumerated`` and
# ``survived`` are totals and ``improving`` annotates survivors, so none of
# them is a reason.
BLOCKING_STAGES = ("apply_fail", "bare_qubit", "k_zero", "disconnected",
                   "locality",
                   "derive_fail", "min_upper", "min_lower", "max_lower_drop",
                   "deep_refuted", "screened", "dominated", "over_budget")


def applicability_blocking(diagnostics, candidates=None):
    """Set each family's ``blocking`` in an applicability record, in place.

    ``blocking`` is ``None`` for a family that was not asked for
    (``enabled`` false: not tried differs from tried and empty) and for a
    family with a usable child.  Otherwise it is the most frequent reason
    its candidates were lost, ties broken by name, or ``"empty domain"``
    when nothing was enumerated.  The reasons are the counts of
    ``BLOCKING_STAGES``, with each ``apply_fail`` counted once: under the
    premise ``refusals`` names when one was recorded, and as
    ``apply_fail`` only for the remainder.

    Without ``candidates`` a child is usable when it ``survived`` the
    search's own stages.  With ``candidates`` (the list `plan` returned,
    as a campaign reads it) a child is usable only when its verdict is not
    ``prune``; the family's pruned children are recorded as
    ``verdict_prune`` and count as a reason, since they derived and were
    dropped by the target verdict.  Returns the record.  This is search
    control: it reads counts and verdicts only.
    """
    usable, pruned = {}, {}
    if candidates is not None:
        for cand in candidates:
            operation = cand.get("operation")
            family = operation.get("op") if isinstance(operation, dict) else None
            tally = pruned if cand.get("verdict") == "prune" else usable
            tally[family] = tally.get(family, 0) + 1
    for family, counts in diagnostics.items():
        if not isinstance(counts, dict):
            continue
        if candidates is not None:
            counts["verdict_prune"] = pruned.get(family, 0)
        if not counts.get("enabled", True):
            counts["blocking"] = None
            continue
        if candidates is None:
            alive = counts.get("survived", 0)
        else:
            alive = usable.get(family, 0)
        if alive > 0:
            counts["blocking"] = None
            continue
        reasons = {stage: counts[stage] for stage in BLOCKING_STAGES
                   if counts.get(stage, 0) > 0}
        refusals = counts.get("refusals") or {}
        if refusals:
            rest = counts.get("apply_fail", 0) - sum(refusals.values())
            reasons.pop("apply_fail", None)
            if rest > 0:
                reasons["apply_fail"] = rest
            for premise, count in refusals.items():
                reasons[premise] = reasons.get(premise, 0) + count
        if counts.get("verdict_prune", 0) > 0:
            reasons["verdict_prune"] = counts["verdict_prune"]
        if reasons:
            counts["blocking"] = max(sorted(reasons),
                                     key=lambda name: reasons[name])
        elif counts.get("enumerated", 0) == 0:
            counts["blocking"] = "empty domain"
        else:
            counts["blocking"] = None
    return diagnostics


def refusal_reason(exc):
    """The failed premise an exception names, with row identifiers erased.

    ``Independent(a3; pres) fails`` and ``Independent(a7; pres) fails`` are
    one reason, so the counts group by premise and not by row.
    """
    return re.sub(r"\(([^,;()]+)([,;])", r"(r\2", str(exc))


def _note_drop(diagnostics, operation, reason, detail=None):
    """Attribute one dropped candidate to its family and first drop reason.

    ``detail`` is the exception of an ``apply_fail``; its premise is counted
    under the family's ``refusals``.
    """
    if diagnostics is None:
        return
    family = operation.get("op") if isinstance(operation, dict) else None
    if family in ("C-DIRECT-SUM", "E-GLUE") and family not in diagnostics:
        diagnostics[family] = new_family_record()
    if family in diagnostics:
        diagnostics[family][reason] += 1
        if detail is not None:
            refusals = diagnostics[family].setdefault("refusals", {})
            key = refusal_reason(detail)
            refusals[key] = refusals.get(key, 0) + 1


LAYOUT_AXES = ("radius", "locality")


def _objective_axis(objective):
    if isinstance(objective, dict):
        return objective.get("axis", "distance")
    return objective if isinstance(objective, str) else None


def _class_rank(name):
    return LOCALITY_CLASS_ORDER.index(name)


def _locality_filter(require_locality, max_radius):
    """The caller's locality screen as a predicate on a verdict, or None."""
    if require_locality is None and max_radius is None:
        return None
    if (require_locality is not None
            and require_locality not in LOCALITY_CLASS_ORDER):
        raise Malformed("require_locality must be one of %s"
                        % ", ".join(LOCALITY_CLASS_ORDER))
    cap = None
    if max_radius is not None:
        try:
            if isinstance(max_radius, (bool, str)):
                raise ValueError
            cap = Fraction(max_radius)
        except (TypeError, ValueError, ArithmeticError):
            raise Malformed("max_radius must be a finite number")
        if cap < 0:
            raise Malformed("max_radius must be non-negative")

    def admits(verdict):
        if verdict is None:
            return False
        # Classes nest: a tighter class qualifies for a looser requirement.
        if (require_locality is not None and
                _class_rank(verdict["class"]) > _class_rank(require_locality)):
            return False
        return cap is None or verdict["radius_squared"] <= cap * cap

    return admits


def objective_improvement(candidate, parent_state, parent_ledger, objective,
                          target_sector, *, layout=None):
    """Whether ``candidate`` improves the caller's chosen search axis.

    ``objective`` is ``"distance"`` (the default: the carried sector interval,
    via ``sector_targeted_improvement``), ``"weight"`` (max displayed check
    weight), ``"n"``, ``"k"``, a dict with an ``axis`` and optional ``targets``
    (a set of admissible child values), or a callable
    ``(child, parent_state, parent_ledger) -> bool``.  This is consumer search
    control: it selects candidates and computes no distance or price.

    ``"board"`` reads the board annotations `plan` attaches when it is given a
    snapshot (``board_annotation``): see ``board_objective_improvement``.

    ``"radius"`` (a strictly smaller interaction radius) and ``"locality"``
    (a strictly tighter locality class) compare the child with the parent in
    ``layout``, the parent's layout.  A child that inherits no layout never
    improves.  ``targets`` applies to ``"locality"`` only.
    """
    if callable(objective):
        import inspect as _inspect
        try:
            _sig = _inspect.signature(objective)
            _params = list(_sig.parameters.values())
        except (TypeError, ValueError):
            _params = []
        if len(_params) >= 4:
            return bool(objective(candidate["state"], candidate.get("ledger"),
                                 parent_state, parent_ledger))
        return bool(objective(candidate["state"], parent_state, parent_ledger))
    if objective is None or objective in ("distance", "sector"):
        improves, _, _, _ = sector_targeted_improvement(
            candidate, parent_ledger, target_sector)
        return bool(improves)
    if objective == BOARD_OBJECTIVE:
        return board_objective_improvement(candidate)
    if isinstance(objective, dict):
        axis = objective.get("axis", "distance")
        targets = objective.get("targets")
        if targets is not None:
            if axis == "radius":
                raise Malformed("the radius objective takes no targets; "
                                "use max_radius")
            if axis == "locality":
                before, after = _layout_pair(candidate, parent_state, layout)
                return (after is not None and after["class"] in targets
                        and after["class"] != before["class"])
            if axis == "weight":
                _child_w = max([len(r.support) for r in candidate["state"].rows] + [0])
                _parent_w = max([len(r.support) for r in parent_state.rows] + [0])
                return (_child_w in targets and _child_w != _parent_w)
            if axis == "n":
                _child_n = candidate.get("n", candidate["state"].n())
                return (_child_n in targets and _child_n != parent_state.n())
            if axis == "k":
                _child_k = candidate.get("k", candidate["state"].k())
                return (_child_k in targets and _child_k != parent_state.k())
            # Fall through to the plain axis comparison for other axes.
        return objective_improvement(candidate, parent_state, parent_ledger,
                                     axis, target_sector, layout=layout)
    if objective in LAYOUT_AXES:
        before, after = _layout_pair(candidate, parent_state, layout)
        if after is None:
            return False
        if objective == "radius":
            return after["radius_squared"] < before["radius_squared"]
        return _class_rank(after["class"]) < _class_rank(before["class"])
    child = candidate["state"]
    if objective == "weight":
        parent_w = max([len(r.support) for r in parent_state.rows] + [0])
        child_w = max([len(r.support) for r in child.rows] + [0])
        return child_w < parent_w
    if objective == "n":
        return child.n() < parent_state.n()
    if objective == "k":
        return child.k() > parent_state.k()
    if objective in ("board_frontier", "frontier"):
        if "advances_by" not in candidate or "board_dominated" not in candidate:
            raise Malformed("the board_frontier objective needs an annotated candidate (pass board=)")
        return not candidate["board_dominated"] and candidate["advances_by"] > 0
    raise Malformed("unknown search objective %r" % (objective,))


def _layout_pair(candidate, parent_state, layout):
    """The parent's and the child's layout verdicts for a layout objective."""
    if layout is None:
        raise Malformed("the radius and locality objectives need a layout")
    placed = layout
    if not (isinstance(layout, PlacedLayout)
            and set(layout.coordinates) == set(parent_state.Q)):
        placed = place_layout(layout, parent_state)
    if "locality" in candidate:
        after = candidate["locality"]
    else:
        child = candidate["state"]
        after = layout_verdict(restrict_layout(placed, child), child)
    return layout_verdict(placed, parent_state), after


def constructor_candidates(parent_state, parent_ledger, specs, target,
                           objective, target_sector):
    """Evaluate typed constructor specs as candidates in the planner's shape.

    Each derived child gets a ``DistanceLedger.for_constructed`` ledger (which
    starts at ``[0, +inf)``: **no automatic distance rule**) and a structural
    profile flagging direct sums before staging.  Non-deriving specs are
    recorded with a reason rather than silently skipped.  A spec whose
    constructor derives but whose ledger inputs are refused is recorded as
    ``derived: True`` with ``ledger_refused`` and no candidate, so the two
    cases stay apart in the record.
    """
    from machine.constructors import (LEDGER_INPUT_KEYS, construct,
                                      structural_profile)
    from machine.intervals import DistanceLedger as _Ledger

    out = []
    for spec in specs:
        if not isinstance(spec, dict):
            out.append({"constructor": "?", "spec": spec, "derived": False,
                        "reason": "Malformed: a constructor spec is a dict"})
            continue
        name = spec.get("constructor", "?")
        entry = {"constructor": name, "spec": spec, "derived": False}
        try:
            res = construct(spec)
            child = res["state"]
            child.validate()
        except (NoDerivation, Malformed) as exc:
            reason = "%s: %s" % (type(exc).__name__, str(exc))
            # Re-run without the ledger inputs only to classify the failure:
            # if the bare spec derives, the constructor did and the refusal
            # belongs to the ledger inputs.
            bare = {k: v for k, v in spec.items() if k not in LEDGER_INPUT_KEYS}
            if len(bare) == len(spec):
                entry["reason"] = reason
                out.append(entry)
                continue
            try:
                child = construct(bare)["state"]
                child.validate()
            except (NoDerivation, Malformed):
                entry["reason"] = reason
                out.append(entry)
                continue
            profile = structural_profile(child)
            entry.update({"derived": True, "ledger_refused": reason,
                          "connected": profile["connected"],
                          "blocks": profile["blocks"]})
            out.append(entry)
            continue
        ledger = res.get("ledger")
        if ledger is None:
            ledger = _Ledger.for_constructed(child)
        profile = structural_profile(child)
        candidate = {
            "operation": {"op": name, "constructor": name},
            "state": child,
            "ledger": ledger,
            "verdict": ledger.decide(target) if target is not None else None,
            "n": child.n(),
            "k": child.k(),
            "connected": profile["connected"],
            "constructor_profile": profile,
        }
        entry.update({"derived": True, "candidate": candidate,
                      "connected": profile["connected"],
                      "blocks": profile["blocks"]})
        out.append(entry)
    return out


def seeded_parents(target, *, max_qubits=8):
    """Starting parents built from ``constructor_seed_specs``, no hand specs.

    Returns the `constructor_candidates` entries of every seed; an entry's
    ``candidate`` holds the ``state`` and ``ledger`` a campaign starts from.
    """
    from machine.constructors import constructor_seed_specs
    return constructor_candidates(
        None, None, constructor_seed_specs(max_qubits=max_qubits), target,
        "distance", None)


COMPOSITIONAL_OPERATIONS = (
    "A-PRODUCT",
    "A-CONCAT",
    "A-PULLBACK",
    "A-PUSHOUT",
    "E-GLUE",
)


def tanner_connected(state):
    """Whether ``state``'s displayed Tanner graph forms a single connected component."""
    if not isinstance(state, CodeState):
        raise Malformed("tanner_connected needs a CodeState")
    if state.n() == 0:
        return False
    from collections import deque
    from machine.layout_provider import qubit_graph
    graph = qubit_graph(state)
    start = state.Q[0]
    seen = {start}
    queue = deque([start])
    while queue:
        node = queue.popleft()
        for nbr in graph[node]:
            if nbr not in seen:
                seen.add(nbr)
                queue.append(nbr)
    return len(seen) == len(state.Q)


def _trivial_composition_reason(state):
    """Return a reason string if ``state`` is a trivial composition, else ``None``."""
    if state.n() == 0:
        return "empty_state"
    if not state.rows:
        return "no_checks"
    if state.k() <= 0:
        return "zero_logical_qubits"
    if has_bare_qubit(state):
        return "bare_qubit"
    return None


def _normalize_pool_entries(pool):
    """Normalize a pool of ``(CodeState, DistanceLedger)`` or dict entries."""
    from machine.intervals import DistanceLedger as _Ledger
    entries = []
    for idx, item in enumerate(pool):
        if isinstance(item, dict):
            state = item.get("state")
            ledger = item.get("ledger")
            layout = item.get("layout")
            label = item.get("label", idx)
        elif isinstance(item, (tuple, list)) and len(item) == 2:
            state, ledger = item
            layout = None
            label = idx
        else:
            raise Malformed("pool entry %d must be (CodeState, DistanceLedger) or a dict" % idx)
        if not isinstance(state, CodeState):
            raise Malformed("pool entry %d state must be a CodeState" % idx)
        if not isinstance(ledger, _Ledger):
            raise Malformed("pool entry %d ledger must be a DistanceLedger" % idx)
        state.validate()
        entries.append({
            "index": idx,
            "label": label,
            "state": state,
            "ledger": ledger,
            "layout": layout,
        })
    return entries


def _find_css_morphism(src, dst, *, max_search=256):
    """Find a valid CSS qubit map ``src.Q -> dst.Q`` if one exists within budget."""
    from machine.constructors import _check_css_morphism
    if not src.Q:
        return {}
    if not dst.Q:
        return None
    # Fast check: constant map to dst.Q[0] works whenever every row of src has even weight.
    const_map = {q: dst.Q[0] for q in src.Q}
    try:
        _check_css_morphism(src, dst, const_map, "morphism")
        if len(dst.Q) == 1 or len(src.Q) > 6:
            return const_map
    except NoDerivation:
        const_map = None

    total = len(dst.Q) ** len(src.Q)
    if total > max_search:
        return const_map

    # Prefer non-constant maps first when small enough to search.
    src_qs = list(src.Q)
    dst_qs = list(dst.Q)
    for combo in itertools.product(dst_qs, repeat=len(src_qs)):
        if len(set(combo)) <= 1 and const_map is not None:
            continue
        mapping = dict(zip(src_qs, combo))
        try:
            _check_css_morphism(src, dst, mapping, "morphism")
            return mapping
        except NoDerivation:
            continue
    return const_map


def _pushout_identification(left, right):
    """A qubit pair ``(q1, q2)`` the bare one-qubit pushout may identify.

    Identifying ``q1`` of ``left`` with ``q2`` of ``right`` makes a left
    row and a right row of opposite sectors overlap in exactly that qubit
    when both contain it, so the pushout refuses (``pushout_code``: the
    rows do not commute) unless no X row of one side and Z row of the
    other both touch the pair.  Returns the first compatible pair, pairs
    whose qubits both lie in some row first (so the glued qubit joins the
    two Tanner graphs), or ``None`` when none is compatible: in particular
    whenever every qubit of both parents lies in rows of both sectors.
    This is a pre-filter on the refusal ``pushout_code`` would raise, not
    a new condition.
    """
    def sectors(state):
        out = {q: set() for q in state.Q}
        for row in state.rows:
            for q in row.support:
                out[q].add(row.sector)
        return out

    left_s, right_s = sectors(left), sectors(right)
    fallback = None
    for q1 in left.Q:
        for q2 in right.Q:
            a, b = left_s[q1], right_s[q2]
            if ("X" in a and "Z" in b) or ("Z" in a and "X" in b):
                continue
            if a and b:
                return (q1, q2)
            if fallback is None:
                fallback = (q1, q2)
    return fallback


def _synthesize_seam_checks(left, right, *, max_seams=1, max_pair_qubits=32):
    """Find commuting seam checks bridging ``left`` and ``right``.

    Searches weight-1 sides first, then weight-2 qubit pairs on each side
    (for factors up to ``max_pair_qubits``) so codes with ``d >= 2`` and no
    weight-1 stabilizers (such as ``[[4,2,2]]`` or ``[[8,2,2]]`` toric codes)
    still yield commuting seams.
    """
    import itertools
    from machine.gf2 import in_span
    left_x = [row.mask for row in left.sector_rows("X")]
    left_z = [row.mask for row in left.sector_rows("Z")]
    right_x = [row.mask for row in right.sector_rows("X")]
    right_z = [row.mask for row in right.sector_rows("Z")]

    def _side_masks(qs, opp_rows):
        masks = []
        for q in qs:
            m = 1 << q
            if all((m & r).bit_count() % 2 == 0 for r in opp_rows):
                masks.append(((q,), m))
        if len(qs) <= max_pair_qubits:
            for q1, q2 in itertools.combinations(qs, 2):
                m = (1 << q1) | (1 << q2)
                if all((m & r).bit_count() % 2 == 0 for r in opp_rows):
                    masks.append(((q1, q2), m))
        return masks

    seams = []
    for sector in ("Z", "X"):
        opp = "X" if sector == "Z" else "Z"
        opp_left = left_x if opp == "X" else left_z
        opp_right = right_x if opp == "X" else right_z
        same_left = left_z if sector == "Z" else left_x
        same_right = right_z if sector == "Z" else right_x
        left_cands = _side_masks(left.Q, opp_left)
        right_cands = _side_masks(right.Q, opp_right)
        for qa_tuple, ma in left_cands:
            for qb_tuple, mb in right_cands:
                if in_span(ma, same_left) and in_span(mb, same_right):
                    continue
                seams.append((sector, qa_tuple + qb_tuple))
                if len(seams) >= max_seams:
                    return seams
    return seams


def _relabel_layout(layout, state, sigma):
    """``layout`` of ``state`` with each qubit renamed by ``sigma``.

    Keeps the coordinates and ``layers`` and renames the qubits, so the
    relabeled layout places ``sigma[q]`` where ``layout`` placed ``q``.
    Returns ``None`` when ``layout`` is ``None``, and raises ``ValueError``
    when it has a shape this helper does not read, so the caller records
    ``layout_error`` as ``compose_layouts`` does for a disjoint pair.
    """
    if layout is None:
        return None
    try:
        if isinstance(layout, dict) and "coordinates" in layout:
            qubits = list(layout.get("qubits", state.Q))
            coords = list(layout["coordinates"])
            if len(qubits) != len(coords):
                raise ValueError(
                    "right layout has %d qubits but %d coordinates"
                    % (len(qubits), len(coords)))
            return {
                "qubits": [sigma[q] for q in qubits],
                "coordinates": coords,
                "layers": layout.get("layers", 1),
            }
        if isinstance(layout, dict):
            return {sigma[q]: layout[q] for q in layout}
    except (KeyError, TypeError) as exc:
        raise ValueError(
            "right layout cannot be relabeled: %s: %s"
            % (type(exc).__name__, exc)) from exc
    raise ValueError("right layout has an unreadable shape %r"
                     % (type(layout).__name__,))


def compositional_search(
    pool,
    target=None,
    *,
    operations=None,
    include_disconnected=False,
    include_trivial=False,
    max_candidates=None,
    seam_checks=None,
    seam_certificate=None,
    interfaces=None,
    subcodes=None,
    pullback_specs=None,
    pushout_specs=None,
    compose_layout=True,
):
    """Pool-based multi-parent compositional search.

    Pairs frontier parents from ``pool`` to propose ``A-PRODUCT``,
    ``A-CONCAT``, ``A-PULLBACK``, ``A-PUSHOUT``, and ``E-GLUE`` candidates,
    filtering disconnected, trivial, or uncertified-glue compositions with
    ``structural_profile`` and ``tanner_connected`` and attaching verdicts.
    This function filters candidates only; it does not rank or order them.

    Pairing convention: ``A-PRODUCT`` and ``A-PULLBACK`` iterate over
    ``i <= j`` (including self-pairs ``(i, i)``); ``A-PUSHOUT`` and
    ``E-GLUE`` iterate over distinct pairs ``i < j``; ``A-CONCAT`` iterates
    over all ordered pairs ``(i, j)``.

    For ``E-GLUE``, ``seam_certificate`` must be ``None`` or a callable
    ``(left_state, right_state, seams) -> certificate | None`` so each pair
    receives its own §2e seam certificate.  Pairs without a certificate are
    recorded under ``filtered`` with ``reason="seam_certificate_missing"``
    (matching ``DistanceLedger.glue``) and counted in ``stats["errors"]``:
    the pair was proposed, and the caller's certificate hook answered
    nothing for it.  When a pair's qubit or ``used``
    sets overlap (seeded codes all use the labels ``0..n-1``), the right
    parent's state and ledger are first renamed with
    ``compositional_pool.relabel_disjoint``; the renaming ``sigma`` is
    carried on the candidate or ``filtered`` record, the seam callables see
    the renamed right state, and a right layout is renamed consistently
    (coordinates kept); a right layout that cannot be renamed is recorded
    as the candidate's ``layout_error``, as a failed ``compose_layouts`` is.
    A static ``seam_checks`` list cannot be renamed, so such a pair is
    recorded as ``static_seam_checks_overlapping_namespaces``; a pair with
    no seam check is recorded as ``no_seam_checks``.  Both are counted in
    ``stats["filtered_incompatible"]``.

    Accounting invariant: every ``filtered`` record is counted exactly once,
    so ``len(filtered) == stats["filtered_disconnected"] +
    stats["filtered_trivial"] + stats["filtered_incompatible"] +
    stats["errors"]``.

    For ``A-PUSHOUT`` without ``subcodes`` the subcode is one bare qubit,
    and the identified qubit pair is chosen by ``_pushout_identification``
    (``psi1``/``psi2`` are carried on the candidate); a pair with no
    sector-compatible qubit is recorded as ``no_sector_compatible_qubit``.
    With caller ``subcodes``, a missing CSS morphism is recorded as
    ``no_css_morphism`` and a pushout whose rows anticommute as
    ``pushout_rows_anticommute``.  These correct refusals are counted in
    ``stats["filtered_incompatible"]``, not ``stats["errors"]``.

    A pair the operation cannot apply to is recorded under ``filtered`` and
    counted in ``stats["filtered_incompatible"]`` rather than skipped
    silently: ``A-CONCAT`` with ``inner_level_unavailable`` (the inner code's
    `tower_level_data` is not computed, with its reason) or
    ``k_in_does_not_divide_outer``, and the default ``A-PULLBACK`` with
    ``no_css_morphism`` (naming the side with no morphism to the interface).
    """
    from machine.constructors import (
        concatenate,
        css_tensor_product,
        lift_concat_witnesses,
        lift_product_witnesses,
        pullback_code,
        pushout_code,
        structural_profile,
        tower_level_data,
    )
    from machine.intervals import DistanceLedger as _Ledger
    from machine.layout_provider import compose_layouts

    ops = tuple(COMPOSITIONAL_OPERATIONS if operations is None else operations)
    for op in ops:
        if op not in COMPOSITIONAL_OPERATIONS:
            raise Malformed("unknown compositional operation %r" % (op,))
    if seam_certificate is not None and not callable(seam_certificate):
        raise Malformed(
            "seam_certificate must be a callable (left_state, right_state, seams) -> certificate | None"
        )

    entries = _normalize_pool_entries(pool)
    candidates = []
    filtered = []
    stats = {
        "pool_size": len(entries),
        "proposed": 0,
        "accepted": 0,
        "filtered_disconnected": 0,
        "filtered_trivial": 0,
        "filtered_incompatible": 0,
        "errors": 0,
    }

    def _record_candidate(op_name, op_meta, left_e, right_e, child, ledger, extra=None):
        if max_candidates is not None and len(candidates) >= max_candidates:
            return
        stats["proposed"] += 1
        # A filtered record keeps the right parent's renaming, so it can be
        # read against the pool as a candidate record can.
        _carried = ({"sigma": extra["sigma"]}
                    if extra and extra.get("sigma") is not None else {})
        profile = structural_profile(child)
        tanner_ok = tanner_connected(child)
        if not include_disconnected and (not profile["connected"] or not tanner_ok):
            stats["filtered_disconnected"] += 1
            filtered.append({
                "operation": op_meta,
                "parents": (left_e["index"], right_e["index"]),
                "reason": "disconnected",
                "connected": profile["connected"],
                "tanner_connected": tanner_ok,
                "blocks": profile["blocks"],
                **_carried,
            })
            return
        trivial = _trivial_composition_reason(child)
        if not include_trivial and trivial is not None:
            stats["filtered_trivial"] += 1
            filtered.append({
                "operation": op_meta,
                "parents": (left_e["index"], right_e["index"]),
                "reason": trivial,
                "n": child.n(),
                "k": child.k(),
                **_carried,
            })
            return
        cand = {
            "operation": op_meta,
            "parents": (left_e["index"], right_e["index"]),
            "state": child,
            "ledger": ledger,
            "verdict": ledger.decide(target) if target is not None else None,
            "n": child.n(),
            "k": child.k(),
            "connected": profile["connected"],
            "tanner_connected": tanner_ok,
            "constructor_profile": profile,
        }
        if extra:
            cand.update(extra)
        candidates.append(cand)
        stats["accepted"] += 1

    def _record_skip(op_name, left_e, right_e, reason, **detail):
        # A pair the operation cannot apply to is a correct refusal, not an
        # error; it is recorded so a pool that yields nothing says why.
        stats["filtered_incompatible"] += 1
        entry = {
            "operation": {"op": op_name},
            "parents": (left_e["index"], right_e["index"]),
            "reason": reason,
        }
        entry.update(detail)
        filtered.append(entry)

    def _record_error(op_name, left_e, right_e, exc):
        stats["proposed"] += 1
        stats["errors"] += 1
        filtered.append({
            "operation": {"op": op_name},
            "parents": (left_e["index"], right_e["index"]),
            "reason": "%s: %s" % (type(exc).__name__, str(exc)),
        })

    n_pool = len(entries)

    if "A-PRODUCT" in ops:
        for i in range(n_pool):
            for j in range(i, n_pool):
                if max_candidates is not None and len(candidates) >= max_candidates:
                    break
                left_e, right_e = entries[i], entries[j]
                try:
                    child, _ = css_tensor_product(left_e["state"], right_e["state"])
                    try:
                        lifted = lift_product_witnesses(
                            left_e["state"], right_e["state"], state=child,
                            left_witnesses=left_e["ledger"].witnesses,
                            right_witnesses=right_e["ledger"].witnesses,
                        )
                    except (NoDerivation, Malformed):
                        lifted = None
                    ledger = _Ledger.for_constructed(child, witnesses=lifted)
                    _record_candidate(
                        "A-PRODUCT", {"op": "A-PRODUCT", "constructor": "A-PRODUCT"},
                        left_e, right_e, child, ledger,
                    )
                except (NoDerivation, Malformed) as exc:
                    _record_error("A-PRODUCT", left_e, right_e, exc)

    if "A-CONCAT" in ops:
        for i in range(n_pool):
            for j in range(n_pool):
                if max_candidates is not None and len(candidates) >= max_candidates:
                    break
                left_e, right_e = entries[i], entries[j]
                level = tower_level_data(right_e["state"])
                if level.get("status") != "computed":
                    _record_skip("A-CONCAT", left_e, right_e,
                                 "inner_level_unavailable",
                                 detail=level.get("reason"))
                    continue
                k_in = level["k_in"]
                if k_in <= 0 or left_e["state"].n() == 0 or left_e["state"].n() % k_in != 0:
                    _record_skip("A-CONCAT", left_e, right_e,
                                 "k_in_does_not_divide_outer",
                                 k_in=k_in, outer_n=left_e["state"].n())
                    continue
                groups = [
                    list(left_e["state"].Q[idx: idx + k_in])
                    for idx in range(0, left_e["state"].n(), k_in)
                ]
                try:
                    child, _ = concatenate(left_e["state"], right_e["state"], groups)
                    try:
                        lifted = lift_concat_witnesses(
                            left_e["state"], right_e["state"], groups, state=child,
                            outer_witnesses=left_e["ledger"].witnesses,
                        )
                    except (NoDerivation, Malformed):
                        lifted = None
                    ledger = _Ledger.for_constructed(child, witnesses=lifted)
                    _record_candidate(
                        "A-CONCAT",
                        {"op": "A-CONCAT", "constructor": "A-CONCAT", "groups": groups},
                        left_e, right_e, child, ledger,
                    )
                except (NoDerivation, Malformed) as exc:
                    _record_error("A-CONCAT", left_e, right_e, exc)

    if "A-PULLBACK" in ops:
        if pullback_specs is not None:
            for spec in pullback_specs:
                if max_candidates is not None and len(candidates) >= max_candidates:
                    break
                left_e = entries[spec["left"]]
                right_e = entries[spec["right"]]
                try:
                    child, _ = pullback_code(
                        left_e["state"], right_e["state"],
                        spec["interface"], spec["phi1"], spec["phi2"],
                    )
                    ledger = _Ledger.for_constructed(child)
                    _record_candidate(
                        "A-PULLBACK", {"op": "A-PULLBACK", "constructor": "A-PULLBACK"},
                        left_e, right_e, child, ledger,
                    )
                except (NoDerivation, Malformed) as exc:
                    _record_error("A-PULLBACK", left_e, right_e, exc)
        else:
            iface_list = list(interfaces) if interfaces is not None else [CodeState((0,), (), frozenset())]
            for i in range(n_pool):
                for j in range(i, n_pool):
                    if max_candidates is not None and len(candidates) >= max_candidates:
                        break
                    left_e, right_e = entries[i], entries[j]
                    for iface in iface_list:
                        phi1 = _find_css_morphism(left_e["state"], iface)
                        phi2 = _find_css_morphism(right_e["state"], iface)
                        if phi1 is None or phi2 is None:
                            _record_skip("A-PULLBACK", left_e, right_e,
                                         "no_css_morphism",
                                         missing=[side for side, phi in
                                                  (("left", phi1),
                                                   ("right", phi2))
                                                  if phi is None])
                            continue
                        try:
                            child, _ = pullback_code(
                                left_e["state"], right_e["state"], iface, phi1, phi2,
                            )
                            ledger = _Ledger.for_constructed(child)
                            _record_candidate(
                                "A-PULLBACK",
                                {"op": "A-PULLBACK", "constructor": "A-PULLBACK"},
                                left_e, right_e, child, ledger,
                            )
                        except (NoDerivation, Malformed) as exc:
                            _record_error("A-PULLBACK", left_e, right_e, exc)

    if "A-PUSHOUT" in ops:
        if pushout_specs is not None:
            for spec in pushout_specs:
                if max_candidates is not None and len(candidates) >= max_candidates:
                    break
                left_e = entries[spec["left"]]
                right_e = entries[spec["right"]]
                try:
                    child, _ = pushout_code(
                        left_e["state"], right_e["state"],
                        spec["subcode"], spec["psi1"], spec["psi2"],
                    )
                    ledger = _Ledger.for_constructed(child)
                    _record_candidate(
                        "A-PUSHOUT", {"op": "A-PUSHOUT", "constructor": "A-PUSHOUT"},
                        left_e, right_e, child, ledger,
                    )
                except (NoDerivation, Malformed) as exc:
                    _record_error("A-PUSHOUT", left_e, right_e, exc)
        else:
            default_sub = subcodes is None
            sub_list = list(subcodes) if subcodes is not None else [CodeState((0,), (), frozenset())]
            for i in range(n_pool):
                for j in range(i + 1, n_pool):
                    if max_candidates is not None and len(candidates) >= max_candidates:
                        break
                    left_e, right_e = entries[i], entries[j]
                    for sub_index, sub in enumerate(sub_list):
                        skip = {
                            "operation": {"op": "A-PUSHOUT", "subcode": sub_index},
                            "parents": (left_e["index"], right_e["index"]),
                        }
                        if default_sub:
                            pick = _pushout_identification(left_e["state"], right_e["state"])
                            if pick is None:
                                stats["filtered_incompatible"] += 1
                                filtered.append(dict(skip, reason="no_sector_compatible_qubit"))
                                continue
                            psi1, psi2 = {0: pick[0]}, {0: pick[1]}
                        else:
                            psi1 = _find_css_morphism(sub, left_e["state"])
                            psi2 = _find_css_morphism(sub, right_e["state"])
                            if psi1 is None or psi2 is None:
                                stats["filtered_incompatible"] += 1
                                filtered.append(dict(skip, reason="no_css_morphism"))
                                continue
                        try:
                            child, _ = pushout_code(
                                left_e["state"], right_e["state"], sub, psi1, psi2,
                            )
                        except NoDerivation as exc:
                            if "do not commute" not in str(exc):
                                _record_error("A-PUSHOUT", left_e, right_e, exc)
                                continue
                            # A correct refusal of this identification, not
                            # a failure of the search.
                            stats["filtered_incompatible"] += 1
                            filtered.append(dict(
                                skip, reason="pushout_rows_anticommute",
                                psi1=psi1, psi2=psi2))
                            continue
                        except Malformed as exc:
                            _record_error("A-PUSHOUT", left_e, right_e, exc)
                            continue
                        ledger = _Ledger.for_constructed(child)
                        _record_candidate(
                            "A-PUSHOUT",
                            {"op": "A-PUSHOUT", "constructor": "A-PUSHOUT"},
                            left_e, right_e, child, ledger,
                            extra={"psi1": psi1, "psi2": psi2},
                        )

    if "E-GLUE" in ops:
        from machine.compositional_pool import relabel_disjoint

        for i in range(n_pool):
            for j in range(i + 1, n_pool):
                if max_candidates is not None and len(candidates) >= max_candidates:
                    break
                left_e, right_e = entries[i], entries[j]
                left_s, right_s = left_e["state"], right_e["state"]
                right_ledger = right_e["ledger"]
                right_layout = right_e["layout"]
                sigma = None
                relabel_layout_error = None
                skip = {
                    "operation": {"op": "E-GLUE"},
                    "parents": (left_e["index"], right_e["index"]),
                }
                if (not set(left_s.Q).isdisjoint(right_s.Q)
                        or not set(left_s.used).isdisjoint(right_s.used)):
                    # Seeded codes share the labels 0..n-1: relabel the
                    # right parent past the left one, as the pool glue path
                    # does, instead of skipping the pair.
                    if seam_checks is not None and not callable(seam_checks):
                        # A static seam list names qubits of the caller's
                        # namespace; it has no reading once the right
                        # parent is renamed.
                        _record_skip(
                            "E-GLUE", left_e, right_e,
                            "static_seam_checks_overlapping_namespaces")
                        continue
                    try:
                        right_s, right_ledger, sigma = relabel_disjoint(
                            left_s, right_s, right_ledger,
                        )
                    except (NoDerivation, Malformed) as exc:
                        _record_error("E-GLUE", left_e, right_e, exc)
                        continue
                    try:
                        right_layout = _relabel_layout(
                            right_layout, right_e["state"], sigma)
                    except ValueError as exc:
                        # Recorded as layout_error, as a disjoint pair's compose_layouts
                        # failure is, instead of dropped silently.
                        right_layout = None
                        relabel_layout_error = str(exc)
                    skip["sigma"] = sigma
                if callable(seam_checks):
                    seams = seam_checks(left_s, right_s)
                elif seam_checks is not None:
                    seams = list(seam_checks)
                else:
                    seams = _synthesize_seam_checks(left_s, right_s)
                if not seams:
                    _record_skip("E-GLUE", left_e, right_e, "no_seam_checks",
                                 **({"sigma": sigma} if sigma is not None else {}))
                    continue
                try:
                    pair_cert = (
                        seam_certificate(left_s, right_s, seams)
                        if seam_certificate is not None
                        else None
                    )
                    if pair_cert is None:
                        stats["proposed"] += 1
                        stats["errors"] += 1
                        filtered.append(dict(
                            skip,
                            operation={"op": "E-GLUE", "seams": seams},
                            reason="seam_certificate_missing",
                        ))
                        continue
                    child = left_s.glue(
                        right_s, seam_checks=seams, seam_certificate=pair_cert,
                    )
                    ledger = left_e["ledger"].glue(
                        right_ledger,
                        seam_certificate=pair_cert,
                        child_state=child,
                    )
                    extra = {"seams": seams}
                    if sigma is not None:
                        extra["sigma"] = sigma
                    if (compose_layout and left_e["layout"] is not None
                            and relabel_layout_error is not None):
                        extra["layout_error"] = relabel_layout_error
                    elif compose_layout and left_e["layout"] is not None and right_layout is not None:
                        try:
                            extra["layout"] = compose_layouts(
                                child, left_s, left_e["layout"], right_s, right_layout,
                            )
                        except ValueError as exc:
                            extra["layout_error"] = str(exc)
                    _record_candidate(
                        "E-GLUE", {"op": "E-GLUE", "seams": seams},
                        left_e, right_e, child, ledger, extra=extra,
                    )
                except (NoDerivation, Malformed) as exc:
                    _record_error("E-GLUE", left_e, right_e, exc)

    return {
        "candidates": candidates,
        "filtered": filtered,
        "stats": stats,
    }


def _deletion_candidates(state, structural=True, diagnostics=None):
    """Yield deletion candidates, skipping ones that free a bare qubit.

    A deletion "frees a bare qubit" when one of the deleted row's qubits
    has column weight 1: it is otherwise unattached, so the child leaves it
    in no displayed check.  Such a child's distance is exactly 1 by
    construction (see ``has_bare_qubit``), so witness search on it can
    never pay.  The campaign notes describe the screen as "a structural
    filter on column weights"; skipping here keeps the planner honest
    about what it proposes.
    """
    weights = {q: 0 for q in state.Q}
    for row in state.rows:
        for q in row.support:
            weights[q] = weights.get(q, 0) + 1
    for row in state.rows:
        if structural and any(weights.get(q, 0) == 1 for q in row.support):
            if diagnostics is not None:
                diagnostics["C-DELETE-CHECK"]["enumerated"] += 1
                diagnostics["C-DELETE-CHECK"]["screened"] += 1
            continue
        yield {"op": "C-DELETE-CHECK", "row_id": row.id}


def _peel_candidates(state):
    # E-PEEL needs a qubit that touches exactly one displayed generator of
    # the selected sector.  Enumerate those syntactically; applicability is
    # still settled by ``apply_operation``.
    for sector in ("X", "Z"):
        for qubit in state.Q:
            touching = [row for row in state.sector_rows(sector)
                        if qubit in row.support]
            if len(touching) == 1:
                yield {"op": "E-PEEL", "qubit": qubit, "sector": sector,
                       "row_id": touching[0].id}


def _puncture_candidates(state):
    for qubit in state.Q:
        yield {"op": "E-PUNCTURE", "qubit": qubit}


def _mark_truncated(diagnostics, family):
    if diagnostics is not None and family in diagnostics:
        diagnostics[family]["truncated"] = True


def _add_check_candidates(state, *, max_weight=8, budget=64, diagnostics=None):
    """Yield up to ``budget`` `C-ADD-CHECK` moves, alternating the sectors.

    Supports come from ``admissible_added_checks`` (lightest first), with at
    most ``max(4096, 64 * budget)`` supports examined per sector.  A cut-off
    enumeration sets ``truncated`` in the family's applicability record.
    """
    from machine.entrypoints import admissible_added_checks
    examined = max(4096, 64 * budget)
    streams = [(sector, admissible_added_checks(
        state, max_weight=max_weight, sectors=(sector,),
        max_examined=examined)) for sector in ("X", "Z")]
    n = len(state.Q)
    total = 0
    for weight in range(1, min(max_weight, n) + 1):
        total += math.comb(n, weight)
        if total > examined:
            _mark_truncated(diagnostics, "C-ADD-CHECK")
            break
    count = 0
    while streams:
        for entry in list(streams):
            sector, stream = entry
            found = next(stream, None)
            if found is None:
                streams.remove(entry)
                continue
            if count >= budget:
                _mark_truncated(diagnostics, "C-ADD-CHECK")
                return
            count += 1
            yield {"op": "C-ADD-CHECK", "sector": sector,
                   "support": list(found[0])}


def _split_candidates(state, *, max_block=3, budget=64, diagnostics=None):
    """Yield up to ``budget`` `E-SPLIT` moves on small connected blocks.

    A block is a set of at most ``max_block`` qubits, connected in the Tanner
    graph and no larger than its complement; of two complementary blocks, which
    give the same cut, only the one holding the least label is tried.  The cut
    is exactly the rows that cross the block, and a block no row crosses is
    already separated.  Blocks are listed by size, over every qubit.  A child
    is separated by construction, so ``plan`` keeps it only with
    ``include_disconnected=True``.
    """
    qubits = sorted(state.Q)
    n = len(qubits)
    neighbours = {q: set() for q in qubits}
    for row in state.rows:
        for q in row.support:
            neighbours[q].update(row.support)
    largest = min(max_block, n // 2)
    level = [frozenset((q,)) for q in qubits]
    count = 0
    for size in range(1, largest + 1):
        for block in level:
            if 2 * size == n and qubits[0] not in block:
                continue
            crossing = state.crossing_rows(sorted(block))
            if not crossing:
                continue
            if count >= budget:
                _mark_truncated(diagnostics, "E-SPLIT")
                return
            count += 1
            yield {"op": "E-SPLIT", "block": sorted(block),
                   "cut_ids": [row.id for row in crossing]}
        if size < largest:
            grown = {block | {other} for block in level for q in block
                     for other in neighbours[q] if other not in block}
            level = sorted(grown, key=sorted)
    if largest < n // 2:
        _mark_truncated(diagnostics, "E-SPLIT")


def has_bare_qubit(state):
    """Whether the state keeps a qubit that no displayed check touches.

    This is the campaign's "bare qubit": column weight zero.  The screen's
    conclusion is elementary over the state's own objects.  Let q be a
    bare qubit and let {q} be the single-qubit support.  Every displayed
    row is zero at q, so {q} commutes with the opposite sector vacuously
    (zero overlap with every check) and lies outside the same-sector span
    (a span of rows that are zero at q is zero at q), so {q} is a
    weight-1 logical on both sectors and the state's distance is exactly
    1; k stays >= 1 because both sectors' row spaces are contained in the
    codimension-1 subspace of vectors that are zero at q, and their
    dimension sum is at most n-1 there.  No witness search can put the state
    above distance 1, which is what makes the screen cheap and safe.
    This is a fact about the state the consumer screens on, not a
    calculus claim: the transport rules of `machine/priced_calculus.py`
    are untouched.
    """
    touched = set()
    for row in state.rows:
        touched.update(row.support)
    return any(q not in touched for q in state.Q)


def reduce_display(state):
    """Return a rank-reduced copy of ``state``'s display.

    Parents imported from raw code data may carry stabilizer generators that
    are linearly dependent within a sector.  Those rows cannot be deleted
    by ``C-DELETE-CHECK`` (the independence premise fails) and otherwise
    only inflate the move list, so more than half of the moves enumerated
    over such a parent derive nothing.  Reducing each sector to a basis
    once, before enumeration, removes that waste without changing the
    row spaces (and therefore ``k`` and the distance intervals): the
    presentation shrinks, but the Tanner graph may change (a dropped
    generator's qubits can stop being connected through it), so reduced
    planning is a presentation-level convenience, not a code-preserving
    rewrite.

    The reduction is greedy in the original row order and keeps the
    original row identifiers of the surviving generators; dropped
    identifiers stay in ``used`` (they are retired, not un-minted), so the
    mint stays monotone.  A state whose display is already independent is
    returned with identical rows.
    """
    if not isinstance(state, CodeState):
        return state
    kept = []
    for sector in ("X", "Z"):
        selected_masks = []
        for row in state.sector_rows(sector):
            if in_span(row.mask, selected_masks):
                continue
            selected_masks.append(row.mask)
            kept.append(row)
    # Preserve original ordering across sectors as in the source state.
    kept_ids = {row.id for row in kept}
    new_rows = tuple(row for row in state.rows if row.id in kept_ids)
    result = CodeState(state.Q, new_rows, state.used)
    return result


_reduce_display_state = reduce_display


def weight_one_logicals(state):
    """Per sector, the qubits that carry a weight-1 logical.

    The single-qubit support ``{q}`` is a logical of sector ``s`` exactly
    when no opposite-sector row contains ``q`` (it commutes with every
    opposite check) and ``{q}`` is outside the span of the ``s`` rows.  Both
    are finite checks over the display, so a nonempty list is a validated
    witness of weight 1 and the sector distance of the state is 1.  A bare
    qubit (``has_bare_qubit``) is the case where ``q`` is in no row of
    either sector.
    """
    found = {}
    for sector in ("X", "Z"):
        opposite = "Z" if sector == "X" else "X"
        touched = set()
        for row in state.sector_rows(opposite):
            touched.update(row.support)
        same = [row.mask for row in state.sector_rows(sector)]
        found[sector] = [q for q in state.Q if q not in touched
                         and not in_span(support_mask((q,)), same)]
    return found


# Parent-level applicability report.  The search record of
# ``new_applicability_record`` counts what a search did.  This report asks
# the earlier question for one parent and no ledger: over the whole domain
# of each move family, which premise refuses each candidate, and which
# screen removes each child that does derive.
REPORT_FAMILIES = ("C-DELETE-CHECK", "C-ADD-CHECK", "E-PEEL", "E-PUNCTURE",
                   "E-GRAFT", "E-SPLIT", "P-REBASE", "E-EXTEND")

# Admitted taxonomy IDs the planner neither proposes as a move family
# (``MOVE_FAMILIES``) nor seeds (``constructors.SEEDED_CONSTRUCTORS``), with
# the recorded reason.  ``machine/test_planner_reach.py`` holds the three sets
# to ``machine/operation_registry.json``.
_NO_SEED = ("constructor without a bounded seed enumeration; supply a spec to "
            "constructor_candidates")
PLANNER_UNPROPOSED_REASONS = {
    "E-DECOUPLE": "needs periods, sites, ancillas and a circuit; a single "
                  "state does not determine them",
    "C-COLUMN-CNOT": "needs a caller's invertible column map U; the domain "
                     "GL(n, F2) has no useful bounded enumeration",
    "C-DIRECT-SUM": "binary move: needs a second factor, and the planner has "
                    "no factor library",
    "E-GLUE": "binary move: needs a second factor, seam checks and a seam "
              "certificate",
    "C-SKIP": "identity move; it changes no search axis",
    "C-SEQUENCE": "composition of moves; plan_chain composes them",
    "P-RELABEL": "changes labels only, and the planner deduplicates up to "
                 "qubit permutation",
    "A-PRODUCT": "its distance cell needs a caller's display certificate; "
                 "supply a spec to constructor_candidates",
    **{name: _NO_SEED for name in (
        "A-PULLBACK", "A-PUSHOUT", "A-QUOTIENT", "L-LIFTED",
        "L-GROUP-ALGEBRA", "L-BALANCED", "L-TANNER", "L-TILE",
        "L-MAPPING-CONE", "L-PAIR-PARTITION", "PP-SCALE", "L-BRUHAT",
        "L-MONOMIAL", "L-BOOTSTRAP", "L-SHEAF", "L-CLIFFORD-IMAGE")},
}

CHILD_SCREENS = ("bare_qubit", "weight_one_logical", "disconnected",
                 "over_weight_cap")
NO_SECTOR_ROW_AT_QUBIT = "no displayed %s-row contains the qubit"


def _report_domain(state, family):
    """Every candidate of ``family`` over ``state``, premises unchecked.

    Each item is ``(operation, None)`` or ``(None, reason)`` when the
    candidate cannot be written as an operation at all.
    """
    if family == "C-DELETE-CHECK":
        for row in state.rows:
            yield {"op": "C-DELETE-CHECK", "row_id": row.id}, None
    elif family == "C-ADD-CHECK":
        for op in _add_check_candidates(state, **ADD_CHECK_DEFAULTS):
            yield op, None
    elif family == "E-PEEL":
        for sector in ("X", "Z"):
            for qubit in state.Q:
                touching = [row for row in state.sector_rows(sector)
                            if qubit in row.support]
                if not touching:
                    yield None, NO_SECTOR_ROW_AT_QUBIT % sector
                    continue
                yield {"op": "E-PEEL", "qubit": qubit, "sector": sector,
                       "row_id": touching[0].id}, None
    elif family == "E-PUNCTURE":
        for qubit in state.Q:
            yield {"op": "E-PUNCTURE", "qubit": qubit}, None
    elif family == "E-GRAFT":
        for sector in ("X", "Z"):
            for qubit in state.Q:
                touching = [row for row in state.sector_rows(sector)
                            if qubit in row.support]
                yield {"op": "E-GRAFT", "qubit": qubit, "sector": sector,
                       "ordered_row_ids": [row.id for row in touching]}, None
    elif family == "E-SPLIT":
        for op in _split_candidates(state, **SPLIT_DEFAULTS):
            yield op, None
    elif family == "P-REBASE":
        for op in _rebase_candidates(state):
            yield op, None
    elif family == "E-EXTEND":
        fresh = max(state.Q) + 1 if state.Q else 0
        yield {"op": "E-EXTEND", "new_qubits": (fresh,), "additions": []}, None
        for sector in ("X", "Z"):
            for qubit in state.Q:
                yield {"op": "E-EXTEND", "new_qubits": (),
                       "additions": [[sector, [qubit]]]}, None


def _column_weights(state):
    summary = {}
    for sector in ("X", "Z"):
        weights = {q: 0 for q in state.Q}
        for row in state.sector_rows(sector):
            for q in row.support:
                weights[q] += 1
        histogram = {}
        for value in weights.values():
            histogram[value] = histogram.get(value, 0) + 1
        summary[sector] = {
            "min": min(weights.values()) if weights else 0,
            "max": max(weights.values()) if weights else 0,
            "histogram": dict(sorted(histogram.items())),
        }
    return summary


def move_applicability_report(state, *, weight_cap=None,
                              include_disconnected=False, rebase=True):
    """Why each move family does or does not give a usable child of ``state``.

    For every family of ``REPORT_FAMILIES`` the candidate domain is tried
    (``C-ADD-CHECK`` and ``E-SPLIT`` under their default bounds, the rest in
    full): every displayed row for a deletion, every qubit and sector for a
    peel or a graft, every qubit for a puncture, every elementary row mix
    for a rebase, and the planner's bounded additions for an extension.
    The planner's own enumerators skip candidates it can see will fail, so
    their output cannot say why a family is empty.  Each candidate lands in
    exactly one place:

    * ``refusals[reason]``: ``apply_operation`` refused it, and ``reason``
      is the premise it named (``refusal_reason``);
    * ``screens[name]``: it derived, and the child fails the first of
      ``CHILD_SCREENS`` that applies: a bare qubit or another validated
      weight-1 logical (the child has distance 1), a disconnected Tanner
      graph unless ``include_disconnected``, or a displayed check weight
      above ``weight_cap`` when one is given;
    * ``usable``: it derived and passed every screen.

    ``blocking`` is ``None`` when ``usable > 0`` and otherwise the most
    frequent reason, which is the premise to retarget the parent against.
    ``example`` holds one operation per reason.  ``best_child_w`` is the
    least displayed check weight among the derived children.

    ``parent`` records ``n``, ``k``, the displayed check weight, the number
    of rows and of dependent rows per sector, the per-sector column-weight
    histogram, and the parent's own weight-1 logicals.  A peel needs a qubit
    of column weight 1 in its sector, so ``column_weight[sector]["min"]``
    above 1 means the family is empty for that sector whatever is searched.

    The report reads the state given, with no display reduction, so a
    dependent row shows as a refused deletion.  A graft is tried in the
    natural order of the rows at the qubit only, as the planner does.  This
    is search control: it reads no ledger, moves no endpoint, and says
    nothing about a child's distance beyond the validated weight-1
    witnesses.
    """
    if not isinstance(state, CodeState):
        raise Malformed("move_applicability_report needs a CodeState")
    if weight_cap is not None and (
            not isinstance(weight_cap, int) or isinstance(weight_cap, bool)
            or weight_cap < 1):
        raise Malformed("weight_cap must be a positive integer")
    reduced = _reduce_display_state(state)
    parent = {
        "n": state.n(),
        "k": state.k(),
        "w": state.w(),
        "rows": {sector: len(state.sector_rows(sector))
                 for sector in ("X", "Z")},
        "dependent_rows": {
            sector: len(state.sector_rows(sector))
            - len(reduced.sector_rows(sector)) for sector in ("X", "Z")},
        "column_weight": _column_weights(state),
        "weight_one_logicals": weight_one_logicals(state),
        "components": tanner_components(state),
    }
    families = {}
    for family in REPORT_FAMILIES:
        entry = {"enabled": True, "domain": 0, "derived": 0, "usable": 0,
                 "refusals": {}, "screens": {}, "example": {},
                 "best_child_w": None, "blocking": None}
        families[family] = entry
        if family == "P-REBASE" and not rebase:
            entry["enabled"] = False
            continue
        for op, reason in _report_domain(state, family):
            entry["domain"] += 1
            if op is not None:
                try:
                    child = apply_operation(state, copy.deepcopy(op))
                except (NoDerivation, Malformed) as refusal:
                    reason = refusal_reason(refusal)
            if reason is not None:
                entry["refusals"][reason] = entry["refusals"].get(reason, 0) + 1
                if op is not None:
                    entry["example"].setdefault(reason, op)
                continue
            entry["derived"] += 1
            child_w = child.w()
            if entry["best_child_w"] is None or child_w < entry["best_child_w"]:
                entry["best_child_w"] = child_w
            if has_bare_qubit(child):
                screen = "bare_qubit"
            elif any(weight_one_logicals(child).values()):
                screen = "weight_one_logical"
            elif not include_disconnected and not board_connected(child):
                screen = "disconnected"
            elif weight_cap is not None and child_w > weight_cap:
                screen = "over_weight_cap"
            else:
                entry["usable"] += 1
                continue
            entry["screens"][screen] = entry["screens"].get(screen, 0) + 1
            entry["example"].setdefault(screen, op)
        if entry["usable"] == 0:
            reasons = dict(entry["refusals"])
            reasons.update(entry["screens"])
            if reasons:
                entry["blocking"] = max(
                    sorted(reasons), key=lambda name: reasons[name])
            else:
                entry["blocking"] = "empty domain"
    return {"parent": parent, "families": families,
            "weight_cap": weight_cap,
            "include_disconnected": bool(include_disconnected),
            "unproposed": dict(PLANNER_UNPROPOSED_REASONS)}


def _extend_candidates(state, diagnostics=None):
    """Yield bounded E-EXTEND candidates.

    E-EXTEND adds a disjoint qubit set and/or new check rows.  The full
    search space is exponential, so this generator stays syntactic and
    bounded: it proposes (a) a namespace extension by one fresh qubit
    (label ``max(Q)+1``) with no new checks, and (b) single-qubit
    additions in each sector over the existing qubits.  Applicability and
    the independence/commutation premises are settled by
    ``apply_operation``/the consumer; a candidate that does not derive is
    dropped by ``plan``.
    """
    if state.Q:
        yield {"op": "E-EXTEND", "new_qubits": (max(state.Q) + 1,),
               "additions": []}
    else:
        yield {"op": "E-EXTEND", "new_qubits": (0,), "additions": []}
    # Cheap premise screen for the single-qubit additions: apply_operation
    # would reject any support that fails opposite-sector commutation or is
    # already in the same-sector span.  Checking that before yielding keeps
    # the budget (and the diagnostics) free of candidates that cannot derive.
    for sector in ("X", "Z"):
        opposite = "Z" if sector == "X" else "X"
        opposite_masks = [row.mask for row in state.sector_rows(opposite)]
        same_masks = [row.mask for row in state.sector_rows(sector)]
        for qubit in state.Q:
            mask = 1 << qubit
            if not commutes(mask, opposite_masks) or in_span(mask, same_masks):
                if diagnostics is not None:
                    diagnostics["E-EXTEND"]["enumerated"] += 1
                    diagnostics["E-EXTEND"]["screened"] += 1
                continue
            yield {"op": "E-EXTEND", "new_qubits": (),
                   "additions": [[sector, [qubit]]]}


def _graft_candidates(state):
    """Yield bounded E-GRAFT candidates.

    A graft needs a qubit that lies in the opposite sector and at least
    one selected-sector check touching it.  For every such qubit/sector
    pair, propose the natural chain order of the touching selected-sector
    rows.  Only this one order is proposed; a graft requiring a different
    chain order is not enumerated (bounded search).  Chain orders that do
    not satisfy coverage/k-preservation are dropped by ``apply_operation``.
    """
    for sector in ("X", "Z"):
        for qubit in state.Q:
            touching = [row for row in state.sector_rows(sector)
                        if qubit in row.support]
            if not touching:
                continue
            yield {"op": "E-GRAFT", "qubit": qubit, "sector": sector,
                   "ordered_row_ids": [row.id for row in touching]}


def _rebase_candidates(state, *, w_first=False, weight_reducing_only=False):
    """Yield bounded P-REBASE candidates (elementary row mixes).

    For each sector with at least two displayed generators, propose the
    elementary GL(m, 2) mix that replaces one displayed row by its sum with
    another (row_i <- row_i + row_j).  The displayed order follows the
    fixed identifier ranking, matching ``CodeState.rebase``.  When
    ``w_first=True``, mixes that strictly reduce max check weight ``w`` (or
    reduce the replaced row's weight without increasing ``w``) are yielded
    first; when ``weight_reducing_only=True``, only such mixes are yielded.
    """
    parent_w = max_check_weight(state)
    scored = []
    for sector in ("X", "Z"):
        displayed = sorted(state.sector_rows(sector),
                           key=lambda row: _identifier_rank(row.id))
        m = len(displayed)
        if m < 2:
            continue
        other_w = max(
            (len(r.support) for r in state.rows if r.sector != sector),
            default=0,
        )
        row_weights = [len(r.support) for r in displayed]
        for i in range(m):
            sup_i = set(displayed[i].support)
            for j in range(m):
                if i == j:
                    continue
                new_len = len(sup_i ^ set(displayed[j].support))
                if new_len == 0:
                    continue
                new_sec_max = max(
                    new_len,
                    max((row_weights[k] for k in range(m) if k != i), default=0),
                )
                new_max_w = max(other_w, new_sec_max)
                reduces_max = new_max_w < parent_w
                reduces_row = new_len < row_weights[i] and new_max_w <= parent_w
                if weight_reducing_only and not (reduces_max or reduces_row):
                    continue
                matrix = [[1 if a == b else 0 for b in range(m)]
                          for a in range(m)]
                matrix[i][j] = 1
                op = {"op": "P-REBASE", "sector": sector, "matrix": matrix}
                if w_first or weight_reducing_only:
                    scored.append((
                        0 if reduces_max else (1 if reduces_row else 2),
                        new_max_w,
                        new_len - row_weights[i],
                        op,
                    ))
                else:
                    scored.append((0, 0, 0, op))
    if w_first or weight_reducing_only:
        scored.sort(key=lambda item: (item[0], item[1], item[2]))
    for _r0, _r1, _r2, op in scored:
        yield op


def _cnot_swap_candidates(state, *, max_candidates=16, weight_reducing_only=True):
    """Yield bounded local 2-qubit ``C-COLUMN-CNOT`` candidates on overlapping
    high-weight checks that strictly reduce max check weight ``w`` (or total
    weight without increasing ``w``).
    """
    n = len(state.Q)
    if n < 2 or not state.rows:
        return
    index_of = {q: i for i, q in enumerate(state.Q)}
    parent_w = max_check_weight(state)
    parent_total_w = sum(len(r.support) for r in state.rows)

    # Focus on high-weight checks first so we don't blow up O(n^2).
    high_rows = sorted(
        (r for r in state.rows if len(r.support) >= 3),
        key=lambda r: (-len(r.support), r.id),
    )
    pair_scores = {}
    seen_pairs = set()
    for row in high_rows[:8]:
        sup = row.support
        for a_idx in range(len(sup)):
            for b_idx in range(a_idx + 1, len(sup)):
                qi = index_of[sup[a_idx]]
                qj = index_of[sup[b_idx]]
                for ctrl, tgt in ((qi, qj), (qj, qi)):
                    if (ctrl, tgt) in seen_pairs:
                        continue
                    seen_pairs.add((ctrl, tgt))
                    U = [[1 if r == c else 0 for c in range(n)] for r in range(n)]
                    U[ctrl][tgt] = 1
                    try:
                        child = state.cnot_swap(U)
                    except (NoDerivation, Malformed):
                        continue
                    cw = max_check_weight(child)
                    ctw = sum(len(r.support) for r in child.rows)
                    if weight_reducing_only and not (
                        cw < parent_w or (cw == parent_w and ctw < parent_total_w)
                    ):
                        continue
                    pair_scores[(ctrl, tgt)] = (
                        0 if cw < parent_w else 1,
                        cw,
                        ctw,
                        {"op": "C-COLUMN-CNOT", "U": U, "pair": (state.Q[ctrl], state.Q[tgt])},
                    )
    ranked = sorted(pair_scores.values(), key=lambda item: (item[0], item[1], item[2]))
    for _r0, _r1, _r2, op in ranked[:max_candidates]:
        yield op


def _compute_deletion_w_del(state, row_id):
    """Brute-force minimum weight of a tau-stabilizer using ``row_id``.

    Returns None when the deleted row cannot be found or the search is too
    large.  This is an exact enumeration over the displayed tau-rows, never a
    fabricated bound.
    """
    target_row = None
    sector = None
    for row in state.rows:
        if row.id == row_id:
            target_row = row
            sector = row.sector
            break
    if target_row is None or sector not in ("X", "Z"):
        return None
    tau_rows = [row for row in state.sector_rows(sector)]
    others = [row for row in tau_rows if row.id != row_id]
    if len(others) > 18:
        return None
    best = None
    for mask_bits in range(1 << len(others)):
        combined = target_row.mask
        for i, row in enumerate(others):
            if (mask_bits >> i) & 1:
                combined ^= row.mask
        weight = combined.bit_count()
        if best is None or weight < best:
            best = weight
    # A valid independent deleted row can never combine to zero, but guard.
    if best == 0:
        return None
    return best


def _deletion_price_for(state, row_id, config=None, **kwargs):
    config = dict(config or {})
    if kwargs:
        config.update(kwargs)
    # Tower path when inner/groups are supplied.
    inner = (config.get("inner_state") or config.get("tower_inner")
             or config.get("inner"))
    groups = (config.get("groups") or config.get("tower_groups"))
    level_data = config.get("level_data")
    if inner is not None and groups is not None:
        try:
            from machine.tower_prices import tower_deletion_prices
            verdict = tower_deletion_prices(inner, state, groups, row_id,
                                           level_data=level_data)
        except (Malformed, ImportError):
            # The providers refuse bad inputs with Malformed and return an
            # "unavailable" verdict for the no-price case.  Do not swallow
            # unrelated exceptions: a defect in the provider is a bug, not a
            # reason to silently weaken the ledger.
            verdict = {"status": "unavailable"}
        if isinstance(verdict, dict) and verdict.get("status") == "computed":
            price = verdict.get("deletion_price")
            if isinstance(price, dict) and price.get("evidence"):
                return price
    # Graphlike path.
    try:
        from machine.connectivity import graphlike_exposure_price
        verdict = graphlike_exposure_price(state, deleted=row_id)
    except (Malformed, ImportError):
        verdict = {"status": "unavailable"}
    if not (isinstance(verdict, dict) and verdict.get("status") == "computed"):
        return None
    w_exp = verdict.get("w_exp")
    if (not isinstance(w_exp, int) or isinstance(w_exp, bool) or w_exp <= 0):
        return None
    w_del = config.get("w_del")
    if isinstance(w_del, dict):
        w_del = w_del.get(row_id, w_del.get(str(row_id)))
    if not (isinstance(w_del, int) and not isinstance(w_del, bool) and w_del > 0):
        w_del = _compute_deletion_w_del(state, row_id)
    if not (isinstance(w_del, int) and not isinstance(w_del, bool) and w_del > 0):
        return None
    evidence = config.get("evidence")
    if not (isinstance(evidence, str) and evidence.strip()):
        evidence = ("graphlike exposure price (machine/connectivity.py) with "
                    "computed w_del over S \\ S'")
    return {"w_del": w_del, "w_exp": w_exp, "evidence": evidence}


CANDIDATE_MOVES_EXTRA_KEYWORDS = frozenset((
    "w_first", "rebase_w_first", "rebase_weight_only", "weight_reducing_rebase",
    "cnot_swap", "column_cnot", "include_cnot_swap", "cnot_max_candidates",
    "cnot_weight_only", "objective",
))
"""Keywords `candidate_moves` reads from ``**kwargs``; any other raises."""


def candidate_moves(state, structural=True, reduce_display=True,
                    rebase=False, rebase_candidates=False,
                    include_rebase=False, rebase_moves=False,
                    presentation=False, presentation_moves=False,
                    include_presentation=False, presentation_budget=None,
                    presentation_include_column_cnot=True,
                    presentation_include_row_mix=True,
                    presentation_skip_column_swaps=False,
                    diagnostics=None, add_check=False, split=False,
                    families=None, **kwargs):
    """Yield every single-step operation applicable in principle to ``state``.

    Applicability is syntactic only; the consumer still decides whether a
    move derives (``NoDerivation``) and the caller must handle that.

    ``structural=True`` applies the cheap syntactic pre-filters at the
    candidate list (currently, deletion candidates that would free a bare
    qubit).  The child-of-move side of the screen is applied by ``plan``
    after ``apply_operation``, which is what covers peel and puncture, and
    is what ``plan`` skips with ``structural=False``.

    ``add_check`` and ``split`` (default off) add the `C-ADD-CHECK` and
    `E-SPLIT` families: ``True`` for ``ADD_CHECK_DEFAULTS`` and
    ``SPLIT_DEFAULTS``, or a dict overriding those bounds.

    ``families`` (default ``None``) selects the unary families by taxonomy
    ID instead, from the registry in `machine.move_families`: a collection of
    IDs, or a mapping from ID to ``True`` or a configuration dict.  When it
    is given, the per-family keywords are ignored and a default family left
    out of it is not enumerated.

    ``reduce_display=True`` (default) reduces the parent's display to an
    independent basis before enumeration, dropping redundant generators
    that would only raise ``NoDerivation``.  The reduction is a no-op on
    an already-independent display.
    """
    _unknown = sorted(set(kwargs) - CANDIDATE_MOVES_EXTRA_KEYWORDS)
    if _unknown:
        raise TypeError("candidate_moves() got unexpected keyword argument(s): %s"
                        % ", ".join(_unknown))
    _rebase_flag = bool(rebase or rebase_candidates or include_rebase or rebase_moves)
    if reduce_display:
        state = _reduce_display_state(state)
    if families is None:
        _w_first = bool(kwargs.get("w_first", False) or kwargs.get("rebase_w_first", False)
                        or kwargs.get("objective") == "weight")
        _w_only = bool(kwargs.get("rebase_weight_only", False)
                       or kwargs.get("weight_reducing_rebase", False))
        _cnot_flag = bool(kwargs.get("cnot_swap", False)
                          or kwargs.get("column_cnot", False)
                          or kwargs.get("include_cnot_swap", False))
        _resolved = resolve_families(None, legacy={
            "add_check": add_check, "split": split,
            "rebase": ({"w_first": int(_w_first), "weight_reducing_only": int(_w_only)}
                       if _rebase_flag else False),
            "cnot_swap": ({"max_candidates": int(kwargs.get("cnot_max_candidates", 16)),
                           "weight_reducing_only": int(bool(kwargs.get("cnot_weight_only", True)))}
                          if _cnot_flag else False),
        })
    else:
        _resolved = resolve_families(families)
        _rebase_flag = "P-REBASE" in _resolved
    yield from enumerate_moves(state, _resolved, diagnostics=diagnostics,
                               structural=structural)
    _presentation_flag = bool(presentation or presentation_moves or include_presentation)
    if _presentation_flag:
        from machine.presentation_search import presentation_candidates
        _pres_cfg = presentation if isinstance(presentation, dict) else {}
        _pres_budget = _pres_cfg.get("budget", presentation_budget)
        _pres_col = _pres_cfg.get("include_column_cnot", presentation_include_column_cnot)
        _pres_row = _pres_cfg.get("include_row_mix", presentation_include_row_mix) and not _rebase_flag
        _pres_skip_swaps = _pres_cfg.get("skip_column_swaps", presentation_skip_column_swaps)
        count = 0
        for op in presentation_candidates(
            state,
            include_column_cnot=_pres_col,
            include_row_mix=_pres_row,
            skip_column_swaps=_pres_skip_swaps,
        ):
            if _pres_budget is not None and count >= _pres_budget:
                if _pres_row:
                    _mark_truncated(diagnostics, "P-REBASE")
                break
            yield op
            count += 1


def _refine_qubit_colors(colors, rows, incident):
    """Split qubit color classes until each is stable under row signatures.

    ``rows`` is a list of ``(sector, support)`` and ``incident[q]`` the row
    indices touching ``q``.  Colors are ranks of signatures that depend only
    on colors and incidence, never on qubit labels, and each signature leads
    with the old color, so refinement splits classes without reordering them.
    """
    while True:
        row_sigs = [(sector, tuple(sorted(colors[q] for q in supp)))
                    for sector, supp in rows]
        sigs = [(colors[q], tuple(sorted(row_sigs[r] for r in incident[q])))
                for q in range(len(colors))]
        rank_of = {sig: i for i, sig in enumerate(sorted(set(sigs)))}
        refined = [rank_of[sig] for sig in sigs]
        if len(rank_of) == len(set(colors)):
            return refined
        colors = refined


def _exact_canonical_form(n, X, Z):
    """Canonical ``(X, Z)`` relabeling of qubits ``0..n-1``.

    Two inputs give the same form exactly when one qubit permutation maps
    each sector's multiset of row supports onto the other's.  Qubits are
    partitioned by label-independent signatures; while a class has several
    members, each is individualized in turn and the partition refined again.
    The form is the least relabeling over all resulting total orders.
    """
    rows = [("X", s) for s in X] + [("Z", s) for s in Z]
    incident = [[] for _ in range(n)]
    for r, (_, supp) in enumerate(rows):
        for q in set(supp):
            incident[q].append(r)

    def relabel(supports, perm):
        return tuple(sorted(
            tuple(sorted(perm[i] for i in supp)) for supp in supports))

    identity = tuple(range(n))
    base = (relabel(X, identity), relabel(Z, identity))

    def interchangeable(u, v):
        swap = list(identity)
        swap[u], swap[v] = v, u
        return (relabel(X, swap), relabel(Z, swap)) == base

    best = None

    def search(colors):
        nonlocal best
        cells = {}
        for q, color in enumerate(colors):
            cells.setdefault(color, []).append(q)
        split = [color for color, cell in cells.items() if len(cell) > 1]
        if not split:
            form = (relabel(X, colors), relabel(Z, colors))
            if best is None or form < best:
                best = form
            return
        target = min(split)
        tried = []
        for v in cells[target]:
            # If swapping v with a tried qubit preserves the state, both
            # branches reach the same set of relabelings.  Neither qubit is
            # individualized yet, so the swap fixes the earlier choices.
            if any(interchangeable(u, v) for u in tried):
                continue
            tried.append(v)
            child = [2 * color + 1 for color in colors]
            child[v] -= 1
            search(_refine_qubit_colors(child, rows, incident))

    search(_refine_qubit_colors([0] * n, rows, incident))
    return best


def _canonical_state_key(state):
    """Best-effort canonical key for a ``CodeState`` up to qubit permutation.

    For small codes (n <= 8) an exact canonical form is used.  For larger
    codes a (weaker) invariant signature is used; this is a performance
    fallback, not an exact equivalence test.
    """
    qubits = sorted(state.Q)
    index = {q: i for i, q in enumerate(qubits)}
    X = [tuple(sorted(index[q] for q in row.support))
         for row in state.sector_rows("X")]
    Z = [tuple(sorted(index[q] for q in row.support))
         for row in state.sector_rows("Z")]
    n = len(qubits)
    k = state.k()
    if n <= 8:
        return (n, k, _exact_canonical_form(n, X, Z))
    return (n, k,
            tuple(sorted(len(s) for s in X)),
            tuple(sorted(len(s) for s in Z)))


def _normalize_symmetry_generators(symmetry, qubits=None):
    """Normalize search-control symmetry metadata into qubit-mapping dicts.

    Accepts ``None``, a metadata dict with ``"generators"`` (as emitted by
    ``construct`` for ``L-LIFTED``, ``L-BALANCED``, and ``L-GROUP-ALGEBRA``),
    or an iterable of permutations (each a dict ``{q: image_q}`` or a
    sequence aligned with ``sorted(qubits)``). Never alters ``CodeState``.
    """
    if symmetry is None:
        return []
    if isinstance(symmetry, dict):
        if "generators" not in symmetry:
            raise Malformed("symmetry metadata dict must carry 'generators'")
        raw_gens = symmetry["generators"]
    elif isinstance(symmetry, (list, tuple)):
        raw_gens = symmetry
    else:
        raise Malformed("symmetry must be a metadata dict or sequence of permutations")

    ordered_q = sorted(qubits) if qubits is not None else None
    normalized = []
    for gen in raw_gens:
        if isinstance(gen, dict):
            mapping = dict(gen)
        elif isinstance(gen, (list, tuple)):
            if ordered_q is not None and len(gen) == len(ordered_q):
                mapping = {q: gen[i] for i, q in enumerate(ordered_q)}
            else:
                mapping = {i: v for i, v in enumerate(gen)}
        else:
            raise Malformed("symmetry generator must be a sequence or mapping")
        if set(mapping.keys()) != set(mapping.values()):
            raise Malformed("symmetry generator must be a bijection on its support")
        normalized.append(mapping)
    return normalized


def symmetry_group_elements(symmetry, qubits, *, max_elements=4096):
    """Generate the finite group elements (as qubit-mapping dicts) from ``symmetry``.

    Uses BFS from the identity permutation, capped at ``max_elements``.
    """
    ordered_q = sorted(qubits)
    gens = _normalize_symmetry_generators(symmetry, ordered_q)
    if not gens:
        return []
    identity = tuple(ordered_q)
    pos_of = {q: i for i, q in enumerate(ordered_q)}
    gen_tuples = []
    for g in gens:
        if set(g.keys()) != set(ordered_q):
            # Restrict to generators whose domain covers ordered_q; if a generator
            # was defined on a larger parent qubit set, only keep if it fixes
            # ordered_q setwise.
            if not all(g.get(q) in pos_of for q in ordered_q):
                continue
        gen_tuples.append(tuple(g[q] for q in ordered_q))
    if not gen_tuples:
        return []

    seen = {identity}
    queue = [identity]
    idx = 0
    while idx < len(queue) and len(seen) < max_elements:
        cur = queue[idx]
        idx += 1
        for gt in gen_tuples:
            nxt = tuple(gt[pos_of[x]] for x in cur)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
                if len(seen) >= max_elements:
                    break
    return [{q: elem[i] for i, q in enumerate(ordered_q)} for elem in queue]


def covariance_defect(state, symmetry):
    """Advisory covariance defect of ``state`` under declared ``symmetry``.

    Measures the fraction of ``(generator, row)`` pairs whose permuted row
    support leaves ``state.Q`` or falls outside ``state``'s sector row space.
    Returns ``None`` if ``symmetry`` is ``None`` or has no generators, and
    ``0.0`` iff ``state`` is strictly invariant under all declared generators.
    """
    if symmetry is None:
        return None
    gens = _normalize_symmetry_generators(symmetry, state.Q if not (isinstance(symmetry, dict) and symmetry.get("generators") and isinstance(symmetry["generators"][0], (list, tuple)) and len(symmetry["generators"][0]) != len(state.Q)) else None)
    if not gens:
        return None
    q_set = set(state.Q)
    rows = list(state.rows)
    if not rows:
        return 0.0
    sector_masks = {
        "X": [support_mask(r.support) for r in state.sector_rows("X")],
        "Z": [support_mask(r.support) for r in state.sector_rows("Z")],
    }
    total = len(gens) * len(rows)
    non_covariant = 0
    for g in gens:
        for row in rows:
            mapped = [g.get(q) for q in row.support]
            if any(m is None or m not in q_set for m in mapped):
                non_covariant += 1
                continue
            if not in_span(support_mask(mapped), sector_masks[row.sector]):
                non_covariant += 1
    return non_covariant / total


def restrict_symmetry(symmetry, state):
    """Return the subset of ``symmetry`` generators that leave ``state`` covariant."""
    if symmetry is None:
        return None
    gens = _normalize_symmetry_generators(
        symmetry,
        state.Q if not (isinstance(symmetry, dict) and symmetry.get("generators")
                         and isinstance(symmetry["generators"][0], (list, tuple))
                         and len(symmetry["generators"][0]) != len(state.Q)) else None,
    )
    if not gens:
        return {"kind": "qubit-permutations", "group_order": 1, "generators": []}
    q_set = set(state.Q)
    sector_masks = {
        "X": [support_mask(r.support) for r in state.sector_rows("X")],
        "Z": [support_mask(r.support) for r in state.sector_rows("Z")],
    }
    surviving = []
    for g in gens:
        if any(g.get(q) not in q_set for q in q_set):
            continue
        ok = True
        for row in state.rows:
            mapped = [g[q] for q in row.support]
            if not in_span(support_mask(mapped), sector_masks[row.sector]):
                ok = False
                break
        if ok:
            surviving.append({q: g[q] for q in state.Q})
    return {
        "kind": "qubit-permutations",
        "group_order": None,
        "generators": surviving,
    }


def orbit_canonical_state_key(state, group_elements):
    """Canonical key of ``state`` over a declared symmetry group ``group_elements``.

    Works at any ``n`` (including ``n > 8``) in ``O(|G| * |rows|)`` time.
    """
    n = len(state.Q)
    k = state.k()
    x_rows = [row.support for row in state.sector_rows("X")]
    z_rows = [row.support for row in state.sector_rows("Z")]
    if not group_elements:
        return (
            n,
            k,
            tuple(sorted(tuple(sorted(s)) for s in x_rows)),
            tuple(sorted(tuple(sorted(s)) for s in z_rows)),
        )
    best = None
    for g in group_elements:
        if not all(q in g for q in state.Q):
            continue
        img = (
            tuple(sorted(tuple(sorted(g[q] for q in s)) for s in x_rows)),
            tuple(sorted(tuple(sorted(g[q] for q in s)) for s in z_rows)),
        )
        if best is None or img < best:
            best = img
    if best is None:
        return (
            n,
            k,
            tuple(sorted(tuple(sorted(s)) for s in x_rows)),
            tuple(sorted(tuple(sorted(s)) for s in z_rows)),
        )
    return (n, k, best[0], best[1])


def dedup_up_to_permutation(items, *, key=None, split_by_locality=False,
                            symmetry=None, max_group_size=4096):
    """Drop entries that are equivalent up to a qubit permutation.

    ``items`` may be ``CodeState`` instances or dicts carrying a ``state``
    key.  When ``symmetry`` is supplied (or an item dict carries a
    ``"symmetry"`` entry) and ``split_by_locality`` is False,
    orbit-equivalent states are deduplicated at any ``n`` using the declared
    symmetry group.  ``split_by_locality=True`` skips orbit deduplication
    (unless the symmetry is known to preserve the layout) and keeps
    equivalent codes whose ``locality`` verdicts differ.  Without
    ``symmetry``, exact canonical deduplication runs for ``n <= 8`` and
    larger codes are kept.  Returns a list with duplicates removed,
    preserving first-seen order.
    """
    seen = set()
    out = []
    group_cache = {}
    for item in items:
        state = item["state"] if isinstance(item, dict) and "state" in item else item
        if not isinstance(state, CodeState):
            out.append(item)
            continue
        item_sym = symmetry
        if item_sym is None and isinstance(item, dict):
            item_sym = item.get("symmetry")
        if not split_by_locality and item_sym is not None:
            q_key = tuple(sorted(state.Q))
            cache_key = (id(item_sym), q_key)
            if cache_key not in group_cache:
                group_cache[cache_key] = symmetry_group_elements(
                    item_sym, q_key, max_elements=max_group_size)
            elems = group_cache[cache_key]
            if elems:
                sig = ("orbit", orbit_canonical_state_key(state, elems))
                if sig in seen:
                    continue
                seen.add(sig)
                out.append(item)
                continue
        # The fallback key for n > 8 is not an exact equivalence test, so
        # deduplication on it can drop inequivalent codes. Only dedup when
        # the canonical form is exact (n <= 8); otherwise keep every candidate.
        if len(state.Q) > 8:
            out.append(item)
            continue
        sig = ("exact", _canonical_state_key(state))
        if (split_by_locality and isinstance(item, dict)
                and item.get("locality") is not None):
            # Equivalent codes placed differently are different candidates.
            sig = (sig, item["locality"]["radius_squared"],
                   item["locality"]["class"])
        if sig in seen:
            continue
        seen.add(sig)
        out.append(item)
    return out


def _lower_rank(value):
    return 10**9 if value is None else value


def _upper_rank(value):
    return 10**9 if value is None else value


def infer_target_sector(ledger, target=None):
    xl = _lower_rank(ledger.sector["X"].lower)
    zl = _lower_rank(ledger.sector["Z"].lower)
    if zl < xl:
        return "Z"
    return "X"


def _normalize_target_sector(target_sector, kwargs):
    for key in ("target_sector", "sector", "targeted_sector",
                "priority_sector", "targeted"):
        if key in kwargs and kwargs[key] is not None:
            target_sector = kwargs[key]
    if isinstance(target_sector, str):
        value = target_sector.strip().upper()
        if value in ("X", "Z"):
            return value
    return None


def _normalize_sector_targeted(sector_targeted, kwargs, target_sector):
    enabled = bool(sector_targeted)
    for key, value in list(kwargs.items()):
        if key in ("targeted_sector", "priority_sector"):
            if isinstance(value, str):
                truthy = value.strip().lower() in ("1", "true", "yes", "on")
            else:
                truthy = bool(value)
            if truthy:
                enabled = True
    if target_sector is not None:
        enabled = True
    return enabled


def sector_targeted_improvement(result, parent_ledger, target_sector):
    child = result["ledger"]
    ts = target_sector
    lower_delta = (_lower_rank(child.sector[ts].lower)
                   - _lower_rank(parent_ledger.sector[ts].lower))
    upper_delta = (_upper_rank(parent_ledger.sector[ts].upper)
                   - _upper_rank(child.sector[ts].upper))
    op = result.get("operation", {})
    peel_bonus = 1 if (op.get("op") == "E-PEEL"
                       and str(op.get("sector", "")).upper() == ts) else 0
    improves = 1 if (lower_delta > 0 or upper_delta > 0) else 0
    return improves, lower_delta, upper_delta, peel_bonus


def _sector_targeted_sort_key(result, parent_ledger, target_sector):
    improves, lower_delta, upper_delta, peel_bonus = sector_targeted_improvement(result, parent_ledger, target_sector)
    order = {"certify": 0, "re-measure": 1, "prune": 2}
    return (
        order.get(result["verdict"], 3),
        -improves,
        -lower_delta,
        -upper_delta,
        -peel_bonus,
        -result["k"],
        result["n"],
        -_lower_rank(result["ledger"].sector[target_sector].lower),
        _upper_rank(result["ledger"].sector[target_sector].upper),
    )


def _layout_sort_terms(result, objective):
    axis = _objective_axis(objective)
    if axis not in LAYOUT_AXES:
        return ()
    verdict = result.get("locality")
    if verdict is None:
        terms = (len(LOCALITY_CLASS_ORDER), math.inf)
    else:
        terms = (_class_rank(verdict["class"]), verdict["radius_squared"])
    return terms if axis == "locality" else terms[::-1]


def _board_sort_terms(result, objective):
    """New (n, k, d) first, then unknown, then taken; then entries dominated."""
    if _objective_axis(objective) != BOARD_OBJECTIVE:
        return ()
    risk = result["collision_risk"]
    return (0.5 if risk is None else risk, -result["advances_by"])


def _objective_sort_key(result, parent_state, parent_ledger, objective,
                        target_sector, layout=None):
    """Order candidates so objective-improving ones are seen within budget."""
    order = {"certify": 0, "re-measure": 1, "prune": 2}
    axis = objective.get("axis", "distance") if isinstance(objective, dict) else objective
    if axis in ("board_frontier", "frontier"):
        return (
            order.get(result["verdict"], 3),
            1 if result.get("board_dominated") else 0,
            -result.get("advances_by", 0),
            result.get("collision_risk", 1.0),
            -result["k"],
            result["n"],
            result.get("w", 1),
        )
    return (
        order.get(result["verdict"], 3),
        -int(objective_improvement(result, parent_state, parent_ledger,
                                   objective, target_sector, layout=layout)),
        *_layout_sort_terms(result, objective),
        *_board_sort_terms(result, objective),
        -result["k"],
        result["n"],
    )


def search_status(results, weight=None):
    if not results:
        if weight is None:
            return "no survivor found"
        return "no survivor found up to weight %s" % weight
    return "survivors found"


def _endpoint(value):
    """Map a carried interval endpoint onto a domination axis.

    A None lower endpoint denotes the vacuous k=0 interval, which
    ``decide`` certifies, so it reads as the best possible lower endpoint.
    A None upper endpoint is an unbounded world: no witness has settled
    anything yet, so it reads as the worst possible upper endpoint -- any
    finite witness tightens it.
    """
    return math.inf if value is None else value


def _candidate_axes(result):
    """The candidate's scored axes; bigger is better on every axis.

    The axes are the verdict class and the full and sector lower endpoints,
    all exported by the ledger.  Domination is stated over exported facts
    only -- no distance, price, or witness is computed for it.  ``k`` is not
    an axis but a guard (`_no_lower_rate`); ``n`` and the upper endpoints
    play no part.
    """
    ledger = result["ledger"]
    order = {"certify": 0, "re-measure": 1, "prune": 2}
    # Domination is stated over verdict and lower endpoints only (WP4): upper
    # endpoints and k/n are not domination axes, so a candidate with a tighter
    # interval or larger k cannot shadow one with a looser interval or smaller
    # k.  k is a guard instead: see `_no_lower_rate`.
    return (
        -order.get(result["verdict"], 3),
        _endpoint(ledger.full.lower),
        _endpoint(ledger.sector["X"].lower),
        _endpoint(ledger.sector["Z"].lower),
    )


def _strictly_dominates(top, bottom):
    """Whether ``top`` dominates ``bottom`` axis-wise.

    At least as good on every axis (a componentwise >=) and strictly
    better on at least one.
    """
    return (all(good >= low for good, low in zip(top, bottom))
            and any(good > low for good, low in zip(top, bottom)))


def _no_lower_rate(top, bottom):
    """Whether ``top`` is at least as good as ``bottom`` on ``k``.

    ``k`` is protective, not a domination axis: a larger ``k`` never makes
    a candidate dominate (WP4), but a candidate behind on ``k`` never drops
    one ahead on it.  A candidate without a ``k`` field is not guarded.
    """
    first, second = top.get("k"), bottom.get("k")
    return first is None or second is None or first >= second


def _no_less_local(top, bottom):
    """Whether ``top`` is at least as local as ``bottom`` in class and radius."""
    first, second = top.get("locality"), bottom.get("locality")
    if second is None:
        return True
    return (first is not None
            and _class_rank(first["class"]) <= _class_rank(second["class"])
            and first["radius_squared"] <= second["radius_squared"])


def domination_prune(results, *, keep_more_local=False):
    """Drop candidates strictly dominated on every scored axis by another.

    The campaign notes reduced 40 gate-passing candidates to 18 "by
    domination" before filing, dropping each entry that a batch-mate at
    the same frontier cell shadowed.  The planner's cheap correspondent
    asks, for each candidate, whether another candidate in the batch is
    at least as good on every axis the ledger exports and strictly better
    on one; if so the dominated candidate survives no witness search the
    dominating one does not, and it is dropped.

    Exact ties on the whole axis vector are kept: they are genuinely
    different children and collapsing them is a filing policy for the
    caller, not a sound pre-filter.  The axes are the verdict and the
    lower endpoints (`_candidate_axes`).  ``k`` is a guard, not an axis: a
    candidate whose child is ahead on k is never dominated by one behind on
    k, however tight the other candidate's interval is, and being ahead on
    k never makes a candidate dominate.

    ``keep_more_local=True`` (a plan ranking or screening by locality) lets a
    candidate drop another only when it is also at least as local, so it never
    drops one the default rule keeps.
    """
    axes_by_result = [_candidate_axes(result) for result in results]
    out = []
    for index, result in enumerate(results):
        axes = axes_by_result[index]
        dominated = any(
            _strictly_dominates(other, axes)
            and _no_lower_rate(results[position], result)
            and (not keep_more_local
                 or _no_less_local(results[position], result))
            for position, other in enumerate(axes_by_result)
            if position != index)
        if not dominated:
            out.append(result)
    return out


DEFAULT_SUPPORT_BUDGET = 4096
"""Default number of supports one ``bounded_support_search`` evaluates."""

DEFAULT_SUPPORT_MAX_WEIGHT = 6
"""Default weight ceiling of ``bounded_support_search`` (capped at ``n``)."""

DEFAULT_INFORMATION_SET_TRIALS = 32
"""Information-set trials per open sector when ``plan`` runs the support
search (``support_search=True`` or a dict without the key); a direct
``bounded_support_search`` call leaves the stage off."""

MINIMUM_SUPPORT_SEARCH_BUDGET = 1024
"""Minimum budget recommended before export : searches below this
floor are unlikely to find a transportable witness."""


def _support_search_config(config):
    """Normalize ``plan``'s ``support_search`` argument to keyword arguments."""
    if config is None or config is False:
        return None
    if config is True:
        return {"information_set_trials": DEFAULT_INFORMATION_SET_TRIALS}
    if isinstance(config, dict):
        out = dict(config)
        out.setdefault("information_set_trials", DEFAULT_INFORMATION_SET_TRIALS)
        return out
    raise Malformed("support_search must be None, a boolean, or a configuration object")


def _layout_ordered_labels(state, layout=None, parent=None, coordinates=None):
    """Qubit labels ordered by a layout's coordinates (spatial order)."""
    coords = None
    if coordinates is not None:
        coords = coordinates
    elif isinstance(layout, dict):
        if isinstance(layout.get("coordinates"), list):
            coords = layout.get("coordinates")
        elif all(isinstance(v, (list, tuple)) for v in layout.values()):
            coords = [layout.get(q, (0,)) for q in state.Q]
    elif isinstance(layout, (list, tuple)):
        coords = list(layout)
    elif parent is not None:
        try:
            from machine.priced_calculus import child_layout as _cl
            cl = _cl(parent, state)
            if isinstance(cl, dict) and isinstance(cl.get("coordinates"), list):
                coords = cl["coordinates"]
        except Exception:
            coords = None
        if coords is None and isinstance(parent, dict):
            loc = parent.get("locality")
            if isinstance(loc, dict) and isinstance(loc.get("coordinates"), list):
                raw = loc["coordinates"]
                try:
                    coords = [raw[q] for q in state.Q]
                except Exception:
                    coords = None
    if not isinstance(coords, list) or len(coords) != len(state.Q):
        return sorted(state.Q)
    pairs = list(zip(state.Q, coords))
    try:
        return [q for q, _ in sorted(pairs, key=lambda item: tuple(item[1]))]
    except Exception:
        return sorted(state.Q)


def bounded_support_search(state, *, sectors=("X", "Z"), max_weight=None,
                           budget=DEFAULT_SUPPORT_BUDGET, seed=None,
                           order_labels=None, layout=None, parent=None,
                           coordinates=None, layout_aware=False,
                           information_set_trials=0, information_set_seed=0,
                           information_set_backend=None):
    """Bounded search over supports for logical operators of ``state``.

    The supports of ``state.Q`` are enumerated in increasing weight, and
    within a weight in lexicographic order of the sorted labels, spending
    at most ``budget`` evaluations (one per support, however many sectors
    are still open) and never passing ``max_weight`` (default
    ``DEFAULT_SUPPORT_MAX_WEIGHT``, capped at ``n``).  A support is a
    witness for sector ``σ`` when it commutes with every displayed row of
    the opposite sector and lies outside the span of the displayed
    ``σ``-rows, which is the test ``validate_witness`` applies; the first
    witness found in a sector is its lightest in the searched region, and
    the sector is then closed.

    The returned record states what was searched: ``evaluated`` and
    ``budget``; ``exhausted`` when the budget stopped the enumeration; and
    per sector the witness (support and weight) or ``None``, the largest
    weight whose supports were all evaluated while the sector was open
    (``exhaustive_weight``), the weight at which the budget cut the
    enumeration with how many of its supports were seen (``partial``), and
    a status sentence in the vocabulary of ``search_status``.

    ``information_set_trials`` (default 0: off) adds a second stage for every
    sector the enumeration left open: `information_set_witness` samples
    light vectors of that sector's logical cosets, seeded by
    ``information_set_seed``, and the lightest one that passes
    ``validate_witness`` becomes the sector's witness, marked
    ``"procedure": "information set"``.  ``information_set_backend``
    injects a consumer accelerator for that stage (same contract, its
    own stream; named in the record's ``information_set`` block).
    The enumeration reaches weight 2
    or 3 on blocks of a few dozen qubits; this stage reaches witnesses at
    the distances of the qLDPC board.  Such a witness is not the lightest in
    any exhausted region, so ``exhaustive_weight`` keeps the enumeration's
    value.  The planner's ``support_search`` configuration turns the stage
    on with ``DEFAULT_INFORMATION_SET_TRIALS`` trials.

    What it licenses.  A found witness is a logical operator of the state,
    so it bounds that sector's distance from above; the planner hands it to
    the consumer's transport as a post-step observation and the endpoint
    moves there, after ``validate_witness``.  A sector with no witness
    licenses nothing: however much of the space was covered, the search
    never raises a lower endpoint (`spec/CLAIMS.md`, *Admission*),
    and the record of "no survivor found up to weight ``w``" is a recorded
    outcome, not a bound.  No distance is recomputed and no oracle is
    consulted.
    """
    if order_labels is not None:
        ordered_labels = list(order_labels)
    elif layout is not None or parent is not None or coordinates is not None or layout_aware:
        ordered_labels = _layout_ordered_labels(state, layout=layout, parent=parent,
                                               coordinates=coordinates)
    elif seed is None:
        ordered_labels = sorted(state.Q)
    else:
        ordered_labels = sorted(state.Q)
        random.Random(seed).shuffle(ordered_labels)
    labels = ordered_labels
    n = len(labels)
    if n == 0:
        raise Malformed("support search needs a state with at least one qubit")
    sectors = tuple(sectors)
    if (not sectors or any(sector not in ("X", "Z") for sector in sectors)
            or len(set(sectors)) != len(sectors)):
        raise Malformed("sectors must list X and/or Z once each")
    if isinstance(budget, bool) or not isinstance(budget, int) or budget < 1:
        raise Malformed("budget must be a positive integer")
    if max_weight is None:
        max_weight = min(n, DEFAULT_SUPPORT_MAX_WEIGHT)
    if isinstance(max_weight, bool) or not isinstance(max_weight, int) or max_weight < 1:
        raise Malformed("max_weight must be a positive integer")
    max_weight = min(max_weight, n)

    masks = {"X": [row.mask for row in state.sector_rows("X")],
             "Z": [row.mask for row in state.sector_rows("Z")]}
    opposite = {"X": "Z", "Z": "X"}
    open_sectors = list(sectors)
    found = {sector: None for sector in sectors}
    exhaustive = {sector: 0 for sector in sectors}
    partial = {sector: None for sector in sectors}
    evaluated = 0
    exhausted = False
    weight = 0
    while open_sectors and weight < max_weight:
        weight += 1
        total = math.comb(n, weight)
        seen = 0
        for combo in itertools.combinations(labels, weight):
            if evaluated >= budget:
                exhausted = True
                break
            evaluated += 1
            seen += 1
            combo_sorted = tuple(sorted(combo))
            mask = support_mask(combo_sorted)
            for sector in list(open_sectors):
                if (commutes(mask, masks[opposite[sector]])
                        and not in_span(mask, masks[sector])):
                    found[sector] = {"support": list(combo_sorted), "value": weight,
                                     "confidence": "screened"}
                    exhaustive[sector] = weight - 1
                    open_sectors.remove(sector)
            if not open_sectors:
                break
        if exhausted:
            for sector in open_sectors:
                partial[sector] = {"weight": weight, "evaluated": seen, "total": total}
            break
        for sector in open_sectors:
            exhaustive[sector] = weight

    if isinstance(information_set_trials, bool) or not isinstance(information_set_trials, int) \
            or information_set_trials < 0:
        raise Malformed("information_set_trials must be a nonnegative integer")
    information_set = None
    if information_set_trials and open_sectors:
        from machine.witness_search import information_set_witness, witness_backend_name
        information_set = {"trials": information_set_trials,
                           "seed": information_set_seed, "run": {}}
        if information_set_backend is not None:
            information_set["backend"] = witness_backend_name(information_set_backend)
        for sector in list(open_sectors):
            support, run = information_set_witness(
                state, sector, trials=information_set_trials,
                seed=information_set_seed, backend=information_set_backend)
            information_set["run"][sector] = run
            if support is not None:
                found[sector] = {"support": list(support), "value": len(support),
                                 "confidence": "screened",
                                 "procedure": "information set"}
                open_sectors.remove(sector)

    per_sector = {}
    for sector in sectors:
        witness = found[sector]
        if witness is not None and witness.get("procedure") == "information set":
            status = ("witness of weight %d found by information-set sampling; "
                      "%s" % (witness["value"],
                              search_status([], exhaustive[sector])))
        elif witness is not None:
            status = ("witness of weight %d found; weights below %d exhausted"
                      % (witness["value"], witness["value"]))
        elif partial[sector] is not None:
            status = ("%s; weight %d searched partially (%d of %d supports) "
                      "before the budget was spent"
                      % (search_status([], exhaustive[sector]),
                         partial[sector]["weight"], partial[sector]["evaluated"],
                         partial[sector]["total"]))
        else:
            status = search_status([], exhaustive[sector])
        per_sector[sector] = {
            "witness": witness,
            "exhaustive_weight": exhaustive[sector],
            "partial": partial[sector],
            "status": status,
        }
    return {
        "procedure": "bounded support search",
        "order": "weight ascending, lexicographic in the sorted qubit labels",
        "n": n,
        "sectors": list(sectors),
        "max_weight": max_weight,
        "budget": budget,
        "evaluated": evaluated,
        "exhausted": exhausted,
        "witnesses": {sector: per_sector[sector]["witness"] for sector in sectors},
        "by_sector": per_sector,
        "information_set": information_set,
        "licenses": ("an upper endpoint for each sector with a witness, through the "
                     "consumer's witness validation on the carrying step; nothing "
                     "for a sector without one, and never a lower endpoint"),
    }


def tighten_ledger_with_search(state, ledger, **config):
    """Run ``bounded_support_search`` on ``state`` and feed the witnesses
    it finds into a copy of ``ledger`` through the consumer's own transport.

    The witnesses are supplied as post-step observations on a ``C-SKIP``
    step, so ``validate_witness`` checks each one and the sector and full
    upper endpoints tighten exactly as for a supplied witness; lower
    endpoints are untouched.  A found witness lighter than a carried lower
    endpoint is a contradicted carried endpoint and raises ``NoDerivation``
    from the transport, as any supplied witness would.  Returns the
    tightened ledger and the search record.
    """
    record = bounded_support_search(state, **config)
    observations = {side: found["support"]
                    for side, found in record["witnesses"].items()
                    if found is not None}
    tightened = ledger.propagate({"op": "C-SKIP"}, state, observations=observations)
    return tightened, record


def _free_cyclic_subgroups(elements, qubits):
    """The distinct free cyclic subgroups generated by ``elements``.

    Each subgroup is returned as the list of its elements (qubit-mapping
    dicts) ``g^0, g^1, ..., g^(m-1)``.  A subgroup is free when no
    non-identity element fixes a qubit; the identity generates nothing.
    Subgroups are deduplicated by their element sets, so ``g`` and its
    inverse give one subgroup.
    """
    ordered = sorted(qubits)
    identity = tuple(ordered)
    seen = set()
    out = []
    for g in elements:
        if any(g.get(q) is None for q in ordered):
            continue
        gt = tuple(g[q] for q in ordered)
        if gt == identity:
            continue
        powers = [identity]
        cur = gt
        free = True
        while cur != identity:
            if any(a == b for a, b in zip(cur, ordered)):
                free = False
                break
            powers.append(cur)
            cur = tuple(g[q] for q in cur)
            if len(powers) > len(ordered):
                free = False
                break
        if not free:
            continue
        key = frozenset(powers)
        if key in seen:
            continue
        seen.add(key)
        out.append([dict(zip(ordered, elem)) for elem in powers])
    return out


def quotient_candidate_specs(state, *, actions=None, symmetry=None,
                             lift_witnesses=True, max_elements=256):
    """Build opt-in ``A-QUOTIENT`` constructor specs for ``state``.

    When ``actions`` is supplied, wraps each group action directly.  Else,
    when ``symmetry`` is declared (the search-control metadata `plan`
    accepts; see ``_normalize_symmetry_generators``), takes the cyclic
    subgroup generated by each element of the declared group (at most
    ``max_elements`` elements, ``symmetry_group_elements``) and keeps the
    free ones, deduplicated.  Only without either does it fall back to the
    free cyclic shifts of the flat label order ``state.Q`` for proper
    divisors of ``len(state.Q)``.  Whether the code's row spaces are
    invariant under a spec's action is checked when ``construct``
    evaluates it; a declared symmetry is an input, not a computed fact.
    """
    if actions is not None:
        return [
            {"constructor": "A-QUOTIENT", "state": state,
             "action": action, "lift_witnesses": lift_witnesses}
            for action in actions
        ]
    if symmetry is not None:
        elements = symmetry_group_elements(symmetry, state.Q,
                                           max_elements=max_elements)
        return [
            {"constructor": "A-QUOTIENT", "state": state,
             "action": group, "lift_witnesses": lift_witnesses}
            for group in _free_cyclic_subgroups(elements, state.Q)
        ]
    n = len(state.Q)
    if n < 4:
        return []
    specs = []
    for order in range(2, n):
        if n % order != 0 or (n // order) < 2:
            continue
        step = n // order
        group = [
            {state.Q[i]: state.Q[(i + k * step) % n] for i in range(n)}
            for k in range(order)
        ]
        specs.append({
            "constructor": "A-QUOTIENT",
            "state": state,
            "action": group,
            "lift_witnesses": lift_witnesses,
        })
    return specs


def decouple_candidate_ops(state, *, periods=None, sites=None,
                           ancillas=("X",), decouple_ops=None):
    """Build opt-in ``E-DECOUPLE`` operation dicts for ``state``.

    When ``decouple_ops`` is supplied, returns deep copies of those ops.
    Otherwise, attempts to synthesize torus ``E-DECOUPLE`` moves for
    translation-invariant torus presentations of ``state``.
    """
    if decouple_ops is not None:
        return [copy.deepcopy(op) for op in decouple_ops]
    from machine.decoupling import (
        apply_gates, cells as torus_cells, decouple as _decouple,
        physical_gates, torus_labels,
    )

    n = len(state.Q)
    anc = list(ancillas)
    configs = []
    if periods is not None:
        p = tuple(periods)
        prod = 1
        for dim in p:
            prod *= dim
        if prod > 0 and n % prod == 0:
            s = sites if sites is not None else (n // prod)
            if s * prod == n and s >= 1:
                configs.append((p, s))
    else:
        site_choices = [sites] if sites is not None else [1, 2]
        for s in site_choices:
            if s < 1 or n % s != 0:
                continue
            g_size = n // s
            if g_size < 4:
                continue
            for p0 in range(2, g_size):
                if g_size % p0 == 0:
                    p1 = g_size // p0
                    if p1 >= 2:
                        configs.append(((p0, p1), s))
            configs.append(((g_size,), s))

    ops = []
    for p, s in configs:
        group = torus_cells(p)
        cell_to_coord = {ci: coord for ci, coord in enumerate(group)}
        try:
            label, delta = torus_labels(state, p, s, anc)
        except (NoDerivation, Malformed):
            continue
        inv_label = {q_lbl: (ci, site) for (ci, site), q_lbl in label.items()}
        additions = []
        for ci in range(len(group)):
            for j, sector in enumerate(anc):
                additions.append((sector, (label[(ci, s + j)],)))
        extended = state.extend_code(tuple(delta), additions) if delta else state
        zero = [0] * len(p)
        total_sites = s + len(anc)
        gate_sets = []
        if anc:
            gate_sets.append([["sum", s, 0, [zero]]])
            gate_sets.append([["swap", 0, s]])
        elif s >= 2:
            gate_sets.append([["sum", 0, 1, [zero]]])

        for gates in gate_sets:
            phys = physical_gates(gates, p, label)
            img_rows = {"X": [], "Z": []}
            for row in extended.rows:
                img_rows[row.sector].append(apply_gates(row.sector, row.support, phys))

            def _orbit_poly_rows(supports):
                # Group translated supports into torus orbits and pick one
                # polynomial-matrix row per orbit.
                seen_orbits = set()
                poly_rows = []
                for sup in supports:
                    if not sup:
                        continue
                    coords_sites = [inv_label[q] for q in sup]
                    # Canonical shift: translate so the lexicographically first
                    # (coord, site) lands at minimal coordinate shift.
                    shifts = set()
                    for ci0, _site0 in coords_sites:
                        c0 = cell_to_coord[ci0]
                        shifted = frozenset(
                            (tuple((cell_to_coord[ci][d] - c0[d]) % p[d]
                                   for d in range(len(p))), site)
                            for ci, site in coords_sites
                        )
                        shifts.add(shifted)
                    canon = min(shifts, key=lambda sh: tuple(sorted(sh)))
                    if canon in seen_orbits:
                        continue
                    seen_orbits.add(canon)
                    row_entry = [[] for _ in range(total_sites)]
                    for rel_c, site in canon:
                        alpha = [(-rel_c[d]) % p[d] for d in range(len(p))]
                        row_entry[site].append(alpha)
                    poly_rows.append(row_entry)
                return poly_rows

            tx = _orbit_poly_rows(img_rows["X"])
            tz = _orbit_poly_rows(img_rows["Z"])
            op = {
                "op": "E-DECOUPLE",
                "periods": list(p),
                "sites": s,
                "ancillas": list(anc),
                "circuit": gates,
                "target_x": tx,
                "target_z": tz,
            }
            try:
                _decouple(state, p, s, anc, gates, tx, tz)
            except (NoDerivation, Malformed):
                continue
            ops.append(op)
    return ops
def _resolve_strict_improvement_hypothesis(spec, working_state, op, child):
    """Resolve a caller-supplied ``C-ADD-CHECK`` strict-improvement hypothesis."""
    if spec is None or spec is False:
        return None
    if callable(spec):
        raw = spec(working_state, op, child)
    elif isinstance(spec, dict):
        if "strict_improvement" in spec:
            return spec
        if "all_minimum_classes_killed" in spec or "base_distance" in spec:
            raw = spec
        else:
            sector = op.get("sector")
            support = tuple(op.get("support", ()))
            raw = spec.get((sector, support))
            if raw is None:
                raw = spec.get((sector, tuple(sorted(support))))
    else:
        raise Malformed(
            "strict_improvement must be a caller-supplied dict or callable"
        )
    if raw is None:
        return None
    if isinstance(raw, dict) and "strict_improvement" in raw:
        return raw
    return {"strict_improvement": raw}


def _resolve_split_block_intervals_hypothesis(spec, working_state, op, child):
    """Resolve a caller-supplied ``E-SPLIT`` block-intervals hypothesis."""
    if spec is None or spec is False:
        return None
    if callable(spec):
        raw = spec(working_state, op, child)
    elif isinstance(spec, dict):
        if "split_block_intervals" in spec:
            return spec
        if "evidence" in spec:
            raw = spec
        else:
            block = tuple(op.get("block", ()))
            raw = spec.get(block)
            if raw is None:
                raw = spec.get(tuple(sorted(block)))
    else:
        raise Malformed(
            "split_block_intervals must be a caller-supplied dict or callable"
        )
    if raw is None:
        return None
    if isinstance(raw, dict) and "split_block_intervals" in raw:
        return raw
    return {"split_block_intervals": raw}


PLAN_EXTRA_KEYWORDS = frozenset((
    "_warn_unanswered", "w_first", "rebase_w_first", "rebase_weight_only",
    "weight_reducing_rebase", "cnot_swap", "column_cnot", "include_cnot_swap",
    "sector", "targeted_sector", "priority_sector", "targeted",
))
"""Keywords `plan` reads from ``**kwargs``: the exact aliases of declared
parameters.  Any other keyword raises ``TypeError``, so a misspelled option
fails instead of being ignored."""


def plan(state, ledger, target=None, *, include_disconnected=False, structural=True,
         reduce_by_domination=True, sector_targeted=False, target_sector=None,
         reduce_display=True, min_child_upper=None, min_child_lower=None,
         max_lower_drop=None, skip_low_distance=False,
         ranking="default", weights=None, support_search=None,
         diagnostics=None, objective=None,
         sector_swap=True, sector_swap_min_gap=0,
         sector_swap_require_exact=False, min_sector_gap=None,
         require_exact_full_distance=None, verifier=None, deep_verify=False,
         deep_check=None, deep_verify_before_staging=None,
         refutation_seeds=None, seeds=None,
         board=None, rebase=False, rebase_candidates=False, include_rebase=False,
         rebase_moves=False, presentation=False, presentation_moves=False,
         include_presentation=False, presentation_budget=None,
         presentation_include_column_cnot=True,
         presentation_include_row_mix=True,
         presentation_skip_column_swaps=False,
         layers=1,
         layout_method="spectral", deletion_prices=False, priced_deletions=False,
         attach_deletion_prices=False, deletion_price=False, w_del=None,
         inner_state=None, groups=None, level_data=None, tower_inner=None,
         tower_groups=None, layout=None, require_locality=None,
         max_radius=None, add_check=False, split=False,
         strict_improvement=None, split_block_intervals=None,
         factor_pool=None, symmetry=None, quotient_moves=False,
         quotient_actions=None, decouple_moves=False, decouple_ops=None,
         decouple_periods=None, decouple_sites=None,
         decouple_ancillas=("X",), families=None, verifier_cache=None,
         **kwargs):
    """Propose single-step moves and their target verdict.

    Returns a list of dicts::

        {"operation": <op>, "state": <child CodeState>,
         "ledger": <child DistanceLedger>, "verdict": "certify"|"prune"|"re-measure",
         "n": ..., "k": ...}

    Moves that raise ``NoDerivation`` or ``Malformed`` are skipped.  Moves
    that disconnect the Tanner graph are skipped unless
    ``include_disconnected`` is true.  Children with ``k = 0`` are always
    skipped (drop reason ``k_zero``): a code with no logical qubit has a
    vacuous distance interval, so it would meet every target, and the
    board refuses it.

    ``structural=True`` applies the cheap syntactic pre-filters: the
    candidate-list screen on deletion candidates (_deletion_candidates),
    and a child-of-move screen that drops any candidate whose child keeps
    a bare qubit -- a qubit no displayed check touches -- for every
    candidate family (see ``has_bare_qubit``).  The child screen runs
    after ``apply_operation`` and before transport, so witness search is
    spent only on survivors.  It does not depend on the target: a child
    with a bare qubit has distance exactly 1, which is known without a
    search whatever the target is.  The screen never filters on
    connectivity grounds.

    ``reduce_by_domination=True`` drops candidates that another survivor
    strictly dominates on the ledger's exported axes (see
    ``domination_prune``).  Disable both for the raw batch.

    ``support_search`` (default ``None``: off) runs ``bounded_support_search``
    on every child that passes the screens, with the given configuration
    (``True`` for the defaults, or a dict of its keyword arguments), and
    supplies the witnesses it finds to the child's transport as post-step
    observations.  Each result then carries the search record under
    ``"support_search"`` (``None`` when the search is off).  The budget is
    per child, so a batch of ``m`` survivors spends at most ``m`` times it.
    A found witness lighter than a carried lower endpoint contradicts that
    endpoint, which makes the step non-derivable (``_transport_interval``),
    and the candidate is dropped as every non-deriving step is.

    ``sector_swap=True`` (the default) adds the ``E-LOCAL-HADAMARD`` sector
    exchange at ``T = Q`` to the batch when the planning is sector-targeted
    and the carried ledger says the other sector is the stronger one for the
    target (``sector_swap_exploitation``).  The candidate carries that
    record under ``"sector_swap"`` (``None`` on every other result); its
    full distance is the parent's, so its verdict is the parent's, and only
    the sector-targeted ordering ranks it.  The opt-in guards are forwarded
    as ``sector_swap_min_gap`` and ``sector_swap_require_exact``.

    ``verifier`` (default ``None``: off) is the deep-refutation hook:
    a callable ``verifier(child_state)`` returning the child's
    distance as an integer, a mapping with ``d`` or ``distance``, or ``None``
    when it cannot tell.  A child whose returned distance differs from its
    witnessed upper endpoint, in either direction, is dropped and counted as
    ``deep_refuted``: lower means the witness does not attain the distance
    the child would be staged with, higher contradicts a validated witness
    and so means the verifier is wrong, and either way the child is not
    staged on that claim.  A child whose verifier returns ``None`` or raises
    is kept, and counted per family as ``verifier_unanswered`` or
    ``verifier_errors`` (``verifier_answered`` otherwise); when the verifier
    answered for none of the children it was asked about, ``plan`` raises a
    `VerifierUnansweredWarning`.  Every result carries
    the returned value under ``"verified_distance"`` (``None`` when off or
    unanswered).  The verifier is the caller's and so is its claim: its
    number never enters a ledger, a verdict, or an obligation.
    The verifier is asked once per distinct child: its answers (an integer
    or ``None``; not a raise, which may be transient) are kept in
    ``verifier_cache``, a dict keyed by the child's exact presentation
    (``_verifier_cache_key``: qubit labels and displayed rows, not up to
    relabeling), and a repeated child reuses the answer.  The answer is
    still counted under ``verifier_answered`` / ``verifier_unanswered``,
    and also under ``verifier_cached``.  ``verifier_cache`` defaults to a
    fresh dict per call; `run_campaign` shares one across its steps.  A
    cache belongs to one verifier: do not share it between two.
    `command_verifier` wraps an external command (an exhaustive or
    randomized dry-run) as one.  ``deep_verify`` is the older name; a
    callable there is the same hook, and ``deep_verify=True`` -- which names
    no verifier -- turns screening off with a `DeepVerifyDisabledWarning`
    rather than failing.

    ``layout`` (default ``None``) is the parent's ``locality`` block.  On its
    own it changes no choice or order of candidates: each result then carries the child's inherited layout under ``"layout"`` and
    its radius and locality class under ``"locality"`` (both ``None`` for a
    child with a new qubit).  ``require_locality`` and ``max_radius`` drop
    children outside the class or radius, before any witness search; the
    ``"radius"`` and ``"locality"`` objectives rank by them.  All three need
    ``layout``.

    ``families`` (default ``None``) selects move families by taxonomy ID
    from the registry in `machine.move_families` (a collection of IDs, or a
    mapping from ID to ``True`` or a configuration dict) and then overrides
    ``add_check``, ``split``, ``rebase``, ``cnot_swap``, ``sector_swap``,
    ``quotient_moves`` and ``decouple_moves``; a default family left out of
    it is not proposed.  The binary families still need ``factor_pool``.

    ``quotient_moves`` (default off) proposes `A-QUOTIENT` children from
    ``quotient_candidate_specs``: the caller's ``quotient_actions`` when
    given, else the free cyclic subgroups of the declared ``symmetry``,
    else the cyclic shifts of the flat label order.  When ``diagnostics``
    is given, its ``"A-QUOTIENT"`` record counts the specs, where they came
    from (``source``), and why each was lost, so a request with no
    constructible spec says so.

    ``add_check`` and ``split`` (default off) propose `C-ADD-CHECK` and
    `E-SPLIT` moves under a budget (see ``candidate_moves``).  By default no
    supplied price or enumeration is attached to them; callers may supply
    ``strict_improvement`` (a dict or ``(state, op, child) -> dict`` callable
    for `C-ADD-CHECK`) or ``split_block_intervals`` (a dict or
    ``(state, op, child) -> dict`` callable for `E-SPLIT`) to attach the
    corresponding conditional-cell hypothesis.  For `C-ADD-CHECK` moves when
    the parent's full distance is a positive point, each result also reports
    the ``strict_improvement_feasible`` diagnostic under
    ``"strict_improvement_feasible"`` without minting a hypothesis.  A split
    child is separated, so it is kept only with ``include_disconnected=True``.

    ``board`` (default ``None``) is a board snapshot.  With one, every result
    carries ``board_dominated``, ``advances_by`` (entries it dominates on
    (n, k, d, w), with d the ledger's upper endpoint when finite, so a
    prediction) and ``collision_risk`` (1.0 when the board already has its
    (n, k, d), 0.0 when it does not, ``None`` when d is unknown), and
    ``objective="board"`` ranks by them.

    Results are sorted certify/re-measure/prune (larger k, then smaller n
    within a class), deduplicated up to qubit permutation, and reduced by
    domination before return.
    """
    if target is None:
        _upper = ledger.full.upper
        if _upper is not None and _upper < 1:
            # A code with a logical has distance at least 1, so an upper
            # endpoint below 1 is a malformed ledger, not a target to plan for.
            raise Malformed(
                "the ledger's full-distance upper endpoint is %r; it must be "
                "at least 1 to serve as the default target" % (_upper,))
        target = _upper if _upper is not None else 10 ** 9
    _warn_if_unanswered = kwargs.pop("_warn_unanswered", True)
    for _name, _spec in (("strict_improvement", strict_improvement),
                         ("split_block_intervals", split_block_intervals)):
        if _spec is not None and _spec is not False and not (
                isinstance(_spec, dict) or callable(_spec)):
            raise Malformed(
                "%s must be a caller-supplied dict or callable" % (_name,))
    deep_verify = _resolve_verifier(
        verifier=verifier, deep_verify=deep_verify, deep_check=deep_check,
        deep_verify_before_staging=deep_verify_before_staging)
    _verifier_tally = {"answered": 0, "unanswered": 0, "error": 0}
    _verifier_first_error = None
    if verifier_cache is None:
        verifier_cache = {}
    elif not isinstance(verifier_cache, dict):
        raise Malformed("verifier_cache must be a dict")
    _unknown = sorted(set(kwargs) - PLAN_EXTRA_KEYWORDS)
    if _unknown:
        raise TypeError("plan() got unexpected keyword argument(s): %s"
                        % ", ".join(_unknown))
    _rebase_flag = bool(rebase or rebase_candidates or include_rebase or rebase_moves)
    if not hasattr(state, "sector_rows"):
        raise Malformed("plan is CSS-only: a stabilizer-sort state is expanded "
                        "by machine.stabilizer_source.StabilizerSource")
    _families = None if families is None else resolve_families(families)
    if _families is not None and CROSS_SORT_FAMILIES & set(_families):
        raise Malformed("plan does not propose the cross-sort families %s; "
                        "machine.stabilizer_source.StabilizerSource does"
                        % ", ".join(sorted(CROSS_SORT_FAMILIES & set(_families))))
    if _families is not None:
        add_check = _families.get("C-ADD-CHECK", False)
        split = _families.get("E-SPLIT", False)
        _rebase_flag = "P-REBASE" in _families
        sector_swap = "E-LOCAL-HADAMARD" in _families
        quotient_moves = "A-QUOTIENT" in _families
        decouple_moves = "E-DECOUPLE" in _families
        if not ({"C-DIRECT-SUM", "E-GLUE"} & set(_families)):
            factor_pool = None
        _unary = {fid: cfg for fid, cfg in _families.items()
                  if fid in ENUMERATED_FAMILIES}

    _deletion_price_enabled = bool(deletion_prices or priced_deletions
                                   or attach_deletion_prices or deletion_price)
    _deletion_price_configs = []
    for _obj in (deletion_prices, priced_deletions, attach_deletion_prices, deletion_price):
        if isinstance(_obj, dict):
            _deletion_price_configs.append(_obj)
    _deletion_price_config = None
    if _deletion_price_enabled:
        _deletion_price_config = {}
        for _cfg in _deletion_price_configs:
            _deletion_price_config.update(_cfg)
        if w_del is not None:
            _deletion_price_config.setdefault("w_del", w_del)
        _inner = tower_inner if tower_inner is not None else inner_state
        if _inner is not None:
            _deletion_price_config.setdefault("inner_state", _inner)
        _groups = tower_groups if tower_groups is not None else groups
        if _groups is not None:
            _deletion_price_config.setdefault("groups", _groups)
        if level_data is not None:
            _deletion_price_config.setdefault("level_data", level_data)

    if min_sector_gap is not None:
        sector_swap_min_gap = min_sector_gap
    if require_exact_full_distance is not None:
        sector_swap_require_exact = require_exact_full_distance
    _search_config = _support_search_config(support_search)
    _target_sector = _normalize_target_sector(target_sector, kwargs)
    _sector_targeted = _normalize_sector_targeted(sector_targeted, kwargs,
                                                  _target_sector)
    if _target_sector is None and _sector_targeted:
        _target_sector = infer_target_sector(ledger, target)

    _custom_objective = not (objective is None or
                             (isinstance(objective, str)
                              and objective in ("distance", "sector")))
    # Diagnostics count "improving" even on a non-sector-targeted plan, where
    # no target sector was supplied; infer one for that accounting only.
    _diag_sector = _target_sector or infer_target_sector(ledger, target)

    # Applicability diagnostics: fill the caller's record in place so the
    # accounting costs one increment per drop, not a second plan replay.
    if diagnostics is not None:
        for family in MOVE_FAMILIES:
            diagnostics.setdefault(family, new_applicability_record()[family])
        # A caller that performs the swap itself (bounded_sector_search) has
        # already marked the family enabled; do not clobber that flag here.
        diagnostics["E-LOCAL-HADAMARD"]["enabled"] = bool(
            diagnostics["E-LOCAL-HADAMARD"].get("enabled")
            or (sector_swap and _sector_targeted))
        _presentation_flag_diag = bool(
            presentation or presentation_moves or include_presentation)
        diagnostics["P-REBASE"]["enabled"] = bool(
            _rebase_flag or (_presentation_flag_diag and presentation_include_row_mix))
        diagnostics["C-ADD-CHECK"]["enabled"] = bool(add_check)
        diagnostics["E-SPLIT"]["enabled"] = bool(split)
        for family in MOVE_FAMILIES:
            for reason in DROP_REASONS:
                diagnostics[family].setdefault(reason, 0)
            diagnostics[family].setdefault("refusals", {})

    if skip_low_distance and min_child_upper is None:
        min_child_upper = 3

    _admits = _locality_filter(require_locality, max_radius)
    if layout is None and (_admits is not None
                           or _objective_axis(objective) in LAYOUT_AXES):
        raise Malformed("a radius or locality objective or screen needs a "
                        "layout")
    _placed = None if layout is None else place_layout(layout, state)
    _frontier_objective = _objective_axis(objective) in ("board_frontier", "frontier")
    _effective_board = board
    if _effective_board is None and isinstance(objective, dict):
        _effective_board = objective.get("board")
    if _frontier_objective and _effective_board is None:
        raise Malformed("the board_frontier objective needs a board snapshot")
    _frontier_entries = None
    if _effective_board is not None and _frontier_objective:
        _frontier_entries = _board_entries(_effective_board)
        if not _frontier_entries:
            raise Malformed("board snapshot yielded no valid entries")
    if board is None and _objective_axis(objective) == BOARD_OBJECTIVE:
        raise Malformed("the board objective needs a board snapshot")
    _snapshot = None if board is None else load_board(board)
    if _objective_axis(objective) == BOARD_OBJECTIVE \
            and not _snapshot["entries"] and not _snapshot["occupied"]:
        # As board_frontier does: a snapshot that yields no entry and no
        # occupied slug (an empty list or directory, or bare (n, k, d, w)
        # tuples, which are not entries) would otherwise rank every child as
        # an advance over an empty board instead of failing.
        raise Malformed("board snapshot yielded no valid entries")

    def _on_board(candidate):
        if _frontier_objective:
            return board_frontier_assessment(candidate, _frontier_entries)
        if _snapshot is None:
            return {}
        return board_annotation(candidate, _snapshot)

    def _placement(child):
        if _placed is None:
            return {}
        child_layout = restrict_layout(_placed, child)
        return {"layout": child_layout,
                "locality": layout_verdict(child_layout, child)}

    # When reduce_display is requested, plan over the reduced presentation:
    # enumerate and apply operations against the reduced state, so that the
    # candidates enumerated are actually derivable.  Dropped identifiers stay
    # in `used` (retired) on the reduced state.
    working_state = state
    if reduce_display:
        working_state = _reduce_display_state(state)

    _by_locality = (_admits is not None
                    or _objective_axis(objective) in LAYOUT_AXES)
    _symmetry_elems = (
        symmetry_group_elements(symmetry, working_state.Q)
        if symmetry is not None and not _by_locality else []
    )
    _seen_orbits = set()

    results = []
    if sector_swap and _sector_targeted:
        swap = sector_swap_exploitation(
            working_state, ledger, _target_sector or infer_target_sector(ledger, target),
            min_sector_gap=sector_swap_min_gap,
            require_exact_full_distance=sector_swap_require_exact)
        _note_drop(diagnostics, {"op": "E-LOCAL-HADAMARD"}, "enumerated")
        if not swap["applied"]:
            _note_drop(diagnostics, {"op": "E-LOCAL-HADAMARD"}, "apply_fail")
        elif swap["state"].k() == 0:
            _note_drop(diagnostics, {"op": "E-LOCAL-HADAMARD"}, "k_zero")
        elif not (include_disconnected or board_connected(swap["state"])):
            _note_drop(diagnostics, {"op": "E-LOCAL-HADAMARD"}, "disconnected")
        elif (_admits is not None
              and not _admits(_placement(swap["state"])["locality"])):
            # One chain, so a swap is dropped for its first failing screen
            # only, as every other family's child is.
            _note_drop(diagnostics, {"op": "E-LOCAL-HADAMARD"}, "locality")
        else:
            results.append({
                "operation": swap["operation"],
                "state": swap["state"],
                "ledger": swap["ledger"],
                "verdict": swap["ledger"].decide(target),
                "n": swap["state"].n(),
                "k": swap["state"].k(),
                "w": len(swap["operation"]["qubits"]) or 1,
                "connectivity": tanner_components(swap["state"]),
                "sector_swap": swap,
                # The swap keeps the parent's code up to a presentation
                # symmetry, so the verifier is not asked about it.
                "verified_distance": None,
                "lower_transport": lower_bound_transport(
                    ledger, swap["ledger"]),
                **_placement(swap["state"]),
            })
    _cnot_flag = bool(
        kwargs.pop("cnot_swap", False)
        or kwargs.pop("column_cnot", False)
        or kwargs.pop("include_cnot_swap", False)
    )
    _w_first = bool(
        kwargs.pop("w_first", False)
        or kwargs.pop("rebase_w_first", False)
        or objective == "weight"
    )
    _rebase_w_only = bool(
        kwargs.pop("rebase_weight_only", False)
        or kwargs.pop("weight_reducing_rebase", False)
    )
    if _families is not None:
        _cnot_flag = "C-COLUMN-CNOT" in _families
    if diagnostics is not None and _cnot_flag:
        diagnostics.setdefault(
            "C-COLUMN-CNOT", new_family_record(over_weight_cap=0))
    extra_ops = []
    for entry in (factor_pool or ()):
        if isinstance(entry, tuple) and len(entry) == 2:
            right_state, right_ledger = entry
            seam_checks = None
            seam_certificate = None
        elif isinstance(entry, dict):
            right_state = entry.get("state") or entry.get("right_state")
            right_ledger = entry.get("ledger") or entry.get("right_ledger")
            seam_checks = entry.get("seam_checks")
            seam_certificate = entry.get("seam_certificate")
        else:
            raise Malformed("factor_pool entries must be (state, ledger) pairs or dicts")
        if not isinstance(right_state, CodeState):
            raise Malformed("factor_pool entry state must be a CodeState")
        if not isinstance(right_ledger, DistanceLedger):
            raise Malformed("factor_pool entry ledger must be a DistanceLedger")
        extra_ops.append({
            "op": "C-DIRECT-SUM",
            "right_state": right_state,
            "hypothesis": {"right_ledger": right_ledger},
        })
        if seam_certificate is not None:
            extra_ops.append({
                "op": "E-GLUE",
                "right_state": right_state,
                "seam_checks": seam_checks,
                "seam_certificate": seam_certificate,
                "hypothesis": {
                    "right_ledger": right_ledger,
                    "seam_certificate": seam_certificate,
                },
            })

    if decouple_moves or decouple_ops is not None:
        extra_ops.extend(decouple_candidate_ops(
            working_state, periods=decouple_periods, sites=decouple_sites,
            ancillas=decouple_ancillas, decouple_ops=decouple_ops))

    _presentation_flag = bool(presentation or presentation_moves or include_presentation)
    _parent_r = None
    if _presentation_flag and layout is not None:
        from machine.presentation_search import state_radius
        _parent_r = state_radius(working_state, layout)
    for op in list(candidate_moves(working_state, structural=structural,
                                   reduce_display=False, rebase=_rebase_flag,
                                   presentation=_presentation_flag,
                                   presentation_budget=presentation_budget,
                                   presentation_include_column_cnot=presentation_include_column_cnot,
                                   presentation_include_row_mix=presentation_include_row_mix,
                                   presentation_skip_column_swaps=presentation_skip_column_swaps,
                                   w_first=_w_first,
                                   rebase_weight_only=_rebase_w_only,
                                   cnot_swap=_cnot_flag,
                                   objective=objective,
                                   diagnostics=diagnostics, add_check=add_check,
                                   split=split,
                                   families=None if _families is None else _unary)) + extra_ops:
        if op.get("op") in ("C-DIRECT-SUM", "E-GLUE"):
            op = dict(op)
        else:
            op = copy.deepcopy(op)
        _note_drop(diagnostics, op, "enumerated")
        try:
            if op.get("op") == "C-COLUMN-CNOT":
                child = working_state.cnot_swap(op.get("U"))
            else:
                child = apply_operation(working_state, op)
        except (NoDerivation, Malformed) as refusal:
            _note_drop(diagnostics, op, "apply_fail", detail=refusal)
            continue
        if structural and has_bare_qubit(child) and target is not None and target > 1:
            _note_drop(diagnostics, op, "bare_qubit")
            continue
        if child.k() == 0:
            # No logical qubit: the distance interval is vacuous, so the
            # child would "meet" every target, and the board refuses it.
            _note_drop(diagnostics, op, "k_zero")
            continue
        if not include_disconnected and not board_connected(child):
            _note_drop(diagnostics, op, "disconnected")
            continue
        placement = _placement(child)
        if _admits is not None and not _admits(placement["locality"]):
            _note_drop(diagnostics, op, "locality")
            continue
        if _symmetry_elems:
            orbit_key = (op.get("op"), orbit_canonical_state_key(child, _symmetry_elems))
            if orbit_key in _seen_orbits:
                _note_drop(diagnostics, op, "dominated")
                continue
            _seen_orbits.add(orbit_key)
        search_record = None
        observations = None
        hypothesis = op.get("hypothesis")
        deletion_price = None
        si_feasibility = None
        if (_deletion_price_config is not None
                and op.get("op") == "C-DELETE-CHECK"):
            deletion_price = _deletion_price_for(
                working_state, op.get("row_id"), _deletion_price_config)
            if deletion_price is not None:
                hypothesis = {"deletion_price": deletion_price}
                op = copy.deepcopy(op)
                op["hypothesis"] = hypothesis
        elif op.get("op") == "C-ADD-CHECK":
            if (ledger.full.lower is not None
                    and ledger.full.upper is not None
                    and ledger.full.lower == ledger.full.upper
                    and ledger.full.lower >= 1
                    and working_state.k() >= 1):
                from machine.entrypoints import strict_improvement_feasible
                try:
                    si_feasibility = strict_improvement_feasible(
                        working_state, op.get("support", []), op.get("sector"),
                        ledger.full.lower, ledger=ledger,
                        allow_enumeration=(ledger.full.lower == 1
                                           or working_state.n() <= 16),
                    )
                except (NoDerivation, Malformed):
                    si_feasibility = None
            if strict_improvement not in (None, False):
                si_hyp = _resolve_strict_improvement_hypothesis(
                    strict_improvement, working_state, op, child)
                if si_hyp is not None:
                    hypothesis = si_hyp
                    op = copy.deepcopy(op)
                    op["hypothesis"] = hypothesis
        elif (op.get("op") == "E-SPLIT"
              and split_block_intervals not in (None, False)):
            sbi_hyp = _resolve_split_block_intervals_hypothesis(
                split_block_intervals, working_state, op, child)
            if sbi_hyp is not None:
                hypothesis = sbi_hyp
                op = copy.deepcopy(op)
                op["hypothesis"] = hypothesis
        if _search_config is not None:
            # The only witnesses the planner ever supplies are the ones the
            # bounded search finds on the child itself; the consumer's
            # transport validates them before any endpoint moves.
            search_record = bounded_support_search(child, **_search_config)
            observations = {side: found["support"]
                            for side, found in search_record["witnesses"].items()
                            if found is not None}
        try:
            # Without a search no witness is invented here; the child ledger
            # is propagated with the parent's (possibly empty) carried
            # witnesses only.
            if op.get("op") == "C-COLUMN-CNOT":
                child_ledger = ledger.propagate(op, working_state)
                _tighten_ledger_with_search(child, child_ledger, search_record)
            else:
                child_ledger = ledger.propagate(op, child, parent_state=working_state,
                                                observations=observations,
                                                hypothesis=hypothesis)
        except (NoDerivation, Malformed):
            _note_drop(diagnostics, op, "derive_fail")
            continue
        verdict = child_ledger.decide(target)
        if (min_child_upper is not None
                and child_ledger.full.upper is not None
                and child_ledger.full.upper < min_child_upper):
            # Child's transported upper bound is below the requested floor
            # (e.g. d <= 2 on a sparse board): skip the gate call entirely.
            _note_drop(diagnostics, op, "min_upper")
            continue
        if (min_child_lower is not None
                and child_ledger.full.lower is not None
                and child_ledger.full.lower < min_child_lower):
            _note_drop(diagnostics, op, "min_lower")
            continue
        if (max_lower_drop is not None
                and ledger.full.lower is not None
                and child_ledger.full.lower is not None
                and (ledger.full.lower - child_ledger.full.lower) > max_lower_drop):
            _note_drop(diagnostics, op, "max_lower_drop")
            continue
        corrected = None
        if deep_verify is not None:
            _vkey = _verifier_cache_key(child)
            _cached = verifier_cache.get(_vkey)
            if _cached is not None:
                corrected, _status = _cached
                _error = None
            else:
                corrected, _status, _error = _deep_corrected_distance(
                    child, deep_verify)
                if _status != "error":
                    verifier_cache[_vkey] = (corrected, _status)
            _verifier_tally[_status] += 1
            if _error is not None and _verifier_first_error is None:
                _verifier_first_error = _error
            if diagnostics is not None:
                _fam = diagnostics.get(op.get("op"))
                if _fam is not None:
                    _key = {"answered": "verifier_answered",
                            "unanswered": "verifier_unanswered",
                            "error": "verifier_errors"}[_status]
                    _fam[_key] = _fam.get(_key, 0) + 1
                    if _cached is not None:
                        _fam["verifier_cached"] = (
                            _fam.get("verifier_cached", 0) + 1)
            if (corrected is not None
                    and child_ledger.full.upper is not None
                    and corrected != child_ledger.full.upper):
                _note_drop(diagnostics, op, "deep_refuted")
                continue
        # Operation weight: for a deletion, the deleted check's support size;
        # for the other single-qubit moves, 1. Connectivity is the child's
        # Tanner component count (1 = connected).
        op_weight = 1
        if op.get("op") == "C-DELETE-CHECK":
            rid = op.get("row_id")
            for row in working_state.rows:
                if row.id == rid:
                    op_weight = len(row.support)
                    break
        elif op.get("op") == "C-ADD-CHECK":
            op_weight = len(op["support"])
        elif op.get("op") == "E-LOCAL-HADAMARD":
            op_weight = len(op.get("qubits", [])) or 1
        _layout_info = None
        _child_r = None
        if _presentation_flag and op.get("op") in ("P-REBASE", "C-COLUMN-CNOT"):
            from machine.presentation_search import derive_presentation_layout
            _layout_info = derive_presentation_layout(
                working_state, child, op, parent_layout=layout,
                layers=layers, method=layout_method,
            )
            _child_r = _layout_info["radius"]
            op_weight = max([len(row.support) for row in child.rows] + [0])
        if diagnostics is not None and si_feasibility is not None:
            _fam = diagnostics.get("C-ADD-CHECK")
            if _fam is not None:
                _si_diag = _fam.setdefault("strict_improvement_feasible", {})
                _si_status = si_feasibility.get("status")
                if _si_status is not None:
                    _si_diag[_si_status] = _si_diag.get(_si_status, 0) + 1
        cand_entry = {
            "operation": op,
            "state": child,
            "ledger": child_ledger,
            "verdict": verdict,
            "n": child.n(),
            "k": child.k(),
            "w": op_weight,
            "r": _child_r,
            "parent_r": _parent_r,
            "layout_info": _layout_info,
            "connectivity": tanner_components(child),
            "support_search": search_record,
            "sector_swap": None,
            "hypothesis": hypothesis,
            "deletion_price": deletion_price,
            "strict_improvement_feasible": si_feasibility,
            "verified_distance": corrected,
            "lower_transport": lower_bound_transport(ledger, child_ledger),
            **placement,
        }
        if symmetry is not None:
            cand_entry["covariance_defect"] = covariance_defect(child, symmetry)
            cand_entry["symmetry"] = restrict_symmetry(symmetry, child)
        results.append(cand_entry)
        _for_objective = {"state": child, "ledger": child_ledger,
                          "operation": op, "n": child.n(), "k": child.k(),
                          **placement}
        _for_objective.update(_on_board(_for_objective))
        if objective_improvement(_for_objective, state, ledger, objective,
                                 _diag_sector, layout=_placed):
            _note_drop(diagnostics, op, "improving")
    if quotient_moves or quotient_actions is not None:
        q_specs = quotient_candidate_specs(working_state, actions=quotient_actions,
                                           symmetry=symmetry)
        _q_op = {"op": "A-QUOTIENT"}
        if diagnostics is not None:
            # Not a MOVE_FAMILIES member: its record exists once asked for,
            # so a request with no constructible spec still says why.
            diagnostics.setdefault("A-QUOTIENT", new_family_record())
            diagnostics["A-QUOTIENT"]["source"] = (
                "actions" if quotient_actions is not None
                else "symmetry" if symmetry is not None
                else "label-rotation")
            diagnostics["A-QUOTIENT"]["specs"] = (
                diagnostics["A-QUOTIENT"].get("specs", 0) + len(q_specs))
        for q_entry in constructor_candidates(
                working_state, ledger, q_specs, target, objective, _diag_sector):
            _note_drop(diagnostics, _q_op, "enumerated")
            cand = q_entry.get("candidate")
            if cand is None:
                if q_entry.get("ledger_refused"):
                    _note_drop(diagnostics, _q_op, "derive_fail")
                else:
                    _note_drop(diagnostics, _q_op, "apply_fail",
                               detail=q_entry.get("reason"))
                continue
            child = cand["state"]
            if structural and has_bare_qubit(child) and target is not None and target > 1:
                _note_drop(diagnostics, _q_op, "bare_qubit")
                continue
            if child.k() == 0:
                _note_drop(diagnostics, _q_op, "k_zero")
                continue
            if not include_disconnected and not board_connected(child):
                _note_drop(diagnostics, _q_op, "disconnected")
                continue
            cand.setdefault("w", child.w())
            cand.setdefault("connectivity", tanner_components(child))
            cand.setdefault("support_search", None)
            cand.setdefault("sector_swap", None)
            results.append(cand)
    _asked = sum(_verifier_tally.values())
    if (_warn_if_unanswered and deep_verify is not None and _asked
            and not _verifier_tally["answered"]):
        _warn_unanswered(_asked, _verifier_tally["error"],
                         _verifier_first_error)
    for _r in results:
        _r.update(_on_board(_r))
    # certify first, then re-measure, then prune; within a class, prefer
    # larger k and smaller n.
    order = {"certify": 0, "re-measure": 1, "prune": 2}
    if _custom_objective:
        results.sort(key=lambda r: _objective_sort_key(
            r, state, ledger, objective, _diag_sector, layout=_placed))
    elif _sector_targeted:
        ts = _target_sector or infer_target_sector(ledger, target)
        results.sort(key=lambda r: _sector_targeted_sort_key(r, ledger, ts))
    else:
        results.sort(key=lambda r: (order.get(r["verdict"], 3),
                                    -r["k"], r["n"],
                                    r.get("covariance_defect") or 0.0))
    _pre_dedup = list(results)
    # A layout alone only reports: it changes which candidates are kept only
    # when the caller ranks or screens by locality.
    results = dedup_up_to_permutation(
        results,
        split_by_locality=_by_locality,
        symmetry=None if _by_locality else symmetry,
    )
    _dedup_ids = {id(r) for r in results}
    for _r in _pre_dedup:
        if id(_r) not in _dedup_ids:
            _note_drop(diagnostics, _r["operation"], "dominated")
    if reduce_by_domination:
        _pre_dom = list(results)
        results = domination_prune(results, keep_more_local=_by_locality)
        _dom_ids = {id(r) for r in results}
        for _r in _pre_dom:
            if id(_r) not in _dom_ids:
                _note_drop(diagnostics, _r["operation"], "dominated")
    for _r in results:
        _note_drop(diagnostics, _r["operation"], "survived")
    if ranking == "pareto":
        results = pareto_rank(results, weights=weights)
    elif _custom_objective:
        results.sort(key=lambda r: _objective_sort_key(
            r, state, ledger, objective, _diag_sector, layout=_placed))
    elif _sector_targeted:
        ts = _target_sector or infer_target_sector(ledger, target)
        results.sort(key=lambda r: _sector_targeted_sort_key(r, ledger, ts))
    else:
        # default ordering already applied earlier; re-apply for safety
        order = {"certify": 0, "re-measure": 1, "prune": 2}
        results.sort(key=lambda r: (order.get(r["verdict"], 3),
                                    -r["k"], r["n"],
                                    r.get("covariance_defect") or 0.0))
    return results


def _locality_record(verdict):
    """A verdict as a JSON-serializable record: the exact square as a string."""
    if verdict is None:
        return None
    return dict(verdict, radius_squared=str(verdict["radius_squared"]))


def _needs_layout(options):
    return (options.get("require_locality") is not None
            or options.get("max_radius") is not None
            or _objective_axis(options.get("objective")) in LAYOUT_AXES)


def plan_chain(state, ledger, target, depth=2, *, structural=True,
               reduce_by_domination=True, include_disconnected=False,
               sector_targeted=False, target_sector=None, reduce_display=True,
               min_child_upper=None, skip_low_distance=False,
               refutation_seeds=None, seeds=None, board=None,
               sector_swap_min_gap=0, sector_swap_require_exact=False,
               layout=None, symmetry=None, **kwargs):
    """Greedy depth-limited planning: expand only certify/re-measure nodes.

    This is a thin convenience over `plan`; it does not memoise or beam, and
    is intended as a starting point for consumer configuration.  The
    ``structural`` and ``reduce_by_domination`` flags are forwarded to
    every `plan` call.
    """
    out = []
    frontier = [(state, ledger, [], layout, symmetry)]
    needs_layout = _needs_layout(kwargs)
    for _ in range(depth):
        next_frontier = []
        for st, ld, seq, placed, st_sym in frontier:
            for cand in plan(st, ld, target, structural=structural,
                             layout=placed,
                             reduce_by_domination=reduce_by_domination,
                             include_disconnected=include_disconnected,
                             sector_targeted=sector_targeted,
                             target_sector=target_sector,
                             reduce_display=reduce_display,
                             min_child_upper=min_child_upper,
                             skip_low_distance=skip_low_distance,
                             sector_swap_min_gap=sector_swap_min_gap,
                             sector_swap_require_exact=sector_swap_require_exact,
                             refutation_seeds=refutation_seeds,
                             seeds=seeds, board=board,
                             symmetry=st_sym, **kwargs):
                if cand["verdict"] == "prune":
                    continue
                # A child that lost its layout cannot be expanded under a
                # layout objective or screen.
                child_sym = cand.get("symmetry", st_sym)
                if not (needs_layout and cand.get("layout") is None):
                    next_frontier.append((cand["state"], cand["ledger"],
                                          seq + [cand["operation"]],
                                          cand.get("layout"), child_sym))
                entry = {"sequence": seq + [cand["operation"]],
                         "verdict": cand["verdict"],
                         "n": cand["n"], "k": cand["k"]}
                if layout is not None:
                    entry["locality"] = _locality_record(cand.get("locality"))
                if "covariance_defect" in cand:
                    entry["covariance_defect"] = cand["covariance_defect"]
                out.append(entry)
        frontier = next_frontier
        if not frontier:
            break
    return out


def screen_candidates(candidates, *, structural=True):
    """Apply the campaign's cheap screens to an already-built candidate batch.

    ``structural=True`` drops any candidate whose child keeps a bare qubit
    (a qubit no displayed check touches), since that child's distance is
    exactly 1 by construction.  Domination reduction then drops candidates
    strictly dominated on the ledger's exported axes by a batch-mate.  Both
    are consumer-side pre-filters; the calculus transport rules are untouched.
    Returns a new list; the input is not mutated.
    """
    out = list(candidates)
    if structural:
        out = [c for c in out if not has_bare_qubit(c["state"])]
    out = domination_prune(out)
    return out


def _staged_claim(ledger):
    """The distance a staged screen is asked to refute: the upper endpoint
    of the carried full interval, or the lower one if no upper is carried."""
    claimed = None
    if ledger is not None and getattr(ledger, "full", None) is not None:
        upper = ledger.full.upper
        lower = ledger.full.lower
        claimed = upper if upper is not None else lower
    if not isinstance(claimed, int) or isinstance(claimed, bool) or (claimed or 0) < 1:
        claimed = 10 ** 9
    return claimed


def _tighten_from_screen(state, ledger, staged_record):
    """A copy of ``ledger`` with the witnesses of the refuting screen depth
    fed through the consumer's transport (a ``C-SKIP`` step, as in
    `tighten_ledger_with_search`), or ``None`` if the transport refuses them.
    """
    depth = staged_record.get("refuted_depth")
    observations = {}
    for entry in staged_record.get("records") or []:
        if depth is not None and entry.get("depth") != depth:
            continue
        for side, found in ((entry.get("record") or {}).get("witnesses")
                            or {}).items():
            if found is not None:
                observations[side] = found["support"]
    if not observations:
        return None
    try:
        return ledger.propagate({"op": "C-SKIP"}, state,
                                observations=observations)
    except Exception:
        return None


def run_campaign(state, ledger, target, *, steps=5, structural=True,
                 reduce_display=True, reduce_by_domination=True,
                 sector_targeted=False, target_sector=None,
                 support_search=True, sector_swap=True, ranking="default",
                 weights=None, log_path=None, verifier=None, deep_verify=False,
                 deep_check=None, deep_verify_before_staging=None, slugs=None,
                 board=None,
                 staged=False, staged_depths=None, rebase=False,
                 rebase_candidates=False, include_rebase=False, rebase_moves=False,
                 deletion_prices=False, priced_deletions=False,
                 attach_deletion_prices=False, deletion_price=False, w_del=None,
                 inner_state=None, groups=None, level_data=None,
                 tower_inner=None, tower_groups=None,
                 sector_swap_min_gap=0, sector_swap_require_exact=False,
                 min_sector_gap=None, require_exact_full_distance=None,
                 return_states=False, layout=None, factor_pool=None, **kwargs):
    """Greedy campaign loop: repeatedly plan, pick the top survivor, apply it.

    Returns a list of per-step records, each with the chosen operation, the
    resulting state/ledger, the verdict, and the full candidate batch.  When
    ``log_path`` is given, each record is also appended as one JSON object per
    line (the harness logging seam), with state/ledger summaries rather than
    full objects.  Stops early when no non-prune candidate survives.  Each
    termination record carries a ``stop_reason`` (``no-survivor``,
    ``operation-failed``, or ``step-limit-reached``) as descriptive reporting;
    it does not change the campaign.  Every record carries ``applicability``,
    the step's per-family record (`new_applicability_record`) filled by its
    `plan` call: the drop counts, the ``refusals`` by premise, the children
    pruned by verdict (``verdict_prune``), and ``blocking``
    (`applicability_blocking`), so a record says why a parent yielded no
    usable child without a re-run.  This is consumer-side search control: it never recomputes a
    distance or discharges an obligation.  ``support_search`` defaults to ``True``, so each
    surviving child runs ``bounded_support_search``; pass ``False`` (or a
    config dict) to control or disable that cost.

    ``verifier`` is the deep-refutation hook of `plan`, passed to every
    step; see `plan` for what it is asked and how its answer is used,
    and `command_verifier` for wrapping an external dry-run.  It defaults to
    ``None``.  A campaign whose target exceeds the parent's witnessed upper
    endpoint is distance-raising: its children's distances are upper bounds
    from bounded support search, so without a verifier an inflated one is
    staged unrefuted, and a `NoVerifierWarning` says so once per campaign.
    ``deep_verify`` and its aliases are resolved as `plan` resolves them,
    once per campaign, so ``deep_verify=True`` warns once and screens
    nothing.  Each record carries ``verifier`` (whether one ran).

    Each record counts what the verifier said about the step's children
    (``verifier_answered``, ``verifier_unanswered``, ``verifier_errors``,
    and ``verifier_cached``: the answers reused from the campaign's
    verifier cache, which every step's `plan` shares, instead of a call), and
    a `VerifierUnansweredWarning` is raised once, at the end, when a verifier
    was asked about children and answered for none of them: a hook that
    always raises or returns ``None`` screens nothing, and says so.

    The returned history is JSON-serializable, exactly the records the
    ``log_path`` lines hold.  With ``return_states=True`` each step record
    also carries ``state`` and ``ledger``, the campaign's state after the
    step, so a caller can export or gate it (see
    ``machine/experiments/campaign_with_gate.py``); the log lines leave
    those two out either way.

    A declared ``symmetry`` (passed through to `plan`) is used until a
    step advances by a constructor candidate (``advanced_by ==
    "constructor"``): that child lives in a fresh namespace whose symmetry
    is unknown, so later steps get ``symmetry=None``.
    """
    import json as _json
    verifier = _resolve_verifier(
        verifier=verifier, deep_verify=deep_verify, deep_check=deep_check,
        deep_verify_before_staging=deep_verify_before_staging)
    if verifier is None and ledger.full.upper is not None \
            and isinstance(target, int) and target > ledger.full.upper:
        warnings.warn(
            "run_campaign targets d = %d above the parent's witnessed upper "
            "endpoint %d with no verifier: children's distances are upper "
            "bounds from bounded support search and are staged unrefuted. "
            "Pass verifier=<callable> (see command_verifier) to refute "
            "inflated ones." % (target, ledger.full.upper),
            NoVerifierWarning, stacklevel=2)

    kwargs["_warn_unanswered"] = False
    # One verifier cache for the whole campaign: each step's plan proposes
    # many of the previous step's children again.
    if kwargs.get("verifier_cache") is None:
        kwargs["verifier_cache"] = {}
    _verifier_totals = {"verifier_answered": 0, "verifier_unanswered": 0,
                        "verifier_errors": 0, "verifier_cached": 0}

    def _count_verifier(record, diagnostics):
        for key in _verifier_totals:
            value = sum(fam.get(key, 0) for fam in diagnostics.values())
            record[key] = value
            _verifier_totals[key] += value

    def _log(record):
        if log_path is None:
            return
        line = {key: value for key, value in record.items()
                if key not in ("state", "ledger")}
        with open(log_path, "a") as fh:
            fh.write(_json.dumps(line, default=str) + "\n")

    history = []
    cur_state, cur_ledger = state, ledger
    cur_layout = layout
    # The declared symmetry names permutations of the parent's qubits; a
    # constructor step moves to a fresh namespace, whose symmetry is unknown.
    cur_symmetry = kwargs.pop("symmetry", None)
    needs_layout = _needs_layout(kwargs)
    for step in range(steps):
        # This step's applicability record, filled by the plan call itself
        # and read against its verdicts.
        _diagnostics = new_applicability_record()
        cands = plan(
            cur_state, cur_ledger, target, diagnostics=_diagnostics,
            structural=structural, reduce_display=reduce_display,
            reduce_by_domination=reduce_by_domination,
            sector_targeted=sector_targeted, target_sector=target_sector,
            support_search=support_search, sector_swap=sector_swap,
            sector_swap_min_gap=(min_sector_gap if min_sector_gap is not None else sector_swap_min_gap),
            sector_swap_require_exact=(require_exact_full_distance if require_exact_full_distance is not None else sector_swap_require_exact),
            ranking=ranking, weights=weights, verifier=verifier,
            board=board, rebase=rebase, rebase_candidates=rebase_candidates,
            include_rebase=include_rebase, rebase_moves=rebase_moves,
            deletion_prices=deletion_prices, priced_deletions=priced_deletions,
            attach_deletion_prices=attach_deletion_prices,
            deletion_price=deletion_price, w_del=w_del, inner_state=inner_state,
            groups=groups, level_data=level_data, tower_inner=tower_inner,
            tower_groups=tower_groups, layout=cur_layout,
            factor_pool=factor_pool, symmetry=cur_symmetry, **kwargs,
        )
        applicability_blocking(_diagnostics, cands)
        survivors = [c for c in cands if c["verdict"] != "prune"
                     and not (needs_layout and c.get("layout") is None)]
        if not survivors:
            _record = {"step": step, "chosen": None, "verdict": None,
                       "candidates": len(cands), "reason": "no survivor",
                       "stop_reason": "no-survivor",
                       "verifier": verifier is not None,
                       "applicability": _diagnostics}
            _count_verifier(_record, _diagnostics)
            history.append(_record)
            _log(_record)
            break
        chosen = survivors[0]
        if slugs is None:
            slugs = []
        _base_slug = None
        try:
            from machine.priced_calculus import submission_slug, variant_slug
            _base_slug = submission_slug(chosen["state"], chosen["ledger"])
            _slug = variant_slug(_base_slug, slugs)
            slugs.append(_slug)
        except Exception:
            _slug = None
        record = {
            "step": step,
            "operation": chosen["operation"],
            "verdict": chosen["verdict"],
            "n": chosen["n"], "k": chosen["k"], "w": chosen["w"],
            "candidates": len(cands), "survivors": len(survivors),
            "slug": _slug,
            "verifier": verifier is not None,
            "verified_distance": chosen.get("verified_distance"),
            "lower_transport": chosen.get("lower_transport"),
            "applicability": _diagnostics,
        }
        _count_verifier(record, _diagnostics)
        # apply the move to advance the campaign state. A constructor
        # candidate (A-QUOTIENT, say) is not an evaluator transition of the
        # parent: its child was built and validated by `construct` in a fresh
        # namespace, so the campaign advances on that child.
        try:
            if (isinstance(chosen["operation"], dict)
                    and "constructor" in chosen["operation"]
                    and isinstance(chosen.get("state"), CodeState)):
                new_state = chosen["state"]
                record["advanced_by"] = "constructor"
            else:
                new_state = apply_operation(cur_state, chosen["operation"])
            new_ledger = chosen["ledger"]
        except (NoDerivation, Malformed) as exc:
            record["error"] = repr(exc)
            record["stop_reason"] = "operation-failed"
            history.append(record)
            _log(record)
            break
        cur_state, cur_ledger = new_state, new_ledger
        cur_layout = chosen.get("layout")
        if record.get("advanced_by") == "constructor":
            # The parent's permutations do not act on the child's fresh
            # namespace 0..n'-1; passing them on would make step 2 propose
            # quotients by maps that are not symmetries of its state.
            cur_symmetry = None
        if layout is not None:
            record["locality"] = _locality_record(chosen.get("locality"))
        if return_states:
            record["state"] = cur_state
            record["ledger"] = cur_ledger
        record["state_n"] = cur_state.n()
        record["state_k"] = cur_state.k()
        record["full"] = (cur_ledger.full.lower, cur_ledger.full.upper)
        if step == steps - 1:
            record["stop_reason"] = "step-limit-reached"
        if staged:
            try:
                from machine.priced_calculus import staged_distance_check as _sdc
                claimed = _staged_claim(cur_ledger)
                staged_record = _sdc(cur_state, claimed=claimed,
                                     depths=staged_depths)
                if staged_record.get("refuted"):
                    # The screen found a logical lighter than the carried
                    # upper endpoint. That witness is evidence, not only a
                    # refutation: feed it through the consumer's transport
                    # and re-screen the tightened child. Adopt the tightened
                    # ledger only if the child still reaches the target, so a
                    # campaign never stages a code below its own target.
                    tightened = _tighten_from_screen(
                        cur_state, cur_ledger, staged_record)
                    if tightened is not None and tightened.full.lower >= target:
                        rescreen = _sdc(cur_state,
                                        claimed=_staged_claim(tightened),
                                        depths=staged_depths)
                        if not rescreen.get("refuted"):
                            record["tightened_from_screen"] = {
                                "claimed_before": claimed,
                                "full_before": [cur_ledger.full.lower,
                                                cur_ledger.full.upper],
                                "full_after": [tightened.full.lower,
                                               tightened.full.upper]}
                            cur_ledger = tightened
                            record["full"] = (tightened.full.lower,
                                              tightened.full.upper)
                            if return_states:
                                record["ledger"] = cur_ledger
                            staged_record = rescreen
                record["staged"] = staged_record
            except Exception as exc:
                record["staged_error"] = repr(exc)
        history.append(record)
        _log(record)
    _asked = sum(value for key, value in _verifier_totals.items()
                 if key != "verifier_cached")
    if verifier is not None and _asked \
            and not _verifier_totals["verifier_answered"]:
        warnings.warn(
            "the verifier was asked about %d child(ren) over the campaign and "
            "answered for none (%d raised), so nothing was screened. Check "
            "the hook: it must return an int or a mapping with 'd'."
            % (_asked, _verifier_totals["verifier_errors"]),
            VerifierUnansweredWarning, stacklevel=2)
    return history


# Public aliases for candidate generators.


_DEFAULT_WEIGHTS = {
    "verdict": 1.0,
    "d": 1.0,
    "k": 1.0,
    "n": 1.0,
    "w": 1.0,
    "connectivity": 1.0,
}


def _verdict_rank(verdict):
    return {"certify": 0, "re-measure": 1, "prune": 2}.get(verdict, 3)


def _pareto_key(result):
    """Return a tuple of (direction, value) pairs for Pareto comparison.

    Directions: verdict lower better, d higher better, k higher better,
    n lower better, w lower better, connectivity lower better.
    """
    if not isinstance(result, dict):
        raise Malformed("pareto candidate must be a mapping")
    ledger = result.get("ledger")
    d = None
    if ledger is not None and getattr(ledger, "full", None) is not None:
        d = ledger.full.lower
    d_val = d if d is not None else 0
    k = result.get("k", None)
    n = result.get("n", None)
    # Missing fields read as worst on their axis, never as best.
    k_term = (-(k) if isinstance(k, int) and not isinstance(k, bool)
               else float("inf"))
    n_term = (n if isinstance(n, int) and not isinstance(n, bool)
              else float("inf"))
    return (
        _verdict_rank(result.get("verdict")),   # lower better
        -d_val,                             # higher better -> negate
        k_term,                            # higher better -> negate (worst when missing)
        n_term,                            # lower better (worst when missing)
        result.get("w", 1),                # lower better
        result.get("connectivity", 1),     # lower better
    )


def pareto_dominates(a, b):
    """Whether candidate a Pareto-dominates candidate b (all axes, >=)."""
    if not isinstance(a, dict) or not isinstance(b, dict):
        raise Malformed("pareto candidate must be a mapping")
    ka = _pareto_key(a)
    kb = _pareto_key(b)
    # Convert to "higher is better" scores for dominance.
    # ka/kb are already oriented so that smaller is better on every axis,
    # so a dominates b if ka <= kb componentwise and ka < kb somewhere.
    if all(x <= y for x, y in zip(ka, kb)) and any(x < y for x, y in zip(ka, kb)):
        return True
    return False


def pareto_front(results):
    """Return the non-dominated subset of ``results``."""
    if results is None:
        results = []
    results = list(results)
    for r in results:
        if not isinstance(r, dict):
            raise Malformed("pareto candidate must be a mapping")
    out = []
    for r in results:
        if any(pareto_dominates(other, r) for other in results if other is not r):
            continue
        out.append(r)
    return out


_ALIASES = {"distance": "d", "dist": "d", "weight": "w",
            "conn": "connectivity", "components": "connectivity"}


def pareto_rank(results, weights=None):
    """Rank candidates by Pareto dominance, then a weighted scalar score.

    Non-dominated candidates come first.  Within the same dominance layer,
    candidates are sorted by a weighted scalar where each axis is oriented
    so that larger is better.  ``weights`` maps axis name to a (possibly
    negative) weight; defaults are all 1.0.
    """
    if results is None:
        results = []
    results = list(results)
    for r in results:
        if not isinstance(r, dict):
            raise Malformed("pareto candidate must be a mapping")

    w = dict(_DEFAULT_WEIGHTS)
    if weights:
        if not isinstance(weights, dict):
            raise Malformed("weights must be a mapping")
        for key in weights:
            if key not in _DEFAULT_WEIGHTS and key not in _ALIASES:
                raise Malformed("unknown weight key %r" % key)
        # conflicting canonical/alias pairs are an error.
        for alias, canonical in _ALIASES.items():
            if alias in weights and canonical in weights:
                raise Malformed("conflicting weight keys %r and %r" % (alias, canonical))
        for key, value in weights.items():
            target = _ALIASES.get(key, key)
            w[target] = value

    def scalar(r):
        ledger = r.get("ledger")
        d = None
        if ledger is not None and getattr(ledger, "full", None) is not None:
            d = ledger.full.lower
        d_val = d if d is not None else 0
        k = r.get("k", 0)
        n = r.get("n", 0)
        if not isinstance(k, int) or isinstance(k, bool):
            k = 0
        if not isinstance(n, int) or isinstance(n, bool):
            n = 0
        return (
            w.get("verdict", 1.0) * (-_verdict_rank(r.get("verdict")))
            + w.get("d", 1.0) * d_val
            + w.get("k", 1.0) * k
            + w.get("n", 1.0) * (-n)
            + w.get("w", 1.0) * (-r.get("w", 1))
            + w.get("connectivity", 1.0) * (-r.get("connectivity", 1))
        )

    # Layer by Pareto dominance (peel off fronts).
    remaining = list(results)
    layers = []
    while remaining:
        front = [r for r in remaining
                 if not any(pareto_dominates(o, r) for o in remaining if o is not r)]
        if not front:
            front = remaining[:]
        for r in front:
            remaining.remove(r)
        layers.append(sorted(
            front,
            key=lambda r: (-scalar(r), r.get("n", 0), - (r.get("k", 0) if isinstance(r.get("k"), int) and not isinstance(r.get("k"), bool) else 0),
                          r.get("w", 1), r.get("connectivity", 1),
                          r.get("covariance_defect") if r.get("covariance_defect") is not None else 0.0)))
    out = []
    for li, layer in enumerate(layers):
        for r in layer:
            # Assign outright so a re-ranking does not keep stale values.
            r["pareto_layer"] = li
            r["pareto_rank"] = li
            r["pareto_dominated"] = li > 0
        out.extend(layer)
    return out


def pareto_annotate(results):
    """Annotate candidates with their Pareto-dominance status (non-destructive)."""
    if results is None:
        results = []
    out_results = []
    for r in results:
        if not isinstance(r, dict):
            raise Malformed("pareto candidate must be a mapping")
        out_results.append(dict(r))
    results = out_results
    remaining = list(results)
    layer = 0
    layers = {}
    while remaining:
        front = [r for r in remaining
                 if not any(pareto_dominates(o, r) for o in remaining if o is not r)]
        if not front:
            front = remaining[:]
        for r in front:
            layers[id(r)] = layer
            remaining.remove(r)
        layer += 1
    for r in results:
        r["pareto_dominated"] = layers.get(id(r), 0) > 0
        r["pareto_layer"] = layers.get(id(r), 0)
        r["pareto_rank"] = layers.get(id(r), 0)
        r["dominated"] = r["pareto_dominated"]
    return results


def pareto_filter(results, *, drop=True):
    if results is None:
        results = []
    annotated = pareto_annotate(results)
    if not drop:
        return annotated
    out = []
    for r in annotated:
        if not r.get("pareto_dominated"):
            out.append(r)
    return out


# Aliases.

def bounded_sector_search(state, ledger, target_sector, *, target=None, budget=128,
                         max_depth=1, structural=True, reduce_by_domination=True,
                         reduce_display=True, include_disconnected=False,
                         min_child_upper=None, min_child_lower=None,
                         max_lower_drop=None, skip_low_distance=False,
                         sector_swap=True, sector_swap_min_gap=0,
                         sector_swap_require_exact=False, min_sector_gap=None,
                         require_exact_full_distance=None,
                         objective="distance", diagnostics=None,
                         constructor_specs=(), layout=None,
                         require_locality=None, max_radius=None, board=None,
                         quotient_moves=False, quotient_actions=None,
                         decouple_moves=False, decouple_ops=None,
                         decouple_periods=None, decouple_sites=None,
                         decouple_ancillas=("X",), **kwargs):
    """Bounded, interval-only search for moves that improve ``target_sector``.

    Consumer-side search control : expands the planner's candidate
    moves and keeps those whose transported interval improves the target
    sector's lower/upper bound.  It never recomputes a distance; every
    verdict comes from the carried ledger's transport rules.  The search
    stops once ``budget`` candidate evaluations have been spent, and the
    returned record states how much of the budget was used.

    ``target`` is the distance target handed to ``plan`` for verdict
    classification; when omitted it defaults to the parent's full upper
    bound (or a large sentinel when that is ``None``).

    ``objective`` selects the axis on which a candidate counts as improving:
    ``"distance"`` (default, the carried sector interval), ``"weight"``
    (max displayed check weight), ``"n"``, ``"k"``, a dict with ``axis`` and
    optional ``targets`` (e.g. a missing-n set), or a callable.  It is
    consumer search control and computes no distance or price.  Use the
    weight/n objectives for campaigns that target those axes: the default
    distance predicate cannot see a weight or n gain.

    ``constructor_specs`` adds typed constructor outputs to the candidate
    pool through the same objective filter and structural screening; each
    output is reported under ``"constructor_candidates"`` with its
    ``connected`` flag.  A constructed ledger starts at ``[0, +inf)`` and
    carries no automatic distance rule.

    ``diagnostics`` may be a record from ``new_applicability_record`` to fill
    in place; one is always created and returned under ``"applicability"`` so
    a consumer can tell an inapplicable move from an unsearched one.
    Entries carry ``enabled`` and per-family drop counts.

    ``sector_swap=True`` (the default) exploits the sector exchange first
    : when the carried ledger says the other sector is the
    stronger one for the target, ``E-LOCAL-HADAMARD`` at ``T = Q`` is applied
    once, at the start, as the root of the search, and it costs one
    evaluation of the budget.  The swap is a presentation symmetry: it
    leaves the full distance, weight and n unchanged, so it is returned
    separately under ``"presentation_candidates"`` and is **not** counted as
    an improving candidate (§4.27).  The record of
    ``sector_swap_exploitation`` is returned under ``"sector_swap"`` whether
    or not the swap applied, with its reason.

    The opt-in guards are forwarded as ``sector_swap_min_gap`` and
    ``sector_swap_require_exact`` (or their ``min_sector_gap`` /
    ``require_exact_full_distance`` aliases).

    ``layout``, ``require_locality``, ``max_radius`` and the ``"radius"`` and
    ``"locality"`` objectives work as in ``plan``; each child's layout is
    carried to the next depth.  Constructor outputs have no layout, so a
    locality screen screens them out.

    Returns a dict with the improving candidates, the full evaluation count,
    the budget, an ``exhausted`` flag (the budget was spent), a ``truncated``
    flag (the budget cut work off), a ``stop_reason`` naming why the loop
    ended (``budget-exhausted`` / ``frontier-exhausted`` /
    ``max-depth-reached``), ``budget_declined`` (the unspent budget when the
    loop ended for a reason other than budget exhaustion), the applicability
    record, and the presentation-only swap candidates.  Several aliases are
    provided for callers that use a different name for the same operation.
    """
    if not isinstance(state, CodeState):
        raise Malformed("sector-targeted search needs a CodeState")
    # An invalid parent (rows that do not commute, say) has no code space, so
    # no carried interval speaks about it; refuse it rather than search it.
    state.validate()
    if not isinstance(ledger, DistanceLedger):
        raise Malformed("sector-targeted search needs a distance ledger")

    if target is not None and (isinstance(target, bool)
                               or not isinstance(target, int) or target < 1):
        raise Malformed("target must be a positive integer")

    if target is None:
        parent_upper = ledger.full.upper
        target = parent_upper if parent_upper is not None else 10 ** 9

    _explicit_sector = target_sector
    for _key in ("target_sector", "sector", "targeted_sector",
                 "priority_sector", "targeted"):
        if _key in kwargs and kwargs[_key] is not None:
            _explicit_sector = kwargs[_key]
    _target_sector = _normalize_target_sector(target_sector, kwargs)
    if _target_sector is None:
        if _explicit_sector is not None:
            raise Malformed("target sector must be X or Z")
        _target_sector = infer_target_sector(ledger, target)

    if isinstance(budget, bool) or not isinstance(budget, int) or budget < 1:
        raise Malformed("budget must be a positive integer")
    if isinstance(max_depth, bool) or not isinstance(max_depth, int) or max_depth < 1:
        raise Malformed("max_depth must be a positive integer")

    if min_sector_gap is not None:
        sector_swap_min_gap = min_sector_gap
    if require_exact_full_distance is not None:
        sector_swap_require_exact = require_exact_full_distance
    _min_gap = sector_swap_min_gap
    _require_exact = sector_swap_require_exact
    for _k in ("sector_swap_min_gap", "min_sector_gap"):
        if _k in kwargs:
            _min_gap = kwargs.pop(_k)
    for _k in ("sector_swap_require_exact", "require_exact_full_distance"):
        if _k in kwargs:
            _require_exact = kwargs.pop(_k)

    _admits = _locality_filter(require_locality, max_radius)
    _needs = _admits is not None or _objective_axis(objective) in LAYOUT_AXES
    if layout is None and _needs:
        raise Malformed("a radius or locality objective or screen needs a "
                        "layout")
    _placed = None if layout is None else place_layout(layout, state)

    def _placement(child, parent_layout):
        if parent_layout is None:
            return {}
        child_layout = restrict_layout(parent_layout, child)
        return {"layout": child_layout,
                "locality": layout_verdict(child_layout, child)}

    if diagnostics is None:
        diagnostics = new_applicability_record()
    diagnostics["E-LOCAL-HADAMARD"]["enabled"] = bool(sector_swap)
    improving = []
    presentation = []
    constructor_records = []
    evaluated = 0
    exhausted = False
    truncated = False
    frontier = [(state, ledger, [], _placed)]
    swap = None
    if sector_swap:
        # Allow kwargs aliases (min_sector_gap / require_exact_full_distance)
        # but prefer the named parameters.
        swap = sector_swap_exploitation(state, ledger, _target_sector,
                                       min_sector_gap=_min_gap,
                                       require_exact_full_distance=_require_exact)
        diagnostics["E-LOCAL-HADAMARD"]["enabled"] = True
        diagnostics["E-LOCAL-HADAMARD"]["enumerated"] += 1
        if swap["applied"]:
            diagnostics["E-LOCAL-HADAMARD"]["survived"] += 1
            evaluated += 1
            presentation.append({
                "sequence": [swap["operation"]],
                "operation": swap["operation"],
                "state": swap["state"],
                "ledger": swap["ledger"],
                "verdict": swap["ledger"].decide(target),
                "n": swap["state"].n(),
                "k": swap["state"].k(),
                "sector": _target_sector,
                "sector_swap": swap,
                "presentation_only": True,
                **_placement(swap["state"], _placed),
            })
            frontier = [(swap["state"], swap["ledger"], [swap["operation"]],
                         restrict_layout(_placed, swap["state"]))]
        else:
            diagnostics["E-LOCAL-HADAMARD"]["apply_fail"] += 1

    # Constructor outputs are reported under constructor_candidates only;
    # they are not treated as moves from the parent (no sequence/sector).
    all_constructor_specs = list(constructor_specs)
    if quotient_moves or quotient_actions is not None:
        all_constructor_specs.extend(
            quotient_candidate_specs(state, actions=quotient_actions,
                                     symmetry=kwargs.get("symmetry"))
        )
    for spec in all_constructor_specs:
        if evaluated >= budget:
            exhausted = True
            truncated = True
            break
        entries = constructor_candidates(state, ledger, [spec], target,
                                         objective, _target_sector)
        for entry in entries:
            cand = entry.get("candidate")
            # Honour the same connectivity screen as planner moves unless
            # the caller asked for disconnected candidates; a screened
            # constructor uses no budget and its record says why.
            if cand is not None and not (include_disconnected
                                         or cand.get("connected", True)):
                entry["screened"] = "disconnected"
            elif cand is not None and _admits is not None:
                entry["screened"] = "locality"
            constructor_records.append({k: v for k, v in entry.items()
                                        if k != "candidate"})
            if cand is None or "screened" in entry:
                continue
            evaluated += 1

    for _depth in range(max_depth):
        next_frontier = []
        for st, ld, seq, placed in frontier:
            if exhausted:
                break
            remaining = budget - evaluated
            if remaining <= 0:
                exhausted = True
                truncated = True
                break
            # ``plan`` already applies structural screens, transport, and
            # domination; we only filter on the chosen objective afterwards.
            candidates = plan(
                st, ld, target,
                structural=structural,
                reduce_by_domination=reduce_by_domination,
                include_disconnected=include_disconnected,
                sector_targeted=True,
                target_sector=_target_sector,
                reduce_display=reduce_display,
                min_child_upper=min_child_upper,
                min_child_lower=min_child_lower,
                max_lower_drop=max_lower_drop,
                skip_low_distance=skip_low_distance,
                sector_swap=False,
                sector_swap_min_gap=_min_gap,
                sector_swap_require_exact=_require_exact,
                diagnostics=diagnostics,
                objective=objective,
                decouple_moves=decouple_moves,
                decouple_ops=decouple_ops,
                decouple_periods=decouple_periods,
                decouple_sites=decouple_sites,
                decouple_ancillas=decouple_ancillas,
                layout=placed,
                require_locality=require_locality,
                max_radius=max_radius,
                board=board,
                **kwargs,
            )
            # Honour the budget on the number of candidates inspected.
            for cand in candidates:
                if evaluated >= budget:
                    exhausted = True
                    truncated = True
                    fam = cand["operation"].get("op")
                    if fam in diagnostics and diagnostics[fam].get("survived", 0) > 0:
                        diagnostics[fam]["survived"] -= 1
                    _note_drop(diagnostics, cand["operation"], "over_budget")
                    continue
                evaluated += 1
                if objective_improvement(cand, st, ld, objective,
                                         _target_sector, layout=placed):
                    improving.append({
                        "sequence": seq + [cand["operation"]],
                        "operation": cand["operation"],
                        "state": cand["state"],
                        "ledger": cand["ledger"],
                        "verdict": cand["verdict"],
                        "n": cand["n"],
                        "k": cand["k"],
                        "sector": _target_sector,
                        "support_search": cand.get("support_search"),
                        "sector_swap": None,
                        **({"layout": cand["layout"],
                            "locality": cand["locality"]}
                           if placed is not None else {}),
                    })
                    if not (_needs and cand.get("layout") is None):
                        next_frontier.append(
                            (cand["state"], cand["ledger"],
                             seq + [cand["operation"]], cand.get("layout")))
            if exhausted:
                break
        frontier = next_frontier
        if not frontier or exhausted:
            break

    exhausted = evaluated >= budget

    if truncated:
        stop_reason = "budget-exhausted"
    elif not frontier:
        stop_reason = "frontier-exhausted"
    else:
        stop_reason = "max-depth-reached"
    budget_declined = 0 if truncated else budget - evaluated

    # Why each family gave no surviving child.
    applicability_blocking(diagnostics)

    return {
        "candidates": improving,
        "results": improving,
        "improving": improving,
        "presentation_candidates": presentation,
        "constructor_candidates": constructor_records,
        "applicability": diagnostics,
        "objective": objective,
        "budget": budget,
        "budget_used": evaluated,
        "evaluated": evaluated,
        "exhausted": exhausted,
        "truncated": truncated,
        "stop_reason": stop_reason,
        "budget_declined": budget_declined,
        "target_sector": _target_sector,
        "search_status": search_status(improving),
        # The admitted record of a heuristic search outcome (spec/CLAIMS.md,
        # Admission 2026-11-11, issue #329): a probabilistic claim about this
        # bounded search, never a ledger endpoint.
        "heuristic_outcome": heuristic_outcome(
            "bounded sector-targeted move search over the planner's candidates, "
            "interval transport only",
            "planner candidate moves from the given state to depth %d, judged on "
            "sector %s" % (max_depth, _target_sector),
            evaluated, budget=budget, exhausted=exhausted, found=bool(improving),
            statement=search_status(improving)),
        "sector_swap": swap,
    }


# Aliases for callers that use a different name for the same operation.
sector_targeted_search = bounded_sector_search
search_improving_qubits = bounded_sector_search
bounded_search = bounded_sector_search
sector_search = bounded_sector_search
plan_sector_targeted_search = bounded_sector_search


LOWER_TRANSPORT_CHANGES = ("unchanged", "raised", "lowered", "vacuous")


def lower_bound_transport(parent_ledger, child_ledger):
    """How each lower endpoint differs across one step.

    Returns ``{"d": ..., "d_X": ..., "d_Z": ...}``, each
    ``{"parent", "child", "change"}`` with ``change`` one of
    `LOWER_TRANSPORT_CHANGES`: ``unchanged``, ``raised``, ``lowered``
    (including down to 0), or ``vacuous`` (either endpoint is infinite,
    ``k = 0``). The label only compares the two ledgers; it does not say
    which rule of `spec/JUDGMENT_LAYER.md` §2b produced the child endpoint.
    The record is attached to `plan` results and `run_campaign` records;
    `run_sequence` and a direct `DistanceLedger.propagate` do not carry it.
    """
    def change(parent, child):
        if parent is None or child is None:
            return "vacuous"
        if child == parent:
            return "unchanged"
        return "raised" if child > parent else "lowered"

    out = {}
    for key, before, after in (
            ("d", parent_ledger.full, child_ledger.full),
            ("d_X", parent_ledger.sector["X"], child_ledger.sector["X"]),
            ("d_Z", parent_ledger.sector["Z"], child_ledger.sector["Z"])):
        out[key] = {"parent": before.lower, "child": after.lower,
                    "change": change(before.lower, after.lower)}
    return out


class DeepVerifyDisabledWarning(UserWarning):
    """``deep_verify=True`` was passed without a verifier; screening is off."""


class NoVerifierWarning(UserWarning):
    """A distance-raising campaign runs without a deep-refutation verifier."""


def _resolve_verifier(*, verifier=None, deep_verify=False, deep_check=None,
                      deep_verify_before_staging=None, stacklevel=3):
    """The one deep-refutation callable for a ``plan``/``run_campaign`` call.

    ``verifier`` is the documented hook. ``deep_verify``,
    ``deep_check`` and ``deep_verify_before_staging`` are accepted for older
    callers. A callable is the verifier; ``False`` and ``None`` mean none.
    ``True`` asks for screening without saying how: the planner never runs
    the in-repo exhaustive oracle on the consumer path, so it is accepted,
    screening is turned off, and a `DeepVerifyDisabledWarning` says so.
    Two different callables are refused as `Malformed`.
    """
    offered = [("verifier", verifier), ("deep_verify", deep_verify),
               ("deep_check", deep_check),
               ("deep_verify_before_staging", deep_verify_before_staging)]
    chosen = None
    asked_true = []
    for key, value in offered:
        if value is None or value is False:
            continue
        if value is True:
            asked_true.append(key)
            continue
        if not callable(value):
            raise Malformed("%s must be a verifier callable, True, False, or "
                            "None, not %r" % (key, type(value).__name__))
        if chosen is not None and value != chosen[1]:
            raise Malformed("two different verifiers were given (%s and %s)"
                            % (chosen[0], key))
        chosen = chosen or (key, value)
    if chosen is None and asked_true:
        warnings.warn(
            "%s=True names no verifier, so deep refutation is off for this "
            "call: the planner never runs the exhaustive oracle on the "
            "consumer path. Pass verifier=<callable> (for an external dry-run, "
            "see command_verifier) to screen children." % asked_true[0],
            DeepVerifyDisabledWarning, stacklevel=stacklevel)
    return chosen[1] if chosen is not None else None


def command_verifier(argv, *, timeout=600, parse=None, document=None,
                     cwd=None):
    """A ``verifier`` that asks an external command for a state's distance.

    For each child the verifier writes a JSON draft of the state to a
    temporary file, runs ``argv + [path]``, and reads the distance from what
    the command prints. ``document(state)`` builds the draft; the default
    carries ``n``, ``k``, ``code_type`` and ``checks`` in the relabeling
    `export_challenge_entry` uses. ``parse(stdout)`` turns the output into an
    integer or ``None``; by default stdout is read as one JSON object and its
    top-level ``d`` or ``distance`` key is used (a ``distance`` object's
    ``d`` too). A nonzero exit, a timeout, or output that does not parse
    gives ``None``; ``plan`` keeps such a child and counts it
    (``verifier_unanswered``), and warns when no child got an answer.
    The verifier takes an optional round ``deadline`` (`takes_deadline`,
    a `time.monotonic` value): the subprocess timeout is then the
    smaller of ``timeout`` and the time left, and an expiry of that
    deadline raises `TimeoutError` instead of giving ``None``.

    The defaults fit the qldpc-challenge dry-run as it stands (checked
    2026-11-28): ``cli/qldpc.py submit`` accepts such a draft, and with
    ``--json`` prints a record whose top-level ``d`` is its distance::

        command_verifier(
            [".venv/bin/python", "cli/qldpc.py", "submit", "--authors", "@me",
             "--dry-run", "--json", "--no-circuit", "--fast-trials", "2000",
             "--out", "/tmp/cc-dry-run"],
            cwd="/path/to/qldpc-challenge", timeout=600)

    It runs the board's whole gate, not only the distance search, so it took
    about three minutes per child on a 9-qubit code: a check for a handful
    of finalists, not a screen for a whole batch. Without ``--json`` the CLI
    prints prose, which the default ``parse`` reads as no answer. The
    ``./qldpc`` launcher needs ``uv`` on ``PATH``.

    The command is the caller's, and so is its claim: the planner uses the
    number only to drop a child whose witnessed upper endpoint it differs
    from (``deep_refuted``) and never writes it into a ledger.
    """
    import json as _json
    import os as _os
    import subprocess as _subprocess
    import tempfile as _tempfile
    import time as _time

    argv = [str(part) for part in argv]
    if not argv:
        raise Malformed("command_verifier needs a command")

    def _default_document(state):
        relabel = {q: i for i, q in enumerate(state.Q)}
        return {"code_type": "CSS", "n": state.n(), "k": state.k(),
                "checks": state.to_challenge_checks(relabel)}

    def _default_parse(stdout):
        try:
            data = _json.loads(stdout)
        except ValueError:
            return None
        if isinstance(data, dict):
            value = data.get("d", data.get("distance"))
            if isinstance(value, dict):
                value = value.get("d")
            return value
        return None

    build = document or _default_document
    read = parse or _default_parse

    def verify(state, deadline=None):
        effective = timeout
        if deadline is not None:
            remaining = deadline - _time.monotonic()
            if remaining <= 0:
                raise TimeoutError("verifier deadline has passed")
            effective = remaining if timeout is None else min(timeout, remaining)
        handle = _tempfile.NamedTemporaryFile(
            "w", suffix=".json", prefix="cc-verify-", delete=False)
        try:
            with handle:
                _json.dump(build(state), handle)
            try:
                done = _subprocess.run(argv + [handle.name], cwd=cwd,
                                       capture_output=True, text=True,
                                       timeout=effective)
            except _subprocess.TimeoutExpired:
                if deadline is not None and _time.monotonic() >= deadline:
                    raise TimeoutError("verifier passed its deadline") from None
                return None
            except OSError:
                return None
            if done.returncode != 0:
                return None
            value = read(done.stdout)
            if isinstance(value, bool) or not isinstance(value, int):
                return None
            return value
        finally:
            _os.unlink(handle.name)

    verify.argv = list(argv)
    verify.takes_deadline = True
    return verify


def _verifier_cache_key(state):
    """The verifier cache key of ``state``: its exact presentation.

    Qubit labels and the displayed rows by sector, up to row order and row
    identifiers.  Two states with one key are the same code, so a verifier
    (a function of the code) gives them one answer.  Not up to qubit
    relabeling: ``_canonical_state_key`` is exact only for ``n <= 8`` and is
    a weight signature above that, which would conflate distinct codes.
    """
    return (tuple(sorted(state.Q)),
            tuple(sorted(row.support for row in state.sector_rows("X"))),
            tuple(sorted(row.support for row in state.sector_rows("Z"))))


def _deep_corrected_distance(state, deep_verify):
    """Ask the verifier about ``state``.

    Returns ``(value, status, error)``: ``status`` is ``answered`` with an
    integer ``value``, ``unanswered`` when the verifier returned ``None`` or
    something that is not a distance, or ``error`` when it raised (``error``
    is then its ``repr``).  Only ``answered`` can refute a child.
    """
    if not callable(deep_verify):
        return None, "unanswered", None
    try:
        value = deep_verify(state)
    except Exception as exc:  # noqa: BLE001 - counted and reported, not hidden
        return None, "error", repr(exc)
    if isinstance(value, dict):
        value = value.get("d", value.get("distance"))
        if isinstance(value, dict):
            value = value.get("d")
    if isinstance(value, bool) or not isinstance(value, int):
        return None, "unanswered", None
    return value, "answered", None


class VerifierUnansweredWarning(UserWarning):
    """A verifier was asked about children and answered for none of them."""


def _warn_unanswered(asked, errors, first_error, stacklevel=3):
    warnings.warn(
        "the verifier was asked about %d child(ren) and answered for none "
        "(%d raised%s), so nothing was screened. Check the hook: it must "
        "return an int or a mapping with 'd'."
        % (asked, errors, ("; first error: %s" % first_error)
                          if first_error else ""),
        VerifierUnansweredWarning, stacklevel=stacklevel)


STAGED_DISTANCE_DEPTHS = (2000, 20000, 200000, 2000000)

# Default RIS screening depths.  The 2000-trial first pass is too
# shallow for d >= 2 candidates, so a deeper first pass is used when the
# claimed distance is at least 2.  The deep pass (2_000_000) is unchanged.
DEFAULT_SCREENING_DEPTHS_D1 = (2000, 20000, 200000, 2000000)
DEFAULT_SCREENING_DEPTHS_D2 = (20000, 200000, 2000000)


def screening_depths(claimed=None):
    """Default staged-distance depths for a claimed distance.

    Returns the shallow-first-pass depths for ``claimed == 1`` (or unknown)
    and a deeper first pass for ``claimed >= 2``. The caller
    may still override via ``depths=``.
    """
    if isinstance(claimed, bool) or not isinstance(claimed, int) or claimed < 2:
        return DEFAULT_SCREENING_DEPTHS_D1
    return DEFAULT_SCREENING_DEPTHS_D2


def witness_confidence_for_trials(trials, deep_threshold=200000):
    """Alias surface for ``machine.priced_calculus.witness_confidence``."""
    from machine.priced_calculus import witness_confidence as _wc
    return _wc(trials, deep_threshold=deep_threshold)


def layout_aware_support_search(state, *, sectors=("X", "Z"), max_weight=None,
                                    budget=DEFAULT_SUPPORT_BUDGET, seed=None,
                                    layout=None, parent=None, coordinates=None,
                                    **kwargs):
    """Layout-aware witness search over supports."""
    ordered = _layout_ordered_labels(state, layout=layout, parent=parent,
                                    coordinates=coordinates)
    rec = bounded_support_search(
        state, sectors=sectors, max_weight=max_weight, budget=budget, seed=None,
        order_labels=ordered, layout=layout, parent=parent, coordinates=coordinates,
        layout_aware=True, **{k: v for k, v in kwargs.items()
                            if k not in ("layout", "parent", "coordinates")})
    rec = dict(rec)
    rec["layout_aware"] = True
    rec["procedure"] = "layout-aware support search"
    rec["ordered_labels"] = ordered
    return rec


def staged_distance_check(state, claimed=None, depths=None, trials=None, sectors=("X", "Z"),
                         max_weight=None, budget_per_depth=None, seeds=None,
                         seed=None, refutation_seeds=None, layout=None, parent=None,
                         coordinates=None, layout_aware=False, certified=False,
                         exact=False, oracle=False, support_search=None, search=None):
    if certified or exact or oracle:
        from machine.priced_calculus import certified_distance_check as _cdc
        return _cdc(state, claimed=claimed, depths=depths, trials=trials, sectors=sectors,
                    max_weight=max_weight, budget_per_depth=budget_per_depth, seeds=seeds,
                    seed=seed, refutation_seeds=refutation_seeds, layout=layout, parent=parent,
                    coordinates=coordinates, layout_aware=layout_aware)
    if depths is None and trials is not None:
        depths = tuple(trials)
    if depths is None:
        depths = STAGED_DISTANCE_DEPTHS
    depths = tuple(depths)
    if not depths:
        raise Malformed("depths must be nonempty")
    if claimed is None:
        claimed = 10 ** 9
    if isinstance(claimed, bool) or not isinstance(claimed, int) or claimed < 1:
        raise Malformed("claimed distance must be a positive integer")
    sectors = tuple(sectors)
    if seeds is None:
        seeds = refutation_seeds
    if seeds is None and seed is not None:
        seeds = [seed]
    if seeds is None:
        seeds = [None]
    if isinstance(seeds, (int, str)):
        seeds = [seeds]
    seeds = list(seeds)
    if not seeds:
        raise Malformed("seeds must be nonempty")
    records = []
    settled_depth = None
    refuted = False
    refuted_seed = None
    refuted_side = None
    refuted_witness = None
    refuted_depth = None
    for depth in depths:
        budget = depth if budget_per_depth is None else budget_per_depth
        depth_refuted = False
        depth_all_exhausted = True
        for current_seed in seeds:
            _search = search or support_search
            if _search is None and (layout_aware or layout is not None or parent is not None or coordinates is not None):
                _search = layout_aware_support_search
            if _search is None:
                _search = bounded_support_search
            if _search is layout_aware_support_search:
                record = _search(
                    state, sectors=sectors, max_weight=max_weight, budget=budget,
                    seed=current_seed, layout=layout, parent=parent, coordinates=coordinates,
                )
            else:
                record = _search(
                    state, sectors=sectors, max_weight=max_weight, budget=budget,
                    seed=current_seed,
                )
            records.append({"depth": depth, "seed": current_seed,
                            "budget": budget, "record": record})
            for side in sectors:
                witness = (record.get("witnesses") or {}).get(side)
                if isinstance(witness, dict) and witness.get("value") is not None \
                        and witness["value"] < claimed:
                    refuted = True
                    depth_refuted = True
                    refuted_seed = current_seed
                    refuted_side = side
                    refuted_witness = witness
                    refuted_depth = depth
                    break
            if depth_refuted:
                break
            for side in sectors:
                by = (record.get("by_sector") or {}).get(side, {})
                exhaustive = by.get("exhaustive_weight", 0)
                cap = record.get("max_weight", 0)
                if exhaustive < min(claimed - 1, cap):
                    depth_all_exhausted = False
                    break
        if depth_refuted:
            break
        if depth_all_exhausted:
            settled_depth = depth
            break
    result = {
        "depths": list(depths),
        "seeds": list(seeds),
        "records": records,
        "settled_depth": settled_depth,
        "settled_at": settled_depth,
        "depth_settled": settled_depth,
        "refuted": refuted,
        "refuted_seed": refuted_seed,
        "refuted_depth": refuted_depth,
        "refuted_side": refuted_side,
        "refuted_witness": refuted_witness,
        "claimed": claimed,
    }
    return result


def deep_verify_candidates(verifier, *args, **kwargs):
    """``plan`` with an external verifier callable for candidate screening.

    The verifier is supplied by the caller and is never the in-repo exact-
    distance oracle; the planner does not compute a distance itself.
    """
    if verifier is not True and not callable(verifier):
        raise Malformed("deep verification requires a verifier callable")
    # ``True`` names no verifier: as for ``plan`` it warns and screens
    # nothing.
    kwargs["deep_verify"] = verifier
    return plan(*args, **kwargs)


deep_verify = deep_verify_candidates


def witness_confidence(*args, **kwargs):
    from machine.priced_calculus import witness_confidence as _wc
    return _wc(*args, **kwargs)


def load_board(board):
    """Read a snapshot once: its (n, k, d, w) entries and occupied (n, k, d).

    An (n, k, d) is occupied by an entry with those values, or by a slug of
    that form (``n-k-d``, with or without a variant suffix) taken from a file
    stem, a mapping key, or an entry's ``slug``.
    """
    entries = []
    occupied = set()
    for stem, entry in _board_items(board):
        if isinstance(entry, dict) and entry.get("code_type") == "stabilizer":
            continue
        axes = _entry_axes(entry)
        if axes is not None:
            entries.append(axes)
            occupied.add(axes[:3])
        slugs = [stem]
        if isinstance(entry, dict):
            slugs.append(entry.get("slug"))
        for slug in slugs:
            match = _SLUG.match(str(slug))
            if match:
                occupied.add(tuple(int(part) for part in match.groups()))
    return {"entries": entries, "occupied": occupied}


def _candidate_point(candidate):
    """The candidate's predicted (n, k, d, w); unknown values are ``None``.

    d is the ledger's finite upper endpoint, else its positive lower one; a
    ledger with neither says nothing about d.  w is the
    child's maximum check weight; a candidate's own ``w`` is the weight of the
    operation and is read only when there is no child state.
    """
    ledger = candidate.get("ledger")
    d = None
    if ledger is not None:
        upper = ledger.full.upper
        d = upper if upper is not None else (ledger.full.lower or None)
    if d is None:
        d = candidate.get("d")
    state = candidate.get("state")
    w = state.w() if state is not None else candidate.get("w")
    return candidate.get("n"), candidate.get("k"), d, w


def board_dominates(candidate, board_entries):
    """Whether any board entry dominates the candidate on (n, k, d, w)."""
    return point_dominated(_candidate_point(candidate), board_entries)


def board_advances(candidate, board_entries):
    """How many board entries the candidate strictly dominates."""
    return points_advanced(_candidate_point(candidate), board_entries)


def board_annotation(candidate, snapshot):
    """The board fields of a candidate against a ``load_board`` snapshot.

    A prediction for ordering a search: d may be only an upper bound, and no
    value here enters a ledger or a verdict.  With d unknown the candidate
    dominates nothing and ``collision_risk`` is ``None``.
    """
    n, k, d, _ = _candidate_point(candidate)
    return {
        "board_dominated": board_dominates(candidate, snapshot["entries"]),
        "advances_by": board_advances(candidate, snapshot["entries"]),
        "collision_risk": (None if d is None else
                           1.0 if (n, k, d) in snapshot["occupied"] else 0.0),
    }


def board_objective_improvement(candidate):
    """Whether an annotated candidate would advance the board.

    It must be undominated, and either dominate an entry or take an (n, k, d)
    the board does not have.
    """
    if "collision_risk" not in candidate:
        raise Malformed("the board objective needs a board snapshot")
    return bool(not candidate["board_dominated"]
                and (candidate["advances_by"] > 0
                     or candidate["collision_risk"] == 0.0))


def board_prefilter(candidates, board=None, *, drop=False):
    """Classify (and optionally drop) candidates dominated by a board snapshot.

    The planner ranks moves per-move, but the board decides on
    ``(n, k, d, w)`` against existing entries.  This helper takes the same
    board snapshot forms accepted by ``plan`` (a list of entry dicts, a dict
    with ``entries``/``codes``, or a directory of JSON files) and annotates
    every candidate with ``board_dominated`` (bool).  By default it
    *reports* rather than discards, returning the full list in input order;
    pass ``drop=True`` to also drop the dominated candidates.  Dominated
    candidates that pass the gate are still worth keeping staged, so the
    default is report-only.
    """
    entries = _board_entries(board)
    out = []
    for candidate in candidates or []:
        candidate = dict(candidate)
        candidate.setdefault("board_dominated", board_dominates(candidate, entries))
        if drop and candidate["board_dominated"]:
            continue
        out.append(candidate)
    return out


def prune_by_lower_bound(candidates, *, min_lower=None, parent_ledger=None,
                         max_drop=None):
    """Prune candidates whose carried full lower bound violates a floor or drop cap.

    Consumer-side pruning hook: reads carried ``ledger.full.lower``
    only (never infers or raises lower bounds).  A ``None`` lower endpoint
    denotes the vacuous ``k = 0`` interval and is never pruned by a floor.
    """
    for name, value in (("min_lower", min_lower), ("max_drop", max_drop)):
        if value is not None and (isinstance(value, bool)
                                  or not isinstance(value, int)
                                  or value < 0):
            raise Malformed(f"{name} must be a nonnegative integer")
    parent_lower = None
    if parent_ledger is not None:
        parent_lower = parent_ledger.full.lower
    kept = []
    for candidate in candidates or []:
        ledger = candidate.get("ledger")
        child_lower = ledger.full.lower if ledger is not None else None
        if min_lower is not None and child_lower is not None and child_lower < min_lower:
            continue
        if (max_drop is not None and parent_lower is not None
                and child_lower is not None
                and (parent_lower - child_lower) > max_drop):
            continue
        kept.append(candidate)
    return kept


def detect_candidate_inflation(candidate, *, reported_distance=None,
                               sector_distances=None, witnesses=None,
                               raise_on_contradiction=False):
    """Detect carried lower-bound contradiction / shallow-screen inflation."""
    ledger = candidate.get("ledger")
    if ledger is None:
        raise Malformed("candidate must carry a DistanceLedger")
    return ledger.detect_inflation(
        candidate.get("state"),
        reported_distance=reported_distance,
        sector_distances=sector_distances,
        witnesses=witnesses,
        raise_on_contradiction=raise_on_contradiction,
    )


def board_frontier_assessment(candidate, board_entries):
    """Compute advisory frontier-advancement and heuristic novelty scores.

    Compares ``candidate`` against normalized ``board_entries``
    ``(n, k, d, w)``.  Claimed advancement uses the guaranteed lower endpoint
    ``ledger.full.lower``; the upper endpoint ``ledger.full.upper`` is used
    only to rule an advance out (a candidate whose upper endpoint does not
    beat the board cannot advance it).  ``collision_risk`` and
    ``new_slug_score`` are heuristic ranking scores, not calibrated
    probabilities.  These metrics are search-control signals only; they never
    compute a distance or alter a ledger interval or verdict.
    """
    if not board_entries:
        raise Malformed("board snapshot yielded no valid entries")

    n = candidate.get("n")
    k = candidate.get("k")
    ledger = candidate.get("ledger")
    lower = None
    upper = None
    if ledger is not None:
        lower = ledger.full.lower
        upper = ledger.full.upper
    else:
        d_val = candidate.get("d")
        lower = d_val
        upper = d_val
    unmeasured_upper = upper is None

    w = candidate.get("w")
    if w is None and candidate.get("state") is not None:
        w = max([len(r.support) for r in candidate["state"].rows] + [0])

    dominated = False
    if n is not None and k is not None and w is not None and upper is not None:
        dominated = any(
            bn <= n and bk >= k and bd >= upper and bw <= w
            and (bn < n or bk > k or bd > upper or bw < w)
            for bn, bk, bd, bw in board_entries
        )

    exact_collision = (
        n is not None and k is not None and upper is not None
        and any(
            bn == n and bk == k and bd >= upper and (w is None or bw <= w)
            for bn, bk, bd, bw in board_entries
        )
    )

    if dominated or exact_collision:
        return {
            "board_dominated": dominated,
            "advances_by": 0,
            "collision_risk": 1.0,
            "new_slug_score": 0.0,
        }

    if n is None or k is None or lower is None:
        risk = 0.5
        return {
            "board_dominated": False,
            "advances_by": 0,
            "collision_risk": risk,
            "new_slug_score": round(1.0 - risk, 4),
        }

    same_nk = [
        (bn, bk, bd, bw) for bn, bk, bd, bw in board_entries
        if bn == n and bk == k
    ]

    if lower <= 0:
        d_gain = 0
        w_gain = 0
        k_gain = 0
        n_gain = 0
    else:
        comparable_d = [
            bd for bn, bk, bd, bw in board_entries
            if bn <= n and bk >= k and (w is None or bw <= w)
        ]
        d_gain = max(0, lower - max(comparable_d)) if comparable_d else lower

        w_gain = 0
        if w is not None:
            comparable_w = [
                bw for bn, bk, bd, bw in board_entries
                if bn <= n and bk >= k and bd >= lower
            ]
            if comparable_w:
                w_gain = max(0, min(comparable_w) - w)

        comparable_k = [
            bk for bn, bk, bd, bw in board_entries
            if bn <= n and bd >= lower and (w is None or bw <= w)
        ]
        k_gain = max(0, k - max(comparable_k)) if comparable_k else 0

        comparable_n = [
            bn for bn, bk, bd, bw in board_entries
            if bk >= k and bd >= lower and (w is None or bw <= w)
        ]
        n_gain = max(0, min(comparable_n) - n) if comparable_n else 0

    advances = d_gain + w_gain + k_gain + n_gain

    if advances > 0 and not same_nk:
        risk = 0.0
    elif advances > 0 and same_nk:
        risk = 0.15
    elif same_nk:
        risk = 0.65
    else:
        risk = 0.25

    if unmeasured_upper:
        risk = min(0.95, risk + 0.15)
    risk = round(max(0.0, min(1.0, risk)), 4)
    return {
        "board_dominated": False,
        "advances_by": int(advances),
        "collision_risk": risk,
        "new_slug_score": round(1.0 - risk, 4),
    }


def rank_by_board_frontier(candidates, board=None):
    """Annotate and rank candidates by board-frontier advancement and heuristic score."""
    if board is None:
        raise Malformed("board snapshot is required")
    entries = _board_entries(board)
    if not entries:
        raise Malformed("board snapshot yielded no valid entries")
    order = {"certify": 0, "re-measure": 1, "prune": 2}
    annotated = []
    for candidate in candidates or []:
        cand = dict(candidate)
        assessment = board_frontier_assessment(cand, entries)
        cand["board_dominated"] = assessment["board_dominated"]
        cand["advances_by"] = assessment["advances_by"]
        cand["collision_risk"] = assessment["collision_risk"]
        cand["new_slug_score"] = assessment["new_slug_score"]
        annotated.append(cand)
    annotated.sort(key=lambda r: (
        order.get(r.get("verdict"), 3),
        1 if r.get("board_dominated") else 0,
        -r.get("advances_by", 0),
        r.get("collision_risk", 1.0),
        -(r.get("k") if isinstance(r.get("k"), int) else -1),
        r.get("n") if isinstance(r.get("n"), int) else float("inf"),
        r.get("w", 1),
    ))
    return annotated
# Certified-distance entry point, which returns None rather than raising.
def certified_distance(*args, **kwargs):
    from machine.priced_calculus import certified_distance as _cd
    try:
        return _cd(*args, **kwargs)
    except Exception:
        return None


from machine.priced_calculus import certified_distance_check



from machine.compositional_pool import (  # noqa: E402
    ParentEntry,
    ParentPool,
    board_annotation as _pool_board_annotation,
    board_objective_improvement as _pool_board_objective_improvement,
    load_board as _pool_load_board,
    max_check_weight,
    predict_concat_params,
    predict_glue_params,
    predict_product_params,
    propose_seam_checks,
    relabel_disjoint,
)


def _tighten_ledger_with_search(child, child_ledger, search_record):
    """Record bounded_support_search witnesses onto ``child_ledger`` without
    ever raising uncertified lower endpoints."""
    if search_record is None:
        return child_ledger
    for side, found in search_record.get("witnesses", {}).items():
        if found is None:
            continue
        try:
            child_ledger.record_witness(
                child,
                side,
                found["support"],
                source="bounded support search",
                confidence=found.get("confidence"),
                trials=found.get("trials"),
                depth=found.get("depth"),
            )
        except (NoDerivation, Malformed):
            continue
    for side in ("X", "Z"):
        upper = min((w["value"] for w in child_ledger.witnesses.get(side, ())), default=None)
        cur = child_ledger.sector[side]
        if upper is not None and (cur.upper is None or upper < cur.upper):
            child_ledger.sector[side] = Interval(cur.lower, upper)
    sec_upper = None
    for side in ("X", "Z"):
        u = child_ledger.sector[side].upper
        if u is not None and (sec_upper is None or u < sec_upper):
            sec_upper = u
    if sec_upper is not None and (child_ledger.full.upper is None or sec_upper < child_ledger.full.upper):
        child_ledger.full = Interval(child_ledger.full.lower, sec_upper)
    return child_ledger


def plan_pool(pool, target=None, *, board=None,
              moves=("E-GLUE", "A-CONCAT", "A-PRODUCT"),
              max_pairs=None, max_seam_checks=2, weight_cap=None,
              support_search=True, lift_witnesses=True,
              deep_verify=False, ranking="pareto", weights=None,
              diagnostics=None, include_disconnected=False,
              filter_by_board=True, seam_certificate=None):
    """Pool-level multi-parent planner over ``E-GLUE``, ``A-CONCAT``, and
    ``A-PRODUCT``.

    Screens disconnected parents for ``E-GLUE``, relabels paired parents to
    disjoint ``Q`` and ``used``, pre-filters pairs against ``board`` via
    ``board_objective_improvement``, checks ``is_tanner_connected`` and
    ``over_weight_cap``, lifts witnesses across ``E-GLUE`` / ``A-CONCAT`` /
    ``A-PRODUCT``, optionally runs ``bounded_support_search``, and annotates
    each survivor with ``board_annotation`` without raising uncertified lower
    endpoints.
    """
    from machine.connectivity import is_tanner_connected, tanner_components
    from machine.constructors import construct, lift_glue_witnesses, tower_level_data

    pool_obj = ParentPool.from_items(pool)
    entries = pool_obj.entries
    board_entries = _pool_load_board(board)
    _search_config = _support_search_config(support_search)
    results = []
    move_set = set(moves)
    if diagnostics is not None:
        for _fam in move_set:
            diagnostics.setdefault(_fam, new_family_record(over_weight_cap=0))

    def _finalize_candidate(move_name, op, child, child_ledger, parents_label):
        diag_op = op if "op" in op else {"op": move_name}
        if not include_disconnected and not is_tanner_connected(child):
            _note_drop(diagnostics, diag_op, "disconnected")
            return None
        child_w = max_check_weight(child)
        if weight_cap is not None and child_w > weight_cap:
            _note_drop(diagnostics, diag_op, "over_weight_cap")
            return None
        search_record = None
        if _search_config is not None:
            search_record = bounded_support_search(child, **_search_config)
            _tighten_ledger_with_search(child, child_ledger, search_record)
        if deep_verify:
            corrected = _deep_corrected_distance(child, deep_verify)
            if (corrected is not None
                    and child_ledger.full.upper is not None
                    and corrected != child_ledger.full.upper):
                _note_drop(diagnostics, op, "deep_refuted")
                return None
        cand = {
            "operation": op,
            "move": move_name,
            "state": child,
            "ledger": child_ledger,
            "verdict": child_ledger.decide(target),
            "n": child.n(),
            "k": child.k(),
            "w": child_w,
            "connectivity": tanner_components(child),
            "parents": parents_label,
            "support_search": search_record,
        }
        cand = _pool_board_annotation(cand, board_entries)
        _note_drop(diagnostics, op, "survived")
        return cand

    if "E-GLUE" in move_set:
        connected = []
        for idx, entry in enumerate(entries):
            if not include_disconnected and not is_tanner_connected(entry.state):
                _note_drop(diagnostics, {"op": "E-GLUE"}, "disconnected")
                continue
            connected.append((idx, entry))
        pairs_done = 0
        for a_pos in range(len(connected)):
            for b_pos in range(a_pos + 1, len(connected)):
                if max_pairs is not None and pairs_done >= max_pairs:
                    break
                idx_a, entry_a = connected[a_pos]
                idx_b, entry_b = connected[b_pos]
                b_rel, b_rel_ledger, _sigma = relabel_disjoint(
                    entry_a.state, entry_b.state, entry_b.ledger
                )
                pred = predict_glue_params(
                    entry_a.state, entry_a.ledger, b_rel, b_rel_ledger
                )
                if filter_by_board and board_entries and not _pool_board_objective_improvement(pred, board_entries):
                    continue
                pairs_done += 1
                seam_options = propose_seam_checks(
                    entry_a.state,
                    b_rel,
                    max_seam_checks=max_seam_checks,
                    weight_cap=weight_cap,
                    left_ledger=entry_a.ledger,
                    right_ledger=b_rel_ledger,
                )
                for seam_checks in seam_options:
                    op = {
                        "op": "E-GLUE",
                        "right_state": b_rel,
                        "seam_checks": seam_checks,
                    }
                    _note_drop(diagnostics, op, "enumerated")
                    try:
                        child = apply_operation(entry_a.state, op)
                    except (NoDerivation, Malformed) as refusal:
                        _note_drop(diagnostics, op, "apply_fail", detail=refusal)
                        continue
                    if seam_certificate is not None:
                        try:
                            prop_op = {
                                **op,
                                "right_ledger": b_rel_ledger,
                                "seam_certificate": seam_certificate,
                                "lift_witnesses": lift_witnesses,
                            }
                            child_ledger = entry_a.ledger.propagate(
                                prop_op, child, parent_state=entry_a.state
                            )
                        except (NoDerivation, Malformed):
                            _note_drop(diagnostics, op, "derive_fail")
                            continue
                    else:
                        lifted = (
                            lift_glue_witnesses(
                                entry_a.state,
                                b_rel,
                                seam_checks,
                                state=child,
                                left_ledger=entry_a.ledger,
                                right_ledger=b_rel_ledger,
                            )
                            if lift_witnesses
                            else {"X": [], "Z": []}
                        )
                        child_ledger = DistanceLedger.for_constructed(
                            child, witnesses=lifted
                        )
                    cand = _finalize_candidate(
                        "E-GLUE",
                        op,
                        child,
                        child_ledger,
                        (entry_a.name or f"parent-{idx_a}", entry_b.name or f"parent-{idx_b}"),
                    )
                    if cand is not None:
                        results.append(cand)
            if max_pairs is not None and pairs_done >= max_pairs:
                break

    if "A-CONCAT" in move_set:
        pairs_done = 0
        for idx_o, outer in enumerate(entries):
            for idx_i, inner in enumerate(entries):
                if max_pairs is not None and pairs_done >= max_pairs:
                    break
                pred = predict_concat_params(
                    outer.state, outer.ledger, inner.state, inner.ledger
                )
                if pred is None:
                    continue
                if filter_by_board and board_entries and not _pool_board_objective_improvement(pred, board_entries):
                    continue
                pairs_done += 1
                level = tower_level_data(inner.state)
                k_in = level["k_in"]
                q_list = list(outer.state.Q)
                groups = [tuple(q_list[i:i + k_in]) for i in range(0, len(q_list), k_in)]
                op = {
                    "constructor": "A-CONCAT",
                    "outer": outer.state,
                    "inner": inner.state,
                    "groups": groups,
                    "lift_witnesses": lift_witnesses,
                }
                _note_drop(diagnostics, op, "enumerated")
                try:
                    built = construct(op)
                except (NoDerivation, Malformed) as refusal:
                    _note_drop(diagnostics, op, "apply_fail", detail=refusal)
                    continue
                cand = _finalize_candidate(
                    "A-CONCAT",
                    op,
                    built["state"],
                    built["ledger"],
                    (outer.name or f"parent-{idx_o}", inner.name or f"parent-{idx_i}"),
                )
                if cand is not None:
                    results.append(cand)
            if max_pairs is not None and pairs_done >= max_pairs:
                break

    if "A-PRODUCT" in move_set:
        pairs_done = 0
        for idx_a in range(len(entries)):
            for idx_b in range(idx_a, len(entries)):
                if max_pairs is not None and pairs_done >= max_pairs:
                    break
                left = entries[idx_a]
                right = entries[idx_b]
                pred = predict_product_params(
                    left.state, left.ledger, right.state, right.ledger
                )
                if filter_by_board and board_entries and not _pool_board_objective_improvement(pred, board_entries):
                    continue
                pairs_done += 1
                op = {
                    "constructor": "A-PRODUCT",
                    "left": left.state,
                    "right": right.state,
                    "lift_witnesses": lift_witnesses,
                }
                _note_drop(diagnostics, op, "enumerated")
                try:
                    built = construct(op)
                except (NoDerivation, Malformed) as refusal:
                    _note_drop(diagnostics, op, "apply_fail", detail=refusal)
                    continue
                cand = _finalize_candidate(
                    "A-PRODUCT",
                    op,
                    built["state"],
                    built["ledger"],
                    (left.name or f"parent-{idx_a}", right.name or f"parent-{idx_b}"),
                )
                if cand is not None:
                    results.append(cand)
            if max_pairs is not None and pairs_done >= max_pairs:
                break

    if ranking == "pareto" and results:
        results = pareto_rank(results, weights=weights)
        results.sort(
            key=lambda r: (
                0 if r.get("board_objective_improvement") else 1,
                r.get("pareto_layer", 0),
                -r["k"],
                r["n"],
                r["w"],
            )
        )
    else:
        results.sort(
            key=lambda r: (
                0 if r.get("board_objective_improvement") else 1,
                -r["k"],
                r["n"],
                r["w"],
            )
        )
    return results


def run_pool_campaign(pool, target=None, *, steps=2, board=None, **kwargs):
    """Greedy pool campaign: repeatedly run ``plan_pool``, admit the top
    board-advancing survivor into the pool, and stop on ``no-survivor`` or
    ``step-limit-reached``.
    """
    pool_obj = ParentPool.from_items(pool)
    working = ParentPool(pool_obj.entries)
    history = []
    for step in range(steps):
        diag = new_applicability_record()
        cands = plan_pool(working, target, board=board, diagnostics=diag, **kwargs)
        applicability_blocking(diag, cands)
        survivors = [c for c in cands if c["verdict"] != "prune"]
        if not survivors:
            history.append({
                "step": step,
                "chosen": None,
                "candidates": len(cands),
                "pool_size": len(working),
                "stop_reason": "no-survivor",
                "applicability": diag,
            })
            break
        chosen = survivors[0]
        working.add(
            chosen["state"],
            chosen["ledger"],
            name=f"pool-step-{step}-{chosen['move']}",
        )
        history.append({
            "step": step,
            "chosen": chosen,
            "candidates": len(cands),
            "pool_size": len(working),
            "stop_reason": "step-limit-reached" if step == steps - 1 else None,
            "applicability": diag,
        })
    return history
