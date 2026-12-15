"""The registry of the planner's move families.

One record per move family the planner can propose: its taxonomy ID, its
arity, whether `plan` proposes it with no option, the older per-family `plan`
keyword that also enables it (such as ``add_check=``), and, for the unary families that `candidate_moves`
enumerates, the enumerator. A campaign selects families with
``families=`` (a collection of taxonomy IDs) instead of one keyword per
family, and adding a family means adding a record here rather than a
parameter to `plan`.

Search control only: a family decides which operations are tried, never
what a transition does or what the ledger carries.

The `C-DELETE-CHECK` and `C-ADD-CHECK` enumerators dispatch on the sort of
the state they are handed: on a CSS state they yield the CSS operations, on
a stabilizer-sort state (`stdStab-1`) they yield the `SYM-*` machine-side
operations. Selecting those families on a stabilizer-sort state therefore
enumerates stabilizer-sort moves; `plan` itself remains CSS-only and
refuses a stabilizer-sort state and the cross-sort families
(`X-SYMPLECTIC-DOUBLE`, `X-SYMPLECTIC-HALVE`, stage ``"cross-sort"``), which
`machine.stabilizer_source.StabilizerSource` proposes.
"""

import itertools
from dataclasses import dataclass, field
from typing import Callable, Mapping, Optional

from machine.intervals import NoDerivation
from machine.state import Malformed


def _planner():
    from machine import planner
    return planner


@dataclass(frozen=True)
class MoveFamily:
    """A move family the planner can propose.

    ``stage`` is ``"enumerate"`` for the unary families `candidate_moves`
    yields from ``enumerate``, ``"plan"`` for those `plan` adds itself
    (the sector swap, quotients, decoupling) or builds from a second factor
    (``arity`` 2, through ``factor_pool``), and ``"cross-sort"`` for the
    sort-changing commands `StabilizerSource` proposes.  ``config`` holds the default
    bounds a caller's per-family configuration may override.
    """

    id: str
    arity: int
    default: bool
    option: Optional[str]
    stage: str
    enumerate: Optional[Callable] = None
    config: Mapping[str, int] = field(default_factory=dict)


def _is_stabilizer_sort_state(state):
    """Whether ``state`` is a stabilizer-sort state, detected by shape.

    A CSS state exposes ``sector_rows``; a stabilizer-sort state
    (`machine/symplectic_calculus.py`, line `stdStab-1`) does not. The
    detection is duck-typed on purpose: the development repository's
    import-boundary check forbids production modules from
    importing the experimental symplectic module, so the sort dispatch here
    must not import it. The families themselves are keyed by taxonomy ID
    (`C-DELETE-CHECK`, `C-ADD-CHECK` read on either sort); the yielded
    operation names are the machine-side `SYM-*` names on the stabilizer
    sort.
    """
    return not hasattr(state, "sector_rows")


def _sym_delete_candidates(state, structural=True, diagnostics=None):
    """Yield `SYM-DELETE-CHECK` candidates on a stabilizer-sort state.

    Mirrors the CSS deletion screen: with ``structural``, a deletion that
    would free a bare qubit (a qubit in no remaining row, column weight 1
    in the deleted row) is skipped, since such a child's Pauli distance is
    exactly 1. Applicability itself is settled by the transition.
    """
    weights = {q: 0 for q in state.Q}
    for row in state.rows:
        for q in set(row.x) | set(row.z):
            weights[q] = weights.get(q, 0) + 1
    for row in state.rows:
        support = set(row.x) | set(row.z)
        if structural and any(weights.get(q, 0) == 1 for q in support):
            if diagnostics is not None and "C-DELETE-CHECK" in diagnostics:
                diagnostics["C-DELETE-CHECK"]["enumerated"] += 1
                diagnostics["C-DELETE-CHECK"]["screened"] += 1
            continue
        yield {"op": "SYM-DELETE-CHECK", "row_id": row.id}


def _sym_add_candidates(state, *, max_weight=2, budget=64, diagnostics=None):
    """Yield up to ``budget`` `SYM-ADD-CHECK` moves, lightest Pauli weight first.

    Pauli pairs are enumerated by weight (support, then the per-qubit
    X/Y/Z choice) in written ``Q`` order. A pair is kept exactly when
    ``state.add_check`` accepts it (commutes with every row, outside the
    span, canonical mint) — applicability is settled by the transition
    itself, as for the CSS peel candidates. Enumeration stops after
    ``max(4096, 64 * budget)`` examined pairs (mirroring the CSS
    add-check cap) or ``budget`` yields, marking the family ``truncated``
    in diagnostics either way.
    """
    examined_cap = max(4096, 64 * budget)
    examined = 0
    count = 0
    labels = list(state.Q)
    for weight in range(1, min(max_weight, len(labels)) + 1):
        for support in itertools.combinations(labels, weight):
            for kinds in itertools.product("XYZ", repeat=weight):
                examined += 1
                if examined > examined_cap:
                    if diagnostics is not None and "C-ADD-CHECK" in diagnostics:
                        diagnostics["C-ADD-CHECK"]["truncated"] = True
                    return
                x = tuple(sorted(q for q, kind in zip(support, kinds)
                                   if kind in "XY"))
                z = tuple(sorted(q for q, kind in zip(support, kinds)
                                   if kind in "ZY"))
                try:
                    state.add_check(x, z)
                except (NoDerivation, Malformed):
                    continue
                if count >= budget:
                    if diagnostics is not None and "C-ADD-CHECK" in diagnostics:
                        diagnostics["C-ADD-CHECK"]["truncated"] = True
                    return
                count += 1
                yield {"op": "SYM-ADD-CHECK", "x": list(x), "z": list(z)}


def _deletions(state, config, diagnostics, structural):
    if _is_stabilizer_sort_state(state):
        return _sym_delete_candidates(state, structural=structural,
                                      diagnostics=diagnostics)
    return _planner()._deletion_candidates(state, structural=structural,
                                           diagnostics=diagnostics)


def _peels(state, config, diagnostics, structural):
    return _planner()._peel_candidates(state)


def _punctures(state, config, diagnostics, structural):
    return _planner()._puncture_candidates(state)


def _add_checks(state, config, diagnostics, structural):
    if _is_stabilizer_sort_state(state):
        return _sym_add_candidates(state, diagnostics=diagnostics, **config)
    return _planner()._add_check_candidates(state, diagnostics=diagnostics,
                                            **config)


def _splits(state, config, diagnostics, structural):
    return _planner()._split_candidates(state, diagnostics=diagnostics, **config)


def _extends(state, config, diagnostics, structural):
    return _planner()._extend_candidates(state, diagnostics=diagnostics)


def _grafts(state, config, diagnostics, structural):
    return _planner()._graft_candidates(state)


def _rebases(state, config, diagnostics, structural):
    return _planner()._rebase_candidates(
        state, w_first=bool(config.get("w_first", 0)),
        weight_reducing_only=bool(config.get("weight_reducing_only", 0)))


def _cnot_swaps(state, config, diagnostics, structural):
    return _planner()._cnot_swap_candidates(
        state, max_candidates=config.get("max_candidates", 16),
        weight_reducing_only=bool(config.get("weight_reducing_only", 1)))


# The order is the order `candidate_moves` yields in; changing it changes
# the order of every batch before ranking.
FAMILIES = (
    MoveFamily("C-DELETE-CHECK", 1, True, None, "enumerate", _deletions),
    MoveFamily("E-PEEL", 1, True, None, "enumerate", _peels),
    MoveFamily("E-PUNCTURE", 1, True, None, "enumerate", _punctures),
    MoveFamily("C-ADD-CHECK", 1, False, "add_check", "enumerate", _add_checks,
               {"max_weight": 8, "budget": 64}),
    MoveFamily("E-SPLIT", 1, False, "split", "enumerate", _splits,
               {"max_block": 3, "budget": 64}),
    MoveFamily("E-EXTEND", 1, True, None, "enumerate", _extends),
    MoveFamily("E-GRAFT", 1, True, None, "enumerate", _grafts),
    MoveFamily("P-REBASE", 1, False, "rebase", "enumerate", _rebases,
               {"w_first": 0, "weight_reducing_only": 0}),
    MoveFamily("C-COLUMN-CNOT", 1, False, "cnot_swap", "enumerate", _cnot_swaps,
               {"max_candidates": 16, "weight_reducing_only": 1}),
    MoveFamily("E-LOCAL-HADAMARD", 1, True, "sector_swap", "plan"),
    MoveFamily("A-QUOTIENT", 1, False, "quotient_moves", "plan"),
    MoveFamily("E-DECOUPLE", 1, False, "decouple_moves", "plan"),
    MoveFamily("C-DIRECT-SUM", 2, False, "factor_pool", "plan"),
    MoveFamily("E-GLUE", 2, False, "factor_pool", "plan"),
    # The cross-sort commands of line stdStab-1. They are
    # proposed by `machine.stabilizer_source.StabilizerSource`, never by
    # `plan`, which is CSS-only and refuses them. The halving family's
    # ``budget`` bounds the halving-data finder (complete involutions
    # examined); ``doubled_only`` restricts it to the doubled shape.
    MoveFamily("X-SYMPLECTIC-DOUBLE", 1, False, None, "cross-sort"),
    MoveFamily("X-SYMPLECTIC-HALVE", 1, False, None, "cross-sort",
               config={"budget": 2048, "doubled_only": 0}),
)

CROSS_SORT_FAMILIES = frozenset(f.id for f in FAMILIES if f.stage == "cross-sort")

# Size bounds; the other configuration keys are 0/1 switches.
POSITIVE_BOUNDS = frozenset(("max_weight", "budget", "max_block", "max_candidates"))

BY_ID = {family.id: family for family in FAMILIES}
DEFAULT_FAMILIES = frozenset(f.id for f in FAMILIES if f.default)


def resolve_families(families=None, *, legacy=None):
    """The enabled families and their configurations.

    ``families`` is ``None`` (use ``legacy``, the keywords `plan` takes, and
    the defaults), or a collection of taxonomy IDs, or a mapping from ID to
    ``True`` or a configuration dict.  ``legacy`` maps a family's
    ``option`` keyword to its value; it is read only when ``families`` is
    ``None``.  Returns ``{id: config}`` for the enabled families, each
    config being the family's defaults updated by the caller's.
    """
    if families is None:
        legacy = legacy or {}
        chosen = {}
        for family in FAMILIES:
            value = legacy.get(family.option) if family.option else None
            if family.default and value is None:
                value = True
            if value is None or value is False or value == 0:
                continue
            chosen[family.id] = value
    elif isinstance(families, Mapping):
        chosen = {key: value for key, value in families.items()
                  if value is not False and value is not None}
    else:
        if isinstance(families, str):
            raise Malformed("families must be a collection of taxonomy IDs, "
                            "not one string")
        chosen = {key: True for key in families}
    unknown = sorted(set(chosen) - set(BY_ID))
    if unknown:
        raise Malformed("unknown move families: %s (known: %s)"
                        % (", ".join(unknown), ", ".join(BY_ID)))
    resolved = {}
    for family_id, value in chosen.items():
        family = BY_ID[family_id]
        config = dict(family.config)
        if isinstance(value, Mapping):
            if not set(value) <= set(family.config):
                raise Malformed("%s takes True or a dict with keys among %s"
                                % (family_id, ", ".join(sorted(family.config))
                                   or "(none)"))
            config.update(value)
        elif value is not True and family.config:
            raise Malformed("%s takes True or a dict with keys among %s"
                            % (family_id, ", ".join(sorted(family.config))))
        for key, bound in config.items():
            least = 1 if key in POSITIVE_BOUNDS else 0
            if isinstance(bound, bool) or not isinstance(bound, int) or bound < least:
                raise Malformed("%s %s must be an integer of at least %d"
                                % (family_id, key, least))
        resolved[family_id] = config
    return resolved


def enumerate_moves(state, resolved, *, diagnostics=None, structural=True):
    """Yield the operations of every enabled ``"enumerate"``-stage family.

    ``resolved`` is the output of `resolve_families`.  Families yield in
    registry order.
    """
    for family in FAMILIES:
        if family.stage != "enumerate" or family.id not in resolved:
            continue
        yield from family.enumerate(state, resolved[family.id], diagnostics,
                                    structural)
