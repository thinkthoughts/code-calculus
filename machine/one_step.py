"""One-step child proposals of a parent, for campaign scripts.

`one_step_children` walks the move families of `machine.move_families` once
over a parent and yields, lazily, one `ChildProposal` per candidate: the
resolved operation, the child with its ``(n, k, w)`` and checks hash, the
ledger the consumer's own transport gives it, the parent witnesses that did
not survive, or the reason the operation was refused. `resolve_move` applies
one move named by its qubit, finding the row identifiers.

Search control only. Which candidates are tried, the representative of a
colour class, the chain order of a graft and every filter decide what is
proposed, never what a transition does: a child exists only as the value of
`apply_operation`, and its ledger is the value of `DistanceLedger.propagate`
with no hypothesis supplied. A carried upper endpoint is an upper bound; no
proposal claims a distance.

**Class deduplication is a heuristic.** Qubits are grouped by colour
refinement of a Tanner graph. Qubits that a symmetry of the graph exchanges
always share a class, but two qubits of one class need not be exchangeable,
so keeping one representative can lose a child that no kept one is equivalent
to. ``dedup_classes=False`` tries every qubit.

**Which graph.** The import drops dependent rows, and a translation-invariant
presentation loses its symmetry with them: the classes of the retained
display are then mostly single qubits. The row spaces of a peel or graft
child depend on the code, the qubit and the sector, and not on which rows
display the code. So for those two families the classes may be taken from the
whole presentation instead, by passing the `ImportReport` as
``presentation``; two qubits are then merged only when the retained rows at
them also have the same weights, since the child's display does depend on
them. A deletion or a puncture removes displayed rows, and always uses the
classes of the display.
"""

import heapq
from dataclasses import dataclass
from functools import lru_cache
from typing import Callable, Dict, Iterator, Optional, Tuple

from machine.ingestion import checks_sha256, export_challenge
from machine.move_families import BY_ID, enumerate_moves, resolve_families
from machine.planner import _refine_qubit_colors, refusal_reason
from machine.priced_calculus import (
    CodeState,
    DistanceLedger,
    ImportReport,
    Malformed,
    NoDerivation,
    apply_operation,
    opposite_sector_name,
    peel_unit_in_span,
    validate_witness,
)

DEFAULT_FAMILIES = ("E-PEEL", "E-GRAFT")
GRAFT_ORDERS = ("natural", "best", "all")
# Partial chains `graft_chain_orders` extends before it gives up. Seven rows
# at a qubit have at most 8,659 of them, so the search is complete there.
DEFAULT_ORDER_EXPANSIONS = 20000


@dataclass(frozen=True)
class Refusal:
    """Why an operation gave no child.

    ``kind`` is ``"no_derivation"`` (a premise fails) or ``"malformed"``
    (the arguments name no operation). ``reason`` is the evaluator's message
    and ``premise`` the same with row identifiers erased, for counting.
    """

    kind: str
    reason: str
    premise: str

    @classmethod
    def of(cls, exc):
        kind = "malformed" if isinstance(exc, Malformed) else "no_derivation"
        return cls(kind, str(exc), refusal_reason(exc))


@dataclass(frozen=True)
class ResolvedMove:
    """The outcome of `resolve_move`: a child, or a refusal."""

    operation: dict
    child: Optional[CodeState]
    refusal: Optional[Refusal]


@dataclass(frozen=True)
class ChainOrder:
    """A chain order of the rows at a grafted qubit and the rows it mints."""

    row_ids: Tuple[str, ...]
    max_new_weight: int
    total_new_weight: int


@dataclass(frozen=True)
class Candidate:
    """What is known of a child before it is built.

    ``w`` is the child's display weight (`E-PEEL` and `E-GRAFT`, else
    ``None``) and ``ceiling`` the `carried_ceiling`. Both are conditional on
    the operation deriving. ``color_class`` lists the qubits (or, for
    `C-DELETE-CHECK`, the rows) of the candidate's colour class, itself
    included, and is empty without deduplication.
    """

    operation: dict
    w: Optional[int]
    ceiling: Optional[int]
    color_class: Tuple = ()


@dataclass(frozen=True)
class ChildProposal:
    """One candidate of a parent: a child with its metadata, or a refusal.

    When ``refusal`` is set every child field is ``None``. ``ledger`` is the
    child's `DistanceLedger` when a parent ledger was given and the transport
    derives; ``ledger_refusal`` says why it did not. ``lost_witnesses`` lists
    the parent's witnesses that are not logicals of the child, each with
    ``side``, ``support``, ``value`` and ``reason``. The hashes are of the
    displayed rows on contiguous labels (`ingestion.checks_sha256`), so the
    parent's differs from its source document's when the import dropped a
    dependent row.
    """

    parent_sha256: str
    candidate: Candidate
    child: Optional[CodeState] = None
    n: Optional[int] = None
    k: Optional[int] = None
    w: Optional[int] = None
    checks_sha256: Optional[str] = None
    ledger: Optional[DistanceLedger] = None
    ledger_refusal: Optional[Refusal] = None
    lost_witnesses: Tuple[dict, ...] = ()
    refusal: Optional[Refusal] = None

    @property
    def operation(self):
        return self.candidate.operation

    @property
    def rule(self):
        return self.candidate.operation["op"]

    @property
    def upper(self):
        """The child's carried full-distance upper endpoint, or ``None``."""
        return None if self.ledger is None else self.ledger.full.upper

    @property
    def witnesses(self):
        """The parent witnesses that are logicals of the child, by sector."""
        if self.ledger is None:
            return {"X": [], "Z": []}
        return self.ledger.witnesses

    def export(self):
        """The child as a `ChallengeExport`, with its carried witnesses."""
        if self.child is None:
            raise NoDerivation("a refused proposal has no child to export: %s"
                               % self.refusal.reason)
        return export_challenge(self.child, self.witnesses)


def _touching(state, sector, qubit):
    return [row for row in state.sector_rows(sector) if qubit in row.support]


def _state_sha256(state):
    return checks_sha256(
        {"checks": state.to_challenge_checks(state.contiguous_map())})


@lru_cache(maxsize=64)
def _stable_colors(Q, rows):
    index = {q: i for i, q in enumerate(Q)}
    try:
        rows = [(sector, [index[q] for q in support]) for sector, support in rows]
    except KeyError as exc:
        raise Malformed("a presented row leaves the state's Q at %s" % exc)
    incident = [[] for _ in Q]
    for position, (_, support) in enumerate(rows):
        for q in support:
            incident[q].append(position)
    return tuple(_refine_qubit_colors([0] * len(Q), rows, incident))


def qubit_colors(state, presentation=None):
    """The colour of each qubit of ``state.Q``, in the order of ``Q``.

    The stable colouring of the Tanner graph of the displayed rows, or of
    every row of ``presentation``, the `ImportReport` of the state's import.
    Rows are marked with their sector. Cached per graph.
    """
    rows = state.rows if presentation is None else presentation.rows
    return _stable_colors(state.Q, tuple((r.sector, r.support) for r in rows))


def _qubit_classes(state, presentation=None):
    """``(colour by qubit, members by colour)``."""
    color = dict(zip(state.Q, qubit_colors(state, presentation)))
    members = {}
    for q in state.Q:
        members.setdefault(color[q], []).append(q)
    return color, {shade: tuple(qubits) for shade, qubits in members.items()}


def _local_weights(state, qubit):
    """The weights of the rows at ``qubit`` and of their pairwise sums."""
    out = []
    for sector in ("X", "Z"):
        masks = [row.mask for row in _touching(state, sector, qubit)]
        out.append((tuple(sorted(m.bit_count() for m in masks)),
                    tuple(sorted((a ^ b).bit_count() for i, a in enumerate(masks)
                                 for b in masks[:i]))))
    return tuple(out)


def _class_keys(state, presentation):
    """A function from an operation to ``(class key or None, class members)``."""
    shown, shown_members = _qubit_classes(state)
    color, members = (shown, shown_members) if presentation is None \
        else _qubit_classes(state, presentation)
    row_key, rows = {}, {}
    for row in state.rows:
        key = (row.sector, tuple(sorted(shown[q] for q in row.support)))
        row_key[row.id] = key
        rows.setdefault(key, []).append(row.id)

    def key_of(operation):
        op = operation["op"]
        if op in ("E-PEEL", "E-GRAFT"):
            qubit = operation["qubit"]
            return ((op, operation["sector"], color[qubit],
                     None if presentation is None
                     else _local_weights(state, qubit)),
                    members[color[qubit]])
        if op == "E-PUNCTURE":
            shade = shown[operation["qubit"]]
            return (op, shade), shown_members[shade]
        if op == "C-DELETE-CHECK":
            key = row_key[operation["row_id"]]
            return (op, key), tuple(rows[key])
        return None, ()

    return key_of


def graft_chain_orders(state, qubit, sector, *,
                       max_expansions=DEFAULT_ORDER_EXPANSIONS, stats=None):
    """Yield the chain orders of `E-GRAFT` at ``qubit``, cheapest first.

    The cost is the heaviest minted row, then the total weight of the minted
    rows. An order and its reversal mint the same supports, so one of the two
    is listed. At most ``max_expansions`` partial chains are extended; when
    that stops the search, ``stats["truncated"]`` is set, and the displayed
    order is yielded if no order had been found.
    """
    rows = _touching(state, sector, qubit)
    if not rows:
        return
    m = len(rows)
    masks = [row.mask for row in rows]
    pair = [[(a ^ b).bit_count() for b in masks] for a in masks]
    least = min((pair[i][j] for i in range(m) for j in range(i)), default=0)

    def order(path, heaviest, total):
        return ChainOrder(tuple(rows[i].id for i in path), heaviest, total)

    # Best-first on (heaviest, total + least * missing rows): neither part
    # falls along a chain, so complete chains leave the heap in cost order.
    heap = [(0, least * (m - 1), -1, (i,), 0) for i in range(m)]
    expanded, found = 0, False
    while heap:
        heaviest, _, _, path, total = heapq.heappop(heap)
        if len(path) == m:
            if path[0] <= path[-1]:
                found = True
                yield order(path, heaviest, total)
            continue
        if expanded >= max_expansions:
            if stats is not None:
                stats["truncated"] = True
            if not found:
                steps = [pair[i][i + 1] for i in range(m - 1)]
                yield order(tuple(range(m)), max(steps), sum(steps))
            return
        expanded += 1
        for j in range(m):
            if j in path:
                continue
            weight = pair[path[-1]][j]
            longer = path + (j,)
            heapq.heappush(heap, (
                max(heaviest, weight),
                total + weight + least * (m - len(longer)),
                -len(longer), longer, total + weight))


def resolve_move(state, op, sector=None, qubit=None, order=None):
    """Apply a qubit-keyed move, finding its row identifiers.

    ``op`` is `E-PEEL`, `E-GRAFT` or `E-PUNCTURE` (which reads no
    ``sector``). ``order`` is for `E-GRAFT`: ``None`` or ``"natural"`` for
    the displayed order, ``"best"`` for the first of `graft_chain_orders`, or
    the row identifiers in chain order. Returns a `ResolvedMove`; a refusal
    is returned there and not raised.
    """
    operation = {"op": op, "qubit": qubit}
    try:
        if op not in ("E-PEEL", "E-GRAFT", "E-PUNCTURE"):
            raise Malformed("%r is not a qubit-keyed move" % (op,))
        if isinstance(qubit, bool) or not isinstance(qubit, int):
            raise Malformed("%s names one integer qubit label" % op)
        if order is not None and op != "E-GRAFT":
            raise Malformed("%s takes no chain order" % op)
        if op != "E-PUNCTURE":
            operation["sector"] = sector
            rows = _touching(state, sector, qubit)
        if op == "E-PEEL":
            # With several rows any of them reaches the unique-touch premise;
            # with none there is no row to name, so it is refused here.
            if sector in ("X", "Z") and qubit in state.Q and not rows:
                raise NoDerivation("E-PEEL unique-touch fails: q is not in "
                                   "exactly one displayed %s-row" % sector)
            operation["row_id"] = rows[0].id if rows else None
        elif op == "E-GRAFT":
            if order == "best":
                first = next(graft_chain_orders(state, qubit, sector), None)
                ids = first.row_ids if first else ()
            elif order is None or order == "natural":
                ids = [row.id for row in rows]
            elif isinstance(order, (list, tuple)):
                ids = order
            else:
                raise Malformed("a chain order is 'natural', 'best' or a list "
                                "of row identifiers")
            operation["ordered_row_ids"] = list(ids)
        return ResolvedMove(operation, apply_operation(state, operation), None)
    except (NoDerivation, Malformed) as exc:
        return ResolvedMove(operation, None, Refusal.of(exc))


def _display_weight(state, operation, order=None):
    """The display weight of an `E-PEEL` or `E-GRAFT` child, else ``None``."""
    op = operation["op"]
    if op not in ("E-PEEL", "E-GRAFT"):
        return None
    qubit, sector = operation["qubit"], operation["sector"]
    weight = order.max_new_weight if order is not None else 0
    for row in state.rows:
        if qubit not in row.support:
            weight = max(weight, len(row.support))
        elif row.sector != sector:
            weight = max(weight, len(row.support) - 1)
    return weight


def carried_ceiling(state, ledger, operation):
    """The child's full upper endpoint, read before the child is built.

    For `E-PEEL` and `E-GRAFT` at ``q`` with selected (spliced) sector tau it
    is the value `DistanceLedger.propagate` gives, without the transition:
    the other sector's upper endpoint carries, and a tau witness that avoids
    ``q`` is a logical of the child (spec/OPERATIONAL_SEMANTICS.md §4.13,
    §4.28); a peel with ``e_q`` in the tau row space carries every endpoint
    (§4.61). It bounds the child's distance only if the operation derives.
    ``None`` when the parent has no upper endpoint to carry, and for every
    other family, whose endpoint is known once the child is built.
    """
    op = operation["op"]
    if ledger is None or op not in ("E-PEEL", "E-GRAFT"):
        return None
    qubit, tau = operation["qubit"], operation["sector"]
    uppers = [ledger.sector[opposite_sector_name(tau)].upper]
    uppers += [w["value"] for w in ledger.witnesses[tau]
               if qubit not in w["support"]]
    if op == "E-PEEL" and peel_unit_in_span(state, qubit, tau):
        uppers += [ledger.full.upper, ledger.sector[tau].upper]
    return min((u for u in uppers if u is not None), default=None)


def _lost_witnesses(parent_ledger, child, child_ledger):
    kept = {side: {tuple(w["support"]) for w in child_ledger.witnesses[side]}
            for side in ("X", "Z")}
    lost = []
    for side in ("X", "Z"):
        for witness in parent_ledger.witnesses[side]:
            support = tuple(sorted(witness["support"]))
            if support in kept[side]:
                continue
            try:
                validate_witness(child, side, support, witness["value"])
                reason = "not carried by the transition's rule"
            except NoDerivation as exc:
                reason = str(exc)
            lost.append({"side": side, "support": list(support),
                         "value": witness["value"], "reason": reason})
    return tuple(lost)


def _new_counts():
    return {"enumerated": 0, "screened": 0, "truncated": False,
            "deduplicated": 0, "orders_truncated": 0,
            "filtered": {"w_max": 0, "min_upper": 0, "prefilter": 0},
            "refused": 0, "refusals": {}, "yielded": 0}


def _graft_operations(state, operation, graft_order, max_orders, counts):
    """``(operation, ChainOrder)`` for the orders asked for, cheapest first."""
    qubit, sector = operation["qubit"], operation["sector"]
    if graft_order == "natural":
        masks = [row.mask for row in _touching(state, sector, qubit)]
        steps = [(a ^ b).bit_count() for a, b in zip(masks, masks[1:])]
        yield operation, ChainOrder(tuple(operation["ordered_row_ids"]),
                                    max(steps, default=0), sum(steps))
        return
    stats = {}
    orders = graft_chain_orders(state, qubit, sector, stats=stats)
    for index, order in enumerate(orders):
        if index >= (1 if graft_order == "best" else max_orders):
            stats["truncated"] = stats.get("truncated") or graft_order == "all"
            break
        yield dict(operation, ordered_row_ids=list(order.row_ids)), order
    if stats.get("truncated"):
        counts["orders_truncated"] += 1


def one_step_children(
        state: CodeState, ledger: Optional[DistanceLedger] = None, *,
        families=DEFAULT_FAMILIES, w_max: Optional[int] = None,
        min_upper: Optional[int] = None,
        prefilter: Optional[Callable[[Candidate], bool]] = None,
        dedup_classes: bool = True,
        presentation: Optional[ImportReport] = None, graft_order: str = "natural",
        max_orders: int = 24, structural: bool = True,
        include_refused: bool = True,
        counts: Optional[Dict[str, dict]] = None) -> Iterator[ChildProposal]:
    """Yield the one-step children of ``state``, one `ChildProposal` each.

    Nothing past the proposal last asked for has been computed, so a caller
    stops on any budget by leaving the loop. Candidates come in registry
    order, from ``families`` (`resolve_families`; a family `plan` builds
    itself, such as a sector swap, is refused as `Malformed`).

    With ``ledger``, the parent's `DistanceLedger`, each child gets the
    transported one. These drop a candidate, the first three tests before the
    child is built where `Candidate` has the value:

    - ``w_max``: a child display heavier than it;
    - ``min_upper``: a carried upper endpoint below it, so that the child's
      distance is known to be too low;
    - ``prefilter``: a callback on the `Candidate` returning false;
    - ``structural``: the enumerators' own screen (a deletion that frees a
      bare qubit).

    ``graft_order`` is ``"natural"`` (the displayed order), ``"best"`` (the
    order minting the lightest heaviest row) or ``"all"`` (every order up to
    reversal, cheapest first, at most ``max_orders``); the operation records
    the one used. ``dedup_classes`` keeps the first candidate of each colour
    class, a heuristic (module docstring); ``presentation``, the
    `ImportReport` of ``state``, takes the peel and graft classes from every
    presented row.
    An `E-GRAFT` at a qubit in one
    selected-sector row has the same child as the `E-PEEL` there; compare
    ``checks_sha256`` to drop it.

    An inapplicable candidate is yielded with its ``refusal`` unless
    ``include_refused`` is false. ``counts``, when given, is filled as the
    generator runs with one record per family: ``enumerated``, ``screened``,
    ``deduplicated``, ``filtered`` by test, ``refused``, ``refusals`` by
    premise, ``yielded`` (children only), ``truncated`` (the enumerator hit
    its bound) and ``orders_truncated`` (qubits with chain orders untried).
    With ``graft_order="all"`` one enumerated qubit can give several children.
    """
    # Checked here, not at the first `next`: the body is a nested generator.
    if not isinstance(state, CodeState):
        raise Malformed("one_step_children takes a CodeState")
    if graft_order not in GRAFT_ORDERS:
        raise Malformed("graft_order must be one of %s" % ", ".join(GRAFT_ORDERS))
    if isinstance(max_orders, bool) or not isinstance(max_orders, int) \
            or max_orders < 1:
        raise Malformed("max_orders must be a positive integer")
    resolved = resolve_families(families)
    unsupported = sorted(f for f in resolved if BY_ID[f].stage != "enumerate")
    if unsupported:
        raise Malformed("not one-step enumerable: %s" % ", ".join(unsupported))
    counts = {} if counts is None else counts
    for family in resolved:
        counts[family] = _new_counts()
    return _proposals(state, ledger, resolved, w_max, min_upper, prefilter,
                      dedup_classes, presentation, graft_order, max_orders,
                      structural, include_refused, counts)


def _proposals(state, ledger, resolved, w_max, min_upper, prefilter,
               dedup_classes, presentation, graft_order, max_orders,
               structural, include_refused, counts):
    parent_sha256 = _state_sha256(state)
    class_of = (_class_keys(state, presentation) if dedup_classes
                else lambda operation: (None, ()))
    seen = set()

    def dropped_by(w, upper):
        if w_max is not None and w is not None and w > w_max:
            return "w_max"
        if min_upper is not None and upper is not None and upper < min_upper:
            return "min_upper"
        return None

    for enumerated in enumerate_moves(state, resolved, diagnostics=counts,
                                      structural=structural):
        tally = counts[enumerated["op"]]
        tally["enumerated"] += 1
        key, members = class_of(enumerated)
        if key is not None:
            if key in seen:
                tally["deduplicated"] += 1
                continue
            seen.add(key)
        variants = (
            _graft_operations(state, enumerated, graft_order, max_orders, tally)
            if enumerated["op"] == "E-GRAFT" else ((enumerated, None),))
        for operation, order in variants:
            candidate = Candidate(operation,
                                  _display_weight(state, operation, order),
                                  carried_ceiling(state, ledger, operation),
                                  members)
            reason = dropped_by(candidate.w, candidate.ceiling)
            if reason is None and prefilter is not None \
                    and not prefilter(candidate):
                reason = "prefilter"
            if reason is not None:
                tally["filtered"][reason] += 1
                continue
            try:
                child = apply_operation(state, operation)
            except (NoDerivation, Malformed) as exc:
                refusal = Refusal.of(exc)
                tally["refused"] += 1
                tally["refusals"][refusal.premise] = (
                    tally["refusals"].get(refusal.premise, 0) + 1)
                if include_refused:
                    yield ChildProposal(parent_sha256, candidate,
                                        refusal=refusal)
                # No graft premise depends on the chain order: the minted rows
                # of any order span the same space and cover the same qubits.
                break
            child_ledger, ledger_refusal, lost = None, None, ()
            if ledger is not None:
                try:
                    child_ledger = ledger.propagate(operation, child,
                                                    parent_state=state)
                    lost = _lost_witnesses(ledger, child, child_ledger)
                except NoDerivation as exc:
                    ledger_refusal = Refusal.of(exc)
            w = child.w()
            reason = dropped_by(
                w, None if child_ledger is None else child_ledger.full.upper)
            if reason is not None:
                tally["filtered"][reason] += 1
                continue
            tally["yielded"] += 1
            yield ChildProposal(
                parent_sha256, candidate, child, child.n(), child.k(), w,
                _state_sha256(child), child_ledger, ledger_refusal, lost)


__all__ = [
    "Candidate",
    "ChainOrder",
    "ChildProposal",
    "DEFAULT_FAMILIES",
    "Refusal",
    "ResolvedMove",
    "carried_ceiling",
    "graft_chain_orders",
    "one_step_children",
    "qubit_colors",
    "resolve_move",
]
