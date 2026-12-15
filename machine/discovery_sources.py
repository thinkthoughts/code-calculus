"""Candidate sources for the frontier search (`machine/frontier_search.py`).

The greedy campaign draws every candidate from one parent through unary
moves. This module offers three sources behind one interface, so a search can
spend its budget where codes are still being found:

- `UnarySource`: the planner's unary move families (`machine.move_families`)
  applied to the states the search currently keeps;
- `FactorSource`: binary constructors (`A-PRODUCT`, `A-CONCAT`) on pairs
  from a factor library, built only when the predicted parameters
  (`compositional_pool.predict_*`) are not dominated on the board;
- `TwoBlockSource`: `L-GROUP-ALGEBRA` two-block codes over abelian groups
  (generalized and bivariate bicycle codes), sampled at block lengths where
  the board is sparse; the other constructor samplers are in
  `machine.constructor_samplers`.

Every source returns candidate dicts with ``state``, ``ledger``, ``source``
and ``provenance``. A constructed child starts at the ledger
``DistanceLedger.for_constructed`` gives it (``[0, +inf)`` unless witnesses
lift); no constructor distance cell is read, so nothing here supplies a
distance value without its support (the rule `W13` of `spec/CLAIMS.md`).
Search control only.
"""

import itertools

from machine.board import point_dominated
from machine.constructor_samplers import ConstructorSource, sample_two_block
from machine.search_lower_bounds import has_lower
from machine.search_targets import note_off_target
from machine.state import Malformed, NoDerivation


class Source:
    """A named candidate source; `propose` returns up to ``budget`` dicts."""

    name = "source"

    def propose(self, budget, *, beam, rng):
        raise NotImplementedError


def _candidate(source, state, ledger, provenance):
    return {"source": source, "state": state, "ledger": ledger,
            "n": state.n(), "k": state.k(), "provenance": provenance}


class UnarySource(Source):
    """Unary planner moves on the states the search keeps (its beam).

    ``families`` selects move families by taxonomy ID (default: the
    planner's defaults plus `C-ADD-CHECK` and weight-reducing `P-REBASE`
    and `C-COLUMN-CNOT`, the unary moves that can raise distance or lower
    weight, and `E-DECOUPLE` where a state has a torus presentation;
    `E-SPLIT` is left out, since its children are disconnected and the
    board refuses them).  The
    planner's transport gives each child its ledger; children are drawn in a
    random order, ``budget`` at most per call.
    """

    name = "unary"
    checkpoint_attrs = ()   # no position of its own: it reads the beam

    DEFAULT_FAMILIES = {
        "C-DELETE-CHECK": True, "E-PEEL": True, "E-PUNCTURE": True,
        "E-EXTEND": True, "E-GRAFT": True,
        "C-ADD-CHECK": {"budget": 32},
        "P-REBASE": {"weight_reducing_only": 1},
        "C-COLUMN-CNOT": {"max_candidates": 16, "weight_reducing_only": 1},
        "E-DECOUPLE": True,
    }

    def __init__(self, families=None, *, max_n=None):
        self.families = dict(self.DEFAULT_FAMILIES if families is None else families)
        self.max_n = max_n

    def propose(self, budget, *, beam, rng):
        from machine.planner import plan
        # `plan` is CSS-only: stabilizer-sort states the beam may hold
        # are expanded by `machine.stabilizer_source`.
        parents = [entry for entry in beam
                   if (self.max_n is None or entry["state"].n() <= self.max_n)
                   and hasattr(entry["state"], "sector_rows")]
        if not parents:
            return []
        out = []
        order = list(range(len(parents)))
        rng.shuffle(order)
        for index in order:
            parent = parents[index]
            try:
                children = plan(parent["state"], parent["ledger"], 1,
                                families=self.families, structural=True,
                                reduce_by_domination=False, sector_swap=False)
            except (Malformed, NoDerivation):
                continue
            rng.shuffle(children)
            for child in children:
                provenance = {"operation": child["operation"],
                              "parent": parent.get("label")}
                if has_lower(child["ledger"]) and child.get("lower_transport"):
                    # How each lower endpoint moved across the step
                    # (`planner.lower_bound_transport`).
                    provenance["lower_transport"] = child["lower_transport"]
                out.append(_candidate(self.name, child["state"], child["ledger"],
                                      provenance))
                if len(out) >= budget:
                    return out
        return out


def _distinct_factors(factors, canonical_max_n):
    """``factors`` without repeats up to qubit relabeling (first one kept)."""
    from machine.planner import _exact_canonical_form
    out, seen = [], set()
    for factor in factors:
        state = factor["state"]
        if state.n() <= canonical_max_n:
            qubits = sorted(state.Q)
            index = {q: i for i, q in enumerate(qubits)}
            rows = {side: [tuple(sorted(index[q] for q in row.support))
                           for row in state.sector_rows(side)] for side in "XZ"}
            key = _exact_canonical_form(len(qubits), rows["X"], rows["Z"])
            if key in seen:
                continue
            seen.add(key)
        out.append(factor)
    return out


class FactorSource(Source):
    """Binary constructors on pairs of a factor library.

    ``factors`` is a list of dicts with ``state``, ``ledger`` and ``label``.
    Each call ranks the pairs not tried yet by their predicted parameters
    and builds the first ``budget`` whose prediction is not dominated on the
    board and whose block length is at most ``max_n``.  The predicted ``d``
    is the per-sector upper bound of `compositional_pool` (the smaller of
    ``d_X(A) d_X(B)`` and ``d_Z(A) d_Z(B)``), so a prediction can only rule a
    pair out.  Factors equal up to a qubit relabeling (exact canonical form,
    for factors of at most ``canonical_max_n`` qubits) are kept once, so
    their products are not built twice.

    With ``grow`` the library takes in the search's promising finds of at
    most ``grow_max_n`` qubits from the beam it is handed (labelled by the
    beam's label, so lineage follows them), and the pairs with each new
    factor join the ranked queue. A source that has already run dry and
    been stopped by the search does not restart.
    """

    name = "factor"
    OPERATIONS = ("A-PRODUCT", "A-CONCAT")
    checkpoint_attrs = ("_queue", "off_target_pairs", "off_target_points", "factors",
                        "_grown")

    def __init__(self, factors, board_entries, *, max_n=400, operations=None,
                 canonical_max_n=24, grow=False, grow_max_n=24):
        self.factors = _distinct_factors(factors, canonical_max_n)
        self.board = list(board_entries)
        self.max_n = max_n
        self.operations = tuple(operations or self.OPERATIONS)
        self.canonical_max_n = canonical_max_n
        self.grow = grow
        self.grow_max_n = grow_max_n
        self._grown = set()
        self._queue = None
        self.targets = None
        self.off_target_pairs = 0
        self.off_target_points = {}

    def set_targets(self, targets):
        """Aim at ``targets`` (`machine.search_targets.TargetSet`): pairs whose
        predicted ``(n, k, w)`` is in no target are dropped, and the rest are
        ranked by predicted headroom. The prediction is the planner's
        (`compositional_pool.predict_*`): a pair it places off target is
        not built, even if the built code would have landed elsewhere."""
        if self._queue is not None:
            raise Malformed("set the targets before the first proposal")
        self.targets = targets

    def diagnostics(self):
        """Pairs dropped as off target and where their predicted ``(n, k,
        w)`` landed (`search_targets.note_off_target`); both stay zero
        and empty without targets."""
        return {"off_target_pairs": self.off_target_pairs,
                "off_target_points": dict(self.off_target_points)}

    def _predictions(self, pairs=None):
        """The ranked queue entries for ``pairs`` of factor indices (all
        ordered pairs by default)."""
        from machine.compositional_pool import (
            predict_concat_params, predict_product_params)
        queue = []
        if pairs is None:
            pairs = itertools.product(range(len(self.factors)), repeat=2)
        for i, j in pairs:
            left, right = self.factors[i], self.factors[j]
            for op in self.operations:
                if op == "A-PRODUCT":
                    if j < i:
                        continue
                    point = predict_product_params(left["state"], left["ledger"],
                                                   right["state"], right["ledger"])
                else:
                    point = predict_concat_params(left["state"], left["ledger"],
                                                  right["state"], right["ledger"])
                if point is None:
                    continue
                n, k, d, w = point
                if n > self.max_n or k < 1:
                    continue
                if d is not None and point_dominated(point, self.board):
                    continue
                # Rank by the predicted k d^2 / n, unknown d last.
                merit = -1.0 if d is None else k * d * d / n
                if self.targets is not None:
                    if not self.targets.contains(n, k, w):
                        self.off_target_pairs += 1
                        note_off_target(self.off_target_points, n, k, w)
                        continue
                    headroom = self.targets.headroom(point, self.board)
                    if headroom is not None and headroom < 0:
                        # The predicted d is an upper bound: it cannot reach.
                        self.off_target_pairs += 1
                        note_off_target(self.off_target_points, n, k, w)
                        continue
                    # Most headroom first, an unknown d after a known one.
                    merit = (-1.0 if headroom is None else 1.0 + headroom, merit)
                    queue.append(((-merit[0], -merit[1]), n, i, j, op))
                    continue
                queue.append((-merit, n, i, j, op))
        queue.sort()
        return queue

    def _take_in(self, beam):
        """Add the beam's promising finds to the library (``grow``)."""
        added = []
        for entry in beam:
            label = entry.get("label")
            if (not entry.get("promising") or not label or label in self._grown
                    or entry["state"].n() > self.grow_max_n):
                continue
            self._grown.add(label)
            before = len(self.factors)
            factor = {"state": entry["state"], "ledger": entry["ledger"], "label": label}
            self.factors = _distinct_factors(self.factors + [factor], self.canonical_max_n)
            if len(self.factors) > before:
                added.append(len(self.factors) - 1)
        if added:
            new = set(added)
            pairs = [(i, j) for i in range(len(self.factors))
                     for j in range(len(self.factors)) if i in new or j in new]
            self._queue.extend(self._predictions(pairs))
            self._queue.sort()
        return added

    def propose(self, budget, *, beam, rng):
        from machine.planner import compositional_search
        if self._queue is None:
            self._queue = self._predictions()
        if self.grow:
            self._take_in(beam)
        out = []
        while self._queue and len(out) < budget:
            _, _, i, j, op = self._queue.pop(0)
            left, right = self.factors[i], self.factors[j]
            pool = [(left["state"], left["ledger"])]
            if j != i:
                pool.append((right["state"], right["ledger"]))
            want = (0, 0) if j == i else (0, 1)
            result = compositional_search(pool, operations=[op])
            for cand in result["candidates"]:
                if tuple(cand["parents"]) == want:
                    out.append(_candidate(self.name, cand["state"], cand["ledger"], {
                        "operation": cand["operation"],
                        "factors": (left.get("label"), right.get("label")),
                    }))
                    break
        return out

    def exhausted(self):
        return self._queue is not None and not self._queue



class TwoBlockSource(ConstructorSource):
    """Two-block group-algebra codes over Z_l x Z_m (`L-GROUP-ALGEBRA`).

    A sample picks a block length ``n = 2 l m`` from ``sizes``, weighted
    towards lengths where the board has few entries, then ``a`` and ``b`` as
    sums of ``terms`` distinct group elements.  With ``m = 1`` these are
    generalized bicycle codes, and with ``l, m > 1`` bivariate bicycle codes;
    the check weight is ``2 * terms``.  Samples with ``k = 0`` are dropped.
    """

    name = "two-block"

    def __init__(self, sizes, board_entries, *, terms=3, max_tries=20):
        sizes = sorted({int(n) for n in sizes if int(n) % 2 == 0 and int(n) >= 8})
        if not sizes:
            raise Malformed("two-block sizes must include an even length of at least 8")
        super().__init__("L-GROUP-ALGEBRA", sizes, board_entries, name="two-block",
                         sample=lambda rng, n: sample_two_block(rng, n, terms=terms),
                         max_tries=max_tries)
