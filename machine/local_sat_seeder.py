"""SAT-based local CSS parent synthesizer (``local-sat-css`` seeder).

Synthesizes bounded-radius local CSS codes on a 2D or 3D rectilinear grid as
non-algebraic, layout-native discovery seeds matching the ``local-sat-css``
family in ``LEADERBOARD_TAXONOMY.md`` §18.

Backend:
- Uses ``python-sat`` (``pysat``) when installed and requested (``solver="auto"``
  or ``solver="pysat"``), or a custom ``solver_fn(num_vars, clauses)`` callable.
- Falls back to a deterministic pure-Python DPLL solver with unit propagation
  (``solver="builtin"`` or when ``pysat`` is not installed) so small/medium
  grids run with zero optional dependencies.

Boundary:
- Distance remains ``[0, +inf)`` (or witness-bounded upper endpoint via
  ``DistanceLedger.for_constructed`` / ``validate_witness``) until verified.
- Emits ``CodeState`` + layout metadata compatible with
  ``machine/layout_provider.py``.
"""

from __future__ import annotations

import itertools
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Tuple

from machine.gf2 import rank
from machine.intervals import DistanceLedger
from machine.layout import (
    interaction_radius_squared,
    layout_is_honest,
    locality_class,
    radius_nearest_decimal,
)
from machine.priced_calculus import CodeState, Malformed

SEEDS_FAMILY = "local-sat-css"
SEEDER_NAME = "machine.local_sat_seeder"


def _pysat_available() -> bool:
    try:
        import pysat.solvers  # noqa: F401
        return True
    except ImportError:
        return False


def _solve_cnf_pysat(num_vars: int, clauses: Sequence[Sequence[int]],
                     solver_name: str = "cadical195") -> Optional[List[int]]:
    from pysat.solvers import Solver

    with Solver(name=solver_name, bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        model = solver.get_model() or []
        seen = {abs(lit): lit for lit in model}
        return [seen.get(v, v) for v in range(1, num_vars + 1)]


def _solve_cnf_dpll(num_vars: int, clauses: Sequence[Sequence[int]],
                    max_decisions: int = 200_000,
                    preferred_vars: Optional[Sequence[int]] = None) -> Optional[List[int]]:
    """Deterministic pure-Python DPLL SAT solver with unit propagation."""
    cnf = [list(c) for c in clauses]
    for c in cnf:
        if not c:
            return None
    assignment: Dict[int, bool] = {}
    decisions = 0
    pref_order = list(preferred_vars) if preferred_vars is not None else []

    def _propagate(cur_clauses: List[List[int]], assign: Dict[int, bool]) -> Optional[List[List[int]]]:
        changed = True
        active = cur_clauses
        while changed:
            changed = False
            next_active: List[List[int]] = []
            for clause in active:
                satisfied = False
                unassigned: List[int] = []
                for lit in clause:
                    var = abs(lit)
                    val = assign.get(var)
                    if val is None:
                        unassigned.append(lit)
                    elif (lit > 0 and val) or (lit < 0 and not val):
                        satisfied = True
                        break
                if satisfied:
                    continue
                if not unassigned:
                    return None
                if len(unassigned) == 1:
                    lit = unassigned[0]
                    assign[abs(lit)] = lit > 0
                    changed = True
                else:
                    next_active.append(unassigned)
            active = next_active
            if changed:
                continue
        return active

    def _search(cur_clauses: List[List[int]], assign: Dict[int, bool]) -> Optional[Dict[int, bool]]:
        nonlocal decisions
        reduced = _propagate(cur_clauses, assign)
        if reduced is None:
            return None
        if not reduced:
            return assign
        if decisions >= max_decisions:
            return None
        # Pick the first unassigned preferred variable, or shortest active clause.
        var = None
        for pv in pref_order:
            if pv not in assign:
                var = pv
                break
        if var is None:
            shortest = min(reduced, key=len)
            var = abs(shortest[0])
        decisions += 1
        for branch in (True, False):
            sub_assign = dict(assign)
            sub_assign[var] = branch
            res = _search(reduced, sub_assign)
            if res is not None:
                return res
        return None

    result = _search(cnf, assignment)
    if result is None:
        return None
    return [v if result.get(v, True) else -v for v in range(1, num_vars + 1)]


def solve_cnf(
    num_vars: int,
    clauses: Sequence[Sequence[int]],
    *,
    solver: str = "auto",
    solver_fn: Optional[Callable[[int, Sequence[Sequence[int]]], Optional[Sequence[int]]]] = None,
    preferred_vars: Optional[Sequence[int]] = None,
) -> Optional[List[int]]:
    """Solve a DIMACS-style CNF formula and return a 1-indexed model or None."""
    if solver_fn is not None:
        raw = solver_fn(num_vars, clauses)
        if raw is None:
            return None
        seen = {abs(lit): lit for lit in raw}
        return [seen.get(v, v) for v in range(1, num_vars + 1)]
    if solver == "auto":
        if _pysat_available():
            return _solve_cnf_pysat(num_vars, clauses)
        return _solve_cnf_dpll(num_vars, clauses, preferred_vars=preferred_vars)
    if solver == "pysat":
        if not _pysat_available():
            raise RuntimeError("pysat is not installed; install python-sat or use solver='builtin'")
        return _solve_cnf_pysat(num_vars, clauses)
    if solver == "builtin":
        return _solve_cnf_dpll(num_vars, clauses, preferred_vars=preferred_vars)
    raise ValueError(f"unknown SAT solver backend {solver!r}")


class _CNFBuilder:
    """Incremental CNF builder with sequential-counter cardinality & XOR parity."""

    def __init__(self) -> None:
        self.num_vars = 0
        self.clauses: List[List[int]] = []

    def new_var(self) -> int:
        self.num_vars += 1
        return self.num_vars

    def add_clause(self, *lits: int) -> None:
        self.clauses.append(list(lits))

    def at_most(self, lits: Sequence[int], bound: int) -> None:
        """Sinz sequential counter encoding sum(lits) <= bound."""
        k = bound
        n = len(lits)
        if k < 0:
            self.add_clause()
            return
        if k >= n:
            return
        if k == 0:
            for lit in lits:
                self.add_clause(-lit)
            return
        # s[i][j] for i in 0..n-2, j in 0..k-1
        s = [[self.new_var() for _ in range(k)] for _ in range(n - 1)]
        self.add_clause(-lits[0], s[0][0])
        for j in range(1, k):
            self.add_clause(-s[0][j])
        for i in range(1, n - 1):
            self.add_clause(-lits[i], s[i][0])
            self.add_clause(-s[i - 1][0], s[i][0])
            for j in range(1, k):
                self.add_clause(-lits[i], -s[i - 1][j - 1], s[i][j])
                self.add_clause(-s[i - 1][j], s[i][j])
            self.add_clause(-lits[i], -s[i - 1][k - 1])
        self.add_clause(-lits[n - 1], -s[n - 2][k - 1])

    def at_least(self, lits: Sequence[int], bound: int) -> None:
        """sum(lits) >= bound  <=>  sum(-lits) <= len(lits) - bound."""
        if bound <= 0:
            return
        if bound > len(lits):
            self.add_clause()
            return
        self.at_most([-lit for lit in lits], len(lits) - bound)

    def add_and(self, out_var: int, a: int, b: int) -> None:
        """out_var <-> (a AND b)."""
        self.add_clause(-a, -b, out_var)
        self.add_clause(a, -out_var)
        self.add_clause(b, -out_var)

    def add_xor2(self, out_var: int, a: int, b: int) -> None:
        """out_var <-> (a XOR b)."""
        self.add_clause(-a, -b, -out_var)
        self.add_clause(a, b, -out_var)
        self.add_clause(a, -b, out_var)
        self.add_clause(-a, b, out_var)

    def add_even_overlap(self, pairs: Sequence[Tuple[int, int]]) -> None:
        """Constrain sum_{(x, z) in pairs} (x AND z) == 0 (mod 2)."""
        if not pairs:
            return
        if len(pairs) == 1:
            x, z = pairs[0]
            self.add_clause(-x, -z)
            return
        prods = []
        for x, z in pairs:
            p = self.new_var()
            self.add_and(p, x, z)
            prods.append(p)
        acc = prods[0]
        for nxt in prods[1:-1]:
            s = self.new_var()
            self.add_xor2(s, acc, nxt)
            acc = s
        # Final XOR must be 0, so acc == prods[-1].
        last = prods[-1]
        self.add_clause(-acc, last)
        self.add_clause(acc, -last)


def grid_coordinates(dims: Sequence[int], layers: int = 1) -> List[List[int]]:
    """Return integer grid coordinates for ``prod(dims) * layers`` qubits."""
    if not dims or len(dims) not in (2, 3):
        raise Malformed("dims must be a 2-tuple (Lx, Ly) or 3-tuple (Lx, Ly, Lz)")
    if any(isinstance(d, bool) or not isinstance(d, int) or d < 1 for d in dims):
        raise Malformed("grid dimensions must be positive integers")
    if isinstance(layers, bool) or not isinstance(layers, int) or layers < 1:
        raise Malformed("layers must be a positive integer")
    coords: List[List[int]] = []
    for site in itertools.product(*(range(d) for d in dims)):
        for _ in range(layers):
            coords.append(list(site))
    return coords


def default_checkerboard_anchors(dims: Sequence[int]) -> Tuple[List[Tuple[int, ...]], List[Tuple[int, ...]]]:
    """Split grid sites by coordinate-sum parity into X and Z check anchors."""
    x_anchors: List[Tuple[int, ...]] = []
    z_anchors: List[Tuple[int, ...]] = []
    for site in itertools.product(*(range(d) for d in dims)):
        if sum(site) % 2 == 0:
            x_anchors.append(site)
        else:
            z_anchors.append(site)
    return x_anchors, z_anchors


def _squared_dist(a: Sequence[int], b: Sequence[int]) -> int:
    return sum((x - y) ** 2 for x, y in zip(a, b))


# The largest seed ``min_distance`` screens with the exhaustive oracle.
MIN_DISTANCE_SCREEN_MAX_N = 18


@dataclass
class LocalSatSeed:
    """One synthesized local-SAT CSS seed with layout metadata and ledger."""

    state: CodeState
    ledger: DistanceLedger
    layout: Dict[str, Any]
    n: int
    k: int
    solver_used: str
    # True only when ``min_distance`` was given and the seed was small enough
    # (``n <= MIN_DISTANCE_SCREEN_MAX_N``) to be screened by the oracle.
    distance_screened: bool = False


def _build_layout_metadata(
    state: CodeState,
    coordinates: List[List[int]],
    dims: Sequence[int],
    layers: int,
    radius: float | Fraction | int,
    max_weight: int,
    solver_used: str,
) -> Dict[str, Any]:
    if not layout_is_honest(coordinates, layers):
        raise AssertionError("local_sat_seeder produced a dishonest layout")
    supports = [list(row.support) for row in state.rows]
    radius_sq = interaction_radius_squared(coordinates, supports)
    occupancy = Counter(map(tuple, coordinates))
    planar = len(dims) == 2
    loc_class = locality_class(radius_sq, layers, planar=planar)
    return {
        "qubits": list(state.Q),
        "coordinates": coordinates,
        "layers": layers,
        "provenance": {
            "provider": SEEDER_NAME,
            "family": SEEDS_FAMILY,
            "grid": list(dims),
            "anchor_radius": str(radius),
            "max_weight": max_weight,
            "solver": solver_used,
            "claim": ("witness layout: honesty, radius are exact for these "
                      "coordinates; distance remains [0, +inf) until verified"),
        },
        "metrics": {
            "interaction_radius_squared": str(radius_sq),
            "interaction_radius": radius_nearest_decimal(Fraction(radius_sq), 6),
            "locality_class": loc_class,
            "max_site_occupancy": max(occupancy.values()) if occupancy else 0,
            "honest": True,
            "planar": planar,
        },
    }


def synthesize_local_sat_seeds(
    dims: Sequence[int],
    *,
    radius: float | Fraction | int = 1,
    layers: int = 1,
    min_weight: int = 2,
    max_weight: int = 4,
    min_k: int = 1,
    min_distance: Optional[int] = None,
    allow_unscreened: bool = False,
    count: int = 1,
    x_anchors: Optional[Sequence[Sequence[int]]] = None,
    z_anchors: Optional[Sequence[Sequence[int]]] = None,
    witnesses: Optional[Dict[str, Sequence[Sequence[int]]]] = None,
    solver: str = "auto",
    solver_fn: Optional[Callable[[int, Sequence[Sequence[int]]], Optional[Sequence[int]]]] = None,
) -> List[LocalSatSeed]:
    """Synthesize up to ``count`` local-grid CSS ``CodeState`` seeds via SAT.

    Distance starts at ``[0, +inf)`` unless ``witnesses`` are supplied (which
    are checked by ``validate_witness`` inside ``DistanceLedger.for_constructed``).
    With default checkerboard anchors on small grids, SAT seeds frequently
    have ``d = 1`` or unchecked qubits unless ``min_distance`` is specified
    (when ``min_distance`` is given, seeds with ``n <= 18``
    (``MIN_DISTANCE_SCREEN_MAX_N``) are screened against the exhaustive
    oracle; larger seeds cannot be screened and are dropped, unless
    ``allow_unscreened=True``, which returns them with
    ``distance_screened=False``; k = 0 seeds are skipped, having no
    distance to screen).
    """
    if isinstance(min_weight, bool) or not isinstance(min_weight, int) or min_weight < 1:
        raise Malformed("min_weight must be a positive integer")
    if isinstance(max_weight, bool) or not isinstance(max_weight, int) or max_weight < min_weight:
        raise Malformed("max_weight must be an integer >= min_weight")
    if isinstance(min_k, bool) or not isinstance(min_k, int) or min_k < 0:
        raise Malformed("min_k must be a nonnegative integer")
    if min_distance is not None and (
        isinstance(min_distance, bool) or not isinstance(min_distance, int) or min_distance < 1
    ):
        raise Malformed("min_distance must be a positive integer")
    if isinstance(count, bool) or not isinstance(count, int) or count < 1:
        raise Malformed("count must be a positive integer")

    coords = grid_coordinates(dims, layers=layers)
    n = len(coords)
    radius_sq = Fraction(radius) ** 2

    if x_anchors is None or z_anchors is None:
        def_x, def_z = default_checkerboard_anchors(dims)
        if min_k > 0 and x_anchors is None and z_anchors is None:
            budget = max(0, n - min_k)
            while len(def_x) + len(def_z) > budget and (def_x or def_z):
                if len(def_x) >= len(def_z) and def_x:
                    def_x.pop()
                elif def_z:
                    def_z.pop()
        x_anc = [tuple(a) for a in (x_anchors if x_anchors is not None else def_x)]
        z_anc = [tuple(a) for a in (z_anchors if z_anchors is not None else def_z)]
    else:
        x_anc = [tuple(a) for a in x_anchors]
        z_anc = [tuple(a) for a in z_anchors]

    x_nbhd = [
        [q for q, c in enumerate(coords) if Fraction(_squared_dist(c, a)) <= radius_sq]
        for a in x_anc
    ]
    z_nbhd = [
        [q for q, c in enumerate(coords) if Fraction(_squared_dist(c, a)) <= radius_sq]
        for a in z_anc
    ]

    cnf = _CNFBuilder()
    x_vars: List[Dict[int, int]] = []
    for nb in x_nbhd:
        vmap = {q: cnf.new_var() for q in nb}
        x_vars.append(vmap)
        lits = list(vmap.values())
        if len(lits) < min_weight:
            # Cannot satisfy min_weight on this anchor; leave unsatisfiable.
            cnf.add_clause()
        else:
            cnf.at_least(lits, min_weight)
            cnf.at_most(lits, max_weight)

    z_vars: List[Dict[int, int]] = []
    for nb in z_nbhd:
        vmap = {q: cnf.new_var() for q in nb}
        z_vars.append(vmap)
        lits = list(vmap.values())
        if len(lits) < min_weight:
            cnf.add_clause()
        else:
            cnf.at_least(lits, min_weight)
            cnf.at_most(lits, max_weight)

    for xv in x_vars:
        for zv in z_vars:
            overlap = sorted(set(xv) & set(zv))
            if overlap:
                cnf.add_even_overlap([(xv[q], zv[q]) for q in overlap])

    decision_vars = [v for vmap in x_vars for v in vmap.values()] + [
        v for vmap in z_vars for v in vmap.values()
    ]
    solver_used = (
        "custom" if solver_fn is not None
        else ("pysat" if (solver == "pysat" or (solver == "auto" and _pysat_available())) else "builtin")
    )

    seeds: List[LocalSatSeed] = []
    seen_keys = set()
    max_attempts = max(count * 8, 32)
    for _ in range(max_attempts):
        if len(seeds) >= count:
            break
        model = solve_cnf(cnf.num_vars, cnf.clauses, solver=solver,
                          solver_fn=solver_fn, preferred_vars=decision_vars)
        if model is None:
            break
        true_vars = {lit for lit in model if lit > 0}
        # Block this exact check-support assignment on the next iteration.
        cnf.add_clause(*[-v if v in true_vars else v for v in decision_vars])

        x_supports = [
            sorted(q for q, v in vmap.items() if v in true_vars)
            for vmap in x_vars
        ]
        z_supports = [
            sorted(q for q, v in vmap.items() if v in true_vars)
            for vmap in z_vars
        ]
        x_supports = [s for s in x_supports if s]
        z_supports = [s for s in z_supports if s]

        x_masks = [sum(1 << q for q in s) for s in x_supports]
        z_masks = [sum(1 << q for q in s) for s in z_supports]
        k = n - rank(x_masks) - rank(z_masks)
        if k < min_k:
            continue
        state = CodeState.from_challenge({
            "n": n,
            "k": k,
            "checks": {"X": x_supports, "Z": z_supports},
        })
        screened = False
        if min_distance is not None:
            # A k = 0 seed has no logical, hence no distance to screen.
            if k == 0:
                continue
            if n <= MIN_DISTANCE_SCREEN_MAX_N:
                from machine.oracle import exact_distances

                if exact_distances(state)["d"] < min_distance:
                    continue
                screened = True
            elif not allow_unscreened:
                # A filter that cannot run must not pass for one that did:
                # an unscreened seed is returned only on request.
                continue
        key = (
            tuple(tuple(r.support) for r in state.sector_rows("X")),
            tuple(tuple(r.support) for r in state.sector_rows("Z")),
        )
        if key in seen_keys:
            continue
        seen_keys.add(key)

        ledger = DistanceLedger.for_constructed(state, witnesses=witnesses)
        layout = _build_layout_metadata(
            state, coords, dims, layers, radius, max_weight, solver_used
        )
        seeds.append(LocalSatSeed(
            state=state,
            ledger=ledger,
            layout=layout,
            n=n,
            k=k,
            solver_used=solver_used,
            distance_screened=screened,
        ))
    return seeds
