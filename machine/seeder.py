"""Deterministic parameter-space seeder for the 23 admitted constructors.

Generates bounded, reproducible constructor specs and
``(CodeState, DistanceLedger)`` parents for all 23 ``ADMITTED_CONSTRUCTORS``
without depending on the qLDPC challenge board.  This extends the small
(``max_qubits <= 8``, 6-family) ``constructors.constructor_seed_specs`` set
for general-size parent generation and ``discovery_loop`` seeding.

Boundary:
- Consumer-side search control only; never imports ``machine.oracle``.
- Constructed ledgers start at ``[0, +inf)`` by default (``include_cells=False``)
  unless opt-in sourced ``constructor_cell`` inputs are requested (and
  ``A-PRODUCT`` never emits a cell without a caller's display certificate).
- Uses a local ``random.Random(seed)`` instance; never mutates global RNG state.
"""

from __future__ import annotations

import itertools
import random
from typing import Any, Callable, Dict, Iterable, List, Mapping, Optional, Sequence

from machine.constructors import ADMITTED_CONSTRUCTORS, construct
from machine.intervals import DistanceLedger
from machine.state import CodeState, Malformed, NoDerivation, Row


def _repetition(length: int) -> List[List[int]]:
    """Parity-check matrix of the cyclic repetition code of length ``length``."""
    return [
        [1 if j in (i, (i + 1) % length) else 0 for j in range(length)]
        for i in range(length)
    ]


def _hamming_7_4_3() -> List[List[int]]:
    """Parity-check matrix of the classical [7, 4, 3] Hamming code."""
    return [
        [1, 0, 1, 0, 1, 0, 1],
        [0, 1, 1, 0, 0, 1, 1],
        [0, 0, 0, 1, 1, 1, 1],
    ]


def _dihedral_table(m: int) -> List[List[int]]:
    """Cayley table for the dihedral group D_m of order 2m."""
    n = 2 * m
    table = [[0] * n for _ in range(n)]
    for a in range(n):
        ra, sa = a % m, a // m
        for b in range(n):
            rb, sb = b % m, b // m
            r = (ra + rb) % m if sa == 0 else (ra - rb) % m
            s = sa ^ sb
            table[a][b] = s * m + r
    return table


def _random_ldpc_matrix(
    rng: random.Random, rows: int, cols: int, row_weight: int
) -> List[List[int]]:
    """Sample a small binary parity-check matrix with fixed row weight."""
    w = min(max(1, row_weight), cols)
    matrix = []
    for _ in range(rows):
        ones = set(rng.sample(range(cols), w))
        matrix.append([1 if j in ones else 0 for j in range(cols)])
    return matrix


def _small_css_state(n: int, x_supports: Sequence[Sequence[int]],
                     z_supports: Sequence[Sequence[int]]) -> CodeState:
    rows = [Row("a%d" % (i + 1), "X", tuple(s)) for i, s in enumerate(x_supports)]
    rows += [Row("b%d" % (i + 1), "Z", tuple(s)) for i, s in enumerate(z_supports)]
    state = CodeState(tuple(range(n)), tuple(rows), frozenset(r.id for r in rows))
    state.validate()
    return state


def _four_two_two() -> CodeState:
    return _small_css_state(4, [[0, 1, 2, 3]], [[0, 1, 2, 3]])


def _steane_seven() -> CodeState:
    h = _hamming_7_4_3()
    supports = [[j for j, v in enumerate(row) if v] for row in h]
    return _small_css_state(7, supports, supports)


def _toric_grid(length: int) -> CodeState:
    res = construct({
        "constructor": "L-HGP",
        "H1": _repetition(length),
        "H2": _repetition(length),
    })
    return res["state"]


def _seed_l_hgp(rng: random.Random, limit: int, include_cells: bool) -> List[dict]:
    # Repetition codes with sourced distances + random small LDPC pairs.
    presets = [
        (2, _repetition(2), _repetition(2), 2),
        (3, _repetition(3), _repetition(3), 3),
        (4, _repetition(4), _repetition(4), 4),
    ]
    specs = []
    for length, h1, h2, d in presets:
        if len(specs) >= limit:
            break
        spec: Dict[str, Any] = {"constructor": "L-HGP", "H1": h1, "H2": h2}
        if include_cells:
            spec["lift_witnesses"] = True
            spec["constructor_cell"] = {
                "constructor": "L-HGP",
                "source": (
                    f"classical cyclic repetition code [{length}, 1, {length}] "
                    f"and its transpose have distances {d}"
                ),
                "d1": d,
                "d2": d,
                "d1_T": d,
                "d2_T": d,
            }
        specs.append(spec)
    while len(specs) < limit:
        r1 = rng.randint(2, 3)
        c1 = rng.randint(3, 5)
        r2 = rng.randint(2, 3)
        c2 = rng.randint(3, 5)
        h1 = _random_ldpc_matrix(rng, r1, c1, 2)
        h2 = _random_ldpc_matrix(rng, r2, c2, 2)
        specs.append({"constructor": "L-HGP", "H1": h1, "H2": h2})
    return specs[:limit]


def _seed_l_lifted(rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    specs = []
    orders_pool = [[3], [5], [2, 2]]
    for idx in range(limit):
        if idx == 0:
            orders = orders_pool[rng.randrange(len(orders_pool))]
            if len(orders) == 1:
                p = orders[0]
                a = [[[0], [0, 1 % p]], [[1 % p], [0, 2 % p]]]
                b = [[[0]], [[1 % p]]]
            else:
                a = [[[(0, 0)], [(0, 1)]], [[(1, 0)], [(1, 1)]]]
                b = [[[(0, 0)]], [[(0, 1)]]]
            specs.append({"constructor": "L-LIFTED", "group": orders, "A": a, "B": b})
        elif idx == 1:
            table = _dihedral_table(3)
            specs.append({
                "constructor": "L-LIFTED",
                "group": {"table": table},
                "A": [[[0, 1], [0, 3]]],
                "B": [[[0, 2], [0, 4]]],
            })
        else:
            p = rng.choice([3, 5, 7])
            a = [[[0, rng.randrange(p)], [0, rng.randrange(p)]]]
            b = [[[0, rng.randrange(p)], [0, rng.randrange(p)]]]
            specs.append({"constructor": "L-LIFTED", "group": [p], "A": a, "B": b})
    return specs[:limit]


def _seed_l_group_algebra(rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    specs = []
    p_choices = [3, 5, 7]
    for idx in range(limit):
        if idx % 2 == 0:
            p = p_choices[idx % len(p_choices)]
            deg = rng.randint(1, p - 1)
            f = [1] + [rng.randint(0, 1) for _ in range(deg - 1)] + [1]
            g = [1] + [rng.randint(0, 1) for _ in range(deg - 1)] + [1]
            specs.append({
                "constructor": "L-GROUP-ALGEBRA",
                "P": p,
                "f": f[:p],
                "g": g[:p],
            })
        else:
            m = rng.choice([3, 4])
            table = _dihedral_table(m)
            order = 2 * m
            a = sorted(rng.sample(range(order), min(3, order)))
            b = sorted(rng.sample(range(order), min(3, order)))
            specs.append({
                "constructor": "L-GROUP-ALGEBRA",
                "group": {"table": table},
                "a": a,
                "b": b,
            })
    return specs[:limit]


def _seed_a_concat(rng: random.Random, limit: int, include_cells: bool) -> List[dict]:
    specs = []
    inner = _four_two_two()
    outer = _small_css_state(2, [[0, 1]], [])
    outer2 = _small_css_state(4, [[0, 1], [2, 3]], [])
    candidates = [
        (outer, inner, [(0, 1)], 2, 2, 2, 2),
        (outer2, inner, [(0, 1), (2, 3)], 2, 2, 2, 2),
    ]
    for o_st, i_st, groups, dox, doz, dix, diz in candidates[:limit]:
        spec: Dict[str, Any] = {
            "constructor": "A-CONCAT",
            "outer": o_st,
            "inner": i_st,
            "groups": groups,
        }
        if include_cells:
            spec["lift_witnesses"] = True
            spec["constructor_cell"] = {
                "constructor": "A-CONCAT",
                "source": (
                    "2-qubit/4-qubit X-check outer code with [[4, 2, 2]] inner "
                    "code (d_X = d_Z = 2)"
                ),
                "k_in": i_st.k(),
                "d_out_X": dox,
                "d_out_Z": doz,
                "d_in_X": dix,
                "d_in_Z": diz,
            }
        specs.append(spec)
    return specs[:limit]


def _seed_l_balanced(rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    trivial = {"rows": [], "cols": []}
    specs = []
    for idx in range(limit):
        if idx == 0:
            specs.append({
                "constructor": "L-BALANCED",
                "group": (),
                "H1": _repetition(3),
                "action1": trivial,
                "H2": _repetition(3),
                "action2": trivial,
            })
        else:
            r = rng.randint(2, 3)
            c = rng.randint(3, 4)
            specs.append({
                "constructor": "L-BALANCED",
                "group": (),
                "H1": _random_ldpc_matrix(rng, r, c, 2),
                "action1": trivial,
                "H2": _random_ldpc_matrix(rng, r, c, 2),
                "action2": trivial,
            })
    return specs[:limit]


def _seed_l_tanner(_rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    presets = [
        {
            "constructor": "L-TANNER",
            "n": 4,
            "local_x": [[1, 1, 1, 1]],
            "local_z": [[1, 1, 1, 1]],
            "views_x": [[0, 1, 2, 3]],
            "views_z": [[0, 1, 2, 3]],
        },
        {
            "constructor": "L-TANNER",
            "n": 2,
            "local_x": [[1, 1]],
            "local_z": [[1, 1]],
            "views_x": [[0, 1]],
            "views_z": [[0, 1]],
        },
    ]
    return presets[:limit]


def _seed_l_tile(_rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    presets = [
        {
            "constructor": "L-TILE",
            "tiles": [{"qubits": 4, "X": [[0, 1, 2, 3]], "Z": [[0, 1, 2, 3]]}],
            "placements": [(0, [0, 1, 2, 3])],
        },
        {
            "constructor": "L-TILE",
            "tiles": [{"qubits": 2, "X": [[0, 1]], "Z": [[0, 1]]}],
            "placements": [(0, [0, 1])],
        },
    ]
    return presets[:limit]


def _seed_a_product(_rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    c1 = _four_two_two()
    c2 = _steane_seven()
    pairs = [(c1, c1), (c1, c2)]
    # A-PRODUCT's conditional distance cell requires a caller's display
    # certificate (JUDGMENT_LAYER §2g.1); the seeder never fabricates one.
    return [
        {"constructor": "A-PRODUCT", "left": left, "right": right}
        for left, right in pairs[:limit]
    ]


def _seed_a_double(_rng: random.Random, limit: int, include_cells: bool) -> List[dict]:
    c1 = _four_two_two()
    c2 = _steane_seven()
    candidates = [(c1, 2, 2), (c2, 3, 3)]
    specs = []
    for st, dcx, dcz in candidates[:limit]:
        spec: Dict[str, Any] = {"constructor": "A-DOUBLE", "state": st, "wiring": {}}
        if include_cells:
            spec["lift_witnesses"] = True
            spec["constructor_cell"] = {
                "constructor": "A-DOUBLE",
                "source": (
                    f"{'[[4, 2, 2]]' if dcx == 2 else '[[7, 1, 3]] Steane'} "
                    f"code has d_X = {dcx}, d_Z = {dcz}; empty wiring"
                ),
                "wiring_empty": True,
                "d_C_X": dcx,
                "d_C_Z": dcz,
            }
        specs.append(spec)
    return specs[:limit]


def _seed_l_nested_css(_rng: random.Random, limit: int, include_cells: bool) -> List[dict]:
    h = _hamming_7_4_3()
    rep4 = [[1, 1, 1, 1]]
    presets = [
        (h, h, 3, 3),
        (rep4, rep4, 2, 2),
    ]
    specs = []
    for hx, hz, dx, dz in presets[:limit]:
        spec: Dict[str, Any] = {"constructor": "L-NESTED-CSS", "HX": hx, "HZ": hz}
        if include_cells:
            spec["lift_witnesses"] = True
            spec["constructor_cell"] = {
                "constructor": "L-NESTED-CSS",
                "source": (
                    "[7, 4, 3] Hamming code has distance 3"
                    if dx == 3
                    else "even-weight [4, 3, 2] code has distance 2"
                ),
                "d_X": dx,
                "d_Z": dz,
            }
        specs.append(spec)
    return specs[:limit]


def _seed_l_mapping_cone(_rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    presets = [
        {
            "constructor": "L-MAPPING-CONE",
            "d_a": [[1, 1]],
            "d_b": [[1, 1]],
            "f1": [[1]],
            "f0": [[1, 0], [0, 1]],
        },
        {
            "constructor": "L-MAPPING-CONE",
            "d_a": [[1, 1]],
            "d_b": [[1], [1]],
            "f1": [[0, 0]],
            "f0": [[0], [0]],
        },
    ]
    return presets[:limit]


def _seed_l_empty(_rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    return [{"constructor": "L-EMPTY"}][:limit]


def _seed_l_free(rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    specs = []
    for i in range(limit):
        n = 2 + i + rng.randint(0, 1)
        specs.append({"constructor": "L-FREE", "qubits": list(range(n))})
    return specs[:limit]


def _seed_a_pullback(_rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    pair = CodeState((0, 1, 2), (Row("a1", "X", (0, 1)),), frozenset({"a1"}))
    iface1 = CodeState((0,), (), frozenset())
    iface3 = CodeState((0, 1, 2), (), frozenset())
    presets = [
        {
            "constructor": "A-PULLBACK",
            "left": pair,
            "right": pair,
            "interface": iface1,
            "phi1": {0: 0, 1: 0, 2: 0},
            "phi2": {0: 0, 1: 0, 2: 0},
        },
        {
            "constructor": "A-PULLBACK",
            "left": pair,
            "right": pair,
            "interface": iface3,
            "phi1": {0: 0, 1: 0, 2: 2},
            "phi2": {0: 0, 1: 0, 2: 1},
        },
    ]
    return presets[:limit]


def _seed_a_pushout(_rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    pair = CodeState((0, 1, 2), (Row("a1", "X", (0, 1)),), frozenset({"a1"}))
    sub = CodeState((0,), (), frozenset())
    presets = [
        {
            "constructor": "A-PUSHOUT",
            "left": pair,
            "right": pair,
            "subcode": sub,
            "psi1": {0: 2},
            "psi2": {0: 0},
        },
        {
            "constructor": "A-PUSHOUT",
            "left": pair,
            "right": pair,
            "subcode": sub,
            "psi1": {0: 0},
            "psi2": {0: 0},
        },
    ]
    return presets[:limit]


def _seed_l_pair_partition(_rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    presets = [
        {
            "constructor": "L-PAIR-PARTITION",
            "p": 3,
            "blocks_x": [[(2, 0), (2, 0), (2, 1), (2, 1)]],
            "blocks_z": [[(2, 1), (2, 1), (2, 0), (2, 0)]],
        },
        {
            "constructor": "L-PAIR-PARTITION",
            "p": 3,
            "blocks_x": [[(2, 2), (2, 2), (2, 0), (2, 0)]],
            "blocks_z": [[(2, 2), (2, 2), (2, 0), (2, 0)]],
        },
    ]
    return presets[:limit]


def _seed_pp_scale(_rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    bundle5 = {
        "P0": 3,
        "orders_e": [2],
        "roots_r0": [2],
        "roots_r": [4],
        "shape_x": (1, 4),
        "shape_z": (1, 4),
        "Q_x": [[1], [1], [1], [1]],
        "Q_z": [[1], [1], [1], [1]],
        "G_x": [[1], [1], [0], [0]],
        "G_z": [[1], [1], [0], [0]],
        "theta_x": [2],
        "theta_z": [2],
        "blocks_x0": [[(2, 2), (2, 2), (2, 0), (2, 0)]],
        "blocks_z0": [[(2, 2), (2, 2), (2, 0), (2, 0)]],
        "pair_partition": [(0, 1), (2, 3)],
    }
    bundle7 = dict(bundle5, roots_r=[6])
    base = construct({
        "constructor": "L-PAIR-PARTITION",
        "p": 3,
        "blocks_x": bundle5["blocks_x0"],
        "blocks_z": bundle5["blocks_z0"],
    })["state"]
    presets = [
        {"constructor": "PP-SCALE", "state": base, "P": 5, "bundle": bundle5},
        {"constructor": "PP-SCALE", "state": base, "P": 7, "bundle": bundle7},
    ]
    return presets[:limit]


def _seed_l_bruhat(rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    a2 = [[1, 3], [3, 1]]
    b2 = [[1, 4], [4, 1]]
    a3 = [[1, 3, 2], [3, 1, 3], [2, 3, 1]]
    presets = [
        {"constructor": "L-BRUHAT", "coxeter": a2, "words": [[0, 1], [1, 0]], "degree": 2},
        {"constructor": "L-BRUHAT", "coxeter": b2, "words": [[0, 1, 0, 1]], "degree": 2},
        {"constructor": "L-BRUHAT", "coxeter": a3, "words": [[0, 1, 0, 2, 1, 0]], "degree": 3},
    ]
    return _fill_with_samples(presets[:limit], limit, rng, _sample_l_bruhat)


def _downset_masks(m: int, gens: Sequence[Sequence[int]]) -> set:
    masks = [sum(1 << v for v in g) for g in gens]
    return {x for x in range(1 << m) if any((x & g) == x for g in masks)}


def _seed_l_monomial(rng: random.Random, limit: int, include_cells: bool) -> List[dict]:
    specs = []
    # Deterministic preset first, then random admissible downsets.
    preset: Dict[str, Any] = {
        "constructor": "L-MONOMIAL",
        "m": 4,
        "delta": [[0], [1], [2], [3]],
        "gamma": [[]],
    }
    if include_cells:
        preset["lift_witnesses"] = True
    specs.append(preset)
    while len(specs) < limit:
        m = rng.randint(3, 5)
        full = (1 << m) - 1
        for _ in range(32):
            gens = [
                [v for v in range(m) if rng.random() < 0.35]
                for _ in range(rng.randint(1, 3))
            ]
            dset = _downset_masks(m, gens)
            if any((a | b) == full for a in dset for b in dset):
                continue
            members = sorted(dset)
            gamma = [
                [v for v in range(m) if (x >> v) & 1]
                for x in rng.sample(members, rng.randint(1, min(3, len(members))))
            ]
            spec: Dict[str, Any] = {
                "constructor": "L-MONOMIAL",
                "m": m,
                "delta": gens,
                "gamma": gamma,
            }
            if include_cells:
                spec["lift_witnesses"] = True
            specs.append(spec)
            break
    return specs[:limit]


def _seed_l_bootstrap(rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    r2 = _repetition(2)
    r3 = _repetition(3)
    presets = [
        {
            "constructor": "L-BOOTSTRAP",
            "checks": [r2, [list(col) for col in zip(*r2)]],
            "q": 1,
            "w": 0,
            "solutions": [[[0, 1], [[0], [1]]]],
        },
        {
            "constructor": "L-BOOTSTRAP",
            "checks": [r2, r2, r2],
            "q": 2,
            "w": 0,
            "solutions": [[[0, 1, 2], [[0], [1]]], [[0, 1, 2], [[0], [2]]]],
        },
        {
            "constructor": "L-BOOTSTRAP",
            "checks": [r3, [list(col) for col in zip(*r2)]],
            "q": 1,
            "w": 0,
            "solutions": [[[0, 1], [[0], [1]]]],
        },
    ]
    return _fill_with_samples(presets[:limit], limit, rng, _sample_l_bootstrap)


def _seed_l_sheaf(rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    presets = [_torus_sheaf(length, length) for length in (2, 3)]
    return _fill_with_samples(presets[:limit], limit, rng, _sample_l_sheaf)


def _seed_l_clifford_image(rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    identity2 = [[1, 0], [0, 1]]
    hadamard2 = [[0, 1], [1, 0]]
    presets = [
        {
            "constructor": "L-CLIFFORD-IMAGE",
            "n": 4,
            "block_size": 1,
            "stabilizers": ["XXXZ", "ZZZX"],
            "cliffords": [identity2, identity2, identity2, hadamard2],
        },
        {
            "constructor": "L-CLIFFORD-IMAGE",
            "n": 3,
            "block_size": 1,
            "stabilizers": ["XXI", "IXX", "ZZZ"],
            "cliffords": [identity2, identity2, identity2],
        },
    ]
    return _fill_with_samples(presets[:limit], limit, rng, _sample_l_clifford_image)


def _seed_a_quotient(rng: random.Random, limit: int, _include_cells: bool) -> List[dict]:
    toric4 = _toric_grid(4)
    n = toric4.n()

    def shift(dx: int) -> Dict[int, int]:
        # Permute 2*4*4 = 32 qubits by shifting the first coordinate on both edge sublattices.
        perm = {q: q for q in range(n)}
        for base in (0, 16):
            for x in range(4):
                for y in range(4):
                    src = base + 4 * x + y
                    dst = base + 4 * ((x + dx) % 4) + y
                    perm[src] = dst
        return perm

    presets = [
        {"constructor": "A-QUOTIENT", "state": toric4, "action": [shift(0), shift(2)]},
        {"constructor": "A-QUOTIENT", "state": toric4, "action": [shift(i) for i in range(4)]},
    ]
    return _fill_with_samples(presets[:limit], limit, rng, _sample_a_quotient)


# --------------------------------------------------------------------------
# Sampled specs for the constructors whose seeders start from fixed presets.
# Each sampler draws one candidate spec from ``rng``; `_fill_with_samples`
# keeps it only when ``construct`` accepts it, ``k > 0``, and it is new, so
# ``seed_parents`` never meets a refused spec. Presets come first, so a
# ``limit`` no larger than the preset count yields exactly the presets.

_SAMPLE_ATTEMPTS_PER_SPEC = 96

# The invertible 2x2 matrices over F_2: every single-qubit Clifford, up to
# Paulis, acting on (x, z).
_LOCAL_CLIFFORDS = (
    ((1, 0), (0, 1)), ((0, 1), (1, 0)), ((1, 1), (0, 1)),
    ((1, 0), (1, 1)), ((0, 1), (1, 1)), ((1, 1), (1, 0)),
)


def _spec_key(spec: dict) -> str:
    """A hashable identity for a spec (an embedded ``CodeState`` by repr)."""
    return repr(sorted((k, repr(v)) for k, v in spec.items()))


def _accepted(spec: dict) -> bool:
    try:
        return construct(spec)["state"].k() > 0
    except (Malformed, NoDerivation):
        return False


def _fill_with_samples(presets: List[dict], limit: int, rng: random.Random,
                       sampler: Callable[[random.Random], Optional[dict]]) -> List[dict]:
    specs = list(presets)
    seen = {_spec_key(spec) for spec in specs}
    attempts = _SAMPLE_ATTEMPTS_PER_SPEC * max(0, limit - len(specs))
    while len(specs) < limit and attempts > 0:
        attempts -= 1
        spec = sampler(rng)
        if spec is None:
            continue
        key = _spec_key(spec)
        if key in seen or not _accepted(spec):
            continue
        seen.add(key)
        specs.append(spec)
    return specs


def _sample_l_bruhat(rng: random.Random) -> Optional[dict]:
    """A random Coxeter matrix of rank 2 to 4 (labels in {2, 3, 4, 6}) and
    two to four random words of one length ``L``, at degree ``L - 1`` (or
    ``L - 2``). A single lower interval carries no homology, and a union of
    intervals mostly carries it just below the top rank, so that is where
    the sampler looks; non-reduced words are refused by ``construct``."""
    r = rng.choice((2, 3, 4))
    coxeter = [[1] * r for _ in range(r)]
    for i in range(r):
        for j in range(i + 1, r):
            coxeter[i][j] = coxeter[j][i] = rng.choice((2, 3, 3, 4, 6))
    length = rng.randint(3, 6)
    words = []
    for _ in range(rng.randint(2, 4)):
        word = []
        for _ in range(length):
            choices = [g for g in range(r) if not word or g != word[-1]]
            word.append(rng.choice(choices))
        words.append(word)
    degree = length - 1 if rng.random() < 0.8 else length - 2
    return {"constructor": "L-BRUHAT", "coxeter": coxeter, "words": words,
            "degree": degree}


def _sample_l_bootstrap(rng: random.Random) -> Optional[dict]:
    """Two or three small classical checks, ``p > q > w``, and one or two
    random solutions; the bootstrap equation is left to ``construct``."""
    pool = [_repetition(2), _repetition(3), _hamming_7_4_3(),
            [list(col) for col in zip(*_repetition(2))],
            _random_ldpc_matrix(rng, 2, 3, 2), _random_ldpc_matrix(rng, 2, 4, 2)]
    p = rng.choice((2, 3))
    checks = [rng.choice(pool) for _ in range(p)]
    q = rng.randint(1, p - 1)
    w = rng.randint(0, q - 1)
    solutions = []
    for _ in range(rng.choice((1, 2))):
        t = rng.randint(q + 1, p)
        support = sorted(rng.sample(range(p), t))
        monos = [list(c) for c in itertools.combinations(support, t - q)]
        chosen = rng.sample(monos, rng.randint(1, len(monos)))
        solutions.append([support, sorted(chosen)])
    return {"constructor": "L-BOOTSTRAP", "checks": checks, "q": q, "w": w,
            "solutions": solutions}


def _torus_sheaf(lx: int, ly: int) -> dict:
    """The constant sheaf on the ``lx`` x ``ly`` square torus, degree 1."""
    eye = [[1]]
    cells = []
    index = {}
    for deg, kind in ((0, "p"), (1, "h"), (1, "v"), (2, "f")):
        for x in range(lx):
            for y in range(ly):
                index[(kind, x, y)] = len(cells)
                cells.append((deg, 1))
    incidences = []
    for x in range(lx):
        for y in range(ly):
            nx, ny = (x + 1) % lx, (y + 1) % ly
            incidences += [
                (index[("p", x, y)], index[("h", x, y)], eye),
                (index[("p", nx, y)], index[("h", x, y)], eye),
                (index[("p", x, y)], index[("v", x, y)], eye),
                (index[("p", x, ny)], index[("v", x, y)], eye),
                (index[("h", x, y)], index[("f", x, y)], eye),
                (index[("h", x, ny)], index[("f", x, y)], eye),
                (index[("v", x, y)], index[("f", x, y)], eye),
                (index[("v", nx, y)], index[("f", x, y)], eye),
            ]
    return {"constructor": "L-SHEAF", "cells": cells,
            "incidences": incidences, "degree": 1}


def _sample_l_sheaf(rng: random.Random) -> Optional[dict]:
    """A rectangular torus (side lengths 2..5) with the constant sheaf."""
    return _torus_sheaf(rng.randint(2, 5), rng.randint(2, 5))


def _matvec2(m, v):
    return tuple((m[r][0] & v[0]) ^ (m[r][1] & v[1]) for r in range(2))


def _inverse2(m):
    for cand in _LOCAL_CLIFFORDS:
        prod = [[sum(cand[r][k] & m[k][c] for k in range(2)) & 1
                 for c in range(2)] for r in range(2)]
        if prod == [[1, 0], [0, 1]]:
            return cand
    raise Malformed("singular 2x2 matrix over F_2")


def _sample_l_clifford_image(rng: random.Random) -> Optional[dict]:
    """A small CSS code hidden behind a random local Clifford ``U``: the
    stabilizers are ``U``'s image of the code and the declared Cliffords are
    ``U^-1``, optionally followed by a global Hadamard (which keeps CSS)."""
    base = rng.choice((
        _four_two_two, _steane_seven, lambda: _toric_grid(2),
        lambda: _toric_grid(3),
        lambda: construct({"constructor": "L-HGP",
                           "H1": _random_ldpc_matrix(rng, 2, 3, 2),
                           "H2": _random_ldpc_matrix(rng, 2, 3, 2)})["state"],
    ))()
    qubits = list(base.Q)
    n = len(qubits)
    position = {q: i for i, q in enumerate(qubits)}
    local = [rng.choice(_LOCAL_CLIFFORDS) for _ in range(n)]
    letters = {(0, 0): "I", (1, 0): "X", (0, 1): "Z", (1, 1): "Y"}
    stabilizers = []
    for row in base.rows:
        support = {position[q] for q in row.support}
        bits = []
        for i in range(n):
            on = 1 if i in support else 0
            v = (on, 0) if row.sector == "X" else (0, on)
            bits.append(letters[_matvec2(local[i], v)])
        stabilizers.append("".join(bits))
    hadamard = ((0, 1), (1, 0))
    flip = rng.random() < 0.5
    cliffords = []
    for m in local:
        inv = _inverse2(m)
        if flip:
            inv = tuple(tuple(sum(hadamard[r][k] & inv[k][c] for k in range(2)) & 1
                              for c in range(2)) for r in range(2))
        cliffords.append([list(r) for r in inv])
    return {"constructor": "L-CLIFFORD-IMAGE", "n": n, "block_size": 1,
            "stabilizers": stabilizers, "cliffords": cliffords}


def _toric_translation(length: int, dx: int, dy: int) -> Dict[int, int]:
    """Translation by (dx, dy) of both qubit sublattices of ``_toric_grid``."""
    area = length * length
    perm = {}
    for base in (0, area):
        for x in range(length):
            for y in range(length):
                src = base + length * x + y
                perm[src] = base + length * ((x + dx) % length) + (y + dy) % length
    return perm


def _sample_a_quotient(rng: random.Random) -> Optional[dict]:
    """The ``L x L`` toric code (L in 4..6) by the cyclic translation group
    generated by a random nonzero (dx, dy)."""
    length = rng.randint(4, 6)
    dx, dy = rng.randrange(length), rng.randrange(length)
    if (dx, dy) == (0, 0):
        return None
    group = []
    step = (0, 0)
    while True:
        group.append(_toric_translation(length, *step))
        step = ((step[0] + dx) % length, (step[1] + dy) % length)
        if step == (0, 0):
            break
    # (dx, dy) and its inverse generate the same group: list the elements in
    # one canonical order so `_spec_key` sees the same spec for both.
    group.sort(key=lambda perm: tuple(sorted(perm.items())))
    return {"constructor": "A-QUOTIENT", "state": _toric_grid(length),
            "action": group}


_CONSTRUCTOR_SEEDERS: Dict[str, Callable[[random.Random, int, bool], List[dict]]] = {
    "L-HGP": _seed_l_hgp,
    "L-LIFTED": _seed_l_lifted,
    "L-GROUP-ALGEBRA": _seed_l_group_algebra,
    "A-CONCAT": _seed_a_concat,
    "L-BALANCED": _seed_l_balanced,
    "L-TANNER": _seed_l_tanner,
    "L-TILE": _seed_l_tile,
    "A-PRODUCT": _seed_a_product,
    "A-DOUBLE": _seed_a_double,
    "L-NESTED-CSS": _seed_l_nested_css,
    "L-MAPPING-CONE": _seed_l_mapping_cone,
    "L-EMPTY": _seed_l_empty,
    "L-FREE": _seed_l_free,
    "A-PULLBACK": _seed_a_pullback,
    "A-PUSHOUT": _seed_a_pushout,
    "L-PAIR-PARTITION": _seed_l_pair_partition,
    "PP-SCALE": _seed_pp_scale,
    "L-BRUHAT": _seed_l_bruhat,
    "L-MONOMIAL": _seed_l_monomial,
    "L-BOOTSTRAP": _seed_l_bootstrap,
    "L-SHEAF": _seed_l_sheaf,
    "L-CLIFFORD-IMAGE": _seed_l_clifford_image,
    "A-QUOTIENT": _seed_a_quotient,
}


def seed_constructor_specs(
    *,
    constructors: Optional[Sequence[str]] = None,
    seed: int = 0,
    limit_per_constructor: int = 2,
    include_cells: bool = False,
) -> List[dict]:
    """Deterministically generate bounded, typed specs for admitted constructors."""
    if limit_per_constructor < 1:
        raise Malformed("limit_per_constructor must be a positive integer")
    names = list(constructors) if constructors is not None else list(ADMITTED_CONSTRUCTORS)
    rng = random.Random(seed)
    specs: List[dict] = []
    for name in names:
        if name not in _CONSTRUCTOR_SEEDERS:
            raise Malformed("unknown constructor %r" % (name,))
        sub_rng = random.Random(rng.randrange(1 << 30))
        specs.extend(_CONSTRUCTOR_SEEDERS[name](sub_rng, limit_per_constructor, include_cells))
    return specs


def seed_parents(
    *,
    constructors: Optional[Sequence[str]] = None,
    seed: int = 0,
    limit_per_constructor: int = 2,
    include_cells: bool = False,
) -> List[dict]:
    """Materialize ``(CodeState, DistanceLedger)`` parents from seeded specs.

    Every returned ledger is constructed via ``DistanceLedger.for_constructed``:
    it starts at ``[0, +inf)`` unless a sourced ``constructor_cell`` (or
    lifted witness) is attached.
    """
    specs = seed_constructor_specs(
        constructors=constructors,
        seed=seed,
        limit_per_constructor=limit_per_constructor,
        include_cells=include_cells,
    )
    parents: List[dict] = []
    for spec in specs:
        res = construct(spec)
        state = res["state"]
        state.validate()
        ledger = res.get("ledger")
        if ledger is None:
            ledger = DistanceLedger.for_constructed(state)
        parents.append({
            "constructor": res["constructor"],
            "spec": spec,
            "state": state,
            "ledger": ledger,
            "n": res["n"],
            "k": res["k"],
        })
    return parents


def seed_discovery_loop(
    router: Any,
    *,
    target: int,
    budget: int,
    verifier: Callable[[Any], Dict[str, Any]],
    constructors: Optional[Sequence[str]] = None,
    seed: int = 0,
    limit_per_constructor: int = 1,
    include_cells: bool = False,
    backend: Optional[str] = None,
    run_label: Optional[str] = None,
    budget_scope: str = "per-parent",
    allocation: str = "round-robin",
    allocation_backend: Optional[str] = None,
    feedback: bool = True,
    observe_kwargs: Optional[Mapping[str, Any]] = None,
) -> List[dict]:
    """Seed ``machine.discovery_loop.discovery_step`` from admitted constructors.

    ``budget_scope`` says what ``budget`` counts:

    * ``"per-parent"`` (the default): ``budget`` is passed to
      ``discovery_step`` once per seeded parent, so the total verifier budget
      scales linearly with the number of seeded parents. Each run's
      ``step_result`` is that parent's ``StepResult``.
    * ``"shared"``: ``budget`` is one verifier budget for the whole run.
      Each parent's batch is planned and ordered by ``backend`` without
      spending budget (``discovery_loop.prepare_batch``); parents are grouped
      by constructor, interleaved inside a group, and the calls are split
      across constructors by ``allocation`` (``"round-robin"``, an equal
      share in constructor order, or ``"policy"``, where the
      ``allocation_backend`` policy, default ``backend``, picks the
      constructor of each call; ``discovery_loop.spend_shared_budget``).
      Each run's ``step_result.candidates`` holds the steps taken for that
      parent: its bound-decided candidates (no verifier call) and the
      candidates that received a call, in call order; its ``decision`` is the
      ordering decision with that outcome attached. Each run also carries
      ``calls``, the global call numbers it received, and every run carries
      the same ``budget_calls`` list (one record per call).
      ``prepare_batch`` orders every parent's batch before any verifier call,
      so before any outcome exists: under ``"shared"``, feedback can change
      only which group (constructor) receives the next call, through
      ``allocation="policy"``, never the order of the candidates within a
      group.

    With ``feedback`` (the default), every verification outcome is passed to
    the policy through ``DecisionRouter.observe`` (``observe_outcome``, with
    ``observe_kwargs``); a policy without ``observe_outcome`` is unaffected.
    Search control only: no interval, ledger or verdict changes.
    """
    from machine.decision_router import attach_outcome
    from machine.discovery_loop import (
        CandidateStep,
        StepResult,
        discovery_step,
        interleave_queues,
        prepare_batch,
        spend_shared_budget,
        verify_queue_item,
    )

    if budget_scope not in ("per-parent", "shared"):
        raise Malformed("budget_scope must be 'per-parent' or 'shared'")
    parents = seed_parents(
        constructors=constructors,
        seed=seed,
        limit_per_constructor=limit_per_constructor,
        include_cells=include_cells,
    )
    runs = []
    if budget_scope == "per-parent":
        for idx, parent in enumerate(parents):
            step_result = discovery_step(
                parent["state"],
                parent["ledger"],
                router,
                target=target,
                budget=budget,
                verifier=verifier,
                backend=backend,
                step=idx,
                run_label=run_label or f"seed-{seed}-{parent['constructor']}",
                feedback=feedback,
                observe_kwargs=observe_kwargs,
            )
            runs.append({
                "constructor": parent["constructor"],
                "n": parent["n"],
                "k": parent["k"],
                "parent": parent,
                "step_result": step_result,
            })
        return runs

    batches = []
    for idx, parent in enumerate(parents):
        batch = prepare_batch(
            parent["state"], parent["ledger"], router, target=target,
            backend=backend, step=idx,
            run_label=run_label or f"seed-{seed}-{parent['constructor']}",
        )
        batch["group"] = parent["constructor"]
        batch["steps"] = [
            CandidateStep(cand["id"], res["verdict"], "decided-by-bounds",
                          verdict_after=res["verdict"],
                          child_state=res["state"], child_ledger=res["ledger"])
            for cand, res in batch["decided"]
        ]
        batches.append(batch)
    order = []
    for parent in parents:
        if parent["constructor"] not in order:
            order.append(parent["constructor"])
    queues = interleave_queues(batches)
    verify = verify_queue_item(verifier)
    counter = itertools.count()

    def run(batch, cand, result):
        batch.setdefault("calls", []).append(next(counter))
        return verify(batch, cand, result)

    calls = spend_shared_budget(
        queues, router, budget=budget, run=run,
        allocation=allocation,
        backend=allocation_backend if allocation_backend is not None else backend,
        group_order=[g for g in order if g in queues],
        feedback=feedback, observe_kwargs=observe_kwargs,
    )
    for parent, batch in zip(parents, batches):
        decision = attach_outcome(batch["decision"], {
            "candidates": [step.summary() for step in batch["steps"]],
        })
        runs.append({
            "constructor": parent["constructor"],
            "n": parent["n"],
            "k": parent["k"],
            "parent": parent,
            "step_result": StepResult(decision=decision, candidates=batch["steps"],
                                      export=batch["export"]),
            "calls": list(batch.get("calls", [])),
            "budget_calls": calls,
        })
    return runs


__all__ = [
    "seed_constructor_specs",
    "seed_parents",
    "seed_discovery_loop",
]
