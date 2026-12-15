"""Samplers of constructor specifications at the qldpc-challenge board's sizes.

Each sampler is a function ``sample(rng, target_n)`` that returns a spec for
`machine.constructors.construct` whose code has roughly ``target_n`` qubits,
or ``None`` when the draw is unusable. `ConstructorSource` turns one into a
candidate source for the frontier search (`machine/frontier_search.py`): it
picks block lengths where the board has few entries, builds the codes, and
keeps those with at least one logical qubit.

Constructed codes start at the ledger ``DistanceLedger.for_constructed``
gives them, ``[0, +inf)``; no constructor distance cell is read, so a
sampler never supplies a distance. Search control only.
"""

import math
import random

from machine.connectivity import board_connected
from machine.constructors import construct
from machine.intervals import DistanceLedger
from machine.state import Malformed, NoDerivation


# -- GF(2) helpers -------------------------------------------------------------

def _rank(rows):
    basis = {}
    for row in rows:
        v = int("".join(map(str, row)), 2) if row else 0
        for p in sorted(basis, reverse=True):
            if v >> p & 1:
                v ^= basis[p]
        if v:
            basis[v.bit_length() - 1] = v
    return len(basis)


def nullspace(matrix, ncols):
    """A basis of ``{x : M x = 0}`` over GF(2), as 0/1 lists of length ``ncols``."""
    pivots = {}
    rows = [list(r) for r in matrix]
    r = 0
    for c in range(ncols):
        hit = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if hit is None:
            continue
        rows[r], rows[hit] = rows[hit], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                rows[i] = [x ^ y for x, y in zip(rows[i], rows[r])]
        pivots[c] = r
        r += 1
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for f in free:
        x = [0] * ncols
        x[f] = 1
        for c, row in pivots.items():
            if rows[row][f]:
                x[c] = 1
        basis.append(x)
    return basis


def column_weight_matrix(rng, rows, cols, weight):
    """A ``rows x cols`` binary matrix with ``weight`` ones in every column."""
    weight = max(1, min(weight, rows))
    matrix = [[0] * cols for _ in range(rows)]
    for c in range(cols):
        for r in rng.sample(range(rows), weight):
            matrix[r][c] = 1
    return matrix


def classical_distance(matrix, ncols):
    """The minimum weight of a nonzero codeword of ``ker M`` (``None`` if 0).

    Exhaustive over the kernel; callers keep the kernel dimension small.
    """
    basis = [int("".join(map(str, row)), 2) for row in nullspace(matrix, ncols)]
    if not basis:
        return None
    best = None
    for mask in range(1, 1 << len(basis)):
        v = 0
        for i, b in enumerate(basis):
            if mask >> i & 1:
                v ^= b
        w = bin(v).count("1")
        if best is None or w < best:
            best = w
    return best


def good_classical_code(rng, rows, cols, weight, draws=24, max_kernel=12):
    """The best of ``draws`` column-weight matrices by classical distance.

    A draw whose kernel has dimension above ``max_kernel`` is not measured.
    Returns the matrix, or ``None`` when no draw had a nonzero kernel.
    """
    best, best_d = None, 0
    for _ in range(draws):
        matrix = column_weight_matrix(rng, rows, cols, weight)
        if cols - _rank(matrix) > max_kernel:
            continue
        d = classical_distance(matrix, cols)
        if d is not None and d > best_d:
            best, best_d = matrix, d
    return best


def random_full_rank(rng, rows, cols, draws=32):
    """A random ``rows x cols`` binary matrix of rank ``rows``, no zero column."""
    for _ in range(draws):
        matrix = [[rng.randint(0, 1) for _ in range(cols)] for _ in range(rows)]
        if _rank(matrix) == rows and all(any(r[c] for r in matrix) for c in range(cols)):
            return matrix
    return None


def _circulant_block(l, shifts):
    """The ``l x l`` matrix of ``sum_s x^s`` over Z_l."""
    block = [[0] * l for _ in range(l)]
    for s in shifts:
        for r in range(l):
            block[r][(r + s) % l] ^= 1
    return block


def quasi_cyclic(l, protograph):
    """The quasi-cyclic matrix of a protograph of shift lists over Z_l."""
    m, n = len(protograph), len(protograph[0])
    out = [[0] * (n * l) for _ in range(m * l)]
    for a in range(m):
        for i in range(n):
            block = _circulant_block(l, protograph[a][i])
            for r in range(l):
                for c in range(l):
                    out[a * l + r][i * l + c] = block[r][c]
    return out


def _block_shift(l, blocks):
    """The permutation ``(block, r) -> (block, r + 1 mod l)``."""
    return [b * l + (r + 1) % l for b in range(blocks) for r in range(l)]


# -- samplers --------------------------------------------------------------------

def sample_two_block(rng, target_n, terms=3):
    """`L-GROUP-ALGEBRA` over Z_l x Z_m with ``a``, ``b`` of ``terms`` terms.

    ``m = 1`` gives generalized bicycle codes, ``l, m > 1`` bivariate bicycle
    codes; the check weight is ``2 * terms``.
    """
    half = target_n // 2
    pairs = [(half // m, m) for m in range(1, int(half ** 0.5) + 1) if half % m == 0]
    if not pairs:
        return None
    l, m = rng.choice(pairs)
    elements = [(i, j) for i in range(l) for j in range(m)]
    if len(elements) < terms:
        return None
    a = sorted(rng.sample(elements, terms))
    b = sorted(rng.sample(elements, terms))
    if m == 1:
        return {"constructor": "L-GROUP-ALGEBRA", "group": [l],
                "a": [x for x, _ in a], "b": [x for x, _ in b]}
    return {"constructor": "L-GROUP-ALGEBRA", "group": [l, m], "a": a, "b": b}


def sample_hgp(rng, target_n, column_weight=3):
    """`L-HGP` of two random classical codes with fixed column weight.

    The hypergraph product of ``m1 x n1`` and ``m2 x n2`` checks has
    ``n1 n2 + m1 m2`` qubits; the second code's length is chosen to land
    near ``target_n``.  Each classical code is the best of several draws by
    its exact classical distance (`good_classical_code`).
    """
    n1 = rng.randint(6, 20)
    m1 = max(column_weight, round(n1 * rng.choice((0.5, 0.6, 0.75))))
    ratio = rng.choice((0.5, 0.6, 0.75))
    n2 = max(6, round(target_n / (n1 + ratio * m1)))
    m2 = max(column_weight, round(n2 * ratio))
    H1 = good_classical_code(rng, m1, n1, column_weight)
    H2 = good_classical_code(rng, m2, n2, column_weight)
    if H1 is None or H2 is None:
        return None
    return {"constructor": "L-HGP", "H1": H1, "H2": H2}


def _monomial_protograph(rng, l, rows, cols):
    return [[[rng.randrange(l)] for _ in range(cols)] for _ in range(rows)]


def sample_lifted(rng, target_n):
    """`L-LIFTED` over Z_l of a monomial protograph ``A`` and a 1 x 1 ``B``.

    ``A`` is ``m_A x n_A`` with one shift per entry and ``B`` one element of
    two or three terms, so the code has ``l (n_A + m_A)`` qubits.
    """
    m_a = rng.choice((2, 3))
    n_a = rng.choice((3, 4, 5, 6))
    if n_a <= m_a:
        return None
    l = max(3, round(target_n / (n_a + m_a)))
    terms = rng.choice((2, 3))
    A = [[[x] for x in row] for row in
         [[rng.randrange(l) for _ in range(n_a)] for _ in range(m_a)]]
    B = [[sorted(rng.sample(range(l), min(terms, l)))]]
    return {"constructor": "L-LIFTED", "group": [l], "A": A, "B": B}


def sample_balanced(rng, target_n):
    """`L-BALANCED` over Z_l of two quasi-cyclic matrices.

    ``H1`` and ``H2`` come from monomial protographs over Z_l, and Z_l acts on
    both by the block shift, so they are equivariant.  The code has
    ``l (n1 n2 + m1 m2)`` qubits for protographs of shapes ``m x n``.
    """
    m1, n1 = rng.choice(((1, 2), (1, 3), (2, 3)))
    m2, n2 = rng.choice(((1, 2), (1, 3), (2, 3)))
    l = max(3, round(target_n / (n1 * n2 + m1 * m2)))
    P1 = _monomial_protograph(rng, l, m1, n1)
    P2 = _monomial_protograph(rng, l, m2, n2)
    return {"constructor": "L-BALANCED", "group": [l],
            "H1": quasi_cyclic(l, P1),
            "action1": {"rows": [_block_shift(l, m1)], "cols": [_block_shift(l, n1)]},
            "H2": quasi_cyclic(l, P2),
            "action2": {"rows": [_block_shift(l, m2)], "cols": [_block_shift(l, n2)]}}


def _kron(u, v):
    return [x * y for x in u for y in v]


def sample_tanner(rng, target_n):
    """`L-TANNER` on the square complex of two bipartite Cayley graphs.

    ``G_i`` is the double cover of ``Cay(Z_{l_i}, S_i)``: vertices
    ``(g, 0)``, ``(g, 1)`` and an edge ``(g, 0) - (g + s, 1)`` for each
    ``s`` in ``S_i``.  The qubits are the squares ``E_1 x E_2``, so
    ``n = l_1 l_2 |S_1| |S_2|``.  A vertex ``(u, v)`` sees the
    ``|S_1| x |S_2|`` squares of its incident edges.  X-checks sit at the
    vertices whose two coordinates have equal parity, with local rows
    ``P_1 (x) P_2``, and Z-checks at the others, with rows ``Q_1 (x) Q_2``,
    ``Q_i`` spanning the dual of ``P_i``.  An X- and a Z-vertex share
    squares only along one edge, where the overlap is a multiple of
    ``P_i . Q_i = 0``, so the two sectors commute.
    """
    d1, d2 = rng.choice((3, 4, 5)), rng.choice((3, 4, 5))
    product = max(4, round(target_n / (d1 * d2)))
    l1 = rng.choice([x for x in range(max(d1, 2), product + 1) if product // x >= d2] or [d1])
    l2 = max(d2, product // l1)
    S1 = rng.sample(range(l1), d1)
    S2 = rng.sample(range(l2), d2)
    P1 = random_full_rank(rng, rng.randint(1, d1 - 1), d1)
    P2 = random_full_rank(rng, rng.randint(1, d2 - 1), d2)
    if P1 is None or P2 is None:
        return None
    Q1, Q2 = nullspace(P1, d1), nullspace(P2, d2)
    if not Q1 or not Q2:
        return None
    E2 = l2 * d2

    def incident(l, d, vertex, S):
        g, side = vertex
        if side == 0:
            return [g * d + a for a in range(d)]
        return [((g - S[a]) % l) * d + a for a in range(d)]

    views_x, views_z = [], []
    for g1 in range(l1):
        for s1 in (0, 1):
            e1s = incident(l1, d1, (g1, s1), S1)
            for g2 in range(l2):
                for s2 in (0, 1):
                    e2s = incident(l2, d2, (g2, s2), S2)
                    view = [e1 * E2 + e2 for e1 in e1s for e2 in e2s]
                    (views_x if s1 == s2 else views_z).append(view)
    return {"constructor": "L-TANNER", "n": l1 * d1 * E2,
            "local_x": [_kron(p, q) for p in P1 for q in P2],
            "local_z": [_kron(p, q) for p in Q1 for q in Q2],
            "views_x": views_x, "views_z": views_z}


def sample_tile(rng, target_n, weight=3):
    """`L-TILE`: a tile code on two layers of an ``L_x x L_y`` torus.

    The tile is a ``B x B`` box on two layers.  Its X row has ``weight``
    offsets on each layer; its Z row is the point reflection of the X row in
    the box with the layers swapped (as the Z checks of a bivariate bicycle
    code are its X checks transposed), so an X tile and a Z tile meet in as
    many qubits on one layer as on the other, and the overlap is even.  The
    tile is placed at every site, with coordinates taken modulo the torus.
    An open grid would leave qubits near its edges in rows of one sector
    only, which are logicals of weight 1; choosing open boundaries that avoid
    this is not done here, so these codes are periodic.
    """
    B = rng.choice((3, 4))
    cells = [(x, y) for x in range(B) for y in range(B)]
    left = rng.sample(cells, weight)
    right = rng.sample(cells, weight)
    side = max(B + 1, round((target_n / 2) ** 0.5))
    Lx, Ly = side, max(B + 1, round(target_n / 2 / side))
    x_pos = [(x, y, 0) for x, y in left] + [(x, y, 1) for x, y in right]
    z_pos = ([(B - 1 - x, B - 1 - y, 0) for x, y in right]
             + [(B - 1 - x, B - 1 - y, 1) for x, y in left])
    # The tile's qubits are the positions its rows use, so no placed qubit
    # is left outside every row.
    order = sorted(set(x_pos) | set(z_pos), key=lambda t: (t[2], t[0], t[1]))
    local = {pos: i for i, pos in enumerate(order)}
    tile = {"qubits": len(order), "X": [sorted(local[t] for t in x_pos)],
            "Z": [sorted(local[t] for t in z_pos)]}
    placements = []
    for i in range(Lx):
        for j in range(Ly):
            placements.append((0, [(((i + x) % Lx) * Ly + (j + y) % Ly) * 2 + layer
                                   for x, y, layer in order]))
    return {"constructor": "L-TILE", "tiles": [tile], "placements": placements}


def _light_kernel_rows(rng, matrix, ncols, count, max_weight):
    """Up to ``count`` distinct light vectors of ``ker M``, by random pivots."""
    basis = [int("".join(map(str, r)), 2) for r in nullspace(matrix, ncols)]
    found = set()
    for _ in range(8 * count):
        order = list(range(ncols))
        rng.shuffle(order)
        rows = basis[:]
        k = 0
        for q in order:
            bit = 1 << (ncols - 1 - q)
            hit = next((i for i in range(k, len(rows)) if rows[i] & bit), None)
            if hit is None:
                continue
            rows[k], rows[hit] = rows[hit], rows[k]
            for i in range(len(rows)):
                if i != k and rows[i] & bit:
                    rows[i] ^= rows[k]
            k += 1
        for v in rows:
            if v and bin(v).count("1") <= max_weight:
                found.add(v)
        if len(found) >= count:
            break
    return [[(v >> (ncols - 1 - c)) & 1 for c in range(ncols)] for v in sorted(found)[:count]]


def sample_nested_css(rng, target_n):
    """`L-NESTED-CSS`: X checks of a random classical code, Z checks light
    vectors of its kernel, so every X row meets every Z row evenly."""
    n = max(12, min(target_n, 96))
    m = max(3, n // 4)
    HX = column_weight_matrix(rng, m, n, 2)
    kernel = len(nullspace(HX, n))
    HZ = _light_kernel_rows(rng, HX, n, max(2, kernel - rng.randint(2, 6)), 16)
    if not HZ:
        return None
    return {"constructor": "L-NESTED-CSS", "HX": HX, "HZ": HZ}


def sample_mapping_cone(rng, target_n):
    """`L-MAPPING-CONE` of a chain map between two classical codes.

    ``f1 = 0`` and ``f0`` is a sum of rank-one maps ``u v^T`` with ``u`` in
    ``ker d_a``, so ``f0 d_a = 0 = d_b f1``: a chain map by construction.
    """
    a0 = rng.randint(6, 16)
    a1 = max(2, a0 // 2)
    b0 = rng.randint(6, 16)
    b1 = max(2, min(target_n - a0, 3 * b0))
    d_a = column_weight_matrix(rng, a1, a0, 2)
    d_b = column_weight_matrix(rng, b1, b0, 2)
    kernel = nullspace(d_a, a0)
    if not kernel:
        return None
    f0 = [[0] * b0 for _ in range(a0)]
    for _ in range(rng.randint(2, 6)):
        u = rng.choice(kernel)
        v = [rng.randint(0, 1) for _ in range(b0)]
        for i in range(a0):
            if u[i]:
                f0[i] = [x ^ y for x, y in zip(f0[i], v)]
    return {"constructor": "L-MAPPING-CONE", "d_a": d_a, "d_b": d_b,
            "f1": [[0] * b1 for _ in range(a1)], "f0": f0}


def sample_monomial(rng, target_n):
    """`L-MONOMIAL`: a decreasing monomial code on ``m`` variables, ``2^m``
    near ``target_n``, with self-orthogonal ``Delta`` and a punctured
    downset ``Gamma``."""
    # A row of degree a weighs 2^(m - a); m <= 5 keeps rows within the
    # board's check-weight cap of 32.
    m = max(4, min(5, round(math.log2(max(16, target_n)))))
    full = (1 << m) - 1
    gens = [[v for v in range(m) if rng.random() < 0.4] for _ in range(rng.randint(1, 4))]
    masks = set()
    for g in gens:
        top = sum(1 << v for v in g)
        sub = top
        while True:
            masks.add(sub)
            if sub == 0:
                break
            sub = (sub - 1) & top
    if any((a | b) == full for a in masks for b in masks):
        return None
    members = sorted(masks)
    gamma = [[v for v in range(m) if x >> v & 1]
             for x in rng.sample(members, rng.randint(1, min(2, len(members))))]
    return {"constructor": "L-MONOMIAL", "m": m, "delta": gens, "gamma": gamma}


def _coxeter_a(rank):
    return [[1 if i == j else (3 if abs(i - j) == 1 else 2) for j in range(rank)]
            for i in range(rank)]


def _reduced_word(rng, rank, length):
    """A random reduced word in A_rank, read off the symmetric group S_{rank+1}.

    Swapping an ascent ``perm[i] < perm[i+1]`` raises the inversion count,
    which is the Coxeter length, by one, so every step keeps the word reduced.
    """
    perm = list(range(rank + 1))
    word = []
    for _ in range(length):
        ascents = [i for i in range(rank) if perm[i] < perm[i + 1]]
        if not ascents:
            break
        i = rng.choice(ascents)
        perm[i], perm[i + 1] = perm[i + 1], perm[i]
        word.append(i)
    return word


def sample_bruhat(rng, target_n):
    """`L-BRUHAT` on a type-A Coxeter group, over a union of lower intervals.

    One lower Bruhat interval has no homology to carry a logical, so the
    selection is the union of two to four intervals below random reduced
    words.  Codes with logicals are rare and small below rank 5.
    """
    rank = rng.choice((3, 4, 5, 6))
    top = rank * (rank + 1) // 2
    words = [_reduced_word(rng, rank, rng.randint(top // 2, top - 1))
             for _ in range(rng.randint(2, 4))]
    return {"constructor": "L-BRUHAT", "coxeter": _coxeter_a(rank), "words": words,
            "degree": rng.randint(1, top - 2)}


def sample_bootstrap(rng, target_n):
    """`L-BOOTSTRAP` with ``p = 2``, ``q = 1``, ``w = 0`` of two random codes:
    the hypergraph-product case of the bootstrap product."""
    n1 = rng.randint(6, 16)
    n2 = max(6, round(target_n / (2 * n1)))
    H1 = good_classical_code(rng, max(3, n1 // 2), n1, 3)
    H2 = good_classical_code(rng, max(3, n2 // 2), n2, 3)
    if H1 is None or H2 is None:
        return None
    return {"constructor": "L-BOOTSTRAP", "checks": [H1, [list(c) for c in zip(*H2)]],
            "q": 1, "w": 0, "solutions": [[[0, 1], [[0], [1]]]]}


def sample_sheaf(rng, target_n):
    """`L-SHEAF`: the constant sheaf on an ``L_x x L_y`` torus in degree 1."""
    Lx = rng.randint(3, max(3, int((target_n / 2) ** 0.5) + 2))
    Ly = max(3, round(target_n / (2 * Lx)))
    eye = [[1]]
    cells, index = [], {}
    for deg, kind in ((0, "p"), (1, "h"), (1, "v"), (2, "f")):
        for x in range(Lx):
            for y in range(Ly):
                index[(kind, x, y)] = len(cells)
                cells.append((deg, 1))
    incidences = []
    for x in range(Lx):
        for y in range(Ly):
            nx, ny = (x + 1) % Lx, (y + 1) % Ly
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
    return {"constructor": "L-SHEAF", "cells": cells, "incidences": incidences,
            "degree": 1}


_PRIMES = [p for p in range(5, 180) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def sample_pair_partition(rng, target_n):
    """`L-PAIR-PARTITION` over Z_p with one block row of paired descriptors."""
    p = min(_PRIMES, key=lambda q: abs(4 * q - target_n) + rng.random())
    a1, a2 = rng.randrange(1, p), rng.randrange(1, p)
    c = [rng.randrange(p) for _ in range(4)]
    return {"constructor": "L-PAIR-PARTITION", "p": p,
            "blocks_x": [[(a1, c[0]), (a1, c[0]), (a2, c[1]), (a2, c[1])]],
            "blocks_z": [[(a2, c[2]), (a2, c[2]), (a1, c[3]), (a1, c[3])]]}


_PP_BASE = {}


def sample_pp_scale(rng, target_n):
    """`PP-SCALE` of the seeder's pair-partition bundle to a lift size near
    ``target_n / 4``; the root parameter is drawn, and `construct` checks it."""
    if "state" not in _PP_BASE:
        _PP_BASE["state"] = construct({
            "constructor": "L-PAIR-PARTITION", "p": 3,
            "blocks_x": [[(2, 2), (2, 2), (2, 0), (2, 0)]],
            "blocks_z": [[(2, 2), (2, 2), (2, 0), (2, 0)]]})["state"]
    P = max(5, round(target_n / 4))
    bundle = {"P0": 3, "orders_e": [2], "roots_r0": [2], "roots_r": [rng.randrange(2, P)],
              "shape_x": (1, 4), "shape_z": (1, 4),
              "Q_x": [[1], [1], [1], [1]], "Q_z": [[1], [1], [1], [1]],
              "G_x": [[1], [1], [0], [0]], "G_z": [[1], [1], [0], [0]],
              "theta_x": [2], "theta_z": [2],
              "blocks_x0": [[(2, 2), (2, 2), (2, 0), (2, 0)]],
              "blocks_z0": [[(2, 2), (2, 2), (2, 0), (2, 0)]],
              "pair_partition": [(0, 1), (2, 3)]}
    return {"constructor": "PP-SCALE", "state": _PP_BASE["state"], "P": P, "bundle": bundle}


SAMPLERS = {
    "L-GROUP-ALGEBRA": sample_two_block,
    "L-HGP": sample_hgp,
    "L-LIFTED": sample_lifted,
    "L-BALANCED": sample_balanced,
    "L-TANNER": sample_tanner,
    "L-TILE": sample_tile,
    "L-NESTED-CSS": sample_nested_css,
    "L-MAPPING-CONE": sample_mapping_cone,
    "L-MONOMIAL": sample_monomial,
    "L-BRUHAT": sample_bruhat,
    "L-BOOTSTRAP": sample_bootstrap,
    "L-SHEAF": sample_sheaf,
    "L-PAIR-PARTITION": sample_pair_partition,
    "PP-SCALE": sample_pp_scale,
}
TIER_ONE = ("L-GROUP-ALGEBRA", "L-HGP", "L-LIFTED", "L-BALANCED", "L-TANNER")


# -- source ------------------------------------------------------------------------

class ConstructorSource:
    """A candidate source that samples one constructor at sparse board lengths.

    ``sizes`` are the target block lengths; a length is drawn with weight
    ``1 / (1 + entries at that length)``, so lengths where the board is
    sparse come up more often.  Each draw is built with `construct`; draws
    that fail its premises, repeat an earlier spec, fall outside
    ``[min(sizes) / 2, 2 max(sizes)]``, have ``k = 0`` or fail the board's
    connectivity rule (`connectivity.board_connected`, the rule
    `FrontierSearch.evaluate` applies) are skipped, so they take none of the
    round's budget; `diagnostics` counts each reason.

    With ``read_cells`` a draw is first given the sourced analytic bounds
    the repository can compute for its constructor
    (`constructor_bounds.enrich_constructor_spec`; today the `L-HGP` cell,
    from the classical factors' distances by exact enumeration, up to 20
    columns), and the candidate keeps the ledger `construct` returns. Its
    lower endpoint is then the cell's, conditional on the cell's source, and
    the ledger's ``conditions`` say so. Off by default: every candidate then
    starts at ``[0, +inf)``.
    """

    def __init__(self, constructor, sizes, board_entries, *, sample=None, name=None,
                 max_tries=20, read_cells=False):
        if sample is None and constructor not in SAMPLERS:
            raise Malformed("no sampler for %s" % constructor)
        sizes = sorted({int(n) for n in sizes if int(n) >= 4})
        if not sizes:
            raise Malformed("sampler sizes must include a length of at least 4")
        self.constructor = constructor
        self.sample = sample or SAMPLERS[constructor]
        self.name = name or constructor
        self.sizes = sizes
        self.max_tries = max_tries
        self.read_cells = read_cells
        counts = {n: 0 for n in sizes}
        for bn, *_ in board_entries:
            if bn in counts:
                counts[bn] += 1
        self.weights = [1.0 / (1 + counts[n]) for n in sizes]
        self.seen = set()
        self.bounds = (min(sizes) // 2, 2 * max(sizes))
        self.counts = {"no_sample": 0, "repeated": 0, "refused": 0, "out_of_range": 0,
                       "k_zero": 0, "disconnected": 0, "proposed": 0}

    checkpoint_attrs = ("seen", "counts")   # `machine.search_checkpoint`

    def diagnostics(self):
        """Counts of the draws, by why each was or was not proposed."""
        return dict(self.counts)

    def _with_cell(self, spec):
        """``spec`` with the constructor's computable cell, when asked for."""
        if not self.read_cells:
            return spec
        from machine.constructor_bounds import enrich_constructor_spec
        try:
            return enrich_constructor_spec(spec, lift_witnesses=True)
        except (Malformed, NoDerivation, ValueError, KeyError, TypeError):
            return spec

    def propose(self, budget, *, beam, rng):
        counts = self.counts
        out = []
        tries = 0
        while len(out) < budget and tries < budget * self.max_tries:
            tries += 1
            target = rng.choices(self.sizes, weights=self.weights)[0]
            spec = self.sample(rng, target)
            if spec is None:
                counts["no_sample"] += 1
                continue
            key = repr(sorted(spec.items()))
            if key in self.seen:
                counts["repeated"] += 1
                continue
            self.seen.add(key)
            try:
                result = construct(self._with_cell(spec))
            except (Malformed, NoDerivation, ValueError, IndexError, KeyError,
                    TypeError, ZeroDivisionError):
                counts["refused"] += 1
                continue
            state = result["state"]
            if not (self.bounds[0] <= state.n() <= self.bounds[1]):
                counts["out_of_range"] += 1
                continue
            if state.k() < 1:
                counts["k_zero"] += 1
                continue
            if not board_connected(state):
                counts["disconnected"] += 1
                continue
            counts["proposed"] += 1
            ledger = result.get("ledger") if self.read_cells else None
            out.append({"source": self.name, "state": state,
                        "ledger": ledger or DistanceLedger.for_constructed(state),
                        "n": state.n(), "k": state.k(),
                        "symmetry": result.get("symmetry"),
                        "provenance": {"constructor": self.constructor, "spec": spec}})
        return out


def tier_one_sources(sizes, board_entries):
    """Sources for `L-HGP`, `L-LIFTED`, `L-BALANCED`, `L-TANNER` and two-block codes."""
    return [ConstructorSource(c, sizes, board_entries) for c in TIER_ONE]


__all__ = ["ConstructorSource", "SAMPLERS", "column_weight_matrix", "nullspace",
           "quasi_cyclic", "sample_balanced", "sample_hgp", "sample_lifted",
           "sample_tanner", "sample_two_block", "tier_one_sources"]


if __name__ == "__main__":  # pragma: no cover - manual smoke run
    rng = random.Random(0)
    for name, fn in SAMPLERS.items():
        print(name, fn(rng, 144) is not None)
