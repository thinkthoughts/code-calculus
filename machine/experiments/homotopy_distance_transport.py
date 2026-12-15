#!/usr/bin/env python3
"""Exhaustive falsification checks for homotopy-equivalence distance transport.

The homotopy distance-transport design note derives a two-sector lower-bound
transport from a sparse homotopy equivalence between CSS codes (after Stock,
Rajput, Berent, Wille and Vasmer, arXiv:2612.17210v1, Thm 1 and Thm 3):

* Lemma 1: if a linear map L sends every nontrivial tau-logical of B to a
  nontrivial tau-logical of A, then d_tau(B) >= ceil(d_tau(A) / cw(L));
* Lemma 2: degree-1 homotopy data (f, g, h0, h1) supply L = f_1 for the Z
  sector and L = g_1^T for the X sector, so
  d_Z(B) >= ceil(d_Z(A) / cw(f_1)) and d_X(B) >= ceil(d_X(A) / rw(g_1)).

This script checks both statements against exact distances on small random
instances. Two generators are used:

* ``equivalence``: B is A direct-summed with contractible pieces and then
  re-based by random chain isomorphisms, so (f, g, h) is a genuine homotopy
  equivalence with known homotopy maps; the Lemma 2 identity is checked
  explicitly before the bound is tested;
* ``shrinking``: the reverse direction, B small and A = B ⊕ contractibles
  re-based, so n_A >= n_B; f is the inclusion and g the projection. This is
  the direction in which the hypothetical X-sector factor cw(f_1) fails, and
  the script also replays the reviewer's explicit counterexample to it;
* ``random-map``: A and B are independent random complexes and L is a random
  linear map; the Lemma 1 premise is decided by rank and the bound is tested
  whenever the premise holds.

Agreement is evidence that the derivations are transcribed as stated, never a
proof (AGENTS.md). Nothing here is a consumer path and no cell is admitted.

Conventions. A complex is C_2 --d2--> C_1 --d1--> C_0 with qubits C_1, X-checks
the rows of d1 and Z-checks the columns of d2, as in
`MAPPING_CONE_CONSTRUCTOR.md` §1. Then d_Z is the least weight of a
cycle of d1 that is not a boundary of d2, and d_X the least weight of a cocycle
of d2^T that is not a coboundary of d1^T; both are +inf when k = 0. A vector is
a bitmask; a linear map is the list of the images of the source basis vectors.
"""

from __future__ import annotations

import argparse
import json
import math
import random
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from machine.gf2 import in_span, rank  # noqa: E402

INF = math.inf


# --- linear algebra on column lists -----------------------------------------


def apply(cols, v):
    out = 0
    i = 0
    while v:
        if v & 1:
            out ^= cols[i]
        v >>= 1
        i += 1
    return out


def compose(a, b):
    """Matrix of a∘b (b first)."""
    return [apply(a, c) for c in b]


def transpose(cols, rows):
    """Transpose of a map with len(cols) source dims and `rows` target dims."""
    return [
        sum(((cols[j] >> i) & 1) << j for j in range(len(cols)))
        for i in range(rows)
    ]


def identity(n):
    return [1 << i for i in range(n)]


def add(a, b):
    return [x ^ y for x, y in zip(a, b)]


def popcount(v):
    return bin(v).count("1")


def col_weight(cols):
    return max((popcount(c) for c in cols), default=0)


def row_weight(cols, rows):
    return col_weight(transpose(cols, rows))


def random_invertible(n, rng):
    while True:
        cols = [rng.getrandbits(n) for _ in range(n)] if n else []
        if rank(cols) == n:
            return cols


def inverse(cols):
    n = len(cols)
    # Solve cols * x_i = e_i by Gaussian elimination on augmented rows.
    rows = transpose(cols, n)
    aug = [(rows[i], 1 << i) for i in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if (aug[r][0] >> c) & 1)
        aug[c], aug[piv] = aug[piv], aug[c]
        for r in range(n):
            if r != c and (aug[r][0] >> c) & 1:
                aug[r] = (aug[r][0] ^ aug[c][0], aug[r][1] ^ aug[c][1])
    inv_rows = [aug[i][1] for i in range(n)]
    return transpose(inv_rows, n)


def kernel(cols):
    """Basis of the kernel of the map given by `cols`."""
    n = len(cols)
    basis = {}
    for j in range(n):
        val, tag = cols[j], 1 << j
        while val:
            p = val.bit_length() - 1
            if p in basis:
                bv, bt = basis[p]
                val ^= bv
                tag ^= bt
            else:
                basis[p] = (val, tag)
                break
        else:
            yield tag


# --- complexes and distances --------------------------------------------------


class Complex:
    def __init__(self, d2, d1, c2, n, c0):
        self.d2, self.d1, self.c2, self.n, self.c0 = d2, d1, c2, n, c0
        assert all(apply(d1, apply(d2, 1 << i)) == 0 for i in range(c2))

    def k(self):
        return self.n - rank(self.d1) - rank(self.d2)

    def d_z(self):
        boundaries = list(self.d2)
        best = INF
        for x in range(1, 1 << self.n):
            w = popcount(x)
            if w >= best:
                continue
            if apply(self.d1, x) == 0 and not in_span(x, boundaries):
                best = w
        return best

    def dual(self):
        return Complex(
            transpose(self.d1, self.c0),
            transpose(self.d2, self.n),
            self.c0,
            self.n,
            self.c2,
        )

    def d_x(self):
        return self.dual().d_z()


def random_complex(c2, n, c0, rng):
    d1 = [rng.getrandbits(c0) for _ in range(n)]
    ker = list(kernel(d1))
    d2 = []
    for _ in range(c2):
        v = 0
        for b in ker:
            if rng.random() < 0.5:
                v ^= b
        d2.append(v)
    return Complex(d2, d1, c2, n, c0)


# --- Lemma 1 premise ----------------------------------------------------------


def detects_z_logicals(B, A, L):
    """L: B_1 -> A_1 maps cycles to cycles and nontrivial classes to nontrivial."""
    cyc = list(kernel(B.d1))
    for z in cyc:
        if apply(A.d1, apply(L, z)) != 0:
            return False
    # K = {z in Z_B : L z in B_A} must lie in B_B. Compute K as the kernel of
    # Z_B -> A_1 / B_A by testing span membership over the cycle basis.
    bound_a = list(A.d2)
    bound_b = list(B.d2)
    # Kernel of the composite: enumerate the cycle space (small instances).
    for mask in range(1, 1 << len(cyc)):
        z = 0
        for i, c in enumerate(cyc):
            if (mask >> i) & 1:
                z ^= c
        if in_span(apply(L, z), bound_a) and not in_span(z, bound_b):
            return False
    return True


def detects_x_logicals(B, A, M):
    """M: B^1 -> A^1 on cochains, the X-sector analogue."""
    return detects_z_logicals(B.dual(), A.dual(), M)


def bound(d_a, w):
    if d_a == INF:
        return INF
    if w == 0:
        return INF  # premise then forces k_B = 0
    return math.ceil(d_a / w)


# --- generators -----------------------------------------------------------------


def contractible_extension(A, e, ep, rng):
    """S = A ⊕ (e degree-(2,1) and ep degree-(1,0) contractible pairs), re-based
    by a random chain isomorphism P: S -> B.

    Returns B and the maps between A and B: the projection (p1, p0, p2)
    composed with P^{-1}, the inclusion (i2, i1, i0) composed with P, and the
    homotopy (H0, H1) on B with incl∘proj - I = H0 d1 + d2 H1.
    """
    c2, n, c0 = A.c2 + e, A.n + e + ep, A.c0 + ep
    # S: C_2 = A2 ⊕ F^e, C_1 = A1 ⊕ F^e ⊕ F^ep, C_0 = A0 ⊕ F^ep
    d2 = list(A.d2) + [1 << (A.n + i) for i in range(e)]
    d1 = list(A.d1) + [0] * e + [1 << (A.c0 + i) for i in range(ep)]
    S = Complex(d2, d1, c2, n, c0)
    p2 = [1 << i for i in range(A.c2)] + [0] * e
    p1 = [1 << i for i in range(A.n)] + [0] * (e + ep)
    p0 = [1 << i for i in range(A.c0)] + [0] * ep
    i2 = [1 << i for i in range(A.c2)]
    i1 = [1 << i for i in range(A.n)]
    i0 = [1 << i for i in range(A.c0)]
    # i∘p - I on S_1 kills the E part; homotopy: h0: S_0 -> S_1 maps the ep
    # target generators back to their sources, h1: S_1 -> S_2 maps the e
    # degree-1 generators back to their degree-2 sources.
    h0 = [0] * A.c0 + [1 << (A.n + e + i) for i in range(ep)]
    h1 = [0] * A.n + [1 << (A.c2 + i) for i in range(e)] + [0] * ep
    P2, P1, P0 = (random_invertible(c2, rng), random_invertible(n, rng),
                  random_invertible(c0, rng))
    Q2, Q1, Q0 = inverse(P2), inverse(P1), inverse(P0)
    B = Complex(compose(P1, compose(S.d2, Q2)), compose(P0, compose(S.d1, Q1)),
                c2, n, c0)
    proj = (compose(p2, Q2), compose(p1, Q1), compose(p0, Q0))
    incl = (compose(P2, i2), compose(P1, i1), compose(P0, i0))
    H0, H1 = compose(P1, compose(h0, Q0)), compose(P2, compose(h1, Q1))
    return B, proj, incl, (H0, H1)


def check_lemma2_data(A, B, f1, f0, g1, g2, h0, h1):
    """Assert the three Lemma 2 identities for f: B -> A, g: A -> B on B."""
    lhs = add(compose(g1, f1), identity(B.n))
    rhs = add(compose(h0, B.d1), compose(B.d2, h1)) if (h0 or h1) else [0] * B.n
    assert lhs == rhs, "homotopy identity failed"
    assert compose(A.d1, f1) == compose(f0, B.d1)
    assert compose(g1, A.d2) == compose(B.d2, g2)


def equivalence_instance(rng, max_n):
    """Growing direction: A, and B = (A ⊕ contractibles) re-based; f = proj."""
    na = rng.randint(3, max_n - 2)
    A = random_complex(rng.randint(1, 3), na, rng.randint(1, 3), rng)
    e = rng.randint(0, 1)
    ep = rng.randint(0, max(0, max_n - na - e))
    ep = min(ep, max_n - na - e)
    B, (pr2, pr1, pr0), (in2, in1, in0), (H0, H1) = contractible_extension(
        A, e, ep, rng)
    f1, f0, g1, g2 = pr1, pr0, in1, in2
    check_lemma2_data(A, B, f1, f0, g1, g2, H0, H1)
    return A, B, f1, g1


def shrinking_instance(rng, max_n):
    """Shrinking direction: B small, A = (B ⊕ contractibles) re-based, so
    n_A >= n_B. Here f = inclusion, g = projection, g f = I and h = 0. This is
    the direction of the reviewer's X-sector counterexample (§3 of the note).
    """
    nb = rng.randint(1, max_n - 1)
    B = random_complex(rng.randint(0, 3), nb, rng.randint(0, 3), rng)
    e = rng.randint(0, min(4, max_n - nb))
    ep = rng.randint(0, max_n - nb - e)
    A, (pr2, pr1, pr0), (in2, in1, in0), _ = contractible_extension(
        B, e, ep, rng)
    f1, f0, g1, g2 = in1, in0, pr1, pr2
    check_lemma2_data(A, B, f1, f0, g1, g2, None, None)
    return A, B, f1, g1


def reviewer_counterexample():
    """The X-sector counterexample to a cw(f_1) factor (a review finding).

    A: 5 qubits, A_0 = 0, d2 spans the even-weight vectors (k = 1, d_Z = 1,
    d_X = 5). B: one bare qubit. f_1 = e_1, g_1 = the all-ones row, g_1 f_1 = I.
    Returns the exact distances and both candidate X bounds.
    """
    A = Complex([0b00011, 0b00110, 0b01100, 0b11000], [0] * 5, 4, 5, 0)
    B = Complex([], [0], 0, 1, 0)
    f1, f0 = [0b00001], []
    g1, g2 = [1] * 5, [0] * 4
    check_lemma2_data(A, B, f1, f0, g1, g2, None, None)
    assert detects_x_logicals(B, A, transpose(g1, B.n))
    return {
        "k_A": A.k(), "k_B": B.k(),
        "dZ_A": A.d_z(), "dX_A": A.d_x(), "dZ_B": B.d_z(), "dX_B": B.d_x(),
        "cw_f1": col_weight(f1), "rw_g1": row_weight(g1, B.n),
        "x_bound_cw_f1": bound(A.d_x(), col_weight(f1)),
        "x_bound_rw_g1": bound(A.d_x(), row_weight(g1, B.n)),
    }


def random_map_instance(rng, max_n):
    na, nb = rng.randint(3, max_n), rng.randint(3, max_n)
    A = random_complex(rng.randint(1, 3), na, rng.randint(1, 3), rng)
    B = random_complex(rng.randint(1, 3), nb, rng.randint(1, 3), rng)
    density = rng.choice((0.15, 0.3, 0.5))
    L = [sum((rng.random() < density) << i for i in range(na)) for _ in range(nb)]
    return A, B, L


# --- driver ---------------------------------------------------------------------


def run(seed, trials, max_n):
    rng = random.Random(seed)
    report = {
        "seed": seed,
        "trials": trials,
        "max_n": max_n,
        "equivalence": {
            "tested": 0, "k_positive": 0, "z_tight": 0, "x_tight": 0,
            "violations": [],
            # Deliberately wrong rules, to show the check can fail: a Z factor
            # one smaller than cw(f_1), and the X sector with no division.
            "mutation_z_cw_minus_1": 0, "mutation_x_no_division": 0,
        },
        "shrinking": {
            "tested": 0, "k_positive": 0, "z_tight": 0, "x_tight": 0,
            "violations": [],
            # Wrong rules: the X sector priced by cw(f_1) (refuted by the
            # reviewer's counterexample), and the Z factor cw(f_1) - 1.
            "mutation_x_cw_f1": 0, "mutation_z_cw_minus_1": 0,
        },
        "random_map": {"premise_z_k_positive": 0, "premise_x_k_positive": 0,
                       "violations": []},
        "reviewer_counterexample": reviewer_counterexample(),
    }
    for t in range(trials):
        A, B, f1, g1 = equivalence_instance(rng, max_n)
        assert A.k() == B.k()
        ez = report["equivalence"]
        ez["tested"] += 1
        dza, dzb = A.d_z(), B.d_z()
        dxa, dxb = A.d_x(), B.d_x()
        lz = bound(dza, col_weight(f1))
        lx = bound(dxa, row_weight(g1, B.n))
        assert detects_z_logicals(B, A, f1)
        assert detects_x_logicals(B, A, transpose(g1, B.n))
        if dzb < lz or dxb < lx:
            ez["violations"].append({"trial": t, "dz": [dza, dzb, lz],
                                     "dx": [dxa, dxb, lx]})
        if A.k() > 0:
            ez["k_positive"] += 1
            ez["z_tight"] += int(dzb == lz)
            ez["x_tight"] += int(dxb == lx)
            ez["mutation_z_cw_minus_1"] += int(
                dzb < bound(dza, max(1, col_weight(f1) - 1)))
            ez["mutation_x_no_division"] += int(dxb < dxa)

        A, B, f1, g1 = shrinking_instance(rng, max_n)
        assert A.k() == B.k() and A.n >= B.n
        sh = report["shrinking"]
        sh["tested"] += 1
        dza, dzb = A.d_z(), B.d_z()
        dxa, dxb = A.d_x(), B.d_x()
        lz = bound(dza, col_weight(f1))
        lx = bound(dxa, row_weight(g1, B.n))
        assert detects_z_logicals(B, A, f1)
        assert detects_x_logicals(B, A, transpose(g1, B.n))
        if dzb < lz or dxb < lx:
            sh["violations"].append({"trial": t, "dz": [dza, dzb, lz],
                                     "dx": [dxa, dxb, lx]})
        if A.k() > 0:
            sh["k_positive"] += 1
            sh["z_tight"] += int(dzb == lz)
            sh["x_tight"] += int(dxb == lx)
            sh["mutation_x_cw_f1"] += int(dxb < bound(dxa, col_weight(f1)))
            sh["mutation_z_cw_minus_1"] += int(
                dzb < bound(dza, max(1, col_weight(f1) - 1)))

        A, B, L = random_map_instance(rng, max_n)
        rm = report["random_map"]
        if B.k() > 0 and detects_z_logicals(B, A, L):
            rm["premise_z_k_positive"] += 1
            dza, dzb = A.d_z(), B.d_z()
            if dzb < bound(dza, col_weight(L)):
                rm["violations"].append({"trial": t, "sector": "Z"})
        # An independent random map on cochains, B^1 -> A^1, for the X sector.
        M = [sum((rng.random() < 0.3) << i for i in range(A.n)) for _ in range(B.n)]
        if B.k() > 0 and detects_x_logicals(B, A, M):
            rm["premise_x_k_positive"] += 1
            dxa, dxb = A.d_x(), B.d_x()
            if dxb < bound(dxa, col_weight(M)):
                rm["violations"].append({"trial": t, "sector": "X"})
    return report


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--seed", type=int, default=20261211)
    ap.add_argument("--trials", type=int, default=400)
    ap.add_argument("--max-n", type=int, default=11)
    ap.add_argument("--out", type=Path)
    args = ap.parse_args(argv)
    report = run(args.seed, args.trials, args.max_n)
    text = json.dumps(report, indent=2, default=str)
    if args.out:
        args.out.write_text(text + "\n")
    eq, rm = report["equivalence"], report["random_map"]
    sh, rc = report["shrinking"], report["reviewer_counterexample"]
    print(
        f"equivalence: {eq['tested']} tested ({eq['k_positive']} with k>0), "
        f"{len(eq['violations'])} violations, tight Z {eq['z_tight']} "
        f"X {eq['x_tight']}; mutations caught: Z cw-1 "
        f"{eq['mutation_z_cw_minus_1']}, X no-division "
        f"{eq['mutation_x_no_division']}; random-map (k_B>0): premise Z "
        f"{rm['premise_z_k_positive']} X {rm['premise_x_k_positive']}, "
        f"{len(rm['violations'])} violations"
    )
    print(
        f"shrinking: {sh['tested']} tested ({sh['k_positive']} with k>0), "
        f"{len(sh['violations'])} violations, tight Z {sh['z_tight']} "
        f"X {sh['x_tight']}; mutations caught: X cw(f1) "
        f"{sh['mutation_x_cw_f1']}, Z cw-1 {sh['mutation_z_cw_minus_1']}"
    )
    print(
        f"reviewer counterexample: d_X(A) {rc['dX_A']}, d_X(B) {rc['dX_B']}, "
        f"cw(f1) bound {rc['x_bound_cw_f1']} (false), rw(g1) bound "
        f"{rc['x_bound_rw_g1']} (tight)"
    )
    bad = eq["violations"] or sh["violations"] or rm["violations"]
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
