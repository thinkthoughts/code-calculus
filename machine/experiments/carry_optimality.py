#!/usr/bin/env python3
"""Witness families for the attainment of the distance carry cells.

`spec/OPERATIONAL_SEMANTICS.md` §4.63 (2026-12-09) gives, for each endpoint of
the kernel and Gate 6 distance cells, a parametrized family of parents and a
transition whose child distance equals that endpoint, and for three
`unavailable` exact-distance cells a pair of parents with the same inputs and
different child distances. This script builds small instances of those
families, applies the transition with the state methods of `machine/state.py`
(so every applicability premise and guard is checked), and compares the parent
and child distances with the exact oracle of `machine/oracle.py`. §4.68
(2026-12-10) adds the families of the second pass: the split realization of
`E-SPLIT`, the gauging and extinction cells of `C-ADD-CHECK`, the avoidance
minimum of `E-PUNCTURE`, both prices of `E-PEEL`, the add-then-delete
composite, and a check that a single column CNOT moves a sector distance by at
most one.

This is evidence, not proof. A family counts here only when the oracle's
distances are exact (n <= 20); the attainment claims rest on the hand
derivation. The script also searches random small states for a puncture whose
child sector distance exceeds a parent sector distance of at least 2, which
§4.63 shows cannot happen; finding none falsifies nothing and proves nothing.

Usage: ``python3 machine/experiments/carry_optimality.py [--trials N]``.
"""

import argparse
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from machine.oracle import exact_distances  # noqa: E402
from machine.priced_calculus import (  # noqa: E402
    IDENTIFIERS,
    CodeState,
    Malformed,
    Row,
    commutes,
    in_span,
    support_mask,
)

INF = None  # the oracle's reading of "no logical in this sector"


# ---------------------------------------------------------------------------
# Building blocks
# ---------------------------------------------------------------------------

class Builder:
    """Accumulate qubits and typed rows, then mint one state."""

    def __init__(self):
        self.next_qubit = 0
        self.rows = []

    def qubits(self, count):
        start = self.next_qubit
        self.next_qubit += count
        return list(range(start, start + count))

    def row(self, sector, support):
        self.rows.append((sector, tuple(sorted(support))))

    def shor(self, sizes, transpose=False):
        """The generalized Shor code with blocks of the given sizes.

        Untransposed: Z rows are adjacent pairs inside a block and X rows are
        unions of adjacent blocks, so d_X = min(sizes) and d_Z = len(sizes).
        Transposed: the two sectors are exchanged. Returns the blocks and one
        minimum-weight representative of each sector's logical class.
        """
        blocks = [self.qubits(size) for size in sizes]
        inner, outer = ("X", "Z") if transpose else ("Z", "X")
        for block in blocks:
            for left, right in zip(block, block[1:]):
                self.row(inner, (left, right))
        for left, right in zip(blocks, blocks[1:]):
            self.row(outer, left + right)
        smallest = min(blocks, key=len)
        across = [block[0] for block in blocks]
        logical = {outer: smallest, inner: across}
        return {"blocks": blocks, "logical": logical}

    def state(self):
        rows = tuple(Row(IDENTIFIERS[i], sector, support)
                     for i, (sector, support) in enumerate(self.rows))
        result = CodeState(tuple(range(self.next_qubit)), rows,
                           frozenset(row.id for row in rows))
        result.validate()
        return result


def row_id(state, sector, support):
    support = tuple(sorted(support))
    for row in state.rows:
        if row.sector == sector and row.support == support:
            return row.id
    raise KeyError((sector, support))


def touching(state, sector, qubit):
    return [row.id for row in state.sector_rows(sector) if qubit in row.support]


def dist(state):
    found = exact_distances(state)
    return (found["X"], found["Z"])


def full(pair):
    finite = [value for value in pair if value is not None]
    return min(finite) if finite else None


# ---------------------------------------------------------------------------
# Brute-force prices (the consumer never computes these)
# ---------------------------------------------------------------------------

def _vectors(state):
    labels = list(state.Q)
    for bits in range(1, 1 << len(labels)):
        support = tuple(labels[i] for i in range(len(labels)) if bits >> i & 1)
        yield support, support_mask(support)


def logical_supports(state, side):
    opposite = "Z" if side == "X" else "X"
    same = [row.mask for row in state.sector_rows(side)]
    other = [row.mask for row in state.sector_rows(opposite)]
    for support, mask in _vectors(state):
        if commutes(mask, other) and not in_span(mask, same):
            yield support


def exposure_price(state, side, qubit):
    weights = [len(s) - 1 for s in logical_supports(state, side) if qubit in s]
    return min(weights) if weights else None


def deletion_prices(state, identifier):
    """(w_del, w_exp) of deleting ``identifier`` (JUDGMENT_LAYER.md §2c)."""
    row = next(r for r in state.rows if r.id == identifier)
    tau = row.sector
    rest = [r.mask for r in state.sector_rows(tau) if r.id != identifier]
    full_span = rest + [row.mask]
    w_del = w_exp = None
    for support, mask in _vectors(state):
        weight = len(support)
        if in_span(mask, full_span) and not in_span(mask, rest):
            w_del = weight if w_del is None else min(w_del, weight)
        if commutes(mask, rest) and not commutes(mask, [row.mask]):
            w_exp = weight if w_exp is None else min(w_exp, weight)
    return w_del, w_exp


# ---------------------------------------------------------------------------
# Families. Each returns a record with the parent, the child, the distances
# the derivation predicts, and the endpoint of the cell the child attains.
# ---------------------------------------------------------------------------

def _record(name, cell, parent, child, parent_pred, child_pred, note="",
            price=None):
    """``price`` is an optional (expected, thunk) pair: the price the family
    is built to realize and a brute-force computation of it."""
    return {"family": name, "cell": cell, "parent": parent, "child": child,
            "parent_pred": parent_pred, "child_pred": child_pred, "note": note,
            "price": price}


def fam_skip(x, z):
    b = Builder()
    b.shor([x] * z)
    p = b.state()
    return _record("S(x,z)", "C-SKIP: every endpoint", p, p.skip(), (x, z), (x, z))


def fam_direct_sum(x1, z1, x2, z2):
    b1 = Builder()
    b1.shor([x1] * z1)
    left = b1.state()
    b2 = Builder()
    b2.next_qubit = left.n()
    b2.shor([x2] * z2)
    rows = tuple(Row(IDENTIFIERS[len(left.rows) + i], r.sector, r.support)
                 for i, r in enumerate(b2.state().rows))
    right = CodeState(tuple(range(left.n(), b2.next_qubit)), rows,
                      frozenset(r.id for r in rows))
    child = CodeState.direct_sum(left, right)
    return _record("S(x1,z1) + S(x2,z2)", "C-DIRECT-SUM: every endpoint",
                   left, child, (x1, z1), (min(x1, x2), min(z1, z2)))


def fam_delete_frozen(x, z, tau):
    """S(x,z) + a frozen qubit g with the tau-row {g}; delete that row."""
    b = Builder()
    b.shor([x] * z)
    g = b.qubits(1)[0]
    b.row(tau, (g,))
    p = b.state()
    c = p.delete_check(row_id(p, tau, (g,)))
    return _record("S(x,z) + F_tau", "C-DELETE-CHECK unpriced: lower endpoints",
                   p, c, (x, z), (1, 1))


def fam_delete_priced(x, z, tau, p_del, p_exp):
    """S(x,z) + K: K is S(.,.) with tau-distance p_del, other p_exp, plus its
    tau-logical displayed as a row; deleting that row restores the code."""
    b = Builder()
    b.shor([x] * z)
    if tau == "Z":
        gadget = b.shor([p_exp] * p_del)   # d_X = p_exp, d_Z = p_del
    else:
        gadget = b.shor([p_del] * p_exp)   # d_X = p_del, d_Z = p_exp
    support = gadget["logical"][tau]
    b.row(tau, support)
    p = b.state()
    rid = row_id(p, tau, support)
    c = p.delete_check(rid)
    pred = {"X": min(x, p_del if tau == "X" else p_exp),
            "Z": min(z, p_del if tau == "Z" else p_exp)}
    return _record("S(x,z) + K_tau(p_del,p_exp)",
                   "C-DELETE-CHECK priced / unpriced upper endpoints", p, c,
                   (x, z), (pred["X"], pred["Z"]),
                   price=((p_del, p_exp), lambda: deletion_prices(p, rid)))


def fam_add_keep(x, z, n_big, tau):
    """S(x,z) + S(N,N); add the tau-logical of the second block."""
    b = Builder()
    b.shor([x] * z)
    big = b.shor([n_big] * n_big)
    p = b.state()
    c = p.add_check(tau, tuple(sorted(big["logical"][tau])))
    return _record("S(x,z) + S(N,N), add its logical", "C-ADD-CHECK: lower endpoints",
                   p, c, (x, z), (x, z))


def fam_add_kill(x, z, tau):
    b = Builder()
    s = b.shor([x] * z)
    p = b.state()
    c = p.add_check(tau, tuple(sorted(s["logical"][tau])))
    return _record("S(x,z), add its logical", "C-ADD-CHECK: upper endpoint +inf",
                   p, c, (x, z), (INF, INF))


def fam_strict(delta, second):
    """S(delta, delta+1) + S(second, second); add the X-logical of the first."""
    b = Builder()
    first = b.shor([delta] * (delta + 1))
    b.shor([second] * second)
    p = b.state()
    c = p.add_check("X", tuple(sorted(first["logical"]["X"])))
    return _record("S(d,d+1) + S(m,m), add x of the first",
                   "C-ADD-CHECK strict improvement: lower endpoint d+1",
                   p, c, (delta, delta + 1), (second, second))


def fam_strict_pair_other(delta, second):
    """The other parent of the witness pair: add the second block's X-logical."""
    b = Builder()
    b.shor([delta] * (delta + 1))
    other = b.shor([second] * second)
    p = b.state()
    c = p.add_check("X", tuple(sorted(other["logical"]["X"])))
    return _record("S(d,d+1) + S(m,m), add x of the second",
                   "C-ADD-CHECK: d' = d on the same inputs", p, c,
                   (delta, delta + 1), (delta, delta + 1))


def _graft_z(p, q):
    ids = touching(p, "Z", q)
    return p.graft(q, "Z", ids)


def fam_graft_keep(x, z, a, m):
    """S(x,z) + S(a,m); graft at q in the second block, spliced sector Z."""
    b = Builder()
    b.shor([x] * z)
    other = b.shor([a] * m)
    p = b.state()
    q = other["blocks"][0][1]
    c = _graft_z(p, q)
    return _record("S(x,z) + S(a,m), graft Z", "E-GRAFT: spliced lower, non-spliced upper",
                   p, c, (min(x, a), min(z, m)), (min(x, a - 1), min(z, m)))


def fam_graft_loss(a, z):
    """S(a,z); graft at q, spliced sector Z; the X-distance falls by one."""
    b = Builder()
    s = b.shor([a] * z)
    p = b.state()
    c = _graft_z(p, s["blocks"][0][1])
    return _record("S(a,z), graft Z", "E-GRAFT: non-spliced lower L-1",
                   p, c, (a, z), (a - 1, z))


def _gamma(b, b1_sizes, b2_sizes, zt):
    """Gamma(B1,B2,z) of §4.63: qubits q, T (|T| = z-1), B1, B2."""
    q = b.qubits(1)[0]
    t = b.qubits(zt - 1)
    one = b.shor(b1_sizes)
    two = b.shor(b2_sizes)
    for left, right in zip(t, t[1:]):
        b.row("X", (left, right))
    b.row("Z", [q] + t + one["logical"]["Z"])            # s1
    b.row("Z", t + two["logical"]["Z"])                  # s2
    b.row("X", [q, t[0]] + two["logical"]["X"])          # g
    return q, one, two


def fam_graft_jump(b1, b2, zt, extra=None):
    """Gamma(B1,B2,z) (+ S(extra)); graft at q, spliced sector Z."""
    b = Builder()
    q, one, two = _gamma(b, b1, b2, zt)
    dx1, dz1 = min(b1), len(b1)
    dz2 = len(b2)
    parent = (1 + dx1, min(zt, dz1, 1 + dz2))
    child = (dx1, dz1)
    if extra is not None:
        b.shor([extra[0]] * extra[1])
        parent = (min(parent[0], extra[0]), min(parent[1], extra[1]))
        child = (min(child[0], extra[0]), min(child[1], extra[1]))
    p = b.state()
    c = _graft_z(p, q)
    return _record("Gamma(B1,B2,z), graft Z", "E-GRAFT: spliced upper unbounded",
                   p, c, parent, child,
                   price=(dx1, lambda: exposure_price(p, "X", q)))


def fam_graft_priced(x, z, price, m):
    """S(x,z) + S(price+1, m); graft Z in the second: w_expose,X = price."""
    b = Builder()
    b.shor([x] * z)
    other = b.shor([price + 1] * m)
    p = b.state()
    q = other["blocks"][0][1]
    c = _graft_z(p, q)
    return _record("S(x,z) + S(p+1,m), graft Z", "E-GRAFT priced: non-spliced endpoints",
                   p, c, (min(x, price + 1), min(z, m)), (min(x, price), min(z, m)),
                   price=(price, lambda: exposure_price(p, "X", q)))


def _peel_x(p, q):
    ids = touching(p, "X", q)
    assert len(ids) == 1
    return p.peel(q, "X", ids[0])


def fam_peel_keep(x, z, n_big):
    """S(x,z) + S(N,N); peel the first qubit of the second code, sector X."""
    b = Builder()
    b.shor([x] * z)
    big = b.shor([n_big] * n_big)
    p = b.state()
    c = _peel_x(p, big["blocks"][0][0])
    return _record("S(x,z) + S(N,N), peel X", "E-PEEL: selected lower, opposite upper",
                   p, c, (x, z), (x, min(z, n_big - 1)))


def fam_peel_jump(x, n_big, blocks, extra=None):
    """Shor(x, N, ..., N) (+ S(extra)); peel q in the small block, sector X."""
    b = Builder()
    g = b.shor([x] + [n_big] * (blocks - 1))
    parent, child = (x, blocks), (n_big, blocks - 1)
    if extra is not None:
        b.shor([extra[0]] * extra[1])
        parent = (min(parent[0], extra[0]), min(parent[1], extra[1]))
        child = (min(child[0], extra[0]), min(child[1], extra[1]))
    p = b.state()
    c = _peel_x(p, g["blocks"][0][0])
    return _record("Shor(x,N,...), peel X", "E-PEEL: selected upper unbounded, opposite lower L-1",
                   p, c, parent, child)


def fam_peel_priced(x, d, price, blocks):
    """S(x,d) + T(price+1, blocks): T transposed, peel X at a block end."""
    b = Builder()
    b.shor([x] * d)
    t = b.shor([price + 1] * blocks, transpose=True)
    p = b.state()
    q = t["blocks"][0][0]
    c = _peel_x(p, q)
    return _record("S(x,d) + T(p+1,b), peel X", "E-PEEL priced: opposite endpoints",
                   p, c, (min(x, blocks), min(d, price + 1)),
                   (min(x, blocks), min(d, price)),
                   price=(price, lambda: exposure_price(p, "Z", q)))


def fam_peel_in_span(x, z):
    """S(x,z) + a frozen qubit g with X-row {g}; e_g lies in the X-span."""
    b = Builder()
    b.shor([x] * z)
    g = b.qubits(1)[0]
    b.row("X", (g,))
    p = b.state()
    c = p.peel(g, "X", row_id(p, "X", (g,)))
    return _record("S(x,z) + F_X, peel", "E-PEEL with e_q in S_tau: every endpoint",
                   p, c, (x, z), (x, z))


def fam_puncture_frozen(x, z):
    b = Builder()
    b.shor([x] * z)
    g = b.qubits(1)[0]
    b.row("Z", (g,))
    p = b.state()
    return _record("S(x,z) + F_Z, puncture g", "E-PUNCTURE: carried upper (proposed)",
                   p, p.puncture(g), (x, z), (x, z))


def fam_puncture_hole(x, z, h, m):
    """S(x,z) + P(h,m): S(h,m) with q and the rows x+e_q, z+e_q."""
    b = Builder()
    b.shor([x] * z)
    inner = b.shor([h] * m)
    q = b.qubits(1)[0]
    b.row("X", inner["logical"]["X"] + [q])
    b.row("Z", inner["logical"]["Z"] + [q])
    p = b.state()
    return _record("S(x,z) + P(h,m), puncture q", "E-PUNCTURE: lower endpoints",
                   p, p.puncture(q), (x, z), (min(x, h), min(z, m)))


def fam_puncture_jump(n_big, z_extra):
    """J(N) + S(N', z): J is S(N,N) with q and the X-row x+e_q."""
    b = Builder()
    big = b.shor([n_big] * n_big)
    q = b.qubits(1)[0]
    b.row("X", big["logical"]["X"] + [q])
    b.shor([n_big] * z_extra)
    p = b.state()
    return _record("J(N) + S(N,z), puncture q", "E-PUNCTURE: upper unbounded when L = 1",
                   p, p.puncture(q), (1, min(n_big + 1, z_extra)),
                   (n_big, min(n_big, z_extra)))


def fam_extend_floor(x, z):
    b = Builder()
    b.shor([x] * z)
    p = b.state()
    return _record("S(x,z), extend by a free qubit", "E-EXTEND: lower endpoints",
                   p, p.extend_code([p.n()], []), (x, z), (1, 1))


def fam_extend_kill(x, z):
    b = Builder()
    s = b.shor([x] * z)
    p = b.state()
    d = p.n()
    c = p.extend_code([d], [("Z", (d,)), ("Z", tuple(sorted(s["logical"]["Z"])))])
    return _record("S(x,z), extend and kill", "E-EXTEND: upper endpoint +inf",
                   p, c, (x, z), (INF, INF))


def fam_extend_loss(x, z, lowered, m):
    """Extend S(x,z) by the qubits and rows of S(lowered, m)."""
    b = Builder()
    b.shor([x] * z)
    p = b.state()
    blk = Builder()
    blk.next_qubit = p.n()
    blk.shor([lowered] * m)
    new = list(range(p.n(), blk.next_qubit))
    c = p.extend_code(new, [(s, sup) for s, sup in blk.rows])
    return _record("S(x,z), extend by S(l,m)", "E-EXTEND loss: lower endpoint L - loss",
                   p, c, (x, z), (min(x, lowered), min(z, m)))


def fam_hadamard_split(t_pair, r_pair):
    """C_T + C_R with T the first summand; child (min(dZ_T,dX_R), min(dX_T,dZ_R))."""
    b = Builder()
    b.shor([t_pair[0]] * t_pair[1])
    split = b.next_qubit
    b.shor([r_pair[0]] * r_pair[1])
    p = b.state()
    c = p.local_hadamard(list(range(split)))
    return _record("S(T) + S(R), hadamard on T", "E-LOCAL-HADAMARD split subset",
                   p, c, (min(t_pair[0], r_pair[0]), min(t_pair[1], r_pair[1])),
                   (min(t_pair[1], r_pair[0]), min(t_pair[0], r_pair[1])))


def fam_hadamard_swap(x, z):
    b = Builder()
    b.shor([x] * z)
    p = b.state()
    return _record("S(x,z), hadamard on Q", "E-LOCAL-HADAMARD T = Q", p,
                   p.local_hadamard(list(p.Q)), (x, z), (z, x))


def fam_rebase(x, z):
    b = Builder()
    b.shor([x] * z)
    p = b.state()
    m = len(p.sector_rows("Z"))
    matrix = [[1 if (j == i or j == i + 1) else 0 for j in range(m)] for i in range(m)]
    return _record("S(x,z), rebase Z", "P-REBASE: every endpoint", p,
                   p.rebase("Z", matrix), (x, z), (x, z))


def _glue_factor(offset, ident_offset, sizes_list):
    b = Builder()
    b.next_qubit = offset
    parts = [b.shor(sizes) for sizes in sizes_list]
    rows = tuple(Row(IDENTIFIERS[ident_offset + i], s, sup)
                 for i, (s, sup) in enumerate(b.rows))
    state = CodeState(tuple(range(offset, b.next_qubit)), rows,
                      frozenset(r.id for r in rows))
    state.validate()
    return state, parts


def fam_glue_lower(a_pair, b_pair, n_big):
    """A = S(a) + S(N,N), B = S(b) + S(N,N); one Z seam joining the two S(N,N)."""
    left, lparts = _glue_factor(0, 0, [[a_pair[0]] * a_pair[1], [n_big] * n_big])
    right, rparts = _glue_factor(left.n(), len(left.rows),
                                 [[b_pair[0]] * b_pair[1], [n_big] * n_big])
    seam = ("Z", tuple(sorted(lparts[1]["logical"]["Z"] + rparts[1]["logical"]["Z"])))
    child = left.glue(right, seam_checks=[seam])
    return _record("S(a)+S(N,N) glue S(b)+S(N,N)", "E-GLUE: lower endpoints",
                   left, child, (a_pair[0], a_pair[1]),
                   (min(a_pair[0], b_pair[0], n_big), min(a_pair[1], b_pair[1], n_big)),
                   note=json.dumps({"right": list(dist(right))}))


def fam_glue_kill(a_pair, b_pair):
    left, lparts = _glue_factor(0, 0, [[a_pair[0]] * a_pair[1]])
    right, rparts = _glue_factor(left.n(), len(left.rows), [[b_pair[0]] * b_pair[1]])
    seams = [("Z", tuple(sorted(lparts[0]["logical"]["Z"] + rparts[0]["logical"]["Z"]))),
             ("X", tuple(sorted(lparts[0]["logical"]["X"] + rparts[0]["logical"]["X"])))]
    child = left.glue(right, seam_checks=seams)
    return _record("S(a) glue S(b), kill both", "E-GLUE: upper endpoints +inf",
                   left, child, a_pair, (INF, INF))


# ---------------------------------------------------------------------------
# Second pass (§4.68, 2026-12-10)
# ---------------------------------------------------------------------------

def _k_gadget(b, tau, p, e):
    """K_tau(p,e): the Shor code with d_tau = p and the other distance e,
    with a least-weight tau-logical displayed as one more row."""
    if tau == "Z":
        code = b.shor([e] * p)
    else:
        code = b.shor([p] * e)
    support = tuple(sorted(code["logical"][tau]))
    b.row(tau, support)
    return code, (tau, support)


def fam_split(t, a, b_pair, n_big):
    """Lemma 18: parent distances t, restriction displays a and b.

    Block A holds K_X(a_X,N) + K_Z(a_Z,N), block B the same with b, and the
    summands S(t_X,N) and S(N,t_Z) sit in the block holding each sector's
    minimum. The split cuts at block A and deletes the four gadget rows."""
    b = Builder()
    extras = []
    start = b.next_qubit
    _, r = _k_gadget(b, "X", a[0], n_big); extras.append(r)
    _, r = _k_gadget(b, "Z", a[1], n_big); extras.append(r)
    if a[0] <= b_pair[0]:
        b.shor([t[0]] * n_big)
    if a[1] <= b_pair[1]:
        b.shor([n_big] * t[1])
    block_a = list(range(start, b.next_qubit))
    _, r = _k_gadget(b, "X", b_pair[0], n_big); extras.append(r)
    _, r = _k_gadget(b, "Z", b_pair[1], n_big); extras.append(r)
    if a[0] > b_pair[0]:
        b.shor([t[0]] * n_big)
    if a[1] > b_pair[1]:
        b.shor([n_big] * t[1])
    p = b.state()
    cut = [row_id(p, sector, support) for sector, support in extras]
    c = p.split(block_a, cut)
    return _record("split realization (t; a, b)", "E-SPLIT priced: every endpoint",
                   p, c, tuple(t),
                   (min(a[0], b_pair[0]), min(a[1], b_pair[1])))


def fam_gauging(c_pair, p_pair, tau):
    """S(c) + S(p); add the tau-logical of S(p). The child is S(c)'s
    distances, which the gauging hypothesis asserts exactly."""
    b = Builder()
    b.shor([c_pair[0]] * c_pair[1])
    second = b.shor([p_pair[0]] * p_pair[1])
    p = b.state()
    c = p.add_check(tau, tuple(sorted(second["logical"][tau])))
    return _record("S(c) + S(p), gauge S(p)", "C-ADD-CHECK gauging: child pinned at w",
                   p, c, (min(c_pair[0], p_pair[0]), min(c_pair[1], p_pair[1])),
                   tuple(c_pair))


def fam_extinction(a_pair, b_pair):
    """S(a) + S(b); add the X-logical of S(a), which leaves S(b)."""
    b = Builder()
    first = b.shor([a_pair[0]] * a_pair[1])
    b.shor([b_pair[0]] * b_pair[1])
    p = b.state()
    c = p.add_check("X", tuple(sorted(first["logical"]["X"])))
    return _record("S(a) + S(b), extinguish S(a)", "C-ADD-CHECK direct-sum extinction",
                   p, c, (min(a_pair[0], b_pair[0]), min(a_pair[1], b_pair[1])),
                   tuple(b_pair))


def avoidance_minimum(state, side, qubit):
    weights = [len(s) for s in logical_supports(state, side) if qubit not in s]
    return min(weights) if weights else None


def fam_puncture_avoid_low(x, w, blocks, z, n_big):
    """E(x,w,b) + S(N,z): Shor(x,w,...,w) with one more qubit p, p added to
    the X-row B1+B2, and the Z-row {p,q} for q the first qubit of B1.
    Puncturing q exposes e_p (hole price 1), and the avoidance minimum is w."""
    b = Builder()
    g = b.shor([x] + [w] * (blocks - 1))
    extra = b.qubits(1)[0]
    q = g["blocks"][0][0]
    b.rows = [(sector, tuple(sorted(support + (extra,))))
              if sector == "X" and q in support else (sector, support)
              for sector, support in b.rows]
    b.row("Z", (q, extra))
    b.shor([n_big] * z)
    p = b.state()
    c = p.puncture(q)
    return _record("E(x,w,b) + S(N,z), puncture q",
                   "E-PUNCTURE avoidance minimum alone: lower endpoint",
                   p, c, (min(x + 1, w), min(blocks, z)), (1, 1),
                   price=(w, lambda: avoidance_minimum(p, "X", q)))


def fam_peel_both_prices(w, blocks, z, n_big):
    """Shor(1,w,...,w) + S(N,z): peel the one-qubit block, sector X. The
    avoidance minimum is w and the exposure price blocks - 1."""
    b = Builder()
    g = b.shor([1] + [w] * (blocks - 1))
    b.shor([n_big] * z)
    p = b.state()
    q = g["blocks"][0][0]
    c = _peel_x(p, q)
    return _record("Shor(1,w,...) + S(N,z), peel X", "E-PEEL both prices: full distance",
                   p, c, (1, min(blocks, z)), (min(w, n_big), min(blocks - 1, z)),
                   price=((w, blocks - 1),
                          lambda: (avoidance_minimum(p, "X", q),
                                   exposure_price(p, "Z", q))))


def single_cnot_moves(sizes, blocks):
    """Every single column CNOT on Shor(sizes^blocks) moves each sector
    distance by at most one (§4.68, Proposition 22)."""
    b = Builder()
    b.shor([sizes] * blocks)
    p = b.state()
    n = p.n()
    before = dist(p)
    worst = 0
    for a in range(n):
        for t in range(n):
            if a == t:
                continue
            U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            U[a][t] = 1
            after = dist(p.cnot_swap(U))
            for i in range(2):
                worst = max(worst, abs(after[i] - before[i]))
    return {"code": [sizes, blocks], "distances": list(before), "max_move": worst}


def fam_sequence_add_delete(x, z, n_big):
    """S(x,z) + S(N,N): add the Z-logical of the second summand, then delete
    it. The composite returns the parent's display."""
    b = Builder()
    b.shor([x] * z)
    big = b.shor([n_big] * n_big)
    p = b.state()
    support = tuple(sorted(big["logical"]["Z"]))
    mid = p.add_check("Z", support)
    c = mid.delete_check(row_id(mid, "Z", support))
    return _record("add then delete", "C-SEQUENCE: composite of step cells",
                   p, c, (x, z), (x, z))




FAMILIES = [
    lambda: fam_skip(2, 3),
    lambda: fam_direct_sum(2, 3, 3, 2),
    lambda: fam_delete_frozen(3, 2, "Z"),
    lambda: fam_delete_frozen(2, 3, "X"),
    lambda: fam_delete_priced(3, 2, "Z", 2, 3),
    lambda: fam_delete_priced(2, 3, "X", 1, 2),
    lambda: fam_delete_priced(2, 2, "Z", 3, 3),
    lambda: fam_add_keep(2, 3, 3, "Z"),
    lambda: fam_add_kill(3, 2, "X"),
    lambda: fam_strict(2, 3),
    lambda: fam_strict_pair_other(2, 3),
    lambda: fam_graft_keep(2, 3, 4, 3),
    lambda: fam_graft_loss(4, 3),
    lambda: fam_graft_jump([2, 2, 2], [2, 2], 2),
    lambda: fam_graft_jump([2, 2, 2, 2], [2, 2], 2),
    lambda: fam_graft_jump([2, 2, 2], [2, 2], 3),
    lambda: fam_graft_jump([2] * 6, [2, 2], 2),
    lambda: fam_graft_jump([2, 2, 2, 2], [2, 2], 2, extra=(3, 2)),
    lambda: fam_graft_priced(2, 2, 3, 2),
    lambda: fam_graft_priced(3, 2, 2, 3),
    lambda: fam_peel_keep(2, 2, 3),
    lambda: fam_peel_jump(2, 4, 3),
    lambda: fam_peel_jump(3, 4, 3),
    lambda: fam_peel_jump(2, 7, 2),
    lambda: fam_peel_jump(2, 3, 3, extra=(3, 3)),
    lambda: fam_peel_priced(2, 2, 3, 2),
    lambda: fam_peel_priced(2, 3, 1, 2),
    lambda: fam_peel_in_span(2, 3),
    lambda: fam_puncture_frozen(3, 2),
    lambda: fam_puncture_hole(3, 3, 1, 1),
    lambda: fam_puncture_hole(3, 3, 2, 3),
    lambda: fam_puncture_jump(3, 2),
    lambda: fam_extend_floor(2, 3),
    lambda: fam_extend_kill(3, 2),
    lambda: fam_extend_loss(3, 3, 2, 4),
    lambda: fam_hadamard_swap(2, 3),
    lambda: fam_hadamard_split((2, 3), (3, 2)),
    lambda: fam_hadamard_split((2, 4), (4, 2)),
    lambda: fam_rebase(3, 3),
    lambda: fam_glue_lower((2, 2), (3, 1), 2),
    lambda: fam_glue_kill((2, 3), (3, 2)),
    lambda: fam_split((2, 2), (1, 2), (2, 1), 2),
    lambda: fam_split((1, 2), (1, 1), (2, 2), 2),
    lambda: fam_gauging((3, 2), (1, 1), "X"),
    lambda: fam_gauging((2, 3), (1, 2), "Z"),
    lambda: fam_extinction((1, 2), (2, 2)),
    lambda: fam_extinction((2, 1), (2, 3)),
    lambda: fam_puncture_avoid_low(1, 3, 3, 2, 3),
    lambda: fam_puncture_avoid_low(2, 3, 2, 2, 3),
    lambda: fam_peel_both_prices(3, 3, 2, 3),
    lambda: fam_peel_both_prices(2, 4, 3, 3),
    lambda: fam_sequence_add_delete(2, 3, 3),
]


# Witness pairs for three `unavailable` exact-distance cells: the two parents
# have the same exact sector distances (so they satisfy the same inputs, the
# exact intervals) and the same command shape, and their children differ.
PAIRS = [
    ("C-DELETE-CHECK unpriced, exact value",
     lambda: fam_delete_frozen(3, 3, "Z"),
     lambda: fam_delete_priced(3, 3, "Z", 3, 3)),
    ("C-ADD-CHECK, strict improvement without the enumeration",
     lambda: fam_strict(2, 3),
     lambda: fam_strict_pair_other(2, 3)),
    ("E-PUNCTURE unpriced, exact value",
     lambda: fam_puncture_frozen(3, 3),
     lambda: fam_puncture_hole(3, 3, 1, 1)),
]


def check_pair(name, first, second):
    a, b = first(), second()
    pa, pb = dist(a["parent"]), dist(b["parent"])
    ca, cb = dist(a["child"]), dist(b["child"])
    return {"cell": name, "parents": [list(pa), list(pb)],
            "children": [list(ca), list(cb)],
            "ok": pa == pb and full(ca) != full(cb)}


def closure_projection_check(top=6):
    """Compare the §8.8 closure with the exact projection of the meet relation.

    For every triple of intervals with endpoints in 1..top (``None`` = +inf at
    the upper end), the exact projection of {(x, z) : x in I_X, z in I_Z,
    min(x, z) in I_d} onto x is computed by enumeration. The sector pairs are
    realized by the codes S(x, z), so every point of the set is a state. The
    check counts triples where the §8.8 closure leaves a sector upper endpoint
    above the projection, and whether the clause T3 (lower U_X to U_d when
    L_Z > U_d, and symmetrically; admitted to §8.8 on 2026-12-11) closes
    every such gap. The closure compared here is the one without that clause.
    """
    values = list(range(1, top + 1))
    uppers = values + [None]
    cap = top + 2

    def members(lo, hi):
        return range(lo, (cap if hi is None else hi) + 1)

    gaps = closed_by_proposal = 0
    example = None
    for lx in values:
        for ux in uppers:
            if ux is not None and ux < lx:
                continue
            for lz in values:
                for uz in uppers:
                    if uz is not None and uz < lz:
                        continue
                    for ld in values:
                        for ud in uppers:
                            if ud is not None and ud < ld:
                                continue
                            points = [(x, z) for x in members(lx, ux) for z in members(lz, uz)
                                      if ld <= min(x, z) <= (cap if ud is None else ud)]
                            if not points:
                                continue
                            # §8.8 closure.
                            cl_ld = max(ld, min(lx, lz))
                            cl_ux = ux
                            cl_ud = ud if ux is None and uz is None else min(
                                v for v in (ud, ux, uz) if v is not None)
                            best_ux = max(x for x, _ in points)
                            cur = cap if cl_ux is None else cl_ux
                            if cur > best_ux and not (cl_ux is None and best_ux == cap):
                                gaps += 1
                                prop = cur
                                if cl_ud is not None and lz > cl_ud:
                                    prop = min(prop, cl_ud)
                                if prop == best_ux:
                                    closed_by_proposal += 1
                                if example is None:
                                    example = {"I_X": [lx, ux], "I_Z": [lz, uz],
                                               "I_d": [cl_ld, cl_ud],
                                               "best_U_X": best_ux}
    return {"gaps": gaps, "closed_by_proposal": closed_by_proposal,
            "example": example}


def check_record(record):
    parent = dist(record["parent"])
    child = dist(record["child"])
    price_ok = True
    price = None
    if record["price"] is not None:
        expected, thunk = record["price"]
        computed = thunk()
        price = {"expected": expected, "computed": computed}
        price_ok = computed == expected
    return {
        "family": record["family"],
        "cell": record["cell"],
        "n_parent": record["parent"].n(),
        "n_child": record["child"].n(),
        "parent": list(parent),
        "child": list(child),
        "parent_pred": list(record["parent_pred"]),
        "child_pred": list(record["child_pred"]),
        "price": price,
        "ok": (parent == tuple(record["parent_pred"])
               and child == tuple(record["child_pred"]) and price_ok),
        "note": record["note"],
    }


# ---------------------------------------------------------------------------
# Random search: a puncture never raises a sector distance of at least two
# ---------------------------------------------------------------------------

def random_css(rng, n, mx, mz):
    """A random well-formed CSS state on n qubits, or None."""
    x_masks = []
    for _ in range(50):
        if len(x_masks) == mx:
            break
        mask = rng.randrange(1, 1 << n)
        if not in_span(mask, x_masks):
            x_masks.append(mask)
    z_masks = []
    for _ in range(400):
        if len(z_masks) == mz:
            break
        mask = rng.randrange(1, 1 << n)
        if commutes(mask, x_masks) and not in_span(mask, z_masks):
            z_masks.append(mask)
    rows = []
    for sector, masks in (("X", x_masks), ("Z", z_masks)):
        for mask in masks:
            rows.append((sector, tuple(q for q in range(n) if mask >> q & 1)))
    result = CodeState(tuple(range(n)),
                       tuple(Row(IDENTIFIERS[i], s, sup) for i, (s, sup) in enumerate(rows)),
                       frozenset(IDENTIFIERS[i] for i in range(len(rows))))
    try:
        result.validate()
    except Malformed:
        return None
    return result


def puncture_search(trials, seed=908):
    rng = random.Random(seed)
    examined = violations = 0
    raised_from_one = 0
    for _ in range(trials):
        n = rng.randint(3, 8)
        state = random_css(rng, n, rng.randint(0, n - 1), rng.randint(0, n - 1))
        if state is None or state.k() == 0:
            continue
        parent = dist(state)
        for q in state.Q:
            child = dist(state.puncture(q))
            examined += 1
            for i in (0, 1):
                if parent[i] is not None and parent[i] >= 2:
                    if child[i] is None or child[i] > parent[i]:
                        violations += 1
                if parent[i] == 1 and child[i] is not None and child[i] > 1:
                    raised_from_one += 1
    return {"punctures": examined, "violations": violations,
            "raised_from_one": raised_from_one}


def run(trials=300):
    results = [check_record(build()) for build in FAMILIES]
    pairs = [check_pair(*entry) for entry in PAIRS]
    return {"families": results,
            "pairs": pairs,
            "all_ok": all(r["ok"] for r in results) and all(r["ok"] for r in pairs),
            "closure": closure_projection_check(),
            "puncture_search": puncture_search(trials)}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--trials", type=int, default=300)
    args = parser.parse_args(argv)
    report = run(args.trials)
    print(json.dumps(report, indent=2))
    return 0 if report["all_ok"] and report["puncture_search"]["violations"] == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
