"""Usefulness examples for the subset-relative proposal.

Evidence only; nothing here is admitted
(the subset-relative distance proposal, §12). The survey answered the
usefulness question the first 2026-12-09 decision asked; the second
2026-12-09 decision lets the properties be.

Over F_2 a CSS-like entanglement-assisted code is fixed by two row spaces,
``A = row(H_X)`` and ``B = row(H_Z)`` on ``n`` transmitted qubits; ordinary CSS
is the case ``A <= B^perp``. With ``c = dim A - dim(A & B^perp)``:

- ``k = n - dim A - dim B + c``;
- ``d_X|_T = min wt(B^perp minus A)`` and ``d_Z|_T = min wt(A^perp minus B)``
  (an X-error on ``T`` is undetected iff it is in ``B^perp`` and harmless iff
  ``(e, 0)`` is in the extended X-span, i.e. ``e`` in ``A & B^perp``).

`extended_state` builds the CSS state on ``T + B`` that the subset-relative
cells read (rank factorization, the source's Lemma 3 and Eq. (6)); it is a
helper, not a constructor: ``X-EAQLRC`` is not admitted.

Run: ``python3 machine/experiments/subset_relative_examples.py --max-n 6
--out machine/experiments/subset_relative_examples.json`` (about 70 s).
"""

import argparse
import itertools
import json
import os
import sys
import time

if __package__ in (None, ""):
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(
        os.path.abspath(__file__)))))

from machine.gf2 import in_span
from machine.state import CodeState, Row
from machine.experiments.subset_relative import recoverable_from


# -- subspaces of F_2^n, as frozensets of integer vectors ----------------------

def all_subspaces(n):
    """Every subspace of F_2^n, as a frozenset of its vectors."""
    seen = {frozenset({0})}
    frontier = [frozenset({0})]
    while frontier:
        nxt = []
        for space in frontier:
            for v in range(1, 1 << n):
                if v in space:
                    continue
                grown = frozenset(space | {s ^ v for s in space})
                if grown not in seen:
                    seen.add(grown)
                    nxt.append(grown)
        frontier = nxt
    return sorted(seen, key=lambda s: (len(s), sorted(s)))


def dim(space):
    return len(space).bit_length() - 1


def perp(space, n):
    return frozenset(v for v in range(1 << n)
                     if all((v & s).bit_count() % 2 == 0 for s in space))


def basis_of(space):
    out = []
    for v in sorted(space):
        if v and not in_span(v, out):
            out.append(v)
    return out


def min_weight(vectors):
    weights = [v.bit_count() for v in vectors]
    return min(weights) if weights else None


def ea_parameters(a, b, n, perps):
    """``(k, c, d_X|_T, d_Z|_T)`` of the pair of row spaces; None entries = +inf."""
    a_perp, b_perp = perps[a], perps[b]
    c = dim(a) - dim(a & b_perp)
    k = n - dim(a) - dim(b) + c
    return k, c, min_weight(b_perp - a), min_weight(a_perp - b)


def _dmin(dx, dz):
    vals = [d for d in (dx, dz) if d is not None]
    return min(vals) if vals else None


# -- the extended state --------------------------------------------------------

def extended_state(x_basis, z_basis, n):
    """The CSS state on ``n + c`` qubits with rows ``[H_X | F_X]``, ``[H_Z | F_Z]``.

    ``x_basis`` and ``z_basis`` are independent rows (integers over ``n`` bits).
    ``F_X`` is a column basis of ``M = H_X H_Z^T`` and ``F_Z`` the coordinates of
    every column of ``M`` in it. Returns ``(state, register)``.
    """
    m = [[(x & z).bit_count() % 2 for z in z_basis] for x in x_basis]
    columns = [sum(m[i][j] << i for i in range(len(x_basis))) for j in range(len(z_basis))]
    chosen = []
    for j, column in enumerate(columns):
        if column and not in_span(column, [columns[t] for t in chosen]):
            chosen.append(j)
    c = len(chosen)
    coords = []
    for column in columns:
        for coeffs in itertools.product((0, 1), repeat=c):
            value = 0
            for t, j in zip(coeffs, chosen):
                if t:
                    value ^= columns[j]
            if value == column:
                coords.append(coeffs)
                break
    bits = lambda v: [q for q in range(n) if v >> q & 1]
    rows = [Row("a%d" % (i + 1), "X",
                tuple(bits(x) + [n + t for t, j in enumerate(chosen) if m[i][j]]))
            for i, x in enumerate(x_basis)]
    rows += [Row("b%d" % (j + 1), "Z",
                 tuple(bits(z) + [n + t for t in range(c) if coords[j][t]]))
             for j, z in enumerate(z_basis)]
    state = CodeState(tuple(range(n + c)), tuple(rows), frozenset(r.id for r in rows))
    state.validate()
    return state, frozenset(range(n, n + c))


def ordinary_distance(state):
    """Exhaustive ``(d_X, d_Z)`` of a small state, counting every qubit."""
    out = []
    for side, opposite in (("X", "Z"), ("Z", "X")):
        checks = [r.mask for r in state.sector_rows(opposite)]
        span = [r.mask for r in state.sector_rows(side)]
        best = None
        for v in range(1, 1 << state.n()):
            if best is not None and v.bit_count() >= best:
                continue
            if all((v & c).bit_count() % 2 == 0 for c in checks) and not in_span(v, span):
                best = v.bit_count()
        out.append(best)
    return tuple(out)


def least_recovery_sets(state, register, *, read_register=True):
    """Per transmitted qubit, the least recovery set of proposal §6.

    With ``read_register=False`` the register is treated as unreadable: the
    two stabilizers must also vanish on it, which is tested by moving the
    register into the forbidden set (a state on the same rows with ``B`` read
    as transmitted but never allowed). Returns ``{qubit: size}``; a qubit with
    no set at all maps to None.
    """
    transmitted = sorted(set(state.Q) - set(register))
    out = {}
    for qubit in transmitted:
        others = [q for q in transmitted if q != qubit]
        out[qubit] = None
        for size in range(len(others) + 1):
            for recovery in itertools.combinations(others, size):
                if read_register:
                    ok = recoverable_from(state, register, qubit, recovery)
                else:
                    ok = recoverable_from(state, (), qubit, recovery)
                if ok:
                    out[qubit] = size
                    break
            if out[qubit] is not None:
                break
    return out


def _locality(sets):
    vals = list(sets.values())
    return None if any(v is None for v in vals) else max(vals)


# -- the survey ----------------------------------------------------------------

def _singleton_like_slack(n, k, c, d, locality):
    """Slack in the source's Theorem 4, ``2d <= n + c - k - 2 ceil(k/l) + 4``.

    Negative slack would refute the bound or the cells; None when ``l`` is
    unknown or zero.
    """
    if not locality:
        return None
    return n + c - k - 2 * (-(-k // locality)) + 4 - 2 * d


def survey(max_n):
    """Best ``d|_T`` per ``(n, k, c)`` against the best ordinary CSS ``d`` per
    ``(n, k)``, both by exhaustive enumeration of the row-space pairs."""
    rows = []
    for n in range(2, max_n + 1):
        started = time.monotonic()
        spaces = all_subspaces(n)
        perps = {s: perp(s, n) for s in spaces}
        best_css = {}
        best_ea = {}
        pairs = gaps = 0
        for a in spaces:
            for b in spaces:
                k, c, dx, dz = ea_parameters(a, b, n, perps)
                d = _dmin(dx, dz)
                if k < 1 or d is None:
                    continue
                pairs += 1
                if c == 0:
                    best_css[k] = max(best_css.get(k, 0), d)
                entry = best_ea.get((k, c))
                if entry is None or d > entry["d"]:
                    best_ea[(k, c)] = {"d": d, "a": a, "b": b}
        for (k, c) in sorted(best_ea):
            entry = best_ea[(k, c)]
            state, register = extended_state(basis_of(entry["a"]), basis_of(entry["b"]), n)
            ordinary = _dmin(*ordinary_distance(state))
            with_b = _locality(least_recovery_sets(state, register))
            without_b = _locality(least_recovery_sets(state, register, read_register=False))
            rows.append({
                "n": n, "k": k, "c": c, "best_css_d": best_css.get(k),
                "d_T": entry["d"], "ordinary_d_of_extended_state": ordinary,
                "locality_reading_B": with_b, "locality_not_reading_B": without_b,
                "singleton_like_slack": _singleton_like_slack(n, k, c, entry["d"], with_b),
                "x_rows": [bin(v)[2:].zfill(n)[::-1] for v in basis_of(entry["a"])],
                "z_rows": [bin(v)[2:].zfill(n)[::-1] for v in basis_of(entry["b"])],
            })
        rows.append({"n": n, "pairs_with_k_ge_1": pairs,
                     "seconds": round(time.monotonic() - started, 1)})
    return rows


def frontier(max_n):
    """Over every pair with ``k >= 1`` and ``d|_T >= 2``: the least certified
    recovery locality per ``(n, k, d|_T, c)``, and how often the ordinary
    distance of the extended state takes each value when ``c >= 1``.

    A certified locality is the least accepted certificate of proposal §6, an
    upper endpoint; comparing two of them compares upper endpoints only.
    """
    out = []
    for n in range(2, max_n + 1):
        spaces = all_subspaces(n)
        perps = {s: perp(s, n) for s in spaces}
        ordinary = {}
        least = {}
        for a in spaces:
            for b in spaces:
                k, c, dx, dz = ea_parameters(a, b, n, perps)
                d = _dmin(dx, dz)
                if k < 1 or d is None or d < 2:
                    continue
                state, register = extended_state(basis_of(a), basis_of(b), n)
                if c >= 1:
                    od = _dmin(*ordinary_distance(state))
                    ordinary[od] = ordinary.get(od, 0) + 1
                loc = _locality(least_recovery_sets(state, register))
                key = (k, d, c)
                if loc is not None and (key not in least or loc < least[key]):
                    least[key] = loc
        out.append({"n": n,
                    "ordinary_d_of_extended_states_with_c_ge_1":
                        {str(d): m for d, m in sorted(ordinary.items())},
                    "least_certified_locality": [
                        {"k": k, "d_T": d, "c": c, "locality": loc,
                         "singleton_like_slack": _singleton_like_slack(n, k, c, d, loc)}
                        for (k, d, c), loc in sorted(least.items())]})
    return out


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--max-n", type=int, default=5)
    parser.add_argument("--frontier-max-n", type=int, default=5,
                        help="largest n for the locality frontier (n = 5 takes about 35 s)")
    parser.add_argument("--out", default=None, help="write the JSON report here")
    args = parser.parse_args(argv)
    report = {"status": "evidence only; nothing admitted",
              "rows": survey(args.max_n),
              "frontier": frontier(args.frontier_max_n)}
    text = json.dumps(report, indent=1, sort_keys=True)
    if args.out:
        with open(args.out, "w") as fh:
            fh.write(text + "\n")
    print(text)


if __name__ == "__main__":
    main()
