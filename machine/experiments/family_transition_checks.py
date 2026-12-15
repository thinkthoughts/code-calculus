"""Finite checks for the family statements.

`spec/OPERATIONAL_SEMANTICS.md` §4.59 settles family-internal transition
completeness for the elementary fragment as follows.

* Lemma 3: a member of the HGP family, or of the lifted family, displays an
  X-row exactly when it displays a Z-row. Proposition 7 concludes that a
  check-free member is joined, inside the family, to check-free members only,
  which refutes the statement for HGP on members with k >= 1 or above any
  size, and for the lifted family.
* The balanced family has no such lemma: the balanced product over Z_2 of
  `[[1], [1]]` (rows exchanged) with `[[1, 1]]` (columns exchanged) has the
  single X-row {0, 1} and no Z-row. Its statement stays open.
* §4.67, Proposition 10: every state on n >= 2 qubits with no Z-row and an
  X row space of dimension 1 to n - 1 is a balanced member over Z_2
  (`balanced_x_only_member`, checked here on every such row space with
  n <= 5), and a balanced member can display a Z-row and no X-row
  (`balanced_z_only_instance`).
* §4.75, Propositions 11 and 12: a balanced member on two qubits has row
  spaces of dimension at most 1, and a member with no X-row has a Z row space
  with even overlap with both parts of a partition of its qubits. The census
  of two and three qubits (`small_balanced_census`) reaches every code those
  propositions do not exclude, except the full X code on three qubits.
* §4.75, Proposition 13: an E-EXTEND step raises the full distance from 1
  to 2 (`relative_completeness_full_instance`).
* Proposition 8: `concat(O, free({0}))` is `O`, and `product(A, free({0}))`
  is `A`, so those two families are CSS_{>= 1} and CSS_{>= 0}. A double has an
  even number of qubits, so the doubled family is not transition complete.

This script checks those statements on small inputs with the consumer's own
constructors. A finite check can falsify a statement and never proves one:
the derivations are the hand arguments of §4.59, and the family-independent
half of Proposition 7 is `lean/CodeCalculus/FamilyTransitions.lean`.

    python3 machine/experiments/family_transition_checks.py
"""

import itertools
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for path in (ROOT, HERE):
    if path not in sys.path:
        sys.path.insert(0, path)

from machine import constructors  # noqa: E402
from machine.priced_calculus import (  # noqa: E402
    CodeState, Malformed, NoDerivation, Row)

import hgp_transition_search as hgp_search  # noqa: E402
from machine import oracle  # noqa: E402


def matrices(m, n):
    for bits in itertools.product((0, 1), repeat=m * n):
        yield [list(bits[i * n:(i + 1) * n]) for i in range(m)]


def sector_counts(state):
    return (len(state.sector_rows("X")), len(state.sector_rows("Z")))


def sectors_together(state):
    """An X-row is displayed exactly when a Z-row is."""
    x_rows, z_rows = sector_counts(state)
    return (x_rows == 0) == (z_rows == 0)


def code_key(state):
    """The state's (n, X row space, Z row space) up to a qubit bijection."""
    position = {q: i for i, q in enumerate(state.Q)}

    def mask(row):
        return sum(1 << position[q] for q in row.support)

    return hgp_search.code_key(
        tuple(range(len(state.Q))),
        frozenset(mask(r) for r in state.sector_rows("X")),
        frozenset(mask(r) for r in state.sector_rows("Z")))


def row_spaces(state):
    def span(masks):
        vectors = {0}
        for m in masks:
            vectors |= {v ^ m for v in vectors}
        return frozenset(vectors)

    return (tuple(state.Q), span(r.mask for r in state.sector_rows("X")),
            span(r.mask for r in state.sector_rows("Z")))


# --- Lemma 3 on small inputs -------------------------------------------------

def hgp_members(n_max):
    """Every `L-HGP` output with at most ``n_max`` qubits."""
    for n1, n2, m1, m2 in itertools.product(range(1, n_max + 1), repeat=4):
        if n1 * n2 + m1 * m2 > n_max:
            continue
        for h1 in matrices(m1, n1):
            for h2 in matrices(m2, n2):
                yield constructors.hypergraph_product(h1, h2)[0]


def algebra_entries(order):
    """Every element of F_2[Z_order], as a list of group elements."""
    elements = [(g,) for g in range(order)]
    for size in range(order + 1):
        for terms in itertools.combinations(elements, size):
            yield list(terms)


def lifted_members(order, n_blocks_max, subgroup=None):
    """Every `L-LIFTED` output over Z_order with at most ``n_blocks_max``
    blocks of qubits, regular or (with ``subgroup``) on cosets."""
    entries = list(algebra_entries(order))
    for n_a, n_b, m_a, m_b in itertools.product((1, 2), repeat=4):
        if n_a * n_b + m_a * m_b > n_blocks_max:
            continue
        for a_flat in itertools.product(entries, repeat=m_a * n_a):
            a = [list(a_flat[i * n_a:(i + 1) * n_a]) for i in range(m_a)]
            for b_flat in itertools.product(entries, repeat=m_b * n_b):
                b = [list(b_flat[i * n_b:(i + 1) * n_b]) for i in range(m_b)]
                yield constructors.lifted_product([order], a, b, subgroup)[0]


def check_sectors_together(members):
    """(members seen, members that break Lemma 3, members with checks and
    k >= 1)."""
    seen = broken = with_checks_and_logicals = 0
    for state in members:
        seen += 1
        if not sectors_together(state):
            broken += 1
        elif state.rows and state.k() >= 1:
            with_checks_and_logicals += 1
    return seen, broken, with_checks_and_logicals


# --- the balanced family -----------------------------------------------------

def involutions(n):
    for perm in itertools.permutations(range(n)):
        if all(perm[perm[i]] == i for i in range(n)):
            yield list(perm)


def equivariant(matrix, rows, cols):
    return all(matrix[rows[a]][cols[i]] == matrix[a][i]
               for a in range(len(matrix)) for i in range(len(matrix[0])))


def balanced_members_z2(side_max=2):
    """Every `L-BALANCED` output over Z_2 with both matrices at most
    ``side_max`` by ``side_max``."""
    sides = range(1, side_max + 1)
    for m1, n1, m2, n2 in itertools.product(sides, repeat=4):
        for r1, c1, r2, c2 in itertools.product(
                list(involutions(m1)), list(involutions(n1)),
                list(involutions(m2)), list(involutions(n2))):
            for h1 in matrices(m1, n1):
                if not equivariant(h1, r1, c1):
                    continue
                for h2 in matrices(m2, n2):
                    if not equivariant(h2, r2, c2):
                        continue
                    yield constructors.balanced_product(
                        (2,), h1, {"rows": [r1], "cols": [c1]},
                        h2, {"rows": [r2], "cols": [c2]})[0]


def css_code_count(n):
    """The number of CSS codes on ``n`` qubits up to a qubit bijection: pairs
    of orthogonal subspaces of F_2^n."""
    vectors = range(1, 1 << n)
    spans = set()
    for size in range(n + 1):
        for basis in itertools.combinations(vectors, size):
            span = {0}
            for b in basis:
                span |= {v ^ b for v in span}
            if len(span) == 1 << size:
                spans.add(frozenset(span))
    keys = set()
    for x_space in spans:
        for z_space in spans:
            if all(bin(x & z).count("1") % 2 == 0
                   for x in x_space for z in z_space):
                keys.add(hgp_search.code_key(
                    tuple(range(n)),
                    frozenset(v for v in x_space if v),
                    frozenset(v for v in z_space if v)))
    return len(keys)


def balanced_one_sector_instance():
    """The balanced member with one X-row and no Z-row."""
    swap = [1, 0]
    keep = [0]
    return constructors.balanced_product(
        (2,), [[1], [1]], {"rows": [swap], "cols": [keep]},
        [[1, 1]], {"rows": [keep], "cols": [swap]})[0]


def subspaces(n):
    """Every subspace of F_2^n, as a frozenset of nonzero masks, with a basis."""
    seen = {}
    for size in range(n + 1):
        for basis in itertools.combinations(range(1, 1 << n), size):
            span = {0}
            for b in basis:
                span |= {v ^ b for v in span}
            if len(span) == 1 << size:
                key = frozenset(v for v in span if v)
                seen.setdefault(key, basis)
    return seen


def systematic(n, basis):
    """Reduced row echelon form of ``basis``: (pivots, rows), each row a mask
    over ``n`` qubits with a single one among the pivot columns."""
    rows = list(basis)
    pivots = []
    for col in range(n):
        bit = 1 << col
        index = next((i for i in range(len(pivots), len(rows))
                      if rows[i] & bit), None)
        if index is None:
            continue
        row = len(pivots)
        rows[row], rows[index] = rows[index], rows[row]
        for i in range(len(rows)):
            if i != row and rows[i] & bit:
                rows[i] ^= rows[row]
        pivots.append(col)
    return pivots, rows[:len(pivots)]


def balanced_x_only_member(n, basis):
    """§4.67, Proposition 10: the balanced product over Z_2 whose value has
    the X row space spanned by ``basis`` (masks over ``n`` qubits, of
    dimension r with 1 <= r <= n - 1) and no Z-row, up to a qubit bijection.

    H1 has rows (k, s) for k < r and s in {0, 1}, columns the n - r
    non-pivot qubits, entry the coefficient of that qubit in the k-th
    systematic row; the generator exchanges (k, 0) and (k, 1) and fixes the
    columns. H2 = [1 1] with its two columns exchanged."""
    pivots, rows = systematic(n, basis)
    free = [q for q in range(n) if q not in pivots]
    r = len(pivots)
    h1 = [[(rows[k] >> i) & 1 for i in free] for k in range(r) for _ in (0, 1)]
    swap_rows = [2 * k + 1 - s for k in range(r) for s in (0, 1)]
    keep_cols = list(range(len(free)))
    return constructors.balanced_product(
        (2,), h1, {"rows": [swap_rows], "cols": [keep_cols]},
        [[1, 1]], {"rows": [[0]], "cols": [[1, 0]]})[0]


def check_x_only_members(n_max=5):
    """(subspaces checked, those whose balanced member has the target code
    up to a qubit bijection), over every X row space of dimension 1 to n - 1
    on n = 2, ..., n_max qubits."""
    checked = agree = 0
    for n in range(2, n_max + 1):
        for space, basis in subspaces(n).items():
            if not 1 <= len(basis) <= n - 1:
                continue
            member = balanced_x_only_member(n, basis)
            target = hgp_search.code_key(tuple(range(n)), space, frozenset())
            checked += 1
            agree += code_key(member) == target
    return checked, agree


def balanced_z_only_instance():
    """A balanced member with one Z-row and no X-row: over Z_2, H1 = [0 0]
    with its columns exchanged and H2 = [1 1] with its columns exchanged.
    The value has three qubits and the single Z-row on the two left
    orbits."""
    swap = [1, 0]
    return constructors.balanced_product(
        (2,), [[0, 0]], {"rows": [[0]], "cols": [swap]},
        [[1, 1]], {"rows": [[0]], "cols": [swap]})[0]


# --- §4.75: members on two and three qubits ---------------------------------

# One balanced input per member code on two and three qubits, as
# (group generators, H1, action1, H2, action2) in the consumer's
# permutation-generator presentation. Each generator acts on the disjoint
# union of the row and column indices of H1 and of H2. The instances were
# found by a search over cyclic groups and A_4 and are recorded so that this
# check is fast; the search is not part of any claim.
SMALL_BALANCED_INSTANCES = [
    ([[0, 1, 2, 3]], [[0]], {"cols": [[0]], "rows": [[0]]}, [[0]],
     {"cols": [[0]], "rows": [[0]]}),
    ([[1, 0, 2, 3, 5, 4]], [[0], [0]], {"cols": [[0]], "rows": [[1, 0]]},
     [[1, 1]], {"cols": [[1, 0]], "rows": [[0]]}),
    ([[0, 1, 2, 3]], [[0]], {"cols": [[0]], "rows": [[0]]}, [[1]],
     {"cols": [[0]], "rows": [[0]]}),
    ([[1, 0, 2, 3, 5, 4]], [[1], [1]], {"cols": [[0]], "rows": [[1, 0]]},
     [[1, 1]], {"cols": [[1, 0]], "rows": [[0]]}),
    ([[0, 1, 2, 3]], [[1]], {"cols": [[0]], "rows": [[0]]}, [[1]],
     {"cols": [[0]], "rows": [[0]]}),
    ([[0, 1, 2, 3, 4]], [[0]], {"cols": [[0]], "rows": [[0]]}, [[0, 0]],
     {"cols": [[0, 1]], "rows": [[0]]}),
    ([[0, 2, 1, 3, 5, 4]], [[0, 0]], {"cols": [[1, 0]], "rows": [[0]]},
     [[1, 1]], {"cols": [[1, 0]], "rows": [[0]]}),
    ([[1, 0, 2, 3, 4, 6, 5]], [[0], [0]], {"cols": [[0]], "rows": [[1, 0]]},
     [[0, 0], [1, 1]], {"cols": [[1, 0]], "rows": [[0, 1]]}),
    ([[0, 1, 2, 3, 4]], [[0]], {"cols": [[0]], "rows": [[0]]}, [[0, 1]],
     {"cols": [[0, 1]], "rows": [[0]]}),
    ([[0, 1, 2, 3, 4]], [[1]], {"cols": [[0]], "rows": [[0]]}, [[0], [0]],
     {"cols": [[0]], "rows": [[0, 1]]}),
    ([[0, 1, 2, 3, 4]], [[0]], {"cols": [[0]], "rows": [[0]]}, [[1, 1]],
     {"cols": [[0, 1]], "rows": [[0]]}),
    ([[1, 0, 3, 2, 4, 5, 7, 6]], [[0], [0], [0], [0]],
     {"cols": [[0]], "rows": [[1, 0, 3, 2]]}, [[1, 1]],
     {"cols": [[1, 0]], "rows": [[0]]}),
    ([[0, 1, 2, 3, 4]], [[1]], {"cols": [[0]], "rows": [[0]]}, [[0, 0]],
     {"cols": [[0, 1]], "rows": [[0]]}),
    ([[1, 0, 3, 2, 4, 5, 7, 6]], [[0], [0], [1], [1]],
     {"cols": [[0]], "rows": [[1, 0, 3, 2]]}, [[1, 1]],
     {"cols": [[1, 0]], "rows": [[0]]}),
    ([[0, 1, 2, 3, 4]], [[1]], {"cols": [[0]], "rows": [[0]]}, [[0, 1]],
     {"cols": [[0, 1]], "rows": [[0]]}),
    ([[1, 0, 2, 3, 4, 6, 5]], [[0], [0]], {"cols": [[0]], "rows": [[1, 0]]},
     [[1, 1], [1, 1]], {"cols": [[1, 0]], "rows": [[0, 1]]}),
    ([[3, 0, 4, 1, 5, 2, 7, 8, 6, 9, 10, 13, 11, 12, 14],
      [0, 4, 3, 2, 1, 5, 7, 6, 9, 8, 10, 12, 11, 14, 13]],
     [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1],
      [1, 1, 1, 1]],
     {"cols": [[2, 0, 1, 3], [1, 0, 3, 2]],
      "rows": [[1, 3, 5, 0, 2, 4], [0, 4, 3, 2, 1, 5]]},
     [[1, 1, 1, 1]],
     {"cols": [[2, 0, 1, 3], [1, 0, 3, 2]], "rows": [[0], [0]]}),
    ([[0, 1, 2, 3, 4]], [[1]], {"cols": [[0]], "rows": [[0]]}, [[0], [1]],
     {"cols": [[0]], "rows": [[0, 1]]}),
    ([[0, 1, 2, 3, 4]], [[0]], {"cols": [[0]], "rows": [[0]]}, [[1], [1]],
     {"cols": [[0]], "rows": [[0, 1]]}),
    ([[0, 2, 1, 3, 5, 4]], [[1, 1]], {"cols": [[1, 0]], "rows": [[0]]},
     [[1, 1]], {"cols": [[1, 0]], "rows": [[0]]}),
    ([[1, 0, 3, 2, 4, 5, 7, 6]], [[1], [1], [1], [1]],
     {"cols": [[0]], "rows": [[1, 0, 3, 2]]}, [[1, 1]],
     {"cols": [[1, 0]], "rows": [[0]]}),
    ([[0, 1, 2, 3, 4]], [[1]], {"cols": [[0]], "rows": [[0]]}, [[1, 1]],
     {"cols": [[0, 1]], "rows": [[0]]}),
    ([[1, 0, 2, 3, 4, 6, 5]], [[1], [1]], {"cols": [[0]], "rows": [[1, 0]]},
     [[1, 1], [1, 1]], {"cols": [[1, 0]], "rows": [[0, 1]]}),
    ([[1, 0, 2, 4, 3, 6, 5]], [[1], [1]], {"cols": [[0]], "rows": [[1, 0]]},
     [[1, 1], [1, 1]], {"cols": [[1, 0]], "rows": [[1, 0]]}),
    ([[0, 1, 2, 3, 4]], [[1]], {"cols": [[0]], "rows": [[0]]}, [[1], [1]],
     {"cols": [[0]], "rows": [[0, 1]]}),
]


def all_css_codes(n):
    """Every CSS code on ``n`` qubits up to a bijection, as a dict from its
    key to (X row space, Z row space), each a set of masks over 0..n-1."""
    spaces = set()
    for size in range(n + 1):
        for basis in itertools.combinations(range(1, 1 << n), size):
            span = {0}
            for b in basis:
                span |= {v ^ b for v in span}
            if len(span) == 1 << size:
                spaces.add(frozenset(span))
    codes = {}
    for x_space in spaces:
        for z_space in spaces:
            if all(bin(x & z).count("1") % 2 == 0
                   for x in x_space for z in z_space):
                key = hgp_search.code_key(
                    tuple(range(n)), frozenset(v for v in x_space if v),
                    frozenset(v for v in z_space if v))
                codes.setdefault(key, (x_space, z_space))
    return codes


def dimension(space):
    return len(space).bit_length() - 1


def excluded_by_two_qubit_bound(n, x_space, z_space):
    """§4.75, Proposition 11: on two qubits a member has row spaces of
    dimension at most 1, and a zero X row space forces a zero Z row space."""
    if n != 2:
        return False
    return (dimension(x_space) > 1 or dimension(z_space) > 1
            or (len(x_space) == 1 and len(z_space) > 1))


def has_even_partition(n, z_space):
    """Some partition of the n qubits into two nonempty parts, each meeting
    every vector of ``z_space`` evenly (§4.75, Proposition 12)."""
    full = (1 << n) - 1
    return any(all(bin(part & z).count("1") % 2 == 0
                   and bin((full ^ part) & z).count("1") % 2 == 0
                   for z in z_space)
               for part in range(1, full))


def excluded_without_x_rows(n, x_space, z_space):
    """§4.75, Proposition 12: a member with a zero X row space has such a
    partition."""
    return len(x_space) == 1 and not has_even_partition(n, z_space)


def small_balanced_census():
    """For n = 2 and 3: the CSS codes, those a recorded instance reaches,
    those Propositions 11 and 12 exclude, and the (dim X, dim Z) of those
    left. Returns (census, the set of reached keys)."""
    reached = set()
    for gens, h1, a1, h2, a2 in SMALL_BALANCED_INSTANCES:
        state = constructors.balanced_product({"generators": gens}, h1, a1,
                                              h2, a2)[0]
        reached.add(code_key(state))
    census = {}
    for n in (2, 3):
        codes = all_css_codes(n)
        members = {key for key in codes if key in reached}
        excluded = {key for key, (x, z) in codes.items()
                    if excluded_by_two_qubit_bound(n, x, z)
                    or excluded_without_x_rows(n, x, z)}
        left = set(codes) - members - excluded
        census[n] = {
            "codes": len(codes), "members": len(members),
            "excluded": len(excluded),
            "members_also_excluded": len(members & excluded),
            "undecided": sorted(
                (dimension(codes[key][0]), dimension(codes[key][1]))
                for key in left),
        }
    return census, reached


def masks_on_positions(state):
    """The state's row spaces as masks over the positions 0..n-1."""
    position = {q: i for i, q in enumerate(state.Q)}
    _, x_space, z_space = row_spaces(state)

    def relabel(space):
        return {sum(1 << position[q] for q in state.Q if v >> q & 1)
                for v in space}

    return relabel(x_space), relabel(z_space)


def check_bounds_on_outputs(states):
    """(outputs seen, outputs breaking Proposition 11, outputs breaking
    Proposition 12) over the given balanced outputs."""
    seen = broken_11 = broken_12 = 0
    for state in states:
        seen += 1
        x_space, z_space = masks_on_positions(state)
        n = len(state.Q)
        broken_11 += excluded_by_two_qubit_bound(n, x_space, z_space)
        broken_12 += excluded_without_x_rows(n, x_space, z_space)
    return seen, broken_11, broken_12


def hyperplanes(space):
    """Every subspace of codimension one in ``space``."""
    dim = dimension(space)
    out = set()
    if dim == 0:
        return out
    vectors = sorted(v for v in space if v)
    for basis in itertools.combinations(vectors, dim - 1):
        span = {0}
        for b in basis:
            span |= {v ^ b for v in span}
        if len(span) == 1 << (dim - 1):
            out.add(frozenset(span))
    return out


def f1_reached_by_deletions(reached, n_values=(2, 3)):
    """For each reached member code on n qubits, whether removing one row
    space dimension at a time, through reached codes, leads to a code with no
    Z-row and an X row space of dimension at most n - 1 (the class F_1 of
    §4.67, Corollary 3). Deletion is read on codes: one sector's row space
    drops to a hyperplane of itself. Returns (members, members that lead
    there)."""
    total = ok = 0
    for n in n_values:
        codes = all_css_codes(n)
        members = {key for key in codes if key in reached}

        def in_f1(key):
            x_space, z_space = codes[key]
            return len(z_space) == 1 and dimension(x_space) <= n - 1

        for start in members:
            total += 1
            frontier, seen = [start], {start}
            found = in_f1(start)
            while frontier and not found:
                x_space, z_space = codes[frontier.pop()]
                children = ([(h, z_space) for h in hyperplanes(x_space)]
                            + [(x_space, h) for h in hyperplanes(z_space)])
                for cx, cz in children:
                    child = hgp_search.code_key(
                        tuple(range(n)), frozenset(v for v in cx if v),
                        frozenset(v for v in cz if v))
                    if child in members and child not in seen:
                        seen.add(child)
                        frontier.append(child)
                        found = found or in_f1(child)
            ok += found
    return total, ok


# --- §4.75, Proposition 13: the full distance after E-EXTEND -----------------

def relative_completeness_full_instance():
    """The parent (one qubit, no row) and the child of the E-EXTEND step that
    adds the qubits 1, 2, 3 and the rows X{0,1,2,3} and Z{0,1,2,3}."""
    parent = CodeState((0,), (), frozenset())
    child = parent.extend_code((1, 2, 3), [("X", (0, 1, 2, 3)),
                                           ("Z", (0, 1, 2, 3))])
    return parent, child


# --- the expression constructors --------------------------------------------

def random_css(rng, n):
    state = CodeState(tuple(range(n)), (), frozenset())
    for _ in range(3 * n):
        support = tuple(q for q in range(n) if rng.random() < 0.5)
        if not support:
            continue
        try:
            state = state.add_check(rng.choice("XZ"), support)
        except NoDerivation:
            continue
    return state


def check_concat_and_product(trials=80, seed=757):
    """How often `concat(O, free({0}))` and `product(A, free({0}))` have the
    row spaces of their first argument, on its own labels."""
    rng = random.Random(seed)
    free_one = constructors.free_code([0])
    concat_ok = product_ok = 0
    for _ in range(trials):
        state = random_css(rng, rng.randint(1, 5))
        concat = constructors.concatenate(
            state, free_one, [(q,) for q in state.Q])[0]
        product = constructors.css_tensor_product(state, free_one)[0]
        concat_ok += row_spaces(concat) == row_spaces(state)
        product_ok += row_spaces(product) == row_spaces(state)
    return trials, concat_ok, product_ok


def one_qubit_states():
    yield CodeState((0,), (), frozenset())
    for sector, identifier in (("X", "a1"), ("Z", "b1")):
        yield CodeState((0,), (Row(identifier, sector, (0,)),),
                        frozenset((identifier,)))


def doubles_of_one_qubit_states():
    """The codes on two qubits that `A-DOUBLE` gives from a one-qubit state,
    as keys up to a qubit bijection."""
    keys = set()
    for base in one_qubit_states():
        wirings = [{}] + [{row.id: [0]} for row in base.rows]
        for wiring in wirings:
            for conjugate in (False, True):
                try:
                    child = constructors.double_cover(base, wiring,
                                                      conjugate=conjugate)[0]
                except (Malformed, NoDerivation):
                    continue
                keys.add(code_key(child))
    return keys


def run(out=sys.stdout):
    report = {}
    seen, broken, rich = check_sectors_together(hgp_members(6))
    report["hgp"] = {"n_max": 6, "outputs": seen, "break_lemma_3": broken,
                     "with_checks_and_k_at_least_1": rich}
    report["lifted"] = []
    for order, subgroup in ((2, None), (3, None), (2, [(1,)])):
        seen, broken, rich = check_sectors_together(
            lifted_members(order, 2, subgroup))
        report["lifted"].append({
            "group": "Z_%d" % order,
            "cosets_of": None if subgroup is None else "the whole group",
            "outputs": seen, "break_lemma_3": broken,
            "with_checks_and_k_at_least_1": rich})
    balanced = {}
    for state in balanced_members_z2(2):
        balanced.setdefault(len(state.Q), {})[code_key(state)] = \
            sector_counts(state)
    instance = balanced_one_sector_instance()
    report["balanced"] = {
        "group": "Z_2", "side_max": 2,
        "codes_by_n": {n: len(codes) for n, codes in sorted(balanced.items())},
        "css_codes_on_two_qubits": css_code_count(2),
        "codes_with_exactly_one_sector": {
            n: sum(1 for x, z in codes.values() if (x == 0) != (z == 0))
            for n, codes in sorted(balanced.items())},
        "one_sector_instance": {
            "Q": list(instance.Q),
            "rows": [[r.sector, list(r.support)] for r in instance.rows]},
        "status": "open: this enumeration is evidence about the family, "
                  "not a proof or a refutation",
    }
    checked, agree = check_x_only_members(5)
    z_only = balanced_z_only_instance()
    report["balanced_x_only"] = {
        "n_max": 5, "subspaces_checked": checked, "agree": agree,
        "z_only_instance": {
            "Q": list(z_only.Q),
            "rows": [[r.sector, list(r.support)] for r in z_only.rows]},
    }
    trials, concat_ok, product_ok = check_concat_and_product()
    report["concat_with_free_one"] = {"trials": trials, "agree": concat_ok}
    report["product_with_free_one"] = {"trials": trials, "agree": product_ok}
    report["doubles_of_one_qubit_states"] = len(doubles_of_one_qubit_states())
    census, reached = small_balanced_census()
    seen, broken_11, broken_12 = check_bounds_on_outputs(
        balanced_members_z2(2))
    members, lead_to_f1 = f1_reached_by_deletions(reached)
    report["balanced_small_census"] = {
        "by_n": census,
        "z2_outputs_checked": seen,
        "break_proposition_11": broken_11,
        "break_proposition_12": broken_12,
        "members_reaching_f1_by_deletions": [members, lead_to_f1],
        "status": "evidence: membership comes from recorded instances and "
                  "exclusion from Propositions 11 and 12 of §4.75",
    }
    parent, child = relative_completeness_full_instance()
    report["relative_completeness_full"] = {
        "parent": oracle.exact_distances(parent),
        "child": oracle.exact_distances(child),
        "child_k": child.k(),
    }
    json.dump(report, out, indent=2)
    out.write("\n")
    return report


if __name__ == "__main__":
    run()
