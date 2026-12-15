"""Constructor samplers with designed inputs, and group covers of two-block codes.

`machine.constructor_samplers` draws every constructor input at random. On the
qldpc-challenge board those draws were all dominated (a
code-search review of 2026-12-04). The samplers here draw
from structured inputs instead:

- `sample_bb_form` (`L-GROUP-ALGEBRA`): bivariate-bicycle polynomials of the
  form ``a = x^i + y^j + y^k`` and ``b = y^p + x^q + x^r`` over
  ``Z_l x Z_m``, the form of the best known bivariate-bicycle codes, instead
  of arbitrary group elements. `bb_form_specs` enumerates the form at one
  group size.
- `sample_lifted_girth6` (`L-LIFTED`): the lifted product ``LP(A, A*)`` of a
  monomial base matrix ``A`` over ``Z_l`` whose Tanner graph has no 4-cycles,
  with ``A*`` its conjugate transpose.
- `sample_hgp_library` (`L-HGP`): hypergraph products of two cyclic codes
  from `CYCLIC_CODES`, classical codes with known distance.

`TwoBlockLiftSource` takes the two-block codes the search keeps and builds
their group covers along one cyclic factor: the polynomials over ``Z_2l``,
with each exponent lifted to ``e`` or ``e + l``, so the kept code is the image
under ``Z_2l -> Z_l``. A group cover is `L-GROUP-ALGEBRA` evaluated on the
larger group (``spec/TAXONOMY.md`` section 3.8a, *Specialization note: group
covers*); for a base with ``k >= 1`` it is not an evaluation of `A-DOUBLE`
(section 2.16), so `A-DOUBLE` itself still has no source. The cover keeps
``k`` exactly when ``1 + x^l`` lies in the ideal ``(a, b)``
(``spec/OPERATIONAL_SEMANTICS.md`` section 4.60); otherwise ``k`` grows.

Every candidate starts at ``DistanceLedger.for_constructed`` (``[0, +inf)``),
so its distance comes only from the frontier search's witness search and
verifier. Search control only.
"""

import itertools

from machine.connectivity import board_connected
from machine.constructor_samplers import ConstructorSource
from machine.constructors import construct
from machine.intervals import DistanceLedger
from machine.state import Malformed, NoDerivation


# -- bivariate-bicycle form ---------------------------------------------------------

def _group_shapes(target_n, min_side=3):
    """The ``(l, m)`` with ``2 l m = target_n`` and ``l >= m >= min_side``."""
    if target_n % 2:
        return []
    half = target_n // 2
    return [(half // m, m) for m in range(min_side, int(half ** 0.5) + 1) if half % m == 0]


def _bb_spec(l, m, i, j, k, p, q, r):
    return {"constructor": "L-GROUP-ALGEBRA", "group": [l, m],
            "a": [(i, 0), (0, j), (0, k)], "b": [(0, p), (q, 0), (r, 0)]}


def bb_form_specs(l, m):
    """Every spec of the form ``a = x^i + y^j + y^k``, ``b = y^p + x^q + x^r``.

    Exponents ``j < k`` and ``q < r`` are distinct, so each polynomial has
    three terms. The count is ``l * C(m, 2) * m * C(l, 2)``.
    """
    for i in range(l):
        for j, k in itertools.combinations(range(m), 2):
            for p in range(m):
                for q, r in itertools.combinations(range(l), 2):
                    yield _bb_spec(l, m, i, j, k, p, q, r)


def sample_bb_form(rng, target_n):
    """One random spec of the bivariate-bicycle form at length ``target_n``."""
    shapes = _group_shapes(target_n)
    if not shapes:
        return None
    l, m = rng.choice(shapes)
    i, p = rng.randrange(l), rng.randrange(m)
    j, k = sorted(rng.sample(range(m), 2))
    q, r = sorted(rng.sample(range(l), 2))
    return _bb_spec(l, m, i, j, k, p, q, r)


# -- lifted products of girth-6 base matrices ---------------------------------------

def has_four_cycle(l, shifts):
    """Whether the monomial base matrix ``shifts`` over ``Z_l`` has a 4-cycle.

    Rows ``a, b`` and columns ``i, j`` close a 4-cycle exactly when
    ``s[a][i] - s[a][j] + s[b][j] - s[b][i] = 0 (mod l)``.
    """
    rows, cols = len(shifts), len(shifts[0])
    for a, b in itertools.combinations(range(rows), 2):
        for i, j in itertools.combinations(range(cols), 2):
            if (shifts[a][i] - shifts[a][j] + shifts[b][j] - shifts[b][i]) % l == 0:
                return True
    return False


def girth6_shifts(rng, l, rows, cols, draws=200):
    """A random ``rows x cols`` monomial base matrix over ``Z_l`` with no 4-cycle.

    The first row and column are zero, which loses no generality up to
    relabeling. Returns ``None`` when ``draws`` draws all have a 4-cycle.
    """
    for _ in range(draws):
        shifts = [[0] * cols] + [[0] + [rng.randrange(l) for _ in range(cols - 1)]
                                 for _ in range(rows - 1)]
        if not has_four_cycle(l, shifts):
            return shifts
    return None


def sample_lifted_girth6(rng, target_n):
    """`L-LIFTED` ``LP(A, A*)`` over ``Z_l`` with ``A`` a girth-6 monomial matrix.

    ``A`` is ``m x n`` with ``(m, n)`` in ``(2, 3) .. (3, 5)``; ``A*`` is its
    transpose with negated shifts, so the code has ``2 l m n`` qubits.
    """
    m, n = rng.choice(((2, 3), (2, 4), (3, 4), (3, 5)))
    l = round(target_n / (2 * m * n))
    if l < 3:
        return None
    shifts = girth6_shifts(rng, l, m, n)
    if shifts is None:
        return None
    A = [[[s] for s in row] for row in shifts]
    B = [[[(-shifts[a][i]) % l] for a in range(m)] for i in range(n)]
    return {"constructor": "L-LIFTED", "group": [l], "A": A, "B": B}


# -- hypergraph products of known cyclic codes --------------------------------------

# Cyclic codes [n, k, d] by generator polynomial, lowest degree first.
CYCLIC_CODES = {
    "hamming-7-4-3": (7, (1, 1, 0, 1), 3),
    "hamming-15-11-3": (15, (1, 1, 0, 0, 1), 3),
    "bch-15-7-5": (15, (1, 0, 0, 0, 1, 0, 1, 1, 1), 5),
    "qr-17-9-5": (17, (1, 0, 0, 1, 1, 1, 0, 0, 1), 5),
    "golay-23-12-7": (23, (1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1), 7),
    "bch-31-21-5": (31, (1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1), 5),
}


def _poly_divide(num, den):
    """Quotient of GF(2) polynomials given as coefficient lists, lowest first."""
    num = list(num)
    out = [0] * (len(num) - len(den) + 1)
    for shift in range(len(num) - len(den), -1, -1):
        if num[shift + len(den) - 1]:
            out[shift] = 1
            for i, c in enumerate(den):
                num[shift + i] ^= c
    if any(num):
        raise ValueError("generator does not divide x^n - 1")
    return out


def cyclic_parity_check(n, generator):
    """The ``(n - k) x n`` parity-check matrix of the cyclic code of ``generator``.

    With ``h = (x^n - 1) / g``, the rows are the shifts ``x^t h*(x)`` for
    ``t < n - k`` of the reciprocal ``h*``.
    """
    h = _poly_divide([1] + [0] * (n - 1) + [1], generator)
    reciprocal = list(reversed(h))
    rows = []
    for t in range(n - (len(h) - 1)):
        row = [0] * n
        for i, c in enumerate(reciprocal):
            if c:
                row[(i + t) % n] = 1
        rows.append(row)
    return rows


def sample_hgp_library(rng, target_n):
    """`L-HGP` of two codes from `CYCLIC_CODES`, nearest ``target_n`` of three draws."""
    best = None
    names = sorted(CYCLIC_CODES)
    for _ in range(3):
        first, second = rng.choice(names), rng.choice(names)
        (n1, g1, _), (n2, g2, _) = CYCLIC_CODES[first], CYCLIC_CODES[second]
        m1, m2 = n1 - len(g1) + 1, n2 - len(g2) + 1
        size = n1 * n2 + m1 * m2
        if best is None or abs(size - target_n) < abs(best[0] - target_n):
            best = (size, first, second)
    _, first, second = best
    H1 = cyclic_parity_check(CYCLIC_CODES[first][0], CYCLIC_CODES[first][1])
    H2 = cyclic_parity_check(CYCLIC_CODES[second][0], CYCLIC_CODES[second][1])
    return {"constructor": "L-HGP", "H1": H1, "H2": H2}


# Source name -> (constructor, sampler).
DESIGNED = {
    "L-GROUP-ALGEBRA/bb-form": ("L-GROUP-ALGEBRA", sample_bb_form),
    "L-LIFTED/girth-6": ("L-LIFTED", sample_lifted_girth6),
    "L-HGP/library": ("L-HGP", sample_hgp_library),
}


def designed_source(name, sizes, board_entries, **kwargs):
    """The `ConstructorSource` for a name in `DESIGNED`; ``kwargs`` go to it."""
    if name not in DESIGNED:
        raise Malformed("no designed sampler named %s" % name)
    constructor, sample = DESIGNED[name]
    return ConstructorSource(constructor, sizes, board_entries, sample=sample, name=name,
                             **kwargs)


# -- group covers of two-block codes -----------------------------------------------

def _lifts(spec, axis):
    """Specs over the group with factor ``axis`` doubled, one per exponent lift."""
    group = list(spec["group"])
    order = group[axis]
    group[axis] = 2 * order
    univariate = len(group) == 1
    terms = [("a", t) for t in spec["a"]] + [("b", t) for t in spec["b"]]

    def lift(term, up):
        if univariate:
            return term + (order if up else 0)
        out = list(term)
        out[axis] += order if up else 0
        return tuple(out)

    # Lifting every exponent at once is a relabeling of the all-unlifted choice
    # (translate one block by l), so the first term stays unlifted.
    for choice in itertools.product((False, True), repeat=len(terms) - 1):
        ups = (False,) + choice
        lifted = {"a": [], "b": []}
        for (poly, term), up in zip(terms, ups):
            lifted[poly].append(lift(term, up))
        yield {"constructor": "L-GROUP-ALGEBRA", "group": group,
               "a": lifted["a"], "b": lifted["b"]}


class TwoBlockLiftSource:
    """Group covers of the two-block codes in the beam, by exponent lifts.

    For a kept code with an `L-GROUP-ALGEBRA` spec over ``Z_l`` or
    ``Z_l x Z_m``, each cyclic factor is doubled in turn and every exponent
    lifted to ``e`` or ``e + l``. Each lift is a degree-2 group cover of the
    kept code, which is its image under the quotient of the doubled factor;
    covers above ``max_n`` qubits, with ``k = 0``, or that fail the board's
    connectivity rule (`connectivity.board_connected`, the rule
    `FrontierSearch.evaluate` applies) are skipped, so they take none of the
    round's budget; `diagnostics` counts each reason.
    """

    name = "L-GROUP-ALGEBRA/lift"
    # `machine.search_checkpoint`
    checkpoint_attrs = ("queue", "done", "seen", "counts")

    def __init__(self, *, max_n=700):
        self.max_n = max_n
        self.queue = []
        self.done = set()
        self.seen = set()
        self.counts = {"refused": 0, "k_zero": 0, "too_large": 0, "disconnected": 0,
                       "proposed": 0}

    def diagnostics(self):
        """Counts of the lifts built, by why each was or was not proposed."""
        return dict(self.counts, queued=len(self.queue))

    def _enqueue(self, beam):
        for entry in beam:
            provenance = entry.get("provenance") or {}
            spec = provenance.get("spec") or {}
            if spec.get("constructor") != "L-GROUP-ALGEBRA" or "group" not in spec:
                continue
            key = repr(sorted((k, repr(v)) for k, v in spec.items()))
            if key in self.done:
                continue
            self.done.add(key)
            for axis in range(len(spec["group"])):
                for lifted in _lifts(spec, axis):
                    self.queue.append((entry.get("label"), lifted))

    def propose(self, budget, *, beam, rng):
        self._enqueue(beam)
        out = []
        while self.queue and len(out) < budget:
            parent, spec = self.queue.pop(0)
            key = repr(spec)
            if key in self.seen:
                continue
            self.seen.add(key)
            try:
                result = construct(spec)
            except (Malformed, NoDerivation, ValueError, IndexError, KeyError, TypeError):
                self.counts["refused"] += 1
                continue
            state = result["state"]
            if state.k() < 1:
                self.counts["k_zero"] += 1
                continue
            if state.n() > self.max_n:
                self.counts["too_large"] += 1
                continue
            if not board_connected(state):
                self.counts["disconnected"] += 1
                continue
            self.counts["proposed"] += 1
            out.append({"source": self.name, "state": state,
                        "ledger": DistanceLedger.for_constructed(state),
                        "n": state.n(), "k": state.k(), "symmetry": result.get("symmetry"),
                        "provenance": {"constructor": "L-GROUP-ALGEBRA", "spec": spec,
                                       "cover_of": parent}})
        return out

    def exhausted(self):
        return not self.queue


__all__ = ["CYCLIC_CODES", "DESIGNED", "TwoBlockLiftSource", "bb_form_specs",
           "cyclic_parity_check", "designed_source", "girth6_shifts", "has_four_cycle",
           "sample_bb_form", "sample_hgp_library", "sample_lifted_girth6"]
