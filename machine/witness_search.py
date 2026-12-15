"""Coset search for a valid logical witness of one CSS sector.

`bounded_support_search` enumerates supports in weight order and so cannot
reach the logicals of a code whose distance exceeds about two on a large
block: for n = 120 its 4096-evaluation budget covers weight 1 and part of
weight 2. A sector whose witness was dropped by a transport (for example the
spliced sector of `E-GRAFT`, whose witness must be a logical of the child, not
only of the parent) then cannot be exported.

This module finds witnesses by linear algebra, in two ways. Both start from
the same fact: the logical classes of a sector
are the kernel of the opposite-sector checks modulo the same-sector stabilizer
span. A vector in such a class commutes with the opposite checks and is not a
stabilizer, so it is a valid witness whatever its weight. A simulated anneal
over the coset (adding stabilizers and class representatives) lowers its
weight (`coset_witness`, used by export); moves into the trivial
(stabilizer) class are rejected, so the walk stays among nontrivial classes.
Information-set sampling (`information_set_witness`, used by the planner's
support search) instead reduces a basis of the kernel to systematic form along
a random qubit order and keeps its light rows and their pairwise sums, as in
Lee and Brickell's information-set decoding with p = 2. Every candidate is checked by `validate_witness`, so the result is a
sound upper bound and never a lower endpoint.

Search control only: no calculus rule and no ledger endpoint is changed here;
the caller transports the witness through the consumer's own validation.
"""

import math
import random

from machine.intervals import validate_witness, NoDerivation

DEFAULT_ITERATIONS = 20000
DEFAULT_SEED = 0


def _pivot_basis(vectors):
    """Reduced row basis over GF(2): {pivot_bit: vector}, pivots distinct."""
    basis = {}
    for v in vectors:
        for p in sorted(basis, reverse=True):
            if v >> p & 1:
                v ^= basis[p]
        if v:
            p = v.bit_length() - 1
            for q in list(basis):
                if basis[q] >> p & 1:
                    basis[q] ^= v
            basis[p] = v
    return basis


def _reduce(v, basis):
    for p in sorted(basis, reverse=True):
        if v >> p & 1:
            v ^= basis[p]
    return v


def _kernel(rows, qubits):
    """Basis of {x : <row, x> = 0 for every row} over the positions `qubits`."""
    basis = _pivot_basis(rows)
    free = [b for b in qubits if b not in basis]
    out = []
    for f in free:
        x = 1 << f
        for p, row in basis.items():
            if row >> f & 1:
                x |= 1 << p
        out.append(x)
    return out


def _weight(v):
    return bin(v).count("1")


def coset_generators(state, side):
    """``(class_representatives, stabilizer_generators)`` for `side`.

    Representatives are kernel vectors independent modulo the same-sector span,
    so `reps` span the logical classes; `stabs` span the same-sector stabilizers.
    Both are over the bit positions of ``state.Q``.
    """
    same = [r.mask for r in state.sector_rows(side)]
    opposite = [r.mask for r in state.sector_rows("Z" if side == "X" else "X")]
    kernel = _kernel(opposite, list(state.Q))
    stab_basis = _pivot_basis(same)
    reps = []
    for v in kernel:
        if _reduce(v, stab_basis):
            reps.append(v)
            stab_basis = _pivot_basis(list(stab_basis.values()) + [v])
    return reps, list(_pivot_basis(same).values())


def coset_witness(state, side, *, iterations=DEFAULT_ITERATIONS,
                  seed=DEFAULT_SEED):
    """A valid witness support for `side` found by annealing its logical coset.

    Returns a sorted tuple of qubit labels, or ``None`` when the sector has no
    logical class (``k = 0`` on that side) or no candidate validated.
    """
    reps, stabs = coset_generators(state, side)
    if not reps:
        return None
    stab_basis = _pivot_basis(stabs)
    rng = random.Random(seed)
    gens = reps + stabs
    current = 0
    for r in reps:
        current ^= r
    best = None
    best_weight = None
    qubits = list(state.Q)
    for i in range(iterations):
        temperature = 2.0 * (1 - i / iterations) + 0.05
        candidate = current ^ rng.choice(gens)
        # A move by a class representative can land in the stabilizer class
        # (``candidate`` reduces to zero modulo the stabilizer span). Such a
        # state is never a witness, and stabilizers are light, so the walk
        # would otherwise drift into the trivial class and stay there.
        if not _reduce(candidate, stab_basis):
            continue
        delta = _weight(candidate) - _weight(current)
        if delta <= 0 or rng.random() < math.exp(-delta / temperature):
            current = candidate
            if best_weight is None or _weight(current) < best_weight:
                support = tuple(q for q in qubits if current >> q & 1)
                try:
                    validate_witness(state, side, support, len(support))
                except NoDerivation:
                    continue
                best, best_weight = support, len(support)
    return best


DEFAULT_INFORMATION_SET_TRIALS = 32


def witness_backend_name(backend):
    """The name a witness backend records itself by (``"python"`` for the
    built-in search). Used in search records and checkpoint signatures."""
    if backend is None:
        return "python"
    return (getattr(backend, "name", None) or getattr(backend, "__name__", None)
            or type(backend).__name__)


def _backend_witness(state, side, *, trials, seed, stop_at, backend):
    """One injected-backend search, under the built-in search's contract."""
    if trials == 0:
        return None, 0
    support, run = backend(state, side, trials=trials, seed=seed, stop_at=stop_at)
    if isinstance(run, bool) or not isinstance(run, int) or run < 0:
        raise ValueError("witness backend trials_run must be a nonnegative integer")
    run = min(run, trials)
    if support is None:
        return None, run
    qubits = set(state.Q)
    try:
        labels = tuple(sorted(int(q) for q in support))
    except (TypeError, ValueError):
        return None, run
    if not labels or len(set(labels)) != len(labels) or not set(labels) <= qubits:
        return None, run
    try:
        validate_witness(state, side, labels, len(labels))
    except NoDerivation:
        return None, run
    return labels, run


def information_set_witness(state, side, *, trials=DEFAULT_INFORMATION_SET_TRIALS,
                            seed=DEFAULT_SEED, stop_at=None, backend=None):
    """A light valid witness for `side`, found by information-set sampling.

    The candidates are the vectors of the kernel of the opposite-sector
    checks. Each trial draws a random order of the qubits and reduces a
    kernel basis to systematic form along it, so each basis row is zero on
    the other rows' pivots and tends to be light; the rows and their pairwise
    sums are the trial's candidates (Lee-Brickell with p = 2). A candidate
    lighter than the best so far is kept only if it is not in the same-sector
    stabilizer span and passes `validate_witness`, so the result is a sound
    upper bound on that sector's distance, never a lower endpoint.

    Returns ``(support, trials_run)``: a sorted tuple of qubit labels, or
    ``None`` when the sector has no logical class or no candidate validated.
    The search stops early once the best weight is at most ``stop_at``.
    Deterministic for a fixed ``seed``.

    ``backend`` replaces the sampler with an injected callable
    ``backend(state, side, *, trials, seed, stop_at) -> (support, run)``
    (support in the state's qubit labels, or ``None``): a consumer-side
    accelerator with its own sampling stream. Nothing is assumed about
    its stream beyond this contract, and whatever it returns still
    passes through `validate_witness` here, so an unsound backend can
    only fail to find a witness, never inject one. ``None`` (default)
    is the built-in sampler below.
    """
    if isinstance(side, bool) or side not in ("X", "Z"):
        raise ValueError("side must be 'X' or 'Z'")
    if isinstance(trials, bool) or not isinstance(trials, int) or trials < 0:
        raise ValueError("trials must be a nonnegative integer")
    if backend is not None:
        return _backend_witness(state, side, trials=trials, seed=seed,
                                stop_at=stop_at, backend=backend)
    qubits = sorted(state.Q)
    same = [r.mask for r in state.sector_rows(side)]
    opposite = [r.mask for r in state.sector_rows("Z" if side == "X" else "X")]
    kernel = _kernel(opposite, qubits)
    stab_basis = _pivot_basis(same)
    if not kernel or all(not _reduce(v, stab_basis) for v in kernel):
        return None, 0
    rng = random.Random(seed)
    best = None
    best_weight = None
    run = 0
    for run in range(1, trials + 1):
        order = qubits[:]
        rng.shuffle(order)
        rows = kernel[:]
        pivoted = 0
        for q in order:
            bit = 1 << q
            hit = next((i for i in range(pivoted, len(rows)) if rows[i] & bit), None)
            if hit is None:
                continue
            rows[pivoted], rows[hit] = rows[hit], rows[pivoted]
            pivot_row = rows[pivoted]
            for i in range(len(rows)):
                if i != pivoted and rows[i] & bit:
                    rows[i] ^= pivot_row
            pivoted += 1
            if pivoted == len(rows):
                break
        candidates = list(rows)
        for i in range(len(rows)):
            for j in range(i + 1, len(rows)):
                candidates.append(rows[i] ^ rows[j])
        for v in candidates:
            w = v.bit_count()
            if best_weight is not None and w >= best_weight:
                continue
            if not v or not _reduce(v, stab_basis):
                continue
            support = tuple(q for q in qubits if v >> q & 1)
            try:
                validate_witness(state, side, support, len(support))
            except NoDerivation:
                continue
            best, best_weight = support, w
        if stop_at is not None and best_weight is not None and best_weight <= stop_at:
            break
    return best, run
