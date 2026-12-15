"""Subset-relative distance, radius and recovery locality for a state with a
designated noiseless register.

**Experiment; not pursued.** Prototype of the subset-relative distance
proposal, kept as the evidence behind the 2026-12-09 decision to let the
subset-relative properties be: nothing
in the calculus produces a state with a designated register, and the
properties have no use for code discovery. Nothing in this module is a
calculus rule, and ``X-EAQLRC`` stays ``taxonomy-only``
(``spec/TAXONOMY.md`` section 4.9).

Setting. ``state`` is an ordinary CSS ``CodeState`` on the qubits ``Q_C``; the
state model is unchanged. A *designation* ``B`` is a set of qubits of
``Q_C`` typed as a noiseless register; ``T = Q_C \\ B`` are the transmitted
qubits. The designation is judgment data beside the state, as a layout is
(``spec/JUDGMENT_LAYER.md`` section 2d.1): it is not part of the state's
identity and is not minted. The source's notation ``Q \\sqcup B`` is
``T \\sqcup B`` here.

Properties of the pair ``(state, B)``, for a sector ``s`` with opposite ``t``:

- ``d_s|_T``: the least weight of a vector in ``N_s \\ S_s`` whose support lies
  in ``T`` (``+inf`` if there is none). An error on ``T`` leaves ``B``
  untouched, so it is undetected exactly when it is in ``N_s`` and harmless
  exactly when it is in ``S_s``. ``d|_T = min(d_X|_T, d_Z|_T)``.
- ``r|_T``: the interaction radius of the rows restricted to ``T``, in a layout
  of ``T`` only (``B`` is not placed). Exact; no hypothesis.
- recovery locality ``l|_T``: checked only from a supplied certificate, a set
  ``R_i`` of transmitted qubits for each ``i`` in ``T``; see
  `check_recovery_sets`. A checked certificate gives an upper endpoint; no
  lower endpoint is derived.

Interval rules (`subset_relative_ledger`). The lower endpoint carries from the
ordinary ledger, because every logical supported on ``T`` is a logical of the
state, of the same weight, so ``d_s|_T >= d_s``. The upper endpoint comes only
from witnesses validated as logicals with support inside ``T``; an ordinary
witness that meets ``B`` bounds nothing here (the rule `W13` of
``spec/CLAIMS.md``: no value without its support). With ``B`` empty every
property is the ordinary one.
"""

from machine.gf2 import in_span
from machine.intervals import DistanceLedger, Interval, validate_witness
from machine.layout import interaction_radius_squared
from machine.state import Malformed, NoDerivation, support_mask

STATUS = "experiment, not pursued (subset-relative distance proposal)"


def designate(state, register):
    """Check a noiseless-register designation and return ``(B, T)`` as frozensets.

    ``register`` must be a set of qubits of ``state``, and at least one qubit
    must stay transmitted. Raises `Malformed` otherwise.
    """
    try:
        register = frozenset(register)
    except TypeError as exc:
        raise Malformed("a register designation is a set of qubits: %s" % exc)
    qubits = frozenset(state.Q)
    if not register <= qubits:
        raise Malformed("the designated register must be a subset of Q")
    transmitted = qubits - register
    if not transmitted:
        raise Malformed("a designation must leave at least one transmitted qubit")
    return register, transmitted


def _min_lower(a, b):
    """The smaller of two lower endpoints, ``None`` reading as ``+inf``."""
    if a is None:
        return b
    if b is None:
        return a
    return min(a, b)


def _max_lower(a, b):
    """The larger of two lower endpoints, ``None`` reading as ``+inf``."""
    if a is None or b is None:
        return None
    return max(a, b)


def _interval(lower, upper):
    """``Interval(lower, upper)``, refusing a contradicted carried endpoint.

    A witness validated inside ``T`` weighs at least ``d_s``, so it is below a
    carried lower endpoint only when an input of the ordinary ledger is false.
    """
    try:
        return Interval(lower, upper)
    except ValueError as exc:
        raise NoDerivation("a validated witness inside T contradicts the carried "
                           "lower endpoint (%s)" % exc)


def validate_subset_witness(state, register, side, support):
    """Check that ``support`` is a ``side``-logical of ``state`` inside ``T``.

    Raises `NoDerivation` when the support meets the register or is not a
    nontrivial logical (`intervals.validate_witness`).
    """
    register, _ = designate(state, register)
    support = tuple(sorted(support))
    if register & set(support):
        raise NoDerivation("witness support meets the noiseless register")
    validate_witness(state, side, support, len(support))
    return True


class SubsetRelativeLedger:
    """Intervals for ``d_X|_T``, ``d_Z|_T`` and ``d|_T`` of one designation.

    Built by `subset_relative_ledger`; not a `DistanceLedger` and not
    transported by any transition.
    """

    def __init__(self, register, sector, full, witnesses, conditions):
        self.register = register
        self.sector = sector
        self.full = full
        self.witnesses = witnesses
        self.conditions = conditions
        self.status = STATUS

    def summary(self):
        def pair(interval):
            return [interval.lower, interval.upper]
        return {"register": sorted(self.register), "status": self.status,
                "d|_T": pair(self.full), "d_X|_T": pair(self.sector["X"]),
                "d_Z|_T": pair(self.sector["Z"])}


def subset_relative_ledger(state, ledger, register, witnesses=None):
    """The subset-relative intervals of ``(state, register)``.

    ``ledger`` is the state's ordinary `DistanceLedger`. Lower endpoints carry
    from it (``d_s|_T >= d_s``). Upper endpoints are the least weight among the
    ledger's own witnesses and the extra ``witnesses`` (a dict ``side -> list
    of supports``) that `validate_subset_witness` accepts; the others are
    ignored. With an empty register the intervals equal the ledger's sector
    and full intervals, apart from upper endpoints from witnesses the ledger
    lists but does not validate.
    """
    if not isinstance(ledger, DistanceLedger):
        raise Malformed("subset-relative intervals need the state's DistanceLedger")
    register, _ = designate(state, register)
    candidates = {"X": [], "Z": []}
    for side in ("X", "Z"):
        for witness in ledger.witnesses[side]:
            candidates[side].append(tuple(witness["support"]))
        for support in (witnesses or {}).get(side, ()):
            candidates[side].append(tuple(support))
    kept = {"X": [], "Z": []}
    sector = {}
    for side in ("X", "Z"):
        upper = None
        for support in candidates[side]:
            try:
                validate_subset_witness(state, register, side, support)
            except NoDerivation:
                continue
            kept[side].append(sorted(support))
            upper = len(support) if upper is None else min(upper, len(support))
        sector[side] = _interval(ledger.sector[side].lower, upper)
    lower = _max_lower(ledger.full.lower,
                       _min_lower(sector["X"].lower, sector["Z"].lower))
    uppers = [i.upper for i in sector.values() if i.upper is not None]
    full = _interval(lower, min(uppers) if uppers else None)
    conditions = list(ledger.conditions) + [{
        "cell": "subset-relative carry (lower endpoints from the ordinary ledger)",
        "status": "not pursued",
        "source": "subset-relative distance proposal, section 3",
        "admitted_evaluation": False,
    }]
    return SubsetRelativeLedger(register, sector, full, kept, conditions)


def subset_radius_squared(state, register, coordinates):
    """Exact squared interaction radius of the rows restricted to ``T``.

    ``coordinates`` maps every transmitted qubit to a point; register qubits
    need none and any given are ignored. A row whose ``T``-part has at most one
    qubit contributes 0.
    """
    register, transmitted = designate(state, register)
    missing = [q for q in transmitted if q not in coordinates]
    if missing:
        raise Malformed("the layout must place every transmitted qubit")
    supports = []
    for row in state.rows:
        part = [q for q in row.support if q in transmitted]
        if len(part) > 1:
            supports.append(part)
    return interaction_radius_squared(coordinates, supports)


def _vanishing_span(masks, forbidden):
    """Vectors spanning ``{v in span(masks) : v & forbidden == 0}``."""
    pivots = {}
    out = []
    for mask in masks:
        key, full = mask & forbidden, mask
        while key:
            top = key.bit_length() - 1
            if top not in pivots:
                pivots[top] = (key, full)
                break
            other_key, other_full = pivots[top]
            key ^= other_key
            full ^= other_full
        if not key and full:
            out.append(full)
    return out


def recoverable_from(state, register, qubit, recovery):
    """Whether erasing ``qubit`` is corrected by stabilizers read on ``recovery``.

    For each error sector ``s`` (opposite ``t``), one of: (a) some
    ``t``-stabilizer acts on ``qubit`` and meets ``T`` only inside
    ``recovery | {qubit}``, so it detects an ``s``-error there (its support may
    meet the register, which the recovery may read); or (b) the single-qubit
    ``s``-operator on ``qubit`` is itself a stabilizer, so an ``s``-error
    there is harmless. Measuring the detecting stabilizers then identifies
    the Pauli on ``qubit`` up to a stabilizer, so the erasure is corrected from
    those qubits. A sufficient condition, which is all a certificate needs;
    (a) for both sectors is Theorem 1 of the source (arXiv 2607.27091).
    """
    register, transmitted = designate(state, register)
    recovery = frozenset(recovery)
    if qubit not in transmitted or not recovery <= transmitted - {qubit}:
        raise Malformed("a recovery set is a set of transmitted qubits other "
                        "than the erased one")
    forbidden = support_mask(sorted(transmitted - recovery - {qubit}))
    bit = 1 << qubit
    for error, detector in (("X", "Z"), ("Z", "X")):
        detecting = [row.mask for row in state.sector_rows(detector)]
        if any(v & bit for v in _vanishing_span(detecting, forbidden)):
            continue
        if in_span(bit, [row.mask for row in state.sector_rows(error)]):
            continue
        return False
    return True


def check_recovery_sets(state, register, sets):
    """Upper endpoint on the recovery locality from a certificate.

    ``sets`` maps every transmitted qubit ``i`` to a recovery set ``R_i``.
    Returns ``max |R_i|`` when `recoverable_from` accepts every entry; raises
    `NoDerivation` naming the first qubit it refuses, and `Malformed` when a
    transmitted qubit has no set. The value is an upper endpoint only: a
    smaller certificate may exist, and nothing here searches for one.
    """
    _, transmitted = designate(state, register)
    missing = sorted(q for q in transmitted if q not in sets)
    if missing:
        raise Malformed("no recovery set for transmitted qubit(s) %s" % missing)
    worst = 0
    for qubit in sorted(transmitted):
        recovery = sets[qubit]
        if not recoverable_from(state, register, qubit, recovery):
            raise NoDerivation("qubit %d is not recovered from %s"
                               % (qubit, sorted(recovery)))
        worst = max(worst, len(set(recovery)))
    return worst


def is_logical_inside(state, register, side, support):
    """Whether ``support`` is a ``side``-logical inside ``T`` (no exception)."""
    try:
        return validate_subset_witness(state, register, side, support)
    except NoDerivation:
        return False


__all__ = ["STATUS", "SubsetRelativeLedger", "check_recovery_sets", "designate",
           "is_logical_inside", "recoverable_from", "subset_radius_squared",
           "subset_relative_ledger", "validate_subset_witness"]
