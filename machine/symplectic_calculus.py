"""Symplectic state model, move set, and distance ledger for general
(non-CSS) stabilizer codes.

Consumer/model companion to ``machine/priced_calculus.py`` (issue #294 for the
state slice, issue #305 for the move set, the ledger, and the conformance
fixtures). It is not normative. Since 2026-12-11 the two-sorted state model is
admitted as line ``stdStab-1`` (``spec/VERSIONING.md`` section 4.3) with the
two cross-sort moves at ``contract-proved`` since 2026-12-13 (cards in
``spec/OPERATIONAL_SEMANTICS.md`` section 2, *Cross-sort rules*; interval
rules in ``spec/JUDGMENT_LAYER.md`` section 2o), and the four stabilizer-sort
kernel commands are admitted (*Stabilizer-sort kernel rules*, same
section). This module is a **derived transcription** of those cards
(``OBL-STDSTAB-1-CONTRACT`` item 8): the doubled qubits are the positions
``0 .. 2n - 1``, position ``i < n`` the X copy of the ``i``-th qubit of ``Q``
and ``n + i`` its Z copy; the halving data is an ordered list of pairs
``[(a_1, b_1), ..., (a_n, b_n)]`` whose paired order ``a_1 .. a_n, b_1 .. b_n``
must be a permutation of ``Q``, and halved qubit ``i`` is the pair
``(a_i, b_i)``. ``Q`` is held in its written order, not sorted, and the direct
sum's namespace is the concatenation ``Q_1 ++ Q_2`` of the card, because
``X-SYMPLECTIC-DOUBLE`` reads that order: ``(a + b).double()`` and
``(b + a).double()`` differ (the card's restriction: ``==`` is not a congruence
for the doubling). Where this
module and ``spec/`` disagree, ``spec/`` wins. The conformance harness
``machine/experiments/symplectic_conformance_harness.py`` is evidence about
those rules, never a proof.

Representation. A stabilizer code on the qubit labels ``Q`` is a display of
rows, each a Pauli operator up to phase given by its X support and its Z
support (a qubit in both supports carries a Y). ``validate`` checks the list
level (sorted, repeat-free labels and supports inside ``Q``; unique live
identifiers from the fixed enumeration, all in ``used``), pairwise commutation
(even symplectic inner product), and independence over F_2. No distance search
lives in this module; the exhaustive Pauli-distance oracle is in the harness.

Moves. ``SYM-SKIP``, ``SYM-DELETE-CHECK``, ``SYM-ADD-CHECK``, and
``SYM-DIRECT-SUM`` are the stabilizer-sort kernel commands, the taxonomy IDs
``C-SKIP``, ``C-DELETE-CHECK``, ``C-ADD-CHECK`` and ``C-DIRECT-SUM`` read on
the stabilizer sort; the ``SYM-`` labels are the machine-side operation names. The two cross-layer
moves carry the taxonomy IDs of ``spec/TAXONOMY.md`` section 4.3:
``X-SYMPLECTIC-DOUBLE`` (stabilizer code to CSS ``CodeState`` on twice the
qubits) and ``X-SYMPLECTIC-HALVE`` (CSS ``CodeState`` with a fixed-point-free
qubit involution exchanging the sector row spaces, to a stabilizer code on
half the qubits). Both are admitted on line ``stdStab-1``, at ``contract-proved`` since 2026-12-13;
the helpers here are consumer-side models of them.

Ledger. ``SymplecticLedger`` carries one interval for the Pauli distance ``d``
(the sector distances ``d_X`` and ``d_Z`` have no meaning off the CSS layer)
and a list of Pauli witnesses. Transport: skip is the identity; an added
check carries the lower endpoint and rebuilds the upper endpoint from
witnesses valid in the child; a deleted check ``g`` resets the lower endpoint
to zero and caps the upper endpoint at ``min(U, |g|)`` (the deleted row is a
logical of the child); a direct sum takes the minimum of the
endpoints; doubling maps the interval ``[L, U]`` to ``[L, 2U]`` on the full
and both sector intervals of the CSS child; halving meets the CSS full and
sector intervals and maps the met interval ``[L, U]`` to ``[ceil(L / 2), U]``. A witness is revalidated in the
child before it tightens an upper endpoint, and never widens one.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple

from machine.priced_calculus import (
    IDENTIFIERS,
    CodeState,
    DistanceLedger,
    Interval,
    Malformed,
    NoDerivation,
    Row,
    _min_upper,
    _transport_interval,
    challenge_code_type,
    in_span,
    support_mask,
)


# ---------------------------------------------------------------------------
# F_2 vectors
# ---------------------------------------------------------------------------


def _width(Q):
    """Bit width of one Pauli half over the labels ``Q`` (labels, not
    positions, index the bits, so the width is one more than the largest
    label)."""
    return (max(Q) + 1) if Q else 0


def _vector(x_support, z_support, width):
    """Pack an (X support, Z support) pair into one integer: the X half in
    the low ``width`` bits, the Z half in the next ``width`` bits."""
    value = 0
    for q in x_support:
        value |= 1 << q
    for q in z_support:
        value |= 1 << (width + q)
    return value




from machine.gf2 import (  # noqa: E402
    _basis_tuple as _basis_tuple,
    _basis as _basis,
    _rank as _rank,
    _in_span as _in_span,
)


def symplectic_inner_product(a, b):
    """Symplectic inner product, modulo 2, of two (X support, Z support)
    pairs: zero exactly when the two Pauli operators commute."""
    return (len(set(a[0]) & set(b[1])) + len(set(a[1]) & set(b[0]))) % 2


def pauli_weight(x_support, z_support):
    """Weight of the Pauli operator with the given supports: the number of
    qubits it acts on, a Y counted once."""
    return len(set(x_support) | set(z_support))


def _normalize_support(support, what):
    """Shape-check one support the way ``CodeState.add_check`` does: a list
    or tuple (else malformed), sorted (else no derivation), repeat-free (else
    malformed)."""
    if not isinstance(support, (list, tuple)):
        raise Malformed("%s support must be a list or tuple" % what)
    support = tuple(support)
    for q in support:
        if isinstance(q, bool) or not isinstance(q, int) or q < 0:
            raise Malformed("qubit labels must be nonnegative integers")
    if support != tuple(sorted(support)):
        raise NoDerivation("%s support must be sorted" % what)
    if len(set(support)) != len(support):
        raise Malformed("%s support may not repeat qubits" % what)
    return support


def _validate_output(result):
    """A child display that fails validation is a failed premise of the
    move, not malformed input (the inputs were validated already)."""
    try:
        result.validate()
    except ValueError as exc:
        raise NoDerivation(
            "transition output is not a well-formed stabilizer display: %s"
            % exc)


# ---------------------------------------------------------------------------
# State
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SymplecticRow:
    id: str
    x: Tuple[int, ...]
    z: Tuple[int, ...]

    def vector(self, width):
        return _vector(self.x, self.z, width)

    @property
    def weight(self):
        return pauli_weight(self.x, self.z)


class SymplecticState:
    """A presented stabilizer code: labels ``Q``, displayed rows, and the
    ``used`` identifier set (live and retired)."""

    def __init__(self, Q, rows, used=None):
        # Q in written order: X-SYMPLECTIC-DOUBLE reads it (card restriction).
        self.Q = tuple(Q)
        norm = []
        for r in rows:
            if not isinstance(r, SymplecticRow):
                r = SymplecticRow(r[0], tuple(sorted(r[1])), tuple(sorted(r[2])))
            else:
                r = SymplecticRow(r.id, tuple(sorted(r.x)), tuple(sorted(r.z)))
            norm.append(r)
        self.rows = tuple(norm)
        if used is None:
            used = frozenset(r.id for r in self.rows)
        self.used = frozenset(used)

    # ---- basic properties ----
    def n(self):
        return len(self.Q)

    def width(self):
        return _width(self.Q)

    def vectors(self):
        width = self.width()
        return [r.vector(width) for r in self.rows]

    def k(self):
        return self.n() - _rank(self.vectors())

    def w(self):
        ws = [r.weight for r in self.rows]
        return max(ws) if ws else 0

    def row_by_id(self, identifier):
        for r in self.rows:
            if r.id == identifier:
                return r
        return None

    def validate(self):
        Q = self.Q
        if (any(isinstance(q, bool) or not isinstance(q, int) or q < 0 for q in Q)
                or len(set(Q)) != len(Q)):
            raise ValueError("Q must be a finite, repeat-free list of "
                             "nonnegative qubit labels (J4)")
        qset = set(Q)
        live_ids = [r.id for r in self.rows]
        if len(set(live_ids)) != len(live_ids):
            raise ValueError("live row identifiers must be unique")
        if not set(live_ids) <= set(self.used):
            raise ValueError("every live row identifier must be in used")
        if any(identifier not in IDENTIFIERS for identifier in live_ids):
            raise ValueError("live row identifiers must belong to the fixed "
                             "identifier enumeration")
        if any(identifier not in IDENTIFIERS for identifier in self.used):
            raise ValueError("used identifiers must belong to the fixed "
                             "identifier enumeration")
        for r in self.rows:
            for side in (r.x, r.z):
                if any(isinstance(q, bool) or not isinstance(q, int) for q in side):
                    raise ValueError("qubit labels must be integers")
                if len(set(side)) != len(side):
                    raise ValueError("supports may not repeat qubits")
                if tuple(sorted(side)) != side:
                    raise ValueError("supports must be sorted")
            if not (set(r.x) | set(r.z)) <= qset:
                raise ValueError("row support must be contained in Q")
            if not r.x and not r.z:
                raise ValueError("a displayed row may not be the identity")
        # independence: rank == number of rows
        vecs = self.vectors()
        if _rank(vecs) != len(vecs):
            raise ValueError("displayed rows are dependent")
        # symplectic orthogonality: rows commute pairwise
        for i, ri in enumerate(self.rows):
            for rj in self.rows[i + 1:]:
                if symplectic_inner_product((ri.x, ri.z), (rj.x, rj.z)):
                    raise ValueError("symplectic orthogonality violated: rows "
                                     "%s and %s do not commute" % (ri.id, rj.id))
        if self.k() < 0:
            raise ValueError("rank exceeds qubit count")
        return True

    # ---- identifiers ----
    @staticmethod
    def _mint(used):
        """Canonical mint: the first identifier of the enumeration not in
        ``used`` (``spec/STATE_MODEL.md`` I3)."""
        for identifier in IDENTIFIERS:
            if identifier not in used:
                return identifier
        raise NoDerivation("fixed identifier enumeration exhausted")

    # ---- the symplectic kernel moves ----
    def skip(self):
        """``SYM-SKIP``: the identity."""
        return self

    def delete_check(self, identifier):
        """``SYM-DELETE-CHECK``: retire a displayed generator. Its identifier
        stays in ``used``. The deleted generator becomes a logical of the
        child, so the distance cannot rise."""
        row = self.row_by_id(identifier)
        if row is None:
            raise NoDerivation("DisplayedGenerator(%s, pres) fails" % identifier)
        width = self.width()
        others = [r.vector(width) for r in self.rows if r.id != identifier]
        if _in_span(row.vector(width), others):
            raise NoDerivation("Independent(%s; pres) fails" % identifier)
        result = SymplecticState(
            self.Q,
            tuple(r for r in self.rows if r.id != identifier),
            self.used,
        )
        _validate_output(result)
        return result

    def add_check(self, x_support, z_support):
        """``SYM-ADD-CHECK``: display a new generator. It must act on some
        qubit of ``Q``, commute with every displayed row, and lie outside
        their span; its identifier is the canonical mint."""
        x = _normalize_support(x_support, "added X")
        z = _normalize_support(z_support, "added Z")
        if not set(x) <= set(self.Q) or not set(z) <= set(self.Q):
            raise NoDerivation("added row is not a Pauli operator on Q")
        if not x and not z:
            raise NoDerivation("added row is the identity")
        for r in self.rows:
            if symplectic_inner_product((x, z), (r.x, r.z)):
                raise NoDerivation("added row does not commute with displayed "
                                   "row %s" % r.id)
        width = self.width()
        if _in_span(_vector(x, z, width), self.vectors()):
            raise NoDerivation("added row lies in the stabilizer span")
        identifier = self._mint(self.used)
        result = SymplecticState(
            self.Q,
            self.rows + (SymplecticRow(identifier, x, z),),
            self.used | frozenset((identifier,)),
        )
        _validate_output(result)
        return result

    @staticmethod
    def direct_sum(left, right):
        """``SYM-DIRECT-SUM``: disjoint qubit namespaces and disjoint
        ``used`` sets; ``Q`` is the concatenation ``Q_1 ++ Q_2`` in written
        order, rows are concatenated and ``used`` is united."""
        if not isinstance(left, SymplecticState) or not isinstance(right, SymplecticState):
            raise Malformed("SYM-DIRECT-SUM requires two SymplecticState inputs")
        if set(left.Q) & set(right.Q):
            raise NoDerivation("SYM-DIRECT-SUM qubit namespaces overlap")
        if set(left.used) & set(right.used):
            raise NoDerivation("SYM-DIRECT-SUM used sets overlap")
        result = SymplecticState(
            left.Q + right.Q,
            left.rows + right.rows,
            left.used | right.used,
        )
        _validate_output(result)
        return result

    # ---- the cross-layer moves of spec/TAXONOMY.md section 4.3 ----
    def doubling_pairs(self):
        """The halving data that undoes ``X-SYMPLECTIC-DOUBLE``: the ordered
        pairs ``(i, n + i)`` of the X copy and the Z copy of the ``i``-th qubit
        of ``Q``. Its paired order is ``0 .. 2n - 1``, the doubled namespace."""
        n = self.n()
        return tuple((i, n + i) for i in range(n))

    def _doubled_support(self, x_support, z_support):
        """The doubled support of a Pauli pair ``(x | z)``: position ``i`` for
        ``Q[i]`` in ``x`` and position ``n + i`` for ``Q[i]`` in ``z``."""
        n = self.n()
        position = {q: i for i, q in enumerate(self.Q)}
        return tuple(sorted([position[q] for q in x_support]
                            + [n + position[q] for q in z_support]))

    def double(self):
        """``X-SYMPLECTIC-DOUBLE`` (card: ``spec/OPERATIONAL_SEMANTICS.md``
        section 2, *Cross-sort rules*): the CSS state on the labels
        ``0 .. 2n - 1`` whose X rows are the natural rows ``(x | z)`` and whose
        Z rows are their swaps ``(z | x)``, in display order, minted
        canonically over this state's ``used`` set, X rows first. The card's
        retained display drops nothing on a validated (J2) parent."""
        n = self.n()
        Q2 = tuple(range(2 * n))
        used = set(self.used)
        rows = []
        for r in self.rows:
            identifier = self._mint(used)
            used.add(identifier)
            rows.append(Row(identifier, "X", self._doubled_support(r.x, r.z)))
        for r in self.rows:
            identifier = self._mint(used)
            used.add(identifier)
            rows.append(Row(identifier, "Z", self._doubled_support(r.z, r.x)))
        result = CodeState(Q2, tuple(rows), frozenset(used))
        try:
            result.validate()
        except Malformed as exc:
            raise NoDerivation(
                "doubled display is not a well-formed CSS display: %s" % exc)
        return result

    @staticmethod
    def _halving_data(css, pairs):
        """Read the typed halving data: an ordered list of pairs of integer
        labels (else malformed). Its paired order ``a_1 .. a_n, b_1 .. b_n``
        must be a permutation of the CSS state's ``Q`` (else no derivation),
        which makes it a fixed-point-free involution given as pairs. Returns
        the two lists ``(a_1 .. a_n)`` and ``(b_1 .. b_n)``."""
        if not isinstance(pairs, (list, tuple)):
            raise Malformed("halving data must be a list of qubit pairs")
        firsts = []
        seconds = []
        for pair in pairs:
            if (not isinstance(pair, (list, tuple)) or len(pair) != 2
                    or any(isinstance(q, bool) or not isinstance(q, int) for q in pair)):
                raise Malformed("each halving pair must be two integer labels")
            firsts.append(pair[0])
            seconds.append(pair[1])
        paired = firsts + seconds
        if len(set(paired)) != len(paired) or sorted(paired) != sorted(css.Q):
            raise NoDerivation("the paired order of the halving data is not a "
                               "permutation of Q")
        return tuple(firsts), tuple(seconds)

    @staticmethod
    def _halve_support(support, firsts, seconds):
        """The Pauli pair of a parent support: X on ``i`` when ``a_i`` is in
        the support, Z on ``i`` when ``b_i`` is."""
        members = set(support)
        x = tuple(i for i, a in enumerate(firsts) if a in members)
        z = tuple(i for i, b in enumerate(seconds) if b in members)
        return x, z

    @classmethod
    def halve(cls, css, pairs):
        """``X-SYMPLECTIC-HALVE`` (card: ``spec/OPERATIONAL_SEMANTICS.md``
        section 2, *Cross-sort rules*): along ordered halving data
        ``[(a_1, b_1), ..., (a_n, b_n)]`` whose paired order is a permutation
        of ``Q`` and which exchanges the two sector row spaces, the
        stabilizer-sort state on ``0 .. n - 1`` (qubit ``i`` the pair
        ``(a_i, b_i)``) with one row per parent X row, in display order: X on
        ``i`` when ``a_i`` is in the row's support and Z on ``i`` when ``b_i``
        is. The rows are minted canonically over the parent's ``used`` set;
        the parent's Z rows have no image."""
        if not isinstance(css, CodeState):
            raise Malformed("X-SYMPLECTIC-HALVE requires a CodeState input")
        css.validate()
        firsts, seconds = cls._halving_data(css, pairs)
        partner = {}
        for a, b in zip(firsts, seconds):
            partner[a] = b
            partner[b] = a
        x_masks = [row.mask for row in css.sector_rows("X")]
        z_masks = [row.mask for row in css.sector_rows("Z")]
        for row in css.sector_rows("X"):
            image = support_mask(tuple(sorted(partner[q] for q in row.support)))
            if not in_span(image, z_masks):
                raise NoDerivation("the involution does not map the X row "
                                   "space into the Z row space (row %s)" % row.id)
        for row in css.sector_rows("Z"):
            image = support_mask(tuple(sorted(partner[q] for q in row.support)))
            if not in_span(image, x_masks):
                raise NoDerivation("the involution does not map the Z row "
                                   "space into the X row space (row %s)" % row.id)
        used = set(css.used)
        rows = []
        for row in css.sector_rows("X"):
            x, z = cls._halve_support(row.support, firsts, seconds)
            identifier = cls._mint(used)
            used.add(identifier)
            rows.append(SymplecticRow(identifier, x, z))
        result = cls(tuple(range(len(firsts))), tuple(rows), frozenset(used))
        _validate_output(result)
        return result

    # ---- CSS interop (issue #294) ----
    @classmethod
    def from_css(cls, state):
        """Convert a CSS ``CodeState`` to a symplectic state (display order
        X rows, then Z rows)."""
        if not isinstance(state, CodeState):
            raise TypeError("expected a CodeState")
        rows = []
        for r in state.rows:
            if r.sector == "X":
                rows.append(SymplecticRow(r.id, tuple(r.support), ()))
            elif r.sector == "Z":
                rows.append(SymplecticRow(r.id, (), tuple(r.support)))
        return cls(state.Q, rows, state.used)

    def to_css(self):
        """Return a CSS ``CodeState`` if every check is pure X or pure Z."""
        rows = []
        for r in self.rows:
            if r.z and r.x:
                raise ValueError("not a CSS code: mixed X/Z check")
            if r.x and not r.z:
                rows.append(Row(r.id, "X", r.x))
            elif r.z and not r.x:
                rows.append(Row(r.id, "Z", r.z))
        return CodeState(self.Q, tuple(rows), self.used)

    def as_json(self):
        return {
            "Q": list(self.Q),
            "rows": [{"id": r.id, "x": list(r.x), "z": list(r.z)} for r in self.rows],
            "used": sorted(self.used),
        }

    # ---- challenge entries ----
    @classmethod
    def from_challenge(cls, document):
        """Import a stabilizer qLDPC challenge entry (``code_type:
        "stabilizer"``, ``checks.S``) as a ``SymplecticState``.

        Each generator ``{"X": [...], "Z": [...]}`` is a row ``(x | z)`` on
        the labels ``0 .. n - 1``; rows keep their presented order after
        dependent rows are removed (the CSS ingestion discipline), and are
        named ``a1, a2, ...`` from the fixed enumeration. The display must
        validate (J1-J5: labels in ``Q``, no identity row, pairwise
        commuting, independent), and the declared ``n`` and ``k`` must agree
        with the imported display. No distance is read here."""
        try:
            if challenge_code_type(document) != "stabilizer":
                raise ValueError("a CSS entry (checks.X, checks.Z) is ingested "
                                 "by CodeState.from_challenge")
            n = document["n"]
            if not isinstance(n, int) or isinstance(n, bool) or n < 1:
                raise ValueError("n must be a positive integer")
            Q = tuple(range(n))
            width = _width(Q)
            rows = []
            vectors = []
            for generator in document["checks"]["S"]:
                if not isinstance(generator, dict) or not set(generator) <= {"X", "Z"}:
                    raise ValueError("each generator is an object with X and Z lists")
                x = _normalize_support(tuple(sorted(generator.get("X", []))), "X")
                z = _normalize_support(tuple(sorted(generator.get("Z", []))), "Z")
                if not set(x) | set(z) <= set(Q):
                    raise ValueError("a generator acts outside 0 .. n - 1")
                if not x and not z:
                    raise ValueError("a generator is the identity")
                vector = _vector(x, z, width)
                if _in_span(vector, vectors):
                    continue
                vectors.append(vector)
                rows.append(SymplecticRow(IDENTIFIERS[len(rows)], x, z))
            state = cls(Q, tuple(rows))
            state.validate()
        except (KeyError, TypeError, ValueError, Malformed, NoDerivation) as exc:
            raise Malformed("not a stabilizer qLDPC challenge document: %s" % exc)
        declared_k = document.get("k")
        if (not isinstance(declared_k, int) or isinstance(declared_k, bool)
                or declared_k != state.k()):
            raise Malformed("declared k does not match the imported display")
        return state

    def to_challenge_checks(self, relabel=None):
        """The display as ``checks`` of a stabilizer challenge entry,
        ``{"S": [{"X": [...], "Z": [...]}, ...]}``, through ``relabel``
        (default: the labels themselves)."""
        relabel = relabel or {q: q for q in self.Q}
        return {"S": [{"X": sorted(relabel[q] for q in r.x),
                       "Z": sorted(relabel[q] for q in r.z)} for r in self.rows]}

    def __repr__(self):
        return ("SymplecticState(n=%d, k=%d, rows=%d)"
                % (self.n(), self.k(), len(self.rows)))


def is_css(state):
    return all((not r.x or not r.z) for r in state.rows)


def halve_with_ledger(css_state, css_ledger, pairs):
    """``X-SYMPLECTIC-HALVE`` of a CSS parent with its ledger:
    ``(stabilizer_state, stabilizer_ledger)``. The state transition checks
    the halving data's premise; the ledger is transported by
    ``SymplecticLedger.halve``. This is the callable
    `machine.stabilizer_source.StabilizerSource` takes as ``halve=``, so
    the search modules need not import this transcription."""
    state = SymplecticState.halve(css_state, pairs)
    return state, SymplecticLedger.halve(css_ledger, css_state, state, pairs)


def random_stabilizer_state(rng, q_labels, *, rows=None, max_attempts=2000):
    """A well-formed random stabilizer-sort state on ``q_labels`` (seeded
    by ``rng``, a ``random.Random``; budget-bounded by ``max_attempts``).

    Rows are drawn as uniformly random Pauli pairs and kept when they
    commute with, and are independent of, the rows already kept, until
    ``rows`` are kept (default: a random count below ``n``) or the attempts
    run out. Identifiers are the canonical mints ``a1, a2, ...``. Promoted
    from the conformance harness as a search seed generator;
    it is search control and makes no claim about the codes it draws."""
    labels = sorted(q_labels)
    n = len(labels)
    width = _width(labels)
    target = (rng.randrange(0, n) if n else 0) if rows is None else rows
    kept = []
    vectors = []
    attempts = 0
    while len(kept) < target and attempts < max_attempts:
        attempts += 1
        x, z = [], []
        for q in labels:
            pauli = rng.choice("IXZY")
            if pauli in "XY":
                x.append(q)
            if pauli in "ZY":
                z.append(q)
        if not x and not z:
            continue
        if any(symplectic_inner_product((x, z), (r.x, r.z)) for r in kept):
            continue
        vector = _vector(x, z, width)
        if _in_span(vector, vectors):
            continue
        kept.append(SymplecticRow(IDENTIFIERS[len(kept)], tuple(x), tuple(z)))
        vectors.append(vector)
    state = SymplecticState(tuple(labels), tuple(kept))
    state.validate()
    return state


# ---------------------------------------------------------------------------
# Witnesses and the ledger
# ---------------------------------------------------------------------------


def validate_pauli_witness(state, x_support, z_support, claimed_weight):
    """A Pauli witness is an upper bound on the distance: it commutes with
    every displayed row, lies outside the stabilizer span, and has the
    claimed weight. Anything else is a failed premise, not a widened
    interval."""
    x = tuple(sorted(x_support))
    z = tuple(sorted(z_support))
    if (len(set(x)) != len(x) or len(set(z)) != len(z)
            or not set(x) <= set(state.Q) or not set(z) <= set(state.Q)):
        raise NoDerivation("witness support is not a subset of Q")
    if not x and not z:
        raise NoDerivation("witness is the identity")
    if pauli_weight(x, z) != claimed_weight:
        raise NoDerivation("witness weight does not match its support")
    for r in state.rows:
        if symplectic_inner_product((x, z), (r.x, r.z)):
            raise NoDerivation("witness does not commute with displayed row %s" % r.id)
    if _in_span(_vector(x, z, state.width()), state.vectors()):
        raise NoDerivation("witness lies in the stabilizer span")
    return True


class SymplecticLedger:
    """Consumer-side interval for the Pauli distance of a symplectic state,
    with Pauli witnesses and recorded conditions."""

    MOVES = ("SYM-SKIP", "SYM-ADD-CHECK", "SYM-DELETE-CHECK")

    def __init__(self, full, witnesses=None, conditions=None):
        if not isinstance(full, Interval):
            raise Malformed("ledger interval must be an Interval")
        self.full = full
        self.witnesses = [dict(w) for w in (witnesses or [])]
        self.conditions = list(conditions or [])

    def copy(self):
        return SymplecticLedger(self.full,
                                [dict(w) for w in self.witnesses],
                                list(self.conditions))

    def record_witness(self, state, x_support, z_support, source="consumer witness"):
        x = tuple(sorted(x_support))
        z = tuple(sorted(z_support))
        weight = pauli_weight(x, z)
        validate_pauli_witness(state, x, z, weight)
        self.witnesses.append({"x": list(x), "z": list(z), "value": weight,
                               "source": source})

    def _valid_witnesses(self, state):
        valid = []
        seen = set()
        for witness in self.witnesses:
            x = tuple(sorted(witness["x"]))
            z = tuple(sorted(witness["z"]))
            try:
                validate_pauli_witness(state, x, z, witness["value"])
            except NoDerivation:
                continue
            if (x, z) not in seen:
                valid.append({"x": list(x), "z": list(z), "value": witness["value"],
                              "source": witness.get("source", "consumer witness")})
                seen.add((x, z))
        return valid

    def _tightened(self, state, interval):
        """Tighten the upper endpoint by the lightest witness valid in
        ``state``; never widen."""
        valid = self._valid_witnesses(state)
        if not valid:
            return interval
        best = min(w["value"] for w in valid)
        return _transport_interval(interval.lower, _min_upper(interval.upper, best))

    def propagate(self, operation, new_state, parent_state=None):
        """Transport through one unary move of the symplectic kernel, by the
        interval rules of ``spec/JUDGMENT_LAYER.md`` section 2o. A deletion
        reads the deleted row from ``parent_state`` (required for
        ``SYM-DELETE-CHECK``) to apply the cap ``min(U, |g|)``."""
        if not isinstance(operation, dict):
            raise Malformed("operation must be an object")
        op = operation.get("op")
        out = self.copy()
        if op == "SYM-SKIP":
            pass
        elif op == "SYM-ADD-CHECK":
            # An added check never lowers the distance (the child's logicals
            # are logicals of the parent): the lower endpoint carries, the
            # upper endpoint is rebuilt from witnesses valid in the child.
            out.full = Interval(self.full.lower, None)
        elif op == "SYM-DELETE-CHECK":
            # A deleted generator g is a logical of the child (so k' = k + 1 >= 1
            # and the distance is finite), and the distance cannot rise: the
            # lower endpoint resets to zero and the upper endpoint is
            # min(U, |g|), |g| the Pauli weight of g (JUDGMENT_LAYER.md 2o;
            # Lean stabDelete_interval_sound).
            if not isinstance(parent_state, SymplecticState):
                raise Malformed("SYM-DELETE-CHECK transport needs the parent "
                                "SymplecticState to read the deleted row")
            row = parent_state.row_by_id(operation.get("row_id"))
            if row is None:
                raise Malformed("SYM-DELETE-CHECK row_id names no displayed "
                                "row of the parent")
            out.full = Interval(0, _min_upper(self.full.upper, row.weight))
        else:
            raise Malformed("operation is outside the symplectic move set: %s" % op)
        out.full = out._tightened(new_state, out.full)
        return out

    @staticmethod
    def direct_sum(left, right):
        """``SYM-DIRECT-SUM``: the distance of a direct sum is the minimum
        of the factors' distances, so both endpoints combine by ``min``. A
        factor's witness, extended by the identity, is a witness of the
        sum."""
        if not isinstance(left, SymplecticLedger) or not isinstance(right, SymplecticLedger):
            raise Malformed("SYM-DIRECT-SUM requires two SymplecticLedger inputs")
        return SymplecticLedger(
            Interval(_min_upper(left.full.lower, right.full.lower),
                     _min_upper(left.full.upper, right.full.upper)),
            left.witnesses + right.witnesses,
            left.conditions + right.conditions,
        )

    def double(self, state, css_state):
        """``X-SYMPLECTIC-DOUBLE`` transport into a CSS ``DistanceLedger``.
        Every X logical of the doubled code is a logical of the parent read
        in the two copies, and a parent logical of weight ``w`` gives an X
        and a Z logical of the double of weight at most ``2w``; so each
        sector distance and the full distance lie in ``[d, 2d]``, and
        ``[L, U]`` maps to ``[L, 2U]``. Parent witnesses are converted and
        revalidated in the child."""
        lower = self.full.lower
        upper = None if self.full.upper is None else 2 * self.full.upper
        interval = Interval(lower, upper)
        ledger = DistanceLedger(interval, {"X": interval, "Z": interval},
                                witnesses={"X": [], "Z": []},
                                conditions=list(self.conditions))
        for witness in self._valid_witnesses(state):
            x = witness["x"]
            z = witness["z"]
            x_side = state._doubled_support(x, z)
            z_side = state._doubled_support(z, x)
            for side, support in (("X", x_side), ("Z", z_side)):
                try:
                    ledger.record_witness(css_state, side, support,
                                          source="doubled %s" % witness.get("source", "witness"))
                except NoDerivation:
                    continue
        for side in ("X", "Z"):
            valid = ledger._valid_witnesses(css_state, side)
            if valid:
                best = min(w["value"] for w in valid)
                ledger.sector[side] = _transport_interval(
                    ledger.sector[side].lower,
                    _min_upper(ledger.sector[side].upper, best))
        ledger.full = _transport_interval(
            ledger.full.lower,
            _min_upper(ledger.full.upper,
                       _min_upper(ledger.sector["X"].upper, ledger.sector["Z"].upper)))
        ledger.conditions.append({
            "cell": "X-SYMPLECTIC-DOUBLE interval",
            "status": "machine-side",
            "source": "the symplectic move set (2026-11-10)",
        })
        return ledger

    @classmethod
    def halve(cls, css_ledger, css_state, sym_state, pairs):
        """``X-SYMPLECTIC-HALVE`` transport from a CSS ``DistanceLedger``.
        The parent is the double of the child up to relabeling, so the
        parent's distance lies in ``[d', 2d']``. The parent's full and sector
        intervals are met (``d = d_X = d_Z`` on a halving parent) and the met
        interval ``[L, U]`` maps to ``[ceil(L / 2), U]``. Parent sector
        witnesses fold to Pauli witnesses and are revalidated in the
        child."""
        if not isinstance(css_ledger, DistanceLedger):
            raise Malformed("X-SYMPLECTIC-HALVE requires a DistanceLedger input")
        # Ruling 6 (spec/JUDGMENT_LAYER.md section 2o): on a halving parent
        # d = d_X = d_Z, so the three parent intervals are met first.
        parents = [css_ledger.full] + [css_ledger.sector[s] for s in ("X", "Z")
                                       if s in css_ledger.sector]
        lowers = [i.lower for i in parents]
        lower = None if any(x is None for x in lowers) else max(lowers)
        upper = None
        for i in parents:
            upper = _min_upper(upper, i.upper)
        if lower is not None and upper is not None and lower > upper:
            raise Malformed("the parent's full and sector intervals are inconsistent")
        if lower is not None:
            lower = (lower + 1) // 2
        interval = Interval(lower, upper)
        out = cls(interval, conditions=list(css_ledger.conditions))
        firsts, seconds = SymplecticState._halving_data(css_state, pairs)
        for side in ("X", "Z"):
            for witness in css_ledger._valid_witnesses(css_state, side):
                # An X witness is a Pauli witness; a Z witness is one after
                # swapping its halves (Lean `halveWitness`).
                x, z = SymplecticState._halve_support(witness["support"], firsts, seconds)
                if side == "Z":
                    x, z = z, x
                try:
                    out.record_witness(sym_state, x, z,
                                       source="halved %s" % witness.get("source", "witness"))
                except NoDerivation:
                    continue
        out.full = out._tightened(sym_state, out.full)
        out.conditions.append({
            "cell": "X-SYMPLECTIC-HALVE interval",
            "status": "machine-side",
            "source": "the symplectic move set (2026-11-10)",
        })
        return out

    @classmethod
    def from_challenge(cls, state, document, *, lower_bound=None, source=None):
        """A ledger for a stabilizer challenge entry ingested as ``state``.

        The upper endpoint comes only from the entry's Pauli witness
        (``distance.P.witness``, ``{"X": [...], "Z": [...]}``), validated in
        ``state``; the claimed value is never read. A witness that does not
        validate refuses the entry (`Malformed`). The lower endpoint is 0
        unless the caller supplies ``lower_bound`` with its ``source`` (off
        by default, as for CSS parents): it is then an input, recorded as an
        ``input lower bound`` condition, never a computed fact."""
        out = cls(Interval(0, None))
        distance = document.get("distance") if isinstance(document, dict) else None
        pauli = distance.get("P") if isinstance(distance, dict) else None
        witness = pauli.get("witness") if isinstance(pauli, dict) else None
        if witness is not None:
            if not isinstance(witness, dict):
                raise Malformed("distance.P.witness must be an object with X and Z")
            try:
                out.record_witness(state, witness.get("X", []), witness.get("Z", []),
                                   source="challenge entry witness")
            except (NoDerivation, TypeError) as exc:
                raise Malformed("the entry's Pauli witness does not validate: %s" % exc)
        out.full = out._tightened(state, out.full)
        if lower_bound is not None:
            if (isinstance(lower_bound, bool) or not isinstance(lower_bound, int)
                    or lower_bound < 0 or not source):
                raise Malformed("a supplied lower bound is a nonnegative integer "
                                "with a source")
            if out.full.upper is not None and lower_bound > out.full.upper:
                raise Malformed("the supplied lower bound is above the entry's "
                                "witness")
            out.full = Interval(lower_bound, out.full.upper)
            out.conditions.append({"cell": "input lower bound", "property": "d",
                                   "source": source})
        return out

    def decide(self, target):
        if not isinstance(target, int) or isinstance(target, bool) or target < 1:
            raise Malformed("target must be a positive integer")
        if self.full.lower is None or self.full.lower >= target:
            return "certify"
        if self.full.upper is not None and self.full.upper < target:
            return "prune"
        return "re-measure"

    def as_json(self):
        return {
            "d": self.full.as_json(),
            "conditional_inputs": list(self.conditions),
            "witnesses": [dict(w) for w in self.witnesses],
        }


# ---------------------------------------------------------------------------
# Operation dispatch (fixtures)
# ---------------------------------------------------------------------------


def apply_symplectic_operation(state, operation):
    """Apply one move named by an operation object; the cross-layer moves
    change the state type (``X-SYMPLECTIC-DOUBLE`` returns a ``CodeState``,
    ``X-SYMPLECTIC-HALVE`` takes one)."""
    if not isinstance(operation, dict):
        raise Malformed("operation must be an object")
    op = operation.get("op")
    if op == "SYM-SKIP":
        return state.skip()
    if op == "SYM-DELETE-CHECK":
        return state.delete_check(operation.get("row_id"))
    if op == "SYM-ADD-CHECK":
        return state.add_check(operation.get("x", []), operation.get("z", []))
    if op == "SYM-DIRECT-SUM":
        return SymplecticState.direct_sum(state, operation.get("right_state"))
    if op == "X-SYMPLECTIC-DOUBLE":
        return state.double()
    if op == "X-SYMPLECTIC-HALVE":
        return SymplecticState.halve(state, operation.get("pairs"))
    raise Malformed("operation is outside the symplectic move set: %s" % op)
