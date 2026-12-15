"""`E-DECOUPLE`: the certificate-checked translation-invariant decoupling move.

Transcribed from ``spec/OPERATIONAL_SEMANTICS.md`` (``E-DECOUPLE`` card and
section 4.57) after the dated maintainer decision of 2026-11-27
that admitted the certificate-checked relation of
``DECOUPLING_CONSTRUCTOR.md`` as a command production.

The command reads the presented state ``C`` on a finite torus. Its typed
argument is ``(L; q; A; gamma; T_X, T_Z)``:

* ``L``: the periods ``L_1, ..., L_D >= 1`` of the torus group
  ``G = Z_{L_1} x ... x Z_{L_D}``, whose cells are enumerated in
  lexicographic order (``cells``);
* ``q``: the number of sites per cell of ``C``; the premise ``|Q| = q |G|``
  places the ``i``-th label of sorted ``Q`` at cell ``i // q`` and site
  ``i % q`` (the torus presentation);
* ``A``: the ancilla sectors, one per ancilla site ``q + j``; ancilla
  ``(g, q + j)`` gets the label ``max(Q) + 1 + index(g) |A| + j`` and the
  single-qubit row of sector ``A[j]``;
* ``gamma``: a circuit of translation-invariant gates ``("sum", c, t, f)``
  and ``("swap", a, b)`` on the ``q + |A|`` sites;
* ``T_X``, ``T_Z``: the target's matrices over ``F_2[G]`` with ``q + |A|``
  columns.

The command factors as ``extend(Delta; ancillas) ; cnotSwap(U_gamma)``,
guarded by the certificate premise that the image spans the target display in
each sector. Nothing here runs the decoupling algorithm of He, Wang, Song,
and Gu (arXiv 2610.40592); the circuit is the certificate, and the source's
criterion is only its account of when a certificate exists.
"""

from __future__ import annotations

import itertools

from machine.gf2 import rank
from machine.state import CodeState, Malformed, NoDerivation, Row, support_mask


def _positive_int(value, name, minimum=1):
    if isinstance(value, bool) or not isinstance(value, int) or value < minimum:
        raise Malformed("E-DECOUPLE %s must be an integer >= %d" % (name, minimum))
    return value


def validate_periods(periods):
    if not isinstance(periods, (list, tuple)) or not periods:
        raise Malformed("E-DECOUPLE periods must be a nonempty list of positive integers")
    return tuple(_positive_int(p, "period") for p in periods)


def cells(periods):
    """The cells of the torus group, in lexicographic order."""
    return list(itertools.product(*[range(p) for p in periods]))


def validate_ancillas(ancillas):
    if not isinstance(ancillas, (list, tuple)):
        raise Malformed("E-DECOUPLE ancillas must be a list of sectors 'X' or 'Z'")
    for sector in ancillas:
        if sector not in ("X", "Z"):
            raise Malformed("E-DECOUPLE ancilla sector must be 'X' or 'Z'")
    return tuple(ancillas)


def _exponent(alpha, periods, label):
    if not isinstance(alpha, (list, tuple)) or len(alpha) != len(periods):
        raise Malformed("E-DECOUPLE exponent in %s must have length %d" % (label, len(periods)))
    coords = []
    for coord, period in zip(alpha, periods):
        if isinstance(coord, bool) or not isinstance(coord, int):
            raise Malformed("E-DECOUPLE exponent coordinates in %s must be integers" % label)
        coords.append(coord % period)
    return tuple(coords)


def validate_poly(entry, periods, label):
    """An element of F_2[G]: a collection of exponent tuples, reduced mod 2."""
    if not isinstance(entry, (list, tuple, set, frozenset)):
        raise Malformed("E-DECOUPLE %s must be a list of exponent tuples" % label)
    out = set()
    for alpha in entry:
        out ^= {_exponent(alpha, periods, label)}
    return frozenset(out)


def validate_poly_matrix(matrix, columns, periods, name):
    if not isinstance(matrix, (list, tuple)):
        raise Malformed("E-DECOUPLE %s must be a list of rows" % name)
    rows = []
    for i, row in enumerate(matrix):
        if not isinstance(row, (list, tuple)) or len(row) != columns:
            raise Malformed("E-DECOUPLE %s[%d] must have %d entries" % (name, i, columns))
        rows.append([validate_poly(entry, periods, "%s[%d][%d]" % (name, i, a))
                     for a, entry in enumerate(row)])
    return rows


def validate_circuit(circuit, sites, periods):
    if not isinstance(circuit, (list, tuple)):
        raise Malformed("E-DECOUPLE circuit must be a list of gates")
    gates = []
    for idx, gate in enumerate(circuit):
        if not isinstance(gate, (list, tuple)) or not gate:
            raise Malformed("E-DECOUPLE gate %d must be a nonempty list" % idx)
        kind = gate[0]

        def site(value, what):
            if isinstance(value, bool) or not isinstance(value, int) or not 0 <= value < sites:
                raise Malformed("E-DECOUPLE gate %d %s must be a site in 0..%d"
                                % (idx, what, sites - 1))
            return value

        if kind == "swap" and len(gate) == 3:
            gates.append(("swap", site(gate[1], "site a"), site(gate[2], "site b")))
        elif kind == "sum" and len(gate) == 4:
            c, t = site(gate[1], "site c"), site(gate[2], "site t")
            if c == t:
                raise Malformed("E-DECOUPLE sum gate %d requires c != t" % idx)
            gates.append(("sum", c, t, validate_poly(gate[3], periods, "gate %d polynomial" % idx)))
        else:
            raise Malformed("E-DECOUPLE gate %d must be ('sum', c, t, f) or ('swap', a, b)" % idx)
    return gates


def _cell_index(cell, periods):
    index = 0
    for c, p in zip(cell, periods):
        index = index * p + c % p
    return index


def torus_labels(state, periods, sites, ancillas):
    """The torus presentation of ``state`` with its ancillas.

    Returns ``(label, delta)`` where ``label[(cell_index, site)]`` is the
    qubit label of a site and ``delta`` the ancilla labels in increasing
    order. ``|Q| != sites |G|`` has no derivation.
    """
    group = cells(periods)
    if len(state.Q) != sites * len(group):
        raise NoDerivation("E-DECOUPLE torus presentation needs |Q| = q |G| (%d != %d * %d)"
                           % (len(state.Q), sites, len(group)))
    qs = sorted(state.Q)
    base = qs[-1] + 1
    label = {}
    for ci in range(len(group)):
        for a in range(sites):
            label[(ci, a)] = qs[ci * sites + a]
        for j in range(len(ancillas)):
            label[(ci, sites + j)] = base + ci * len(ancillas) + j
    delta = [base + i for i in range(len(group) * len(ancillas))]
    return label, delta


def polynomial_display(matrix, periods, label):
    """Rows of a polynomial matrix on the torus: for row ``i`` and cell ``g``,
    the support ``{(g - alpha, a) : alpha in H[i][a]}`` (mod 2)."""
    group = cells(periods)
    rows = []
    for row in matrix:
        for g in group:
            support = set()
            for a, entry in enumerate(row):
                for alpha in entry:
                    cell = tuple((x - y) % p for x, y, p in zip(g, alpha, periods))
                    support ^= {label[(_cell_index(cell, periods), a)]}
            rows.append(tuple(sorted(support)))
    return rows


def physical_gates(gates, periods, label):
    """The circuit as label-level gates: ``("cnot", control, target)`` and
    ``("swap", a, b)``. ``("sum", c, t, f)`` is the set of CNOTs with control
    ``(g + alpha, t)`` and target ``(g, c)`` for every cell ``g`` and every
    ``alpha`` in ``f``; they commute, since no qubit is both a control and a
    target."""
    group = cells(periods)
    out = []
    for gate in gates:
        if gate[0] == "swap":
            _, a, b = gate
            for g in group:
                ci = _cell_index(g, periods)
                out.append(("swap", label[(ci, a)], label[(ci, b)]))
        else:
            _, c, t, f = gate
            for g in group:
                for alpha in sorted(f):
                    control = tuple((x + y) % p for x, y, p in zip(g, alpha, periods))
                    out.append(("cnot", label[(_cell_index(control, periods), t)],
                                label[(_cell_index(g, periods), c)]))
    return out


def apply_gates(sector, support, gates):
    """Image of a support under the label-level gates: ``CNOT(c, t)`` maps
    ``X_c`` to ``X_c X_t`` and ``Z_t`` to ``Z_c Z_t``."""
    current = set(support)
    for kind, a, b in gates:
        if kind == "swap":
            ina, inb = a in current, b in current
            if ina != inb:
                current ^= {a, b}
        elif sector == "X":
            if a in current:
                current ^= {b}
        else:
            if b in current:
                current ^= {a}
    return tuple(sorted(current))


def circuit_matrix(qubits, gates):
    """``U_gamma`` over ``qubits`` (sorted ``Q`` with its ancillas), as a 0/1
    matrix: ``C-COLUMN-CNOT`` maps X-rows by ``U^{-1}`` and Z-rows by
    ``U^T``, so ``U^{-1} = E_1 ... E_m`` for the elementary matrices ``E_i``
    of the gates in order, and ``U = E_m ... E_1``."""
    pos = {q: i for i, q in enumerate(qubits)}
    n = len(qubits)
    # Row i of U^{-1} is the X-image of the single-qubit X on qubit i.
    inverse = [[0] * n for _ in range(n)]
    for i, q in enumerate(qubits):
        for image in apply_gates("X", (q,), gates):
            inverse[i][pos[image]] = 1
    # Column j of U is the Z-image of the single-qubit Z on qubit j
    # (Z-rows map by U^T, so the image of e_j is row j of U^T).
    forward = [[0] * n for _ in range(n)]
    for j, q in enumerate(qubits):
        for image in apply_gates("Z", (q,), gates):
            forward[pos[image]][j] = 1
    return forward, inverse


def _same_span(rows_a, rows_b):
    masks_a = [support_mask(r) for r in rows_a]
    masks_b = [support_mask(r) for r in rows_b]
    joint = rank(masks_a + masks_b)
    return joint == rank(masks_a) == rank(masks_b)


def _commute(xs, zs):
    return all(len(set(x) & set(z)) % 2 == 0 for x in xs for z in zs)


def parse(operation):
    """The typed argument of an ``E-DECOUPLE`` step, validated (malformed
    otherwise). Canonical keys: ``periods``, ``sites``, ``ancillas``,
    ``circuit``, ``target_x``, ``target_z``."""
    allowed = {"op", "periods", "sites", "ancillas", "circuit", "target_x",
               "target_z", "hypothesis", "witnesses"}
    extra = sorted(set(operation) - allowed)
    if extra:
        raise Malformed("E-DECOUPLE received unexpected key(s) %s"
                        % ", ".join(repr(k) for k in extra))
    for key in ("periods", "sites", "circuit", "target_x", "target_z"):
        if key not in operation:
            raise Malformed("E-DECOUPLE requires %r" % key)
    periods = validate_periods(operation["periods"])
    sites = _positive_int(operation["sites"], "sites")
    ancillas = validate_ancillas(operation.get("ancillas", ()))
    total = sites + len(ancillas)
    gates = validate_circuit(operation["circuit"], total, periods)
    target_x = validate_poly_matrix(operation["target_x"], total, periods, "target_x")
    target_z = validate_poly_matrix(operation["target_z"], total, periods, "target_z")
    return periods, sites, ancillas, gates, target_x, target_z


def decouple(state, periods, sites, ancillas, gates, target_x, target_z):
    """Evaluate ``decouple(L; q; A; gamma; T_X, T_Z)`` on ``state``.

    Returns ``(child, info)``; ``info`` carries ``U``, ``U^{-1}``, the
    ancilla labels and the gate list. Every failed premise is a
    ``NoDerivation``.
    """
    label, delta = torus_labels(state, periods, sites, ancillas)
    group = cells(periods)
    additions = []
    for ci in range(len(group)):
        for j, sector in enumerate(ancillas):
            additions.append((sector, (label[(ci, sites + j)],)))
    goal_x = polynomial_display(target_x, periods, label)
    goal_z = polynomial_display(target_z, periods, label)
    if not _commute(goal_x, goal_z):
        raise NoDerivation("E-DECOUPLE target rows do not commute (T_X T_Z^dagger != 0)")
    extended = state.extend_code(tuple(delta), additions) if delta else state
    phys = physical_gates(gates, periods, label)
    rows = tuple(Row(row.id, row.sector, apply_gates(row.sector, row.support, phys))
                 for row in extended.rows)
    child = CodeState(extended.Q, rows, extended.used)
    child.validate()
    image_x = [row.support for row in child.rows if row.sector == "X"]
    image_z = [row.support for row in child.rows if row.sector == "Z"]
    if not (_same_span(image_x, goal_x) and _same_span(image_z, goal_z)):
        raise NoDerivation("E-DECOUPLE certificate fails: the image does not span the target rows")
    forward, inverse = circuit_matrix(child.Q, phys)
    return child, {"U": forward, "U_inverse": inverse, "delta": delta,
                   "additions": additions, "physical_gates": phys}


def rho(forward, inverse):
    """The four norms of ``U`` (``JUDGMENT_LAYER.md`` section 2k)."""
    n = len(forward)

    def max_row(M):
        return max((sum(row) for row in M), default=0)

    def max_col(M):
        return max((sum(M[i][j] for i in range(n)) for j in range(n)), default=0)

    return {"X": max_row(inverse), "X_inverse": max_row(forward),
            "Z": max_col(forward), "Z_inverse": max_col(inverse)}


__all__ = [
    "cells",
    "torus_labels",
    "polynomial_display",
    "physical_gates",
    "apply_gates",
    "circuit_matrix",
    "parse",
    "decouple",
    "rho",
]
