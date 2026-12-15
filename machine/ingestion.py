"""External code ingestion: a matrix presentation to a Lean `CodeState`.

The contract is `spec/REPRESENTATION.md` §9. A presentation is a document
of the shape `CodeState.from_challenge` accepts: a qubit count ``n``, a
logical count ``k``, and ``checks`` with one list of supports per sector.

Three things are produced from it.

* The ingested state (`ingest`). The rows of each sector are put in
  canonical order (each support sorted, then the rows sorted) and the
  first independent ones are retained, so two presentations with the same
  binding hash give the same state.
* The binding hash (`checks_sha256`): sha256 over the compact JSON of
  ``{"X": rows, "Z": rows}`` in canonical order. It is the
  ``checks_sha256`` of qldpc-challenge's ``verify/check_certs.py`` for a
  CSS entry, digit for digit.
* A Lean block (`lean_ingestion_block`): the presentation as a literal,
  the recorded hash, the state, and the theorem that the state is an
  ingestion of the literal (`presentationBinds`,
  `lean/CodeCalculus/Ingestion.lean`), by kernel ``decide``.

`ingest_with_report` and `export_challenge` are the two directions for a
campaign script: which presented row became which ``Row.id``, and a child
state as a presentation on ``0 .. n - 1`` with its witnesses and recipe
carried by the same relabeling.

Nothing here is trusted. A wrong translation either fails ``decide`` or
yields a module whose literal has another hash. `binding_failures` is the
check for the second case: it reads the literal back out of the Lean
source, hashes it independently of the generator, and compares the result
with the recorded hash and with the hash of the source document.
"""

import hashlib
import json
import re
from dataclasses import dataclass, replace

from machine.certificates import (
    LEAN_SECTOR,
    _lean_bool_list,
    _lean_nat_list,
    lean_state_term,
)
from machine.priced_calculus import (
    CodeState,
    ImportReport,
    Malformed,
    apply_operation,
    support_mask,
    validate_witness,
)

SECTORS = ("X", "Z")
LEAN_NAME = re.compile(r"[a-z][a-z0-9_]*\Z")


def canonical_checks(document):
    """The check rows in canonical order: supports sorted, then rows sorted."""
    try:
        checks = document["checks"]
        if "X" not in checks or "Z" not in checks:
            raise ValueError("checks must carry an X list and a Z list")
        canon = {}
        for side in SECTORS:
            rows = []
            for row in checks[side]:
                support = []
                for q in row:
                    if not isinstance(q, int) or isinstance(q, bool) or q < 0:
                        raise ValueError("a qubit label is not a natural number")
                    support.append(q)
                if len(set(support)) != len(support):
                    raise ValueError("a support repeats a qubit")
                rows.append(sorted(support))
            canon[side] = sorted(rows)
    except (KeyError, TypeError, ValueError) as exc:
        raise Malformed("not a CSS matrix presentation: %s" % exc)
    return canon


def _digest(canon):
    blob = json.dumps(canon, separators=(",", ":"), sort_keys=True)
    return hashlib.sha256(blob.encode("ascii")).hexdigest()


def checks_sha256(document):
    """The binding hash of a presentation."""
    return _digest(canonical_checks(document))


def ingest(document):
    """The ingested state of a presentation.

    `CodeState.from_challenge` applied to the canonically ordered rows:
    qubits ``0 .. n - 1``, the first independent rows of each sector
    retained, identifiers ``a1, a2, ...`` and ``b1, b2, ...`` in that
    order, and ``used`` the retained identifiers. Raises `Malformed` on a
    document that is not a CSS presentation, whose rows do not commute, or
    whose declared ``k`` is not the one the row ranks give.
    """
    return ingest_with_report(document)[0]


def ingest_with_report(document):
    """`ingest`, with an `ImportReport` on every presented row.

    Returns ``(state, report)``. The report's ``index`` is the position in
    ``document``, not in the canonical order the state was built from; of
    several equal rows the first presented one is retained.
    """
    canon = canonical_checks(document)
    try:
        ordered = {"n": document["n"], "k": document.get("k"), "checks": canon}
    except (KeyError, TypeError, AttributeError) as exc:
        raise Malformed("not a CSS matrix presentation: %s" % exc)
    state, report = CodeState.from_challenge_with_report(ordered)
    rows = []
    for side in SECTORS:
        presented = [sorted(row) for row in document["checks"][side]]
        order = sorted(range(len(presented)), key=lambda i: (presented[i], i))
        rows += sorted((replace(row, index=order[row.index])
                        for row in report.sector_rows(side)),
                       key=lambda row: row.index)
    return state, ImportReport(tuple(rows))


# The label-free hypothesis cells a transported recipe may carry: prices and
# their evidence, with no qubit label or row identifier inside.
_LABEL_FREE_HYPOTHESES = frozenset(
    ("graft_price", "peel_price", "puncture_price"))
_RECIPE_FIELDS = {
    "C-SKIP": frozenset(),
    "C-DELETE-CHECK": frozenset(("row_id",)),
    "C-ADD-CHECK": frozenset(("sector", "support")),
    "E-PEEL": frozenset(("qubit", "sector", "row_id")),
    "E-GRAFT": frozenset(("qubit", "sector", "ordered_row_ids")),
    "E-PUNCTURE": frozenset(("qubit",)),
    "E-EXTEND": frozenset(("new_qubits", "additions")),
    "E-SPLIT": frozenset(("block", "cut_ids")),
    "E-LOCAL-HADAMARD": frozenset(("qubits",)),
}


@dataclass(frozen=True)
class ChallengeExport:
    """A state as a challenge presentation, with the maps back to the state.

    ``document`` carries ``code_type``, ``n``, ``k``, ``checks`` on the qubits
    ``0 .. n - 1``, and ``distance`` when witnesses were given for both
    sectors. ``qubit_map`` sends each label of ``state.Q`` to its exported
    label, and ``row_ids`` sends each row identifier of ``state`` to the one
    `CodeState.from_challenge` gives that row when ``document`` is imported.
    """

    state: CodeState
    document: dict
    qubit_map: dict
    row_ids: dict

    def transport_support(self, support):
        """A support on ``state.Q`` in exported labels, sorted."""
        return _map_labels(support, self.qubit_map)

    def transport_recipe(self, operations):
        """``operations``, written for ``state``, rewritten for the export.

        The result applies in order to ``CodeState.from_challenge(document)``
        and gives, step by step, the same code up to the relabeling. Both
        recipes are replayed, because a row minted along the way has another
        identifier on the imported state. A qubit `E-EXTEND` adds takes the
        next label not yet used. An operation whose arguments this function
        cannot rewrite (a matrix over the display or over ``Q``, a second
        factor, a hypothesis that names rows or qubits, a sector swap on a
        proper subset of ``Q``) is `Malformed`.
        """
        source, image = self.state, CodeState.from_challenge(self.document)
        qubits, rows = dict(self.qubit_map), dict(self.row_ids)
        recipe = []
        for operation in operations:
            moved = _transport_operation(operation, qubits, rows)
            if (operation["op"] == "E-LOCAL-HADAMARD"
                    and set(operation.get("qubits") or ()) not in (
                        set(), set(source.Q))):
                raise Malformed("cannot transport E-LOCAL-HADAMARD on a proper "
                                "subset: it splits rows in identifier order")
            source = apply_operation(source, operation)
            image = apply_operation(image, moved)
            # Both displays list a sector's rows in the same order: the export
            # keeps it and every operation above treats rows by position.
            rows = _positional_row_ids(source, image)
            recipe.append(moved)
        return recipe


def _positional_row_ids(source, image):
    return {row.id: other.id for side in SECTORS
            for row, other in zip(source.sector_rows(side),
                                  image.sector_rows(side))}


def _map_labels(labels, mapping):
    try:
        return sorted(mapping[q] for q in labels)
    except (KeyError, TypeError) as exc:
        raise Malformed("a label is outside the relabeling: %s" % exc)


def _transport_operation(operation, qubits, rows):
    """One operation under the maps; ``qubits`` gains the labels it adds."""
    op = operation.get("op") if isinstance(operation, dict) else None
    if op not in _RECIPE_FIELDS:
        raise Malformed("cannot transport a recipe step %r" % (op,))
    unknown = set(operation) - _RECIPE_FIELDS[op] - {
        "op", "hypothesis", "witnesses"}
    if unknown:
        raise Malformed("cannot transport %s field(s) %s"
                        % (op, ", ".join(sorted(map(str, unknown)))))
    hypothesis = operation.get("hypothesis")
    if hypothesis and not (isinstance(hypothesis, dict)
                           and set(hypothesis) <= _LABEL_FREE_HYPOTHESES):
        raise Malformed("cannot transport a %s hypothesis other than %s"
                        % (op, ", ".join(sorted(_LABEL_FREE_HYPOTHESES))))
    moved = dict(operation)
    try:
        for q in operation.get("new_qubits", ()):
            if q in qubits:
                raise Malformed("E-EXTEND adds a label already in use: %r" % (q,))
            qubits[q] = max(qubits.values(), default=-1) + 1
        if "new_qubits" in operation:
            moved["new_qubits"] = [qubits[q] for q in operation["new_qubits"]]
        if "additions" in operation:
            moved["additions"] = [[sector, _map_labels(support, qubits)]
                                  for sector, support in operation["additions"]]
        if "qubit" in operation:
            moved["qubit"] = qubits[operation["qubit"]]
        for name in ("support", "block", "qubits"):
            if operation.get(name) is not None:
                moved[name] = _map_labels(operation[name], qubits)
        if "row_id" in operation:
            moved["row_id"] = rows[operation["row_id"]]
        for name in ("ordered_row_ids", "cut_ids"):
            if name in operation:
                moved[name] = [rows[i] for i in operation[name]]
        if operation.get("witnesses"):
            moved["witnesses"] = {
                side: _map_labels(support, qubits) if support else support
                for side, support in operation["witnesses"].items()}
    except (KeyError, TypeError, ValueError, AttributeError) as exc:
        raise Malformed("cannot transport the %s step: %s" % (op, exc))
    return moved


def export_challenge(state, witnesses=None):
    """``state`` as a challenge presentation on ``0 .. n - 1``.

    Returns a `ChallengeExport`. ``witnesses`` maps a sector to a logical
    support on ``state.Q``, or to a ledger's list of witness records, of which
    the lightest is taken. Each is validated on ``state`` and
    transported by the same relabeling; a witness that is not a logical of
    ``state`` raises `NoDerivation`. ``distance`` is written only when both
    sectors have one, each ``value`` being the witness weight with confidence
    ``upper_bound``: no distance is claimed beyond the witnesses. Name, family
    and provenance are the submitter's and are left out.
    """
    renumbered, qubit_map = state.renumber_qubits()
    document = {"code_type": "CSS", "n": state.n(), "k": state.k(),
                "checks": renumbered.to_challenge_checks()}
    found = {}
    for side, given in (witnesses or {}).items():
        if given and isinstance(given[0], dict):
            given = min((w["support"] for w in given), key=len)
        if not given:
            continue
        support = tuple(sorted(given))
        validate_witness(state, side, support, len(support))
        found[side] = {"value": len(support), "confidence": "upper_bound",
                       "witness": _map_labels(support, qubit_map)}
    if set(found) == set(SECTORS):
        document["distance"] = {"d": min(w["value"] for w in found.values()),
                                **{side: found[side] for side in SECTORS}}
    row_ids = {row.id: "%s%d" % (prefix, index)
               for side, prefix in zip(SECTORS, "ab")
               for index, row in enumerate(state.sector_rows(side), 1)}
    return ChallengeExport(state, document, qubit_map, row_ids)


def _span_coefficients(retained, target):
    """Coefficients over ``retained`` masks whose combination is ``target``."""
    basis = []
    for index, mask in enumerate(retained):
        combo = 1 << index
        for pivot, vector, used in basis:
            if mask >> pivot & 1:
                mask ^= vector
                combo ^= used
        if mask == 0:
            raise ValueError("retained rows are dependent")
        basis.append((mask.bit_length() - 1, mask, combo))
    combo = 0
    for pivot, vector, used in basis:
        if target >> pivot & 1:
            target ^= vector
            combo ^= used
    if target != 0:
        raise ValueError("a presented row is outside the retained span")
    return [bool(combo >> index & 1) for index in range(len(retained))]


def span_coefficients(document, state):
    """For each canonical row, its coefficients over the retained rows."""
    canon = canonical_checks(document)
    result = {}
    for side in SECTORS:
        retained = [row.mask for row in state.sector_rows(side)]
        result[side] = [
            _span_coefficients(retained, support_mask(tuple(support)))
            for support in canon[side]]
    return result


def _lean_rows(rows, render):
    return "[%s]" % ", ".join(render(row) for row in rows)


def lean_ingestion_block(name, document, include_well_formedness=True):
    """Lean source binding the ingested state ``name`` to ``document``.

    Emits ``<name>_presentation``, ``<name>_checks_sha256``, the state
    ``<name>`` with ``<name>_wellFormed``, ``<name>_span``, and the theorem
    ``<name>_binds``. Returns the block and the state.

    With ``include_well_formedness`` false the ``<name>_wellFormed``
    theorem is left out. Its kernel ``decide`` enumerates every
    combination of a sector's other rows for each row, so its cost is
    exponential in the retained rows per sector
    (`well_formedness_feasible`); the binding and certificate theorems do
    not use it.
    """
    if not LEAN_NAME.match(name):
        raise ValueError("not a usable Lean name: %r" % (name,))
    canon = canonical_checks(document)
    state = ingest(document)
    coefficients = span_coefficients(document, state)
    lines = [
        "def %s_presentation : Presentation := {" % name,
        "  n := %d," % state.n(),
        "  X := %s," % _lean_rows(canon["X"], _lean_nat_list),
        "  Z := %s" % _lean_rows(canon["Z"], _lean_nat_list),
        "}",
        "",
        'def %s_checks_sha256 : String := "%s"' % (name, _digest(canon)),
        "",
        "def %s : CodeState := %s" % (name, lean_state_term(state)),
        "",
    ]
    if include_well_formedness:
        lines += [
            "theorem %s_wellFormed : EncodingWellFormed %s :=" % (name, name),
            "  encodingWellFormed_of_bool (by decide)",
            "",
        ]
    lines += [
        "def %s_span : SpanCoefficients := {" % name,
        "  X := %s," % _lean_rows(coefficients["X"], _lean_bool_list),
        "  Z := %s" % _lean_rows(coefficients["Z"], _lean_bool_list),
        "}",
        "",
        "theorem %s_binds :" % name,
        "    presentationBinds %s %s_presentation %s_span = true := by decide"
        % (name, name, name),
    ]
    return "\n".join(lines), state


def lean_ingestion_module(header, blocks, namespace="IngestedInstances"):
    """A Lean module from ingestion blocks and any certificate blocks."""
    parts = [
        "import CodeCalculus.Ingestion",
        "import CodeCalculus.WellFormedBool",
        "",
        "/-!\n%s\n-/" % header.strip(),
        "",
        "namespace CodeCalculus.%s" % namespace,
    ]
    for block in blocks:
        parts += ["", block]
    parts += ["", "end CodeCalculus.%s" % namespace, ""]
    return "\n".join(parts)


_PRESENTATION = re.compile(
    r"^def (?P<name>[a-z][a-z0-9_]*)_presentation : Presentation := \{\n"
    r"  n := (?P<n>[0-9]+),\n"
    r"  X := (?P<X>\[[0-9\[\], ]*\]),\n"
    r"  Z := (?P<Z>\[[0-9\[\], ]*\])\n"
    r"\}$", re.MULTILINE)
_RECORDED = re.compile(
    r'^def (?P<name>[a-z][a-z0-9_]*)_checks_sha256 : String := '
    r'"(?P<hash>[0-9a-f]{64})"$', re.MULTILINE)


def lean_presentations(text):
    """The presentation literals and recorded hashes of a generated module.

    Maps each name to ``{"n", "checks", "recorded"}``. This reader shares
    no code with the emitter beyond the literal's layout, which it matches
    strictly: a literal it cannot read is absent from the result.
    """
    recorded = {m.group("name"): m.group("hash")
                for m in _RECORDED.finditer(text)}
    found = {}
    for match in _PRESENTATION.finditer(text):
        name = match.group("name")
        found[name] = {
            "n": int(match.group("n")),
            "checks": {side: json.loads(match.group(side))
                       for side in SECTORS},
            "recorded": recorded.get(name),
        }
    return found


def binding_failures(text, name, document):
    """Why the Lean module ``text`` does not bind ``name`` to ``document``.

    Empty when the presentation literal of ``name`` hashes to the recorded
    hash and to the hash of ``document``, its ``n`` is the document's, and
    the module states ``<name>_binds``. That the theorem holds is checked
    by `lake build`, not here.
    """
    entry = lean_presentations(text).get(name)
    if entry is None:
        return ["no presentation literal for %s" % name]
    failures = []
    literal = checks_sha256(entry)
    if entry["recorded"] is None:
        failures.append("no recorded hash for %s" % name)
    elif entry["recorded"] != literal:
        failures.append("recorded hash %s is not the literal's hash %s"
                        % (entry["recorded"], literal))
    source = checks_sha256(document)
    if literal != source:
        failures.append("literal hash %s is not the source hash %s"
                        % (literal, source))
    if entry["n"] != document.get("n"):
        failures.append("literal n = %d is not the source n = %r"
                        % (entry["n"], document.get("n")))
    theorem = ("theorem %s_binds :\n    presentationBinds %s %s_presentation "
               "%s_span = true := by decide" % (name, name, name, name))
    if theorem not in text:
        failures.append("the module does not state %s_binds" % name)
    return failures



# Size limits for generated Lean modules. The measurements
# behind them are in `machine/experiments/benchmark_formal_cert.py`.
#
# `<name>_wellFormed` is decided by enumerating, for each retained row, every
# combination of the other rows of its sector, so its kernel cost grows as
# rows * 2^rows. It is emitted only up to this many retained rows in the
# larger sector.
LEAN_WELL_FORMEDNESS_ROW_LIMIT = 8
# Above this many qubits the generator refuses unless asked not to. The
# certificate theorems are checked by kernel evaluation of a tree that grows
# with n and the bound; 42 qubits is the largest size whose module has been
# built here, and a 48-qubit module at bound 8 did not finish.
LEAN_GENERATION_QUBIT_LIMIT = 42


def retained_rows(state):
    """The number of retained rows in the larger sector of ``state``."""
    return max(len(state.sector_rows(side)) for side in SECTORS)


def well_formedness_feasible(state):
    """Whether `<name>_wellFormed` is emitted for ``state`` by default."""
    return retained_rows(state) <= LEAN_WELL_FORMEDNESS_ROW_LIMIT


def lean_certified_block(name, bounds, exact):
    """The theorem ``<name>_certified`` a challenge certificate names.

    One conjunction of ``<name>_binds`` and, for each sector of ``bounds``
    (a mapping from ``"X"``/``"Z"`` to the certified bound), the sector's
    ``_exact`` theorem when the sector is in ``exact`` and its
    ``_lower_bound`` theorem otherwise. The conjuncts are the theorems
    `lean_ingestion_block` and `machine.certificates.lean_tree_instance_block`
    emit under the same ``name``, so one name states the whole payload.
    """
    if not LEAN_NAME.match(name):
        raise ValueError("not a usable Lean name: %r" % (name,))
    statements = ["presentationBinds %s %s_presentation %s_span = true"
                  % (name, name, name)]
    proofs = ["%s_binds" % name]
    for side in SECTORS:
        if side not in bounds:
            continue
        sigma = LEAN_SECTOR[side]
        if side in exact:
            statements.append("exactDistance? %s %s = some %d"
                              % (sigma, name, bounds[side]))
            proofs.append("%s_%s_exact" % (name, side))
        else:
            statements.append("(∀ d : Nat, exactDistance? %s %s = some d → "
                              "%d ≤ d)" % (sigma, name, bounds[side]))
            proofs.append("%s_%s_lower_bound" % (name, side))
    lines = ["theorem %s_certified :" % name]
    lines += ["    %s%s" % (statement, " ∧" if index < len(statements) - 1
                             else " :=")
              for index, statement in enumerate(statements)]
    lines.append("  ⟨%s⟩" % ", ".join(proofs))
    return "\n".join(lines)
