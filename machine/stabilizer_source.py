"""The stabilizer-sort candidate source for the frontier search (line
``stdStab-1``).

`StabilizerSource` proposes children of the states the search keeps by the
admitted stabilizer-sort operations and the two cross-sort commands:

- on a stabilizer-sort parent: ``SYM-DELETE-CHECK`` and ``SYM-ADD-CHECK``
  (the families `C-DELETE-CHECK` and `C-ADD-CHECK`, whose enumerators in
  `machine.move_families` dispatch on the sort), ``SYM-DIRECT-SUM`` with a
  factor library (`C-DIRECT-SUM`), and `X-SYMPLECTIC-DOUBLE` to a CSS child;
- on a CSS parent: `X-SYMPLECTIC-HALVE` along halving data supplied by
  `machine.halving_data.find_halving_pairs` (the doubled shape first, then
  the finder), recorded on the child's provenance with the supplier's
  record, since the data is typed input, not derived state.

`C-SKIP` (``SYM-SKIP``) is bookkeeping and never proposed, as on the CSS
sort. Each child's ledger is the parent's carried through the stabilizer
ledger's own transport (``propagate``, ``direct_sum``, ``double``) or the
injected halving transport, so the interval rules are those of
`spec/JUDGMENT_LAYER.md` §2o; no lower endpoint is raised here.

The source reads states and ledgers through their methods and does not
import the stabilizer-sort transcription (`machine/symplectic_calculus.py`;
the development repository's import-boundary check enforces this): halving starts from a CSS state, so
it takes the transition as the injected callable ``halve(css_state,
css_ledger, pairs) -> (state, ledger)``, which is
`symplectic_calculus.halve_with_ledger`. Search control only.
"""

from machine.discovery_sources import Source, _candidate
from machine.halving_data import DEFAULT_HALVING_BUDGET, find_halving_pairs
from machine.move_families import enumerate_moves, resolve_families
from machine.pauli_search import is_stabilizer_sort
from machine.state import IDENTIFIERS, Malformed, NoDerivation

STABILIZER_FAMILIES = ("C-DELETE-CHECK", "C-ADD-CHECK", "C-DIRECT-SUM",
                       "X-SYMPLECTIC-DOUBLE", "X-SYMPLECTIC-HALVE")
ENUMERATED = ("C-DELETE-CHECK", "C-ADD-CHECK")


def relabel_apart(state, ledger, labels, used):
    """``(state, ledger)`` re-presented on labels above ``labels`` and with
    identifiers outside ``used``, so it can be a direct-sum factor.

    The written order of ``Q`` is kept (qubit ``Q[i]`` becomes ``base + i``)
    and live rows are re-minted canonically outside ``used``; the factor's
    retired identifiers are not carried (it is a new presentation of a
    root). Witnesses are relabeled with the qubits; the transport revalidates
    them in the sum."""
    base = (max(labels) + 1) if labels else 0
    relabel = {q: base + i for i, q in enumerate(state.Q)}
    taken = set(used)
    rows = []
    for row in state.rows:
        identifier = next(i for i in IDENTIFIERS if i not in taken)
        taken.add(identifier)
        rows.append((identifier, tuple(sorted(relabel[q] for q in row.x)),
                     tuple(sorted(relabel[q] for q in row.z))))
    moved = type(state)(tuple(relabel[q] for q in state.Q), tuple(rows))
    moved.validate()
    witnesses = [dict(w, x=sorted(relabel[q] for q in w["x"]),
                      z=sorted(relabel[q] for q in w["z"])) for w in ledger.witnesses]
    return moved, type(ledger)(ledger.full, witnesses, list(ledger.conditions))


class StabilizerSource(Source):
    """Stabilizer-sort and cross-sort moves on the beam (see the module
    docstring).

    ``families`` selects among `STABILIZER_FAMILIES` (a collection of IDs
    or a mapping to ``True`` or a configuration, validated by
    `move_families.resolve_families`); the default is the deletion and
    Pauli additions of weight at most 2 (``budget`` 32 per parent) and the
    doubling. ``factors`` is a list of ``{"state", "ledger", "label"}``
    stabilizer-sort factors for `C-DIRECT-SUM`. ``halve`` is required when
    `X-SYMPLECTIC-HALVE` is selected. ``max_n`` skips larger parents."""

    name = "stabilizer"
    checkpoint_attrs = ("_halving",)

    DEFAULT_FAMILIES = {"C-DELETE-CHECK": True,
                        "C-ADD-CHECK": {"max_weight": 2, "budget": 32},
                        "X-SYMPLECTIC-DOUBLE": True}

    def __init__(self, families=None, *, factors=(), halve=None, max_n=None):
        chosen = self.DEFAULT_FAMILIES if families is None else families
        resolved = resolve_families(chosen)
        outside = sorted(set(resolved) - set(STABILIZER_FAMILIES))
        if outside:
            raise Malformed("not a stabilizer-sort or cross-sort family: %s "
                            "(stabilizer families: %s)"
                            % (", ".join(outside), ", ".join(STABILIZER_FAMILIES)))
        if "X-SYMPLECTIC-HALVE" in resolved and halve is None:
            raise Malformed("X-SYMPLECTIC-HALVE needs the halving transition "
                            "(halve=symplectic_calculus.halve_with_ledger)")
        if "C-DIRECT-SUM" in resolved and not factors:
            raise Malformed("C-DIRECT-SUM needs a factor library (factors=)")
        self.families = resolved
        self.factors = [dict(f) for f in factors]
        for index, factor in enumerate(self.factors):
            if not is_stabilizer_sort(factor["state"]):
                raise Malformed("direct-sum factors are stabilizer-sort states")
            factor.setdefault("label", "factor-%d" % index)
        self.halve = halve
        self.max_n = max_n
        self._halving = {}
        self._diagnostics = {fid: {"proposed": 0, "refused": 0}
                             for fid in resolved}

    def diagnostics(self):
        out = {fid: dict(counts) for fid, counts in self._diagnostics.items()}
        if "X-SYMPLECTIC-HALVE" in out:
            outcomes = {}
            for _, record in self._halving.values():
                outcomes[record["outcome"]] = outcomes.get(record["outcome"], 0) + 1
            out["X-SYMPLECTIC-HALVE"]["halving_data"] = dict(sorted(outcomes.items()))
        return out

    def _note(self, family, ok):
        self._diagnostics[family]["proposed" if ok else "refused"] += 1

    def _stabilizer_children(self, parent):
        state, ledger, label = parent["state"], parent["ledger"], parent.get("label")
        enumerated = {fid: cfg for fid, cfg in self.families.items() if fid in ENUMERATED}
        for operation in enumerate_moves(state, enumerated):
            family = ("C-DELETE-CHECK" if operation["op"] == "SYM-DELETE-CHECK"
                      else "C-ADD-CHECK")
            try:
                if operation["op"] == "SYM-DELETE-CHECK":
                    child = state.delete_check(operation["row_id"])
                else:
                    child = state.add_check(operation["x"], operation["z"])
                child_ledger = ledger.propagate(operation, child, parent_state=state)
            except (NoDerivation, Malformed):
                self._note(family, False)
                continue
            self._note(family, True)
            yield child, child_ledger, {"operation": operation, "parent": label,
                                        "sort": "stabilizer"}
        if "C-DIRECT-SUM" in self.families:
            for factor in self.factors:
                try:
                    right, right_ledger = relabel_apart(
                        factor["state"], factor["ledger"], state.Q, state.used)
                    child = type(state).direct_sum(state, right)
                    child_ledger = type(ledger).direct_sum(ledger, right_ledger)
                    child_ledger.full = child_ledger._tightened(child, child_ledger.full)
                except (NoDerivation, Malformed, ValueError):
                    self._note("C-DIRECT-SUM", False)
                    continue
                self._note("C-DIRECT-SUM", True)
                yield child, child_ledger, {
                    "operation": {"op": "SYM-DIRECT-SUM"}, "parent": label,
                    "factors": [label, factor["label"]], "sort": "stabilizer"}
        if "X-SYMPLECTIC-DOUBLE" in self.families:
            try:
                child = state.double()
                child_ledger = ledger.double(state, child)
            except (NoDerivation, Malformed):
                self._note("X-SYMPLECTIC-DOUBLE", False)
                return
            self._note("X-SYMPLECTIC-DOUBLE", True)
            yield child, child_ledger, {"operation": {"op": "X-SYMPLECTIC-DOUBLE"},
                                        "parent": label, "sort": "CSS"}

    def _halving_data(self, parent):
        from machine.frontier_search import state_fingerprint
        key = state_fingerprint(parent["state"])
        if key not in self._halving:
            config = self.families["X-SYMPLECTIC-HALVE"]
            self._halving[key] = find_halving_pairs(
                parent["state"], budget=config.get("budget", DEFAULT_HALVING_BUDGET),
                doubled_only=bool(config.get("doubled_only", 0)))
        return self._halving[key]

    def _css_children(self, parent):
        if "X-SYMPLECTIC-HALVE" not in self.families:
            return
        pairs, record = self._halving_data(parent)
        if pairs is None:
            self._note("X-SYMPLECTIC-HALVE", False)
            return
        try:
            child, child_ledger = self.halve(parent["state"], parent["ledger"], pairs)
        except (NoDerivation, Malformed):
            self._note("X-SYMPLECTIC-HALVE", False)
            return
        self._note("X-SYMPLECTIC-HALVE", True)
        pair_list = [list(p) for p in pairs]
        yield child, child_ledger, {
            "operation": {"op": "X-SYMPLECTIC-HALVE", "pairs": pair_list},
            "parent": parent.get("label"), "sort": "stabilizer",
            "pairs": pair_list, "pairs_supplier": dict(record)}

    def propose(self, budget, *, beam, rng):
        parents = [entry for entry in beam
                   if self.max_n is None or entry["state"].n() <= self.max_n]
        order = list(range(len(parents)))
        rng.shuffle(order)
        out = []
        for index in order:
            parent = parents[index]
            children = list(self._stabilizer_children(parent)
                            if is_stabilizer_sort(parent["state"])
                            else self._css_children(parent))
            rng.shuffle(children)
            for child, child_ledger, provenance in children:
                out.append(_candidate(self.name, child, child_ledger, provenance))
                if len(out) >= budget:
                    return out
        return out
