"""Import report, relabeled export and one-step proposals."""

import itertools
import json
import os
import random
import unittest

from machine.ingestion import (
    checks_sha256,
    export_challenge,
    ingest,
    ingest_with_report,
)
from machine.one_step import (
    Candidate,
    carried_ceiling,
    graft_chain_orders,
    one_step_children,
    qubit_colors,
    resolve_move,
)
from machine.priced_calculus import (
    CodeState,
    DistanceLedger,
    Malformed,
    NoDerivation,
    Row,
    apply_operation,
    validate_witness,
)

FIXTURES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fixtures")


def _load(name):
    with open(os.path.join(FIXTURES, name)) as fh:
        return json.load(fh)


PARENTS = {p["slug"]: p
           for p in _load("redundant_challenge_parents.json")["parents"]}
SMALL = _load("qldpc_10_2_3_b.json")


def _parent(document):
    state, report = CodeState.from_challenge_with_report(document)
    return state, report, DistanceLedger.from_challenge(state, document)


def _toric(L):
    """The L x L toric code, every star and plaquette presented."""
    def h(i, j):
        return (i % L) * L + j % L

    def v(i, j):
        return L * L + h(i, j)
    stars = [[h(i, j), h(i, j - 1), v(i, j), v(i - 1, j)]
             for i in range(L) for j in range(L)]
    faces = [[h(i, j), h(i + 1, j), v(i, j), v(i, j + 1)]
             for i in range(L) for j in range(L)]
    return {"n": 2 * L * L, "k": 2, "checks": {"X": stars, "Z": faces},
            "distance": {"X": {"value": L, "witness": [v(0, j) for j in range(L)]},
                         "Z": {"value": L, "witness": [h(0, j) for j in range(L)]}}}


class ImportReportTests(unittest.TestCase):

    def _check(self, document, state, report):
        by_id = {row.id: set(row.support) for row in state.rows}
        for side in ("X", "Z"):
            rows = report.sector_rows(side)
            self.assertEqual([r.index for r in rows],
                             list(range(len(document["checks"][side]))))
            for row, presented in zip(rows, document["checks"][side]):
                self.assertEqual(list(row.support), sorted(presented))
                total = set()
                for name in row.combination:
                    total ^= by_id[name]
                self.assertEqual(total, set(presented))
                if row.retained:
                    self.assertEqual(by_id[row.row_id], set(presented))
            self.assertEqual(sorted(r.row_id for r in rows if r.retained),
                             sorted(r.id for r in state.sector_rows(side)))

    def test_the_four_parents_of_the_issue(self):
        dropped = {"84-2-10": 2, "144-10-17": 10, "180-40-5": 4, "255-2-15": 2}
        self.assertEqual(set(dropped), set(PARENTS))
        for slug, document in PARENTS.items():
            with self.subTest(slug):
                state, report = CodeState.from_challenge_with_report(document)
                self.assertEqual(CodeState.from_challenge(document), state)
                self.assertEqual(len(report.dropped), dropped[slug])
                self._check(document, state, report)
                state, report = ingest_with_report(document)
                self.assertEqual(ingest(document), state)
                self.assertEqual(len(report.dropped), dropped[slug])
                self._check(document, state, report)

    def test_zero_and_repeated_rows(self):
        document = {"n": 4, "k": 2, "checks": {
            "X": [[], [3, 2, 1, 0], [0, 1, 2, 3]], "Z": [[0, 1, 2, 3]]}}
        state, report = CodeState.from_challenge_with_report(document)
        self.assertEqual([(r.row_id, r.combination)
                          for r in report.sector_rows("X")],
                         [(None, ()), ("a1", ("a1",)), (None, ("a1",))])
        self._check(document, state, report)
        self.assertEqual(report.as_json()["X"][2],
                         {"index": 2, "support": [0, 1, 2, 3], "row_id": None,
                          "combination": ["a1"]})
        self._check(document, *ingest_with_report(document))


class ExportTests(unittest.TestCase):

    def test_a_restricted_child_round_trips(self):
        gaps = 0
        for document in (_toric(3), SMALL, PARENTS["84-2-10"]):
            state, _, ledger = _parent(document)
            for proposal in one_step_children(state, ledger, graft_order="best"):
                if proposal.child is None:
                    continue
                child, export = proposal.child, proposal.export()
                gaps += child.Q != tuple(range(child.n()))
                self.assertEqual(list(export.qubit_map), list(child.Q))
                back = CodeState.from_challenge(export.document)
                renumbered, mapping = child.renumber_qubits()
                self.assertEqual(mapping, export.qubit_map)
                for side in ("X", "Z"):
                    self.assertEqual(
                        [r.support for r in back.sector_rows(side)],
                        [r.support for r in renumbered.sector_rows(side)])
                    self.assertEqual(
                        [r.id for r in back.sector_rows(side)],
                        [export.row_ids[r.id] for r in child.sector_rows(side)])
                    for witness in proposal.witnesses[side]:
                        validate_witness(
                            back, side,
                            export.transport_support(witness["support"]),
                            witness["value"])
                self.assertEqual(checks_sha256(export.document),
                                 proposal.checks_sha256)
        self.assertGreater(gaps, 0)

    def test_a_witness_avoiding_the_qubit_is_exported(self):
        document = _toric(3)
        state, _, ledger = _parent(document)
        used = {q for w in document["distance"].values() for q in w["witness"]}
        qubit = min(set(state.Q) - used)
        move = resolve_move(state, "E-GRAFT", "X", qubit)
        export = export_challenge(move.child, ledger.witnesses)
        back = CodeState.from_challenge(export.document)
        carried = DistanceLedger.from_challenge(back, export.document)
        self.assertEqual(carried.full.upper, 3)
        self.assertEqual(export.document["distance"]["d"], 3)

    def test_a_stale_witness_is_refused(self):
        state, _, ledger = _parent(_toric(3))
        qubit = ledger.witnesses["X"][0]["support"][0]
        child = resolve_move(state, "E-GRAFT", "X", qubit).child
        with self.assertRaises(NoDerivation):
            export_challenge(child, ledger.witnesses)

    def test_one_sided_witness_claims_no_distance(self):
        state, _, ledger = _parent(_toric(3))
        export = export_challenge(state, {"X": ledger.witnesses["X"]})
        self.assertNotIn("distance", export.document)

    def test_recipes_transport(self):
        # Interleave the sectors and leave gaps in the labels and identifiers,
        # so that neither map is the identity.
        state, _, ledger = _parent(_toric(4))
        child = resolve_move(state, "E-GRAFT", "X", 5).child
        export = export_challenge(child)
        self.assertNotEqual({k for k in export.row_ids},
                            set(export.row_ids.values()))
        source, recipe = child, []
        for op, sector, qubit in (("E-GRAFT", "Z", 9), ("E-GRAFT", "X", 20)):
            move = resolve_move(source, op, sector, qubit, "best")
            recipe.append(move.operation)
            source = move.child
        minted = source.sector_rows("X")[-1]
        recipe.append({"op": "C-DELETE-CHECK", "row_id": minted.id})
        recipe.append({"op": "C-ADD-CHECK", "sector": "X",
                       "support": list(minted.support)})
        fresh = max(source.Q) + 7
        recipe.append({"op": "E-EXTEND", "new_qubits": [fresh],
                       "additions": [["Z", [fresh]]]})
        recipe.append({"op": "E-LOCAL-HADAMARD",
                       "qubits": list(source.Q) + [fresh]})
        for operation in recipe[2:]:
            source = apply_operation(source, operation)
        image = CodeState.from_challenge(export.document)
        for operation in export.transport_recipe(recipe):
            image = apply_operation(image, operation)
        self.assertEqual(image.renumber_qubits()[0].to_challenge_checks(),
                         source.renumber_qubits()[0].to_challenge_checks())

    def test_untransportable_steps_are_refused(self):
        state, _, _ = _parent(_toric(3))
        export = export_challenge(state)
        for operation in (
                {"op": "P-REBASE", "sector": "X", "matrix": [[1]]},
                {"op": "E-PUNCTURE", "qubit": 99},
                {"op": "E-PUNCTURE", "qubit": 0, "note": 1},
                {"op": "E-PUNCTURE", "qubit": 0, "hypothesis": {"other": 1}},
                {"op": "E-EXTEND", "new_qubits": [0], "additions": []},
                {"op": "E-LOCAL-HADAMARD", "qubits": [0]},
                "E-PEEL"):
            with self.subTest(operation), self.assertRaises(Malformed):
                export.transport_recipe([operation])


class ResolveMoveTests(unittest.TestCase):

    def test_rows_are_found(self):
        state, _, _ = _parent(PARENTS["84-2-10"])
        peels = 0
        for sector, qubit in itertools.product("XZ", state.Q):
            ids = [r.id for r in state.sector_rows(sector) if qubit in r.support]
            graft = resolve_move(state, "E-GRAFT", sector, qubit)
            self.assertEqual(graft.operation["ordered_row_ids"], ids)
            self.assertEqual(graft.child, state.graft(qubit, sector, ids))
            backwards = resolve_move(state, "E-GRAFT", sector, qubit, ids[::-1])
            self.assertEqual(backwards.child, state.graft(qubit, sector, ids[::-1]))
            peel = resolve_move(state, "E-PEEL", sector, qubit)
            self.assertEqual(peel.child is not None, len(ids) == 1)
            if len(ids) == 1:
                peels += 1
                self.assertEqual(peel.child, state.peel(qubit, sector, ids[0]))
            else:
                self.assertEqual(peel.refusal.kind, "no_derivation")
                self.assertIn("unique-touch", peel.refusal.reason)
        self.assertEqual(peels, 4)
        self.assertEqual(resolve_move(state, "E-PUNCTURE", qubit=3).child,
                         state.puncture(3))

    def test_refusals_are_structured(self):
        state, _, _ = _parent(SMALL)
        bare = apply_operation(state, {"op": "E-EXTEND", "new_qubits": [10],
                                       "additions": []})
        cases = (
            (state, ("E-PEEL", "X", 99), "no_derivation", "not in Q"),
            (bare, ("E-PEEL", "X", 10), "no_derivation", "unique-touch"),
            (bare, ("E-GRAFT", "X", 10), "no_derivation", "opposite sector"),
            (state, ("E-PEEL", "Y", 0), "malformed", "sector"),
            (state, ("E-PEEL", "X", True), "malformed", "integer"),
            (state, ("E-PEEL", "X", 0, "best"), "malformed", "chain order"),
            (state, ("E-GRAFT", "X", 0, "worst"), "malformed", "chain order"),
            (state, ("E-GRAFT", "X", 0, ["a1"]), "no_derivation", "order every"),
            (state, ("C-DELETE-CHECK", "X", 0), "malformed", "qubit-keyed"))
        for source, args, kind, text in cases:
            with self.subTest(args):
                move = resolve_move(source, *args)
                self.assertIsNone(move.child)
                self.assertEqual(move.refusal.kind, kind)
                self.assertIn(text, move.refusal.reason)


class ChainOrderTests(unittest.TestCase):

    def _brute(self, state, qubit, sector):
        rows = [r for r in state.sector_rows(sector) if qubit in r.support]
        costs = []
        for path in itertools.permutations(range(len(rows))):
            if path[0] > path[-1]:
                continue
            steps = [len(set(rows[a].support) ^ set(rows[b].support))
                     for a, b in zip(path, path[1:])]
            costs.append((max(steps, default=0), sum(steps)))
        return sorted(costs)

    def test_orders_are_complete_and_cheapest_first(self):
        state, _, _ = _parent(PARENTS["144-10-17"])
        for sector, qubit in (("X", 0), ("Z", 70), ("X", 100)):
            orders = list(graft_chain_orders(state, qubit, sector))
            self.assertEqual([(o.max_new_weight, o.total_new_weight)
                              for o in orders],
                             self._brute(state, qubit, sector))
            listed = {o.row_ids for o in orders}
            self.assertEqual(len(listed), len(orders))
            self.assertFalse(listed & {ids[::-1] for ids in listed
                                       if len(ids) > 1})

    def test_the_budget_falls_back_to_the_displayed_order(self):
        state, _, _ = _parent(PARENTS["144-10-17"])
        stats = {}
        orders = list(graft_chain_orders(state, 0, "X", max_expansions=3,
                                         stats=stats))
        self.assertTrue(stats["truncated"])
        self.assertEqual([list(o.row_ids) for o in orders],
                         [[r.id for r in state.sector_rows("X")
                           if 0 in r.support]])

    def test_whether_a_graft_derives_does_not_depend_on_the_order(self):
        # `one_step_children` stops a graft's orders at the first refusal.
        rng = random.Random(1012)
        refused = 0
        for _ in range(60):
            state = _random_state(rng)
            for sector, qubit in itertools.product("XZ", state.Q):
                outcomes = set()
                for order in graft_chain_orders(state, qubit, sector):
                    move = resolve_move(state, "E-GRAFT", sector, qubit,
                                        order.row_ids)
                    outcomes.add(move.refusal)
                self.assertLessEqual(len(outcomes), 1)
                refused += bool(outcomes - {None})
        self.assertGreater(refused, 0)


def _random_state(rng, n=7):
    """A random well-formed state on ``n`` qubits."""
    state = CodeState(tuple(range(n)), (), frozenset())
    for _ in range(40):
        support = sorted(rng.sample(range(n), rng.randint(2, 5)))
        try:
            state = state.add_check(rng.choice("XZ"), support)
        except NoDerivation:
            continue
        if state.k() == 1:
            break
    return state


class OneStepTests(unittest.TestCase):

    def test_metadata_matches_the_transition_and_the_ledger(self):
        for document in (_toric(3), SMALL, PARENTS["84-2-10"],
                         PARENTS["180-40-5"]):
            state, report, ledger = _parent(document)
            seen = 0
            for p in one_step_children(state, ledger, graft_order="best",
                                       presentation=report):
                if p.refusal is not None:
                    continue
                seen += 1
                child = apply_operation(state, p.operation)
                self.assertEqual(child, p.child)
                self.assertEqual((p.n, p.k, p.w),
                                 (child.n(), child.k(), child.w()))
                expected = ledger.propagate(p.operation, child,
                                            parent_state=state)
                self.assertEqual(p.ledger.as_json(), expected.as_json())
                # What the filters read before the child exists.
                self.assertEqual(p.candidate.w, p.w)
                self.assertEqual(p.candidate.ceiling, p.upper)
                self.assertIn(p.operation["qubit"], p.candidate.color_class)
            self.assertGreater(seen, 0)

    def test_the_ceiling_is_the_propagated_upper_endpoint(self):
        # Random states reach cases the board codes do not, such as a unit
        # vector in the row space and unequal sector distances.
        rng = random.Random(7)
        checked = 0
        for _ in range(80):
            state = _random_state(rng)
            if state.k() == 0:
                continue
            ledger = DistanceLedger.unknown()
            for side in "XZ":
                for weight in (1, 2, 3):
                    for support in itertools.combinations(state.Q, weight):
                        try:
                            ledger.record_witness(state, side, support)
                        except NoDerivation:
                            pass
            ledger = ledger.propagate({"op": "C-SKIP"}, state)
            for p in one_step_children(state, ledger, graft_order="all",
                                       dedup_classes=False):
                if p.child is not None:
                    self.assertEqual(
                        carried_ceiling(state, ledger, p.operation), p.upper)
                    checked += 1
        self.assertGreater(checked, 100)

    def test_witnesses_are_kept_or_accounted_for(self):
        state, _, ledger = _parent(_toric(3))
        lost = kept = 0
        for p in one_step_children(state, ledger, dedup_classes=False):
            for side in ("X", "Z"):
                parent = {tuple(w["support"]) for w in ledger.witnesses[side]}
                child = {tuple(w["support"]) for w in p.witnesses[side]}
                gone = {tuple(w["support"]) for w in p.lost_witnesses
                        if w["side"] == side}
                self.assertEqual(child | gone, parent)
                self.assertFalse(child & gone)
                kept, lost = kept + len(child), lost + len(gone)
            self.assertTrue(all(w["reason"] for w in p.lost_witnesses))
        self.assertGreater(kept, 0)
        self.assertGreater(lost, 0)

    def test_presentation_classes_survive_the_dropped_row(self):
        document = _toric(4)
        state, report, _ = _parent(document)
        self.assertEqual(len(set(qubit_colors(state, report))), 1)
        self.assertGreater(len(set(qubit_colors(state))), 1)
        sizes = {}
        for name, options in (("all", {"dedup_classes": False}), ("display", {}),
                              ("presentation", {"presentation": report})):
            counts = {}
            children = list(one_step_children(state, counts=counts, **options))
            graft = counts["E-GRAFT"]
            self.assertEqual(graft["enumerated"], 2 * state.n())
            self.assertEqual(graft["enumerated"], graft["deduplicated"]
                             + graft["refused"] + graft["yielded"])
            sizes[name] = len(children)
        self.assertLess(sizes["presentation"], sizes["display"])
        self.assertLessEqual(sizes["display"], sizes["all"])

    def test_dedup_keeps_every_child_of_a_symmetric_display(self):
        # Steane, small enough for an exact key up to qubit permutation.
        rows = [[0, 2, 4, 6], [1, 2, 5, 6], [3, 4, 5, 6]]
        state = CodeState.from_challenge(
            {"n": 7, "k": 1, "checks": {"X": rows, "Z": rows}})
        from machine.planner import _canonical_state_key
        full = {(p.rule, _canonical_state_key(p.child))
                for p in one_step_children(state, dedup_classes=False)
                if p.child is not None}
        kept = {(p.rule, _canonical_state_key(p.child))
                for p in one_step_children(state) if p.child is not None}
        self.assertEqual(full, kept)

    def test_refusals_are_yielded_and_counted(self):
        # Splicing the only X row leaves the X sector uncovered.
        state = CodeState.from_challenge({"n": 5, "k": 2, "checks": {
            "X": [[0, 1, 2, 3]], "Z": [[0, 1], [2, 3]]}})
        counts = {}
        proposals = list(one_step_children(state, counts=counts))
        refused = [p for p in proposals if p.refusal is not None]
        self.assertTrue(refused)
        for p in refused:
            self.assertEqual(p.refusal.kind, "no_derivation")
            self.assertIsNone(p.child)
            with self.assertRaises(NoDerivation):
                p.export()
        self.assertEqual(len(refused),
                         sum(c["refused"] for c in counts.values()))
        self.assertEqual(len(refused), sum(
            sum(c["refusals"].values()) for c in counts.values()))
        quiet = list(one_step_children(state, include_refused=False))
        self.assertEqual(len(quiet), len(proposals) - len(refused))

    def test_filters_run_before_the_child_is_built(self):
        state, _, ledger = _parent(_toric(3))
        everything = [p for p in one_step_children(
            state, ledger, dedup_classes=False) if p.child is not None]
        for options, keep in (
                ({"w_max": 5}, lambda p: p.w <= 5),
                ({"min_upper": 3}, lambda p: p.upper is None or p.upper >= 3),
                ({"prefilter": lambda c: c.operation["sector"] == "X"},
                 lambda p: p.operation["sector"] == "X")):
            counts = {}
            got = [p.operation for p in one_step_children(
                state, ledger, dedup_classes=False, counts=counts, **options)
                if p.child is not None]
            self.assertEqual(got, [p.operation for p in everything if keep(p)])
            name = next(iter(options))
            self.assertEqual(sum(c["filtered"][name] for c in counts.values()),
                             len(everything) - len(got))
        seen = []
        self.assertEqual([], list(one_step_children(
            state, ledger, prefilter=lambda c: seen.append(c))))
        self.assertTrue(all(isinstance(c, Candidate) for c in seen))

    def test_the_stream_is_lazy(self):
        state, _, ledger = _parent(PARENTS["255-2-15"])
        counts = {}
        stream = one_step_children(state, ledger, counts=counts)
        for _ in range(3):
            next(stream)
        self.assertEqual(sum(c["enumerated"] for c in counts.values()), 3)

    def test_graft_orders(self):
        state, _, _ = _parent(PARENTS["144-10-17"])

        def one(order, **options):
            return [p for p in one_step_children(
                state, families=["E-GRAFT"], graft_order=order,
                prefilter=lambda c: c.operation["qubit"] == 0, **options)
                if p.operation["sector"] == "X"]
        natural, = one("natural")
        best, = one("best")
        counts = {}
        every = one("all", max_orders=5, counts=counts)
        self.assertEqual(len(every), 5)
        self.assertGreater(counts["E-GRAFT"]["orders_truncated"], 0)
        self.assertEqual(every[0].operation, best.operation)
        self.assertLessEqual(best.w, natural.w)
        self.assertEqual([p.w for p in every], sorted(p.w for p in every))

    def test_the_other_unary_families(self):
        state, _, ledger = _parent(SMALL)
        families = ["C-DELETE-CHECK", "E-PUNCTURE", "C-ADD-CHECK", "E-SPLIT",
                    "E-EXTEND", "P-REBASE", "C-COLUMN-CNOT"]
        counts = {}
        yielded = {p.rule for p in one_step_children(
            state, ledger, families=families, structural=False, counts=counts)
            if p.child is not None and (p.ledger or p.ledger_refusal)}
        self.assertEqual(set(counts), set(families))
        self.assertLessEqual({"C-DELETE-CHECK", "E-PUNCTURE", "E-EXTEND",
                              "P-REBASE"}, yielded)

    def test_arguments_are_checked_at_the_call(self):
        state, _, _ = _parent(SMALL)
        for options in ({"families": ["E-LOCAL-HADAMARD"]},
                        {"families": ["E-NOPE"]}, {"graft_order": "worst"},
                        {"max_orders": 0}):
            with self.subTest(options), self.assertRaises(Malformed):
                one_step_children(state, **options)
        with self.assertRaises(Malformed):
            one_step_children(SMALL)
        wider = CodeState.from_challenge_with_report(_toric(3))[1]
        with self.assertRaises(Malformed):
            next(one_step_children(state, presentation=wider))


class ValidateTests(unittest.TestCase):

    def test_identifiers_outside_the_enumeration_are_still_malformed(self):
        for used, row_id in ((("zz", "a1"), "a1"), (("zz",), "zz")):
            with self.assertRaises(Malformed):
                CodeState((0,), (Row(row_id, "X", (0,)),),
                          frozenset(used)).validate()


if __name__ == "__main__":
    unittest.main()
