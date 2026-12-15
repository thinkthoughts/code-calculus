"""Planner reach and the board objective.

Search control only: these tests check which candidates are proposed and how
they are ordered, and that search raises no ledger lower endpoint.
"""

import json
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _path in (ROOT, HERE, os.path.join(HERE, "experiments")):
    if _path not in sys.path:
        sys.path.insert(0, _path)

from pinned_challenge_replay import exact_distances

from machine.constructors import (ADMITTED_CONSTRUCTORS, SEEDED_CONSTRUCTORS,
                                  constructor_seed_specs, construct)
from machine.planner import (MOVE_FAMILIES, PLANNER_UNPROPOSED_REASONS,
                             board_annotation, candidate_moves, load_board,
                             move_applicability_report, new_applicability_record,
                             plan, run_campaign, seeded_parents)
from machine.priced_calculus import (CodeState, DistanceLedger, Interval,
                                     Malformed, NoDerivation, Row,
                                     apply_operation)

FOUR_TWO_TWO = {"n": 4, "k": 2,
                "checks": {"X": [[0, 1, 2, 3]], "Z": [[0, 1, 2, 3]]}}


def toric(size):
    """The size by size toric code."""
    def h(i, j):
        return (i % size) * size + (j % size)

    def v(i, j):
        return size * size + h(i, j)

    cells = [(i, j) for i in range(size) for j in range(size)]
    x = [sorted((h(i, j), h(i, j - 1), v(i, j), v(i - 1, j))) for i, j in cells]
    z = [sorted((h(i, j), h(i + 1, j), v(i, j), v(i, j + 1))) for i, j in cells]
    return CodeState.from_challenge({
        "n": 2 * size * size, "k": 2,
        "checks": {"X": x[:-1], "Z": z[:-1]}})


def ledger(lower=2, upper=2):
    return DistanceLedger(Interval(lower, upper),
                          {side: Interval(lower, upper) for side in "XZ"})


def proposed(state, family, **options):
    return [op for op in candidate_moves(state, **options)
            if op["op"] == family]


class OptInTests(unittest.TestCase):
    def test_new_families_are_off_by_default(self):
        state = toric(2)
        self.assertEqual(proposed(state, "C-ADD-CHECK"), [])
        self.assertEqual(proposed(state, "E-SPLIT"), [])
        record = new_applicability_record()
        plan(state, ledger(), 2, diagnostics=record)
        for family in ("C-ADD-CHECK", "E-SPLIT"):
            self.assertFalse(record[family]["enabled"])
            self.assertEqual(record[family]["enumerated"], 0)

    def test_bounds_are_checked(self):
        state = toric(2)
        for bad in ({"budget": 0}, {"budgets": 3}, 7):
            with self.assertRaises(Malformed):
                list(candidate_moves(state, add_check=bad))
            with self.assertRaises(Malformed):
                list(candidate_moves(state, split=bad))


class AddCheckTests(unittest.TestCase):
    # Two qubits under one X check: k = 1.
    STATE = CodeState((0, 1), (Row("a9001", "X", (0, 1)),),
                      frozenset(("a9001",)))

    # Three qubits under one X check: k = 2, so an added check leaves k = 1.
    # (On STATE every added check leaves k = 0, which plan drops.)
    STATE3 = CodeState((0, 1, 2), (Row("a9001", "X", (0, 1, 2)),),
                       frozenset(("a9001",)))

    def test_success(self):
        results = plan(self.STATE3, ledger(1, 1), 1, add_check=True,
                       structural=False, reduce_by_domination=False)
        added = [r for r in results if r["operation"]["op"] == "C-ADD-CHECK"]
        self.assertTrue(added)
        for result in added:
            self.assertEqual(result["w"], len(result["operation"]["support"]))
            self.assertGreater(result["k"], 0)

    def test_refusal(self):
        # A support in the span of the same sector is not proposed, and the
        # consumer refuses it.
        supports = [(op["sector"], op["support"]) for op in
                    proposed(self.STATE, "C-ADD-CHECK", add_check=True)]
        self.assertNotIn(("X", [0, 1]), supports)
        with self.assertRaises(NoDerivation):
            apply_operation(self.STATE, {"op": "C-ADD-CHECK", "sector": "X",
                                         "support": [0, 1]})

    def test_budget_alternates_sectors_and_is_reported(self):
        record = new_applicability_record()
        ops = proposed(toric(3), "C-ADD-CHECK", add_check={"budget": 6},
                       diagnostics=record)
        self.assertEqual(len(ops), 6)
        self.assertEqual({op["sector"] for op in ops}, {"X", "Z"})
        self.assertTrue(record["C-ADD-CHECK"]["truncated"])

    def test_raises_no_lower_endpoint(self):
        state = toric(2)
        parent = ledger()
        results = plan(state, parent, 2, add_check=True, structural=False,
                       reduce_by_domination=False)
        added = [r for r in results if r["operation"]["op"] == "C-ADD-CHECK"]
        self.assertTrue(added)
        for result in added:
            for side in "XZ":
                self.assertLessEqual(result["ledger"].sector[side].lower,
                                     parent.sector[side].lower)
            self.assertLessEqual(result["ledger"].full.lower, parent.full.lower)

    def test_strict_improvement_diagnostic_never_raises_lower_endpoint(self):
        # 4-qubit code [[4, 2, 1]]: X(0, 1), X(2, 3) -> d_X = 1, d_Z = 2, full = [1, 1].
        # Adding Z(0, 1, 2, 3) kills every weight-1 logical while keeping k = 1,
        # so the diagnostic reports all_killed_by_enumeration, yet search raises
        # no lower endpoint.
        state = CodeState((0, 1, 2, 3),
                          (Row("a9010", "X", (0, 1)),
                           Row("a9011", "X", (2, 3))),
                          frozenset(("a9010", "a9011")))
        parent = ledger(1, 1)
        record = new_applicability_record()
        results = plan(state, parent, 2, add_check=True, structural=False,
                       reduce_by_domination=False, diagnostics=record)
        added = [r for r in results if r["operation"]["op"] == "C-ADD-CHECK"]
        z0123 = [r for r in added
                 if r["operation"]["sector"] == "Z"
                 and r["operation"]["support"] == [0, 1, 2, 3]]
        self.assertEqual(len(z0123), 1)
        self.assertEqual(z0123[0]["strict_improvement_feasible"]["status"],
                         "all_killed_by_enumeration")
        self.assertIsNone(z0123[0]["hypothesis"])
        self.assertEqual(z0123[0]["ledger"].full.lower, 1)
        self.assertEqual(
            record["C-ADD-CHECK"]["strict_improvement_feasible"].get(
                "all_killed_by_enumeration"),
            1,
        )

    def test_caller_supplied_strict_improvement_hypothesis_attaches(self):
        state = CodeState((0, 1, 2, 3),
                          (Row("a9010", "X", (0, 1)),
                           Row("a9011", "X", (2, 3))),
                          frozenset(("a9010", "a9011")))
        parent = ledger(1, 1)
        hyp = {
            "base_distance": 1,
            "all_minimum_classes_killed": True,
            "enumeration_id": "caller:enum:z0123",
        }
        results = plan(state, parent, 2, add_check=True,
                       strict_improvement={("Z", (0, 1, 2, 3)): hyp},
                       structural=False, reduce_by_domination=False)
        z0123 = [r for r in results
                 if r["operation"]["op"] == "C-ADD-CHECK"
                 and r["operation"]["sector"] == "Z"
                 and r["operation"]["support"] == [0, 1, 2, 3]]
        self.assertEqual(len(z0123), 1)
        self.assertEqual(z0123[0]["hypothesis"], {"strict_improvement": hyp})
        self.assertEqual(z0123[0]["ledger"].full.lower, 2)

        # Callable form and bare-True refusal.
        results_cb = plan(
            state, parent, 2, add_check=True,
            strict_improvement=lambda _s, op, _c: (
                hyp if op["sector"] == "Z" and op["support"] == [0, 1, 2, 3]
                else None),
            structural=False, reduce_by_domination=False,
        )
        z0123_cb = [r for r in results_cb
                    if r["operation"]["op"] == "C-ADD-CHECK"
                    and r["operation"]["sector"] == "Z"
                    and r["operation"]["support"] == [0, 1, 2, 3]]
        self.assertEqual(z0123_cb[0]["ledger"].full.lower, 2)
        with self.assertRaises(Malformed):
            plan(state, parent, 2, add_check=True, strict_improvement=True)


class SplitTests(unittest.TestCase):
    def test_success(self):
        results = plan(toric(2), ledger(), 2, split=True, structural=False,
                       include_disconnected=True, reduce_by_domination=False)
        self.assertTrue([r for r in results
                         if r["operation"]["op"] == "E-SPLIT"])

    def test_refusal(self):
        state = toric(2)
        op = proposed(state, "E-SPLIT", split=True)[0]
        with self.assertRaises(NoDerivation):
            apply_operation(state, dict(op, cut_ids=op["cut_ids"][1:]))

    def test_raises_no_lower_endpoint(self):
        results = plan(toric(2), ledger(), 2, split=True, structural=False,
                       include_disconnected=True, reduce_by_domination=False)
        for result in results:
            if result["operation"]["op"] != "E-SPLIT":
                continue
            self.assertLessEqual(result["ledger"].full.lower, 2)
            for side in "XZ":
                self.assertLessEqual(result["ledger"].sector[side].lower, 2)

    def test_domain_is_small_connected_blocks_without_complements(self):
        state = toric(3)
        ops = proposed(state, "E-SPLIT", split={"budget": 10000,
                                                "max_block": 2})
        blocks = [frozenset(op["block"]) for op in ops]
        self.assertEqual(len(blocks), len(set(blocks)))
        self.assertTrue(all(len(block) <= 2 for block in blocks))
        # Every qubit is reached, not only the twelve least labels.
        self.assertEqual(set().union(*blocks), set(state.Q))
        for block in blocks:
            if len(block) == 2:
                self.assertTrue(any(block <= set(row.support)
                                    for row in state.rows))
        half = proposed(toric(2), "E-SPLIT",
                        split={"budget": 10000, "max_block": 4})
        full = set(toric(2).Q)
        found = {frozenset(op["block"]) for op in half}
        self.assertFalse([b for b in found if frozenset(full - b) in found])

    def test_budget_is_reported(self):
        record = new_applicability_record()
        ops = proposed(toric(3), "E-SPLIT", split={"budget": 5},
                       diagnostics=record)
        self.assertEqual(len(ops), 5)
        self.assertTrue(record["E-SPLIT"]["truncated"])

    def test_caller_supplied_split_block_intervals_attaches(self):
        state = toric(2)
        hyp = {
            "evidence": "caller:split:block0",
            "X": {"A": [1, 1], "B": [1, 2]},
            "Z": {"A": [1, 1], "B": [1, 2]},
        }
        results = plan(state, ledger(), 1, split=True,
                       split_block_intervals={(0,): hyp},
                       structural=False, include_disconnected=True,
                       reduce_by_domination=False)
        split0 = [r for r in results
                  if r["operation"]["op"] == "E-SPLIT"
                  and r["operation"]["block"] == [0]]
        self.assertEqual(len(split0), 1)
        self.assertEqual(split0[0]["hypothesis"],
                         {"split_block_intervals": hyp})
        self.assertEqual(split0[0]["ledger"].full.lower, 1)
        self.assertEqual(split0[0]["ledger"].full.upper, 1)

        # Callable form and bare-True refusal.
        results_cb = plan(
            state, ledger(), 1, split=True,
            split_block_intervals=lambda _s, op, _c: (
                hyp if op["block"] == [0] else None),
            structural=False, include_disconnected=True,
            reduce_by_domination=False,
        )
        split0_cb = [r for r in results_cb
                     if r["operation"]["op"] == "E-SPLIT"
                     and r["operation"]["block"] == [0]]
        self.assertEqual(split0_cb[0]["ledger"].full.lower, 1)
        with self.assertRaises(Malformed):
            plan(state, ledger(), 2, split=True, split_block_intervals=True,
                 include_disconnected=True)


class SeedTests(unittest.TestCase):
    def test_every_seed_constructs_and_cells_contain_the_exact_distance(self):
        specs = constructor_seed_specs(max_qubits=8)
        self.assertEqual({spec["constructor"] for spec in specs},
                         set(SEEDED_CONSTRUCTORS))
        for spec in specs:
            result = construct(spec)
            state = result["state"]
            self.assertLessEqual(len(state.Q), 8, spec)
            if "constructor_cell" not in spec:
                continue
            exact = exact_distances(state)
            for side in "XZ":
                lower = result["ledger"].sector[side].lower
                self.assertGreater(lower, 0, spec)
                if exact[side] is not None:
                    self.assertLessEqual(lower, exact[side], spec)

    def test_max_qubits_bounds_the_seeds(self):
        for spec in constructor_seed_specs(max_qubits=4):
            self.assertLessEqual(len(construct(spec)["state"].Q), 4, spec)
        with self.assertRaises(TypeError):
            constructor_seed_specs(max_qubit=4)

    def test_a_campaign_starts_from_a_seed(self):
        seeds = seeded_parents(2, max_qubits=5)
        self.assertTrue(all(entry["derived"] for entry in seeds))
        start = next(entry["candidate"] for entry in seeds
                     if entry["constructor"] == "L-HGP")
        history = run_campaign(start["state"], start["ledger"], 1, steps=1)
        self.assertTrue(history)


class UnproposedTests(unittest.TestCase):
    def test_every_admitted_id_is_proposed_seeded_or_explained(self):
        with open(os.path.join(HERE, "operation_registry.json")) as fh:
            registry = json.load(fh)["operations"]
        admitted = {op["id"] for op in registry
                    if not op["id"].startswith("X-")}
        groups = (set(MOVE_FAMILIES), set(SEEDED_CONSTRUCTORS),
                  set(PLANNER_UNPROPOSED_REASONS))
        self.assertEqual(set().union(*groups), admitted)
        self.assertEqual(sum(len(group) for group in groups), len(admitted))
        self.assertLessEqual(set(SEEDED_CONSTRUCTORS),
                             set(ADMITTED_CONSTRUCTORS))

    def test_report_lists_them_once(self):
        report = move_applicability_report(toric(2))
        self.assertEqual(report["unproposed"], PLANNER_UNPROPOSED_REASONS)
        self.assertNotIn("not_proposed", report)


class BoardTests(unittest.TestCase):
    # Entries as the challenge writes them: no slug key, a free-text name.
    ENTRY = dict(FOUR_TWO_TWO, name="[[4,2,2]] toric code", distance={"d": 2})

    def candidate(self):
        state = CodeState.from_challenge(FOUR_TWO_TWO)
        return {"state": state, "ledger": ledger(), "n": 4, "k": 2, "w": 1}

    def test_collision_with_a_directory_board(self):
        with tempfile.TemporaryDirectory() as board:
            with open(os.path.join(board, "4-2-2.json"), "w") as fh:
                json.dump(self.ENTRY, fh)
            note = board_annotation(self.candidate(), load_board(board))
        self.assertEqual(note["collision_risk"], 1.0)
        self.assertEqual(note["advances_by"], 0)

    def test_collision_from_values_or_slug(self):
        for board in ([self.ENTRY], {"entries": [self.ENTRY]},
                      {"4-2-2-b": {}}, [{"slug": "4-2-2"}]):
            note = board_annotation(self.candidate(), load_board(board))
            self.assertEqual(note["collision_risk"], 1.0, board)

    def test_advance_uses_the_check_weight_not_the_operation_weight(self):
        worse = {"n": 5, "k": 2, "d": 2, "w": 4}
        lighter = {"n": 4, "k": 2, "d": 2, "w": 2}
        note = board_annotation(self.candidate(), load_board([worse]))
        self.assertEqual(note, {"board_dominated": False, "advances_by": 1,
                                "collision_risk": 0.0})
        note = board_annotation(self.candidate(), load_board([lighter]))
        self.assertTrue(note["board_dominated"])

    def test_no_board_means_no_board_fields(self):
        for result in plan(toric(2), ledger(), 2, structural=False):
            for key in ("advances_by", "collision_risk", "board_dominated"):
                self.assertNotIn(key, result)

    def test_unknown_distance_is_not_an_advance(self):
        candidate = dict(self.candidate(), ledger=DistanceLedger(
            Interval(0, None), {side: Interval(0, None) for side in "XZ"}))
        self.assertEqual(board_annotation(candidate, load_board([self.ENTRY])),
                         {"board_dominated": False, "advances_by": 0,
                          "collision_risk": None})

    def test_board_objective_needs_a_board(self):
        with self.assertRaises(Malformed):
            plan(toric(2), ledger(), 2, objective="board")

    def test_board_objective_reorders_and_counts(self):
        state = toric(2)
        options = {"structural": False, "reduce_by_domination": False,
                   "include_disconnected": True, "add_check": True}
        def group(results):
            return [r for r in results if r["verdict"] == "re-measure"]

        # Without a board the (7, 5) puncture comes first in its class.
        self.assertEqual(group(plan(state, ledger(), 2, **options))[0]["k"], 5)
        record = new_applicability_record()
        ranked = group(plan(state, ledger(), 2, board={"8-3-2": {}},
                            objective="board", diagnostics=record, **options))
        order = {0.0: 0, None: 1, 1.0: 2}
        ranks = [order[r["collision_risk"]] for r in ranked]
        self.assertEqual(ranks, sorted(ranks))
        self.assertEqual(set(ranks), {0, 1, 2})
        # The (7, 5) puncture leads here too: since T2 (admitted 2026-12-11)
        # its upper endpoint carries from the parent's [2, 2], so its point
        # (7, 5, 2) is read, and the board does not hold it (risk 0).
        self.assertEqual((ranked[0]["n"], ranked[0]["k"]), (7, 5))
        self.assertEqual(ranked[0]["collision_risk"], 0.0)
        improving = sum(record[f]["improving"] for f in MOVE_FAMILIES)
        enumerated = sum(record[f]["enumerated"] for f in MOVE_FAMILIES)
        self.assertGreater(improving, 0)
        self.assertLess(improving, enumerated)

    def test_results_do_not_carry_the_snapshot(self):
        for result in plan(toric(2), ledger(), 2, board=[self.ENTRY],
                           structural=False):
            self.assertNotIn("board", result)
            self.assertNotIn("board_entries", result)


class ZeroLogicalChildTests(unittest.TestCase):
    """A k = 0 child has a vacuous distance interval: it "meets" every
    target, and the board refuses it, so plan never proposes one."""

    # The degenerate [[2, 1, 1]] L-BRUHAT parent of the discovery campaign:
    # its E-PEEL child [[1, 1]] has an E-EXTEND child [[1, 0]], which a
    # two-step campaign used to choose.
    SPEC = {"constructor": "L-BRUHAT", "coxeter": [[1, 3], [3, 1]],
            "words": [[0, 1], [1, 0]], "degree": 2}

    def test_campaign_never_chooses_a_k0_child(self):
        from machine.planner import tighten_ledger_with_search
        state = construct(self.SPEC)["state"]
        self.assertEqual((state.n(), state.k()), (2, 1))
        parent, _ = tighten_ledger_with_search(
            state, DistanceLedger.for_constructed(state))
        history = run_campaign(state, parent, 1, steps=2, return_states=True)
        chosen = [r for r in history if r.get("operation") is not None]
        self.assertTrue(chosen)
        for record in chosen:
            self.assertGreater(record["k"], 0, record["operation"])
            self.assertGreater(record["state"].k(), 0, record["operation"])

    def test_k0_drop_is_recorded(self):
        # [[1, 1]]: every E-EXTEND child adds a row on the one qubit, k = 0.
        state = CodeState((0,), (), frozenset())
        record = new_applicability_record()
        results = plan(state, ledger(1, 1), 1, diagnostics=record,
                       structural=False)
        self.assertEqual([r for r in results if r["k"] == 0], [])
        self.assertGreater(record["E-EXTEND"]["k_zero"], 0)


if __name__ == "__main__":
    unittest.main()
