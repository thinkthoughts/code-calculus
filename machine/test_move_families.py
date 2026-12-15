"""The move-family registry (`machine/move_families.py`).

The registry is the one place a family is declared. `candidate_moves` and
`plan` dispatch through it: with no ``families`` the legacy keywords give the
same batches as before, and ``families`` selects by taxonomy ID, including
leaving a default family out.
"""

import unittest
from collections import Counter

from machine.move_families import (
    BY_ID,
    DEFAULT_FAMILIES,
    FAMILIES,
    resolve_families,
)
from machine.planner import candidate_moves, plan
from machine.priced_calculus import Malformed
from machine.symplectic_calculus import (
    SymplecticRow,
    SymplecticState,
    apply_symplectic_operation,
)
from machine.test_planner_reach import ledger, toric


def _ops(state, **kwargs):
    return [op for op in candidate_moves(state, **kwargs)]


def _families(state, **kwargs):
    return Counter(op["op"] for op in candidate_moves(state, **kwargs))


class RegistryTests(unittest.TestCase):

    def test_every_family_is_an_admitted_operation(self):
        import json
        import os
        here = os.path.dirname(os.path.abspath(__file__))
        with open(os.path.join(here, "operation_registry.json")) as fh:
            admitted = {op["id"] for op in json.load(fh)["operations"]}
        self.assertTrue(set(BY_ID) <= admitted)
        self.assertEqual(len(BY_ID), len(FAMILIES))

    def test_defaults_are_the_six_default_families(self):
        self.assertEqual(DEFAULT_FAMILIES, {
            "C-DELETE-CHECK", "E-PEEL", "E-PUNCTURE", "E-EXTEND", "E-GRAFT",
            "E-LOCAL-HADAMARD"})
        self.assertEqual(set(resolve_families(None)), DEFAULT_FAMILIES)

    def test_configurations_are_checked(self):
        self.assertEqual(resolve_families({"C-ADD-CHECK": {"budget": 4}}),
                         {"C-ADD-CHECK": {"max_weight": 8, "budget": 4}})
        for bad in ({"C-ADD-CHECK": {"budget": 0}},
                    {"C-ADD-CHECK": {"budgets": 3}},
                    {"C-ADD-CHECK": 7},
                    ["X-GAUGING"],
                    "E-PEEL"):
            with self.assertRaises(Malformed):
                resolve_families(bad)


class DispatchTests(unittest.TestCase):

    def test_legacy_keywords_give_the_same_batch_as_the_registry(self):
        state = toric(2)
        self.assertEqual(_ops(state), _ops(state, families=[
            "C-DELETE-CHECK", "E-PEEL", "E-PUNCTURE", "E-EXTEND", "E-GRAFT"]))
        self.assertEqual(
            _ops(state, add_check={"budget": 5}, rebase=True),
            _ops(state, families={
                "C-DELETE-CHECK": True, "E-PEEL": True, "E-PUNCTURE": True,
                "C-ADD-CHECK": {"budget": 5}, "E-EXTEND": True, "E-GRAFT": True,
                "P-REBASE": True}))

    def test_families_can_leave_a_default_family_out(self):
        state = toric(2)
        self.assertEqual(set(_families(state, families=["E-PEEL"])), {"E-PEEL"})
        self.assertEqual(_ops(state, families=[]), [])

    def test_plan_proposes_only_the_selected_families(self):
        state = toric(3)
        results = plan(state, ledger(0, 3), 2, families=["C-ADD-CHECK"],
                       structural=False, reduce_by_domination=False)
        self.assertTrue(results)
        self.assertEqual({r["operation"]["op"] for r in results}, {"C-ADD-CHECK"})
        legacy = plan(state, ledger(0, 3), 2, add_check=True,
                      structural=False, reduce_by_domination=False)
        self.assertIn("E-PEEL", {r["operation"]["op"] for r in legacy})


class StabilizerSortDispatchTests(unittest.TestCase):
    """The delete/add families dispatch on the state's sort.

    On a stabilizer-sort state the taxonomy families `C-DELETE-CHECK` /
    `C-ADD-CHECK` yield the machine-side `SYM-*` operations; on a CSS state
    they keep yielding the CSS operations (covered by DispatchTests). Full
    `plan` integration for stabilizer parents is later stabilizer-sort work.
    """

    def _five_qubit(self):
        return SymplecticState(
            (0, 1, 2, 3, 4),
            (SymplecticRow("a1", (0, 3), (1, 2)),
             SymplecticRow("a2", (1, 4), (2, 3)),
             SymplecticRow("a3", (0, 2), (3, 4)),
             SymplecticRow("a4", (1, 3), (0, 4))))

    def test_delete_family_yields_applicable_sym_deletes(self):
        state = self._five_qubit()
        ops = _ops(state, families=["C-DELETE-CHECK"])
        self.assertEqual([op["op"] for op in ops],
                         ["SYM-DELETE-CHECK"] * len(state.rows))
        for op in ops:
            child = apply_symplectic_operation(state, op)
            child.validate()
            self.assertEqual(child.k(), state.k() + 1)

    def test_delete_family_structural_screen(self):
        # The sole row touches both qubits once each: deleting it frees
        # bare qubits, so the structural screen skips it.
        state = SymplecticState((0, 1), (SymplecticRow("a1", (0,), (1,)),),
                                frozenset(("a1",)))
        self.assertEqual(_ops(state, families=["C-DELETE-CHECK"]), [])
        self.assertEqual(
            len(_ops(state, families=["C-DELETE-CHECK"], structural=False)), 1)

    def test_add_family_yields_applicable_sym_adds_within_budget(self):
        state = SymplecticState((0, 1, 2), (), frozenset())
        ops = _ops(state, families={"C-ADD-CHECK": {"budget": 3,
                                                     "max_weight": 2}})
        self.assertEqual(len(ops), 3)
        self.assertEqual({op["op"] for op in ops}, {"SYM-ADD-CHECK"})
        for op in ops:
            self.assertIn("x", op)
            self.assertIn("z", op)
            child = apply_symplectic_operation(state, op)
            child.validate()
            self.assertEqual(child.k(), state.k() - 1)

    def test_add_family_on_css_state_still_yields_css_ops(self):
        ops = _ops(toric(2), families={"C-ADD-CHECK": {"budget": 2}})
        self.assertTrue(ops)
        self.assertEqual({op["op"] for op in ops}, {"C-ADD-CHECK"})


if __name__ == "__main__":
    unittest.main()
