"""Tests for `machine/experiments/balanced_descent_checks.py`.

The checks replay the recorded balanced inputs with the consumer's
constructor and test the deletion property of `spec/OPERATIONAL_SEMANTICS.md`
§4.80 on three and four qubits. They are finite checks, not proofs of the
general statement, which stays open.
"""

import io
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
EXPERIMENTS = os.path.join(HERE, "experiments")
if EXPERIMENTS not in sys.path:
    sys.path.insert(0, EXPERIMENTS)

import balanced_descent_checks as bdc  # noqa: E402
import family_transition_checks as ftc  # noqa: E402


class BalancedDescentChecks(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.members = bdc.recorded_member_keys()

    def test_every_four_qubit_input_gives_a_distinct_four_qubit_code(self):
        keys = set()
        for entry in bdc.four_qubit_instances():
            state = bdc.evaluate(entry["generators"], entry["H1"],
                                 entry["action1"], entry["H2"],
                                 entry["action2"])
            self.assertEqual(len(state.Q), 4)
            keys.add(ftc.code_key(state))
        self.assertEqual(len(keys), len(bdc.four_qubit_instances()))

    def test_no_recorded_input_breaks_proposition_12(self):
        for entry in bdc.four_qubit_instances():
            state = bdc.evaluate(entry["generators"], entry["H1"],
                                 entry["action1"], entry["H2"],
                                 entry["action2"])
            x_space, z_space = ftc.masks_on_positions(state)
            self.assertFalse(ftc.excluded_without_x_rows(4, x_space, z_space))

    def test_every_display_descends_on_three_qubits(self):
        checked, failures = bdc.deletion_descent(3, self.members)
        self.assertEqual(checked, 3)
        self.assertEqual(failures, [])

    def test_every_display_descends_on_four_qubits(self):
        checked, failures = bdc.deletion_descent(4, self.members)
        self.assertEqual(checked, 25)
        self.assertEqual(failures, [])

    def test_the_four_qubit_census_leaves_only_the_full_x_code(self):
        census = bdc.four_qubit_census(self.members)
        self.assertEqual(census["codes"], 84)
        self.assertEqual(census["reached_and_excluded"], 0)
        self.assertFalse(census["full_x_reached"])
        self.assertEqual(census["reached"] + census["excluded_by_proposition_12"]
                         + 1 + len(census["not_reached"]), 84)
        self.assertEqual(census["reached"], 72)
        self.assertEqual(census["excluded_by_proposition_12"], 11)
        self.assertEqual(census["not_reached"], [])

    def test_the_report_runs_and_labels_its_status(self):
        report = bdc.run(io.StringIO())
        self.assertIn("BalancedDescent.lean", report["status"])


if __name__ == "__main__":
    unittest.main()
