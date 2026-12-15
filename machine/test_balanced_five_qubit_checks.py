"""Tests for `machine/experiments/balanced_five_qubit_checks.py`.

The checks replay the recorded five-qubit balanced inputs with the
consumer's constructor, and the twin-pair construction of
`spec/OPERATIONAL_SEMANTICS.md` §4.97, Proposition 16. They are finite
checks, not proofs of the general statement, which stays open.
"""

import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
EXPERIMENTS = os.path.join(HERE, "experiments")
if EXPERIMENTS not in sys.path:
    sys.path.insert(0, EXPERIMENTS)

import balanced_five_qubit_checks as b5  # noqa: E402
import family_transition_checks as ftc  # noqa: E402

# The census recorded in §4.97, Proposition 17: allowed codes on five
# qubits with no recorded input.
NOT_REACHED = 2


class BalancedFiveQubitChecks(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.members = b5.five_qubit_member_keys()

    def test_every_input_gives_a_distinct_five_qubit_code(self):
        keys = set()
        for entry in b5.five_qubit_instances():
            state = b5.evaluate(entry)
            self.assertEqual(len(state.Q), 5)
            keys.add(ftc.code_key(state))
        self.assertEqual(len(keys), len(b5.five_qubit_instances()))

    def test_the_census(self):
        census = b5.five_qubit_census(self.members)
        self.assertEqual(census["codes"], 273)
        self.assertEqual(census["allowed"], 248)
        self.assertEqual(census["reached_and_not_allowed"], 0)
        self.assertEqual(len(census["not_reached"]), NOT_REACHED)
        self.assertEqual(census["reached"], 248 - NOT_REACHED)

    def test_every_display_descends_on_five_qubits(self):
        # Every code that Proposition 12 does not exclude with a Z row space
        # of dimension at least 2, recorded or not, and every basis of it.
        checked, failures = b5.bdc.deletion_descent(5, self.members)
        self.assertEqual(checked, 127)
        self.assertEqual(failures, [])

    def test_twin_pair_construction(self):
        trials, mismatches = b5.twin_pair_construction_checks(trials=150)
        self.assertEqual(trials, 150)
        self.assertEqual(mismatches, [])


if __name__ == "__main__":
    unittest.main()
