"""Finite checks behind `spec/OPERATIONAL_SEMANTICS.md` §4.90 (the exchange
normal form of constrained reachability). Agreement on the
namespaces below is evidence about the hand derivation and confirms nothing
beyond the inputs enumerated."""

import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "experiments"))

import exchange_normal_form_checks as checks  # noqa: E402


class NormalFormTests(unittest.TestCase):
    def test_normal_form_agrees_on_three_qubits(self):
        for t in (1, 2):
            with self.subTest(t=t):
                count, bad = checks.normal_form_check(3, t)
                self.assertGreater(count, 0)
                self.assertEqual(bad, [])


class FourPhaseTests(unittest.TestCase):
    def test_example_seven(self):
        result = checks.four_phase_example()
        self.assertEqual(result["distances"], [2, 2, 2, 2, 2])
        self.assertEqual(result["k"], [2, 1, 2, 1, 2])
        self.assertTrue(result["replayed"])
        self.assertTrue(result["ends_at_goal"])
        self.assertEqual(result["valley_of_two_phase"], 1)
        self.assertFalse(result["peak_test"])
        self.assertFalse(result["valley_test"])


if __name__ == "__main__":
    unittest.main()
