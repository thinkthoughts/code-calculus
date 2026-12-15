"""Finite checks behind `spec/OPERATIONAL_SEMANTICS.md` §4.77 (constrained
reachability). The band and row-space graphs are enumerated
completely for the namespaces below; agreement on them is evidence about the
hand derivations and confirms nothing beyond the inputs enumerated."""

import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "experiments"))

import constrained_reachability_checks as checks  # noqa: E402


class KBandTests(unittest.TestCase):
    def test_bands_of_width_one_or_more_are_strongly_connected(self):
        for n in (1, 2, 3):
            displays = checks.all_displays(n)
            for low in range(n + 1):
                for high in range(low + 1, n + 1):
                    with self.subTest(n=n, low=low, high=high):
                        size, moves, strong = checks.band_check(n, low, high, displays)
                        self.assertGreater(size, 0)
                        self.assertGreater(moves, 0)
                        self.assertTrue(strong)

    def test_bands_of_width_zero_admit_no_move(self):
        for n in (1, 2, 3):
            displays = checks.all_displays(n)
            for k in range(n + 1):
                with self.subTest(n=n, k=k):
                    _, moves, _ = checks.band_check(n, k, k, displays)
                    self.assertEqual(moves, 0)


class DistanceTests(unittest.TestCase):
    def test_low_weight_stabilizers_are_constant_per_component(self):
        for n, t in ((3, 2), (4, 2), (4, 3)):
            with self.subTest(n=n, t=t):
                nodes, comp, _ = checks.distance_components(n, t)
                self.assertTrue(checks.low_weight_constant(nodes, comp, t))

    def test_one_qubit_pair_is_separated(self):
        nodes, comp, _ = checks.distance_components(1, 2)
        x = checks.node_of(["1"], [])
        z = checks.node_of([], ["1"])
        self.assertIsNone(nodes[x])
        self.assertIsNone(nodes[z])
        self.assertNotEqual(comp[x], comp[z])

    def test_five_qubit_pair_is_separated(self):
        nodes, comp, _ = checks.distance_components(5, 2)
        a = checks.node_of(*checks.EXAMPLE_A)
        b = checks.node_of(*checks.EXAMPLE_B)
        self.assertEqual((nodes[a], nodes[b]), (2, 2))
        self.assertNotEqual(comp[a], comp[b])

    def test_add_then_delete_witness(self):
        result = checks.swap_witness()
        self.assertEqual(result["add_then_delete"], [2, 2, 2])
        self.assertTrue(result["add_then_delete_replayed"])
        self.assertEqual(result["delete_then_add"][1], 1)
        self.assertTrue(result["same_result"])
        self.assertEqual(result["goal_k"], 2)

    def test_display_level_is_finer_than_row_spaces(self):
        size, ks = checks.closure_example()
        self.assertEqual(size, 7)
        self.assertEqual(ks, [0, 0, 0, 0, 0, 0, 1])
        nodes, comp, _ = checks.distance_components(4, 2)
        positive = {comp[x] for x in nodes if 4 - checks.dim(x[0]) - checks.dim(x[1]) >= 1}
        self.assertEqual(len(positive), 1)


if __name__ == "__main__":
    unittest.main()
