"""Witness families for the attainment of the distance carry cells.

`spec/OPERATIONAL_SEMANTICS.md` §4.63 derives, for each endpoint of the kernel
and Gate 6 distance cells, a family of parents whose child distance equals the
endpoint the cell emits. These tests build small instances with the state
methods (every applicability premise and guard is checked by the transition)
and compare parent and child distances with the exact oracle. They are
evidence for the hand derivation and prove nothing.
"""

import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from machine.experiments import carry_optimality as co  # noqa: E402


class WitnessFamilyTests(unittest.TestCase):

    def test_every_family_matches_the_oracle(self):
        for build in co.FAMILIES:
            record = co.check_record(build())
            with self.subTest(family=record["family"], cell=record["cell"]):
                self.assertLessEqual(record["n_parent"], 20)
                self.assertEqual(record["parent"], record["parent_pred"])
                self.assertEqual(record["child"], record["child_pred"])
                if record["price"] is not None:
                    self.assertEqual(record["price"]["computed"],
                                     record["price"]["expected"])

    def test_graft_spliced_sector_rises_beyond_the_parent(self):
        # Gamma(B1, B2, 2) with B1 = Shor(2^6): d_Z 2 -> 6 under E-GRAFT.
        record = co.check_record(co.fam_graft_jump([2] * 6, [2, 2], 2))
        self.assertEqual(record["parent"][1], 2)
        self.assertEqual(record["child"][1], 6)

    def test_peel_selected_sector_rises_beyond_the_parent(self):
        record = co.check_record(co.fam_peel_jump(2, 7, 2))
        self.assertEqual(record["parent"][0], 2)
        self.assertEqual(record["child"][0], 7)

    def test_graft_non_spliced_sector_falls_by_exactly_one(self):
        record = co.check_record(co.fam_graft_loss(4, 3))
        self.assertEqual(record["parent"][0] - record["child"][0], 1)


class WitnessPairTests(unittest.TestCase):

    def test_unavailable_cells_have_witness_pairs(self):
        for name, first, second in co.PAIRS:
            result = co.check_pair(name, first, second)
            with self.subTest(cell=name):
                self.assertEqual(result["parents"][0], result["parents"][1])
                self.assertNotEqual(co.full(result["children"][0]),
                                    co.full(result["children"][1]))


class ClosureTests(unittest.TestCase):

    def test_reduced_product_closure_misses_one_clause(self):
        result = co.closure_projection_check(top=5)
        self.assertGreater(result["gaps"], 0)
        self.assertEqual(result["gaps"], result["closed_by_proposal"])


class PunctureUpperTests(unittest.TestCase):

    def test_puncture_never_raises_a_sector_distance_of_at_least_two(self):
        result = co.puncture_search(150, seed=20261209)
        self.assertGreater(result["punctures"], 0)
        self.assertEqual(result["violations"], 0)

    def test_puncture_raises_a_distance_one_sector(self):
        record = co.check_record(co.fam_puncture_jump(3, 2))
        self.assertEqual(record["parent"][0], 1)
        self.assertEqual(record["child"][0], 3)


class SecondPassTests(unittest.TestCase):

    def test_single_column_cnot_moves_a_distance_by_at_most_one(self):
        for sizes, blocks in ((2, 3), (3, 2)):
            result = co.single_cnot_moves(sizes, blocks)
            with self.subTest(code=result["code"]):
                self.assertLessEqual(result["max_move"], 1)

    def test_gauging_child_is_pinned_at_the_supplied_minimum(self):
        # The child's X distance is the surviving summand's, 3, far below
        # the +inf the cell emits as its upper endpoint.
        record = co.check_record(co.fam_gauging((3, 2), (1, 1), "X"))
        self.assertEqual(record["child"], [3, 2])

    def test_add_then_delete_returns_the_parent_distances(self):
        record = co.check_record(co.fam_sequence_add_delete(2, 3, 3))
        self.assertEqual(record["parent"], record["child"])


if __name__ == "__main__":
    unittest.main()
