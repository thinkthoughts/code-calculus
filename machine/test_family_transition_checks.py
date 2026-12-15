"""Finite checks behind `spec/OPERATIONAL_SEMANTICS.md` §4.59, Lemma 3 and
Propositions 7 and 8, §4.67, Proposition 10, and §4.75, Propositions 11 to
13. Agreement is evidence about the stated
derivations, on the inputs enumerated, and confirms nothing beyond them."""

import io
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "experiments"))

import family_transition_checks as checks  # noqa: E402

from machine import constructors  # noqa: E402
from machine.priced_calculus import CodeState, Row  # noqa: E402


class SectorsTogetherTests(unittest.TestCase):
    def test_every_small_hgp_output_displays_both_sectors_or_neither(self):
        seen, broken, rich = checks.check_sectors_together(checks.hgp_members(5))
        self.assertGreater(seen, 100)
        self.assertEqual(broken, 0)
        # Members with checks and k >= 1 exist, so the restricted statement
        # is about a nonempty class.
        self.assertGreater(rich, 0)

    def test_every_small_lifted_output_displays_both_sectors_or_neither(self):
        for order, subgroup in ((2, None), (3, None), (2, [(1,)])):
            with self.subTest(order=order, subgroup=subgroup):
                seen, broken, _ = checks.check_sectors_together(
                    checks.lifted_members(order, 2, subgroup))
                self.assertGreater(seen, 0)
                self.assertEqual(broken, 0)

    def test_check_free_and_checked_members_with_logicals_both_exist(self):
        free_two = constructors.hypergraph_product([[0]], [[0]])[0]
        self.assertEqual((free_two.n(), free_two.k(), len(free_two.rows)),
                         (2, 2, 0))
        surface = constructors.hypergraph_product([[1, 1]], [[1, 1]])[0]
        self.assertEqual((surface.n(), surface.k()), (5, 1))
        self.assertTrue(surface.rows)


class BalancedTests(unittest.TestCase):
    def test_a_balanced_member_displays_one_sector_only(self):
        instance = checks.balanced_one_sector_instance()
        self.assertEqual(instance.Q, (0, 1))
        self.assertEqual([(r.sector, r.support) for r in instance.rows],
                         [("X", (0, 1))])
        self.assertFalse(checks.sectors_together(instance))

    def test_the_hgp_counterexample_has_a_balanced_neighbour(self):
        # Proposition 6 uses hgp([1], [1]); deleting its Z-row leaves the
        # single X-row {0, 1}, which is a balanced member.
        c1 = constructors.hypergraph_product([[1]], [[1]])[0]
        z_row = [r for r in c1.rows if r.sector == "Z"][0]
        child = c1.delete_check(z_row.id)
        self.assertEqual(checks.code_key(child),
                         checks.code_key(checks.balanced_one_sector_instance()))


    def test_every_proper_x_only_row_space_is_a_balanced_member(self):
        # §4.67, Proposition 10, on every X row space of dimension 1 to
        # n - 1 with n <= 5.
        checked, agree = checks.check_x_only_members(5)
        self.assertGreater(checked, 300)
        self.assertEqual(agree, checked)

    def test_a_balanced_member_displays_a_z_row_and_no_x_row(self):
        instance = checks.balanced_z_only_instance()
        self.assertEqual(instance.Q, (0, 1, 2))
        self.assertEqual([(r.sector, r.support) for r in instance.rows],
                         [("Z", (0, 1))])

    def test_the_bounded_enumeration_gives_five_of_nine_two_qubit_codes(self):
        codes = {checks.code_key(s) for s in checks.balanced_members_z2(2)
                 if s.n() == 2}
        self.assertEqual((len(codes), checks.css_code_count(2)), (5, 9))


class SmallBalancedCensusTests(unittest.TestCase):
    """§4.75, Propositions 11 and 12, on two and three qubits."""

    @classmethod
    def setUpClass(cls):
        cls.census, cls.reached = checks.small_balanced_census()

    def test_two_qubit_membership_is_decided(self):
        # Five members, and Proposition 11 excludes the other four: the full
        # X code and the three codes with a Z-row and no X-row.
        self.assertEqual(self.census[2], {
            "codes": 9, "members": 5, "excluded": 4,
            "members_also_excluded": 0, "undecided": []})

    def test_three_qubit_membership_leaves_only_the_full_x_code(self):
        self.assertEqual(self.census[3], {
            "codes": 27, "members": 20, "excluded": 6,
            "members_also_excluded": 0, "undecided": [(3, 0)]})

    def test_no_small_balanced_output_breaks_propositions_11_or_12(self):
        seen, broken_11, broken_12 = checks.check_bounds_on_outputs(
            checks.balanced_members_z2(2))
        self.assertGreater(seen, 1000)
        self.assertEqual((broken_11, broken_12), (0, 0))

    def test_the_sectors_are_not_exchangeable(self):
        # The X-only code with the row {0} on two qubits is a member
        # (Proposition 10); its exchange is excluded by Proposition 11.
        x_only = checks.balanced_x_only_member(2, (1,))
        self.assertIn(checks.code_key(x_only), self.reached)
        self.assertTrue(checks.excluded_by_two_qubit_bound(2, {0}, {0, 1}))

    def test_every_small_member_reaches_f1_by_deletions_inside_the_family(self):
        members, ok = checks.f1_reached_by_deletions(self.reached)
        self.assertEqual((members, ok), (25, 25))


class RelativeCompletenessFullTests(unittest.TestCase):
    def test_the_extend_step_raises_the_full_distance(self):
        # §4.75, Proposition 13: the parent has d = 1, the child d = 2.
        parent, child = checks.relative_completeness_full_instance()
        self.assertEqual(checks.oracle.exact_distances(parent)["d"], 1)
        distances = checks.oracle.exact_distances(child)
        self.assertEqual((distances["X"], distances["Z"], distances["d"]),
                         (2, 2, 2))
        self.assertEqual(child.k(), 2)


class ExpressionConstructorTests(unittest.TestCase):
    def test_concat_and_product_with_the_one_qubit_free_code_are_identities(self):
        trials, concat_ok, product_ok = checks.check_concat_and_product(
            trials=40)
        self.assertEqual((concat_ok, product_ok), (trials, trials))

    def test_product_reaches_the_empty_code(self):
        empty = constructors.free_code([])
        product = constructors.css_tensor_product(
            empty, constructors.free_code([0]))[0]
        self.assertEqual((product.Q, product.rows), ((), ()))

    def test_a_double_has_an_even_number_of_qubits(self):
        for n in range(0, 4):
            state = CodeState(tuple(range(n)), (), frozenset())
            double = constructors.double_cover(state, {})[0]
            self.assertEqual(double.n(), 2 * n)

    def test_the_two_qubit_doubles(self):
        # Check-free, {X0, X1}, {Z0, Z1}, and {X0, Z1}: four codes of the
        # nine CSS codes on two qubits.
        self.assertEqual(len(checks.doubles_of_one_qubit_states()), 4)
        single = CodeState((0, 1), (Row("a1", "X", (0, 1)),), frozenset(("a1",)))
        self.assertNotIn(checks.code_key(single),
                         checks.doubles_of_one_qubit_states())


class ReportTests(unittest.TestCase):
    def test_the_report_runs_and_labels_the_balanced_status(self):
        report = checks.run(out=io.StringIO())
        self.assertEqual(report["hgp"]["break_lemma_3"], 0)
        self.assertIn("open", report["balanced"]["status"])


if __name__ == "__main__":
    unittest.main()
