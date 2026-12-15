import unittest

from machine.priced_calculus import CodeState, Interval, Malformed, NoDerivation, Row
from machine.symplectic_calculus import (
    SymplecticLedger,
    SymplecticRow,
    SymplecticState,
    apply_symplectic_operation,
    is_css,
    validate_pauli_witness,
)


def five_qubit_code():
    """The [[5,1,3]] code: XZZXI and its cyclic shifts."""
    return SymplecticState(
        (0, 1, 2, 3, 4),
        (SymplecticRow("a1", (0, 3), (1, 2)),
         SymplecticRow("a2", (1, 4), (2, 3)),
         SymplecticRow("a3", (0, 2), (3, 4)),
         SymplecticRow("a4", (1, 3), (0, 4))),
    )


class SymplecticStateTests(unittest.TestCase):
    def test_validates_a_non_css_stabilizer_code(self):
        # A non-CSS stabilizer code: single check X0 Z1 (mixed).
        # n=2, one check -> k=1. Orthogonality trivial (one row).
        st = SymplecticState((0, 1), (SymplecticRow("a1", (0,), (1,)),))
        st.validate()
        self.assertEqual(st.n(), 2)
        self.assertEqual(st.k(), 1)
        self.assertEqual(st.w(), 2)

    def test_five_qubit_code_validates_with_k_one(self):
        st = five_qubit_code()
        st.validate()
        self.assertFalse(is_css(st))
        self.assertEqual((st.n(), st.k(), st.w()), (5, 1, 4))

    def test_rejects_non_commuting_rows(self):
        rows = (
            SymplecticRow("a1", (0,), ()),
            SymplecticRow("a2", (), (0,)),
        )
        st = SymplecticState((0,), rows)
        with self.assertRaises(ValueError):
            st.validate()

    def test_rejects_dependent_rows(self):
        rows = (
            SymplecticRow("a1", (0, 1), ()),
            SymplecticRow("a2", (0, 1), ()),
        )
        st = SymplecticState((0, 1), rows)
        with self.assertRaises(ValueError):
            st.validate()

    def test_rejects_identifiers_outside_the_enumeration(self):
        st = SymplecticState((0, 1), (SymplecticRow("s1", (0,), (1,)),))
        with self.assertRaises(ValueError):
            st.validate()

    def test_weight_counts_a_y_once(self):
        st = SymplecticState((0, 1), (SymplecticRow("a1", (0, 1), (0, 1)),))
        st.validate()
        self.assertEqual(st.w(), 2)

    def test_css_round_trip(self):
        css = CodeState(
            (0, 1, 2),
            (Row("a1", "X", (0, 1)), Row("b1", "Z", (0, 1))),
            frozenset(("a1", "b1")),
        )
        sym = SymplecticState.from_css(css)
        sym.validate()
        self.assertTrue(is_css(sym))
        back = sym.to_css()
        self.assertEqual(back.Q, css.Q)
        self.assertEqual(sorted(r.id for r in back.rows),
                         sorted(r.id for r in css.rows))
        self.assertEqual(back.k(), css.k())

    def test_non_css_is_not_css(self):
        st = SymplecticState((0, 1), (SymplecticRow("a1", (0,), (1,)),))
        self.assertFalse(is_css(st))

    def test_k_for_trivial_code(self):
        st = SymplecticState((0, 1, 2), ())
        st.validate()
        self.assertEqual(st.k(), 3)

    def test_vectors_use_labels_not_positions(self):
        # Labels 0 and 2 with n = 2: a Z on label 0 must not collide with an
        # X on label 2 in the packed vector.
        st = SymplecticState((0, 2), (SymplecticRow("a1", (2,), ()),
                                      SymplecticRow("a2", (), (0,))))
        st.validate()
        self.assertEqual(st.k(), 0)


class SymplecticMoveTests(unittest.TestCase):
    def test_delete_retires_the_identifier(self):
        st = five_qubit_code()
        child = st.delete_check("a1")
        self.assertEqual([r.id for r in child.rows], ["a2", "a3", "a4"])
        self.assertEqual(child.used, st.used)
        self.assertEqual(child.k(), 2)
        with self.assertRaises(NoDerivation):
            st.delete_check("a9")

    def test_add_mints_canonically_and_checks_premises(self):
        st = five_qubit_code()
        child = st.delete_check("a1").add_check((0, 3), (1, 2))
        self.assertEqual(child.rows[-1].id, "a5")
        self.assertEqual(child.k(), 1)
        with self.assertRaises(NoDerivation):
            st.add_check((0,), ())          # anticommutes with a4
        with self.assertRaises(NoDerivation):
            st.add_check((0, 3), (1, 2))    # already displayed
        with self.assertRaises(NoDerivation):
            st.add_check((), ())            # identity
        with self.assertRaises(NoDerivation):
            st.add_check((7,), ())          # outside Q
        with self.assertRaises(Malformed):
            st.add_check((0, 0), ())        # repeated label

    def test_direct_sum_requires_disjoint_factors(self):
        st = five_qubit_code()
        other = SymplecticState((5, 6), (SymplecticRow("b1", (5, 6), ()),))
        total = SymplecticState.direct_sum(st, other)
        self.assertEqual((total.n(), total.k()), (7, 2))
        with self.assertRaises(NoDerivation):
            SymplecticState.direct_sum(st, st)
        clash = SymplecticState((5, 6), (SymplecticRow("a1", (5, 6), ()),))
        with self.assertRaises(NoDerivation):
            SymplecticState.direct_sum(st, clash)

    def test_double_gives_a_css_code_with_doubled_parameters(self):
        st = five_qubit_code()
        css = st.double()
        css.validate()
        self.assertEqual((css.n(), css.k()), (10, 2))
        self.assertEqual([r.sector for r in css.rows], ["X"] * 4 + ["Z"] * 4)
        self.assertEqual(css.rows[0].support, (0, 3, 6, 7))
        self.assertEqual(css.rows[4].support, (1, 2, 5, 8))
        self.assertTrue(st.used <= css.used)

    def test_halve_of_double_returns_the_code(self):
        st = five_qubit_code()
        css = st.double()
        back = SymplecticState.halve(css, st.doubling_pairs())
        self.assertEqual(back.Q, st.Q)
        self.assertEqual([(r.x, r.z) for r in back.rows],
                         [(r.x, r.z) for r in st.rows])
        self.assertEqual(back.k(), st.k())

    def test_halve_four_two_two(self):
        css = CodeState((0, 1, 2, 3),
                        (Row("a1", "X", (0, 1, 2, 3)), Row("b1", "Z", (0, 1, 2, 3))),
                        frozenset(("a1", "b1")))
        folded = SymplecticState.halve(css, [(0, 1), (2, 3)])
        # Card labels: halved qubit i is the i-th pair of the halving data.
        self.assertEqual(folded.Q, (0, 1))
        self.assertEqual([(r.x, r.z) for r in folded.rows], [((0, 1), (0, 1))])
        self.assertEqual(folded.k(), 1)

    def test_halve_reads_ordered_pairs(self):
        # The halving data is ordered: (a, b) and (b, a) give different
        # halved rows (spec/OPERATIONAL_SEMANTICS.md section 2, cross-sort
        # rules); qubit i is the pair (a_i, b_i), X on a_i and Z on b_i.
        css = CodeState((0, 1, 2, 3),
                        (Row("a1", "X", (0, 2)), Row("a2", "X", (1, 3)),
                         Row("b1", "Z", (0, 2)), Row("b2", "Z", (1, 3))),
                        frozenset(("a1", "a2", "b1", "b2")))
        one = SymplecticState.halve(css, [(0, 1), (2, 3)])
        self.assertEqual([(r.x, r.z) for r in one.rows], [((0, 1), ()), ((), (0, 1))])
        other = SymplecticState.halve(css, [(1, 0), (3, 2)])
        self.assertEqual([(r.x, r.z) for r in other.rows], [((), (0, 1)), ((0, 1), ())])
        self.assertEqual(one.k(), other.k())

    def test_double_uses_card_positions_on_any_labels(self):
        # Card labels: position i is the X copy of the i-th qubit of Q and
        # n + i its Z copy, whatever the labels of Q.
        st = SymplecticState((3, 7), (SymplecticRow("a1", (3,), (7,)),))
        css = st.double()
        self.assertEqual(css.Q, (0, 1, 2, 3))
        self.assertEqual([(r.sector, r.support) for r in css.rows],
                         [("X", (0, 3)), ("Z", (1, 2))])
        back = SymplecticState.halve(css, st.doubling_pairs())
        self.assertEqual(back.Q, (0, 1))
        self.assertEqual([(r.x, r.z) for r in back.rows], [((0,), (1,))])

    def test_double_reads_the_written_order_of_q(self):
        # Q is kept in written order and the direct sum concatenates
        # Q_1 ++ Q_2 (card of SYM-DIRECT-SUM), so (a + b); sdouble follows
        # the card: X rows {0}, {3} and Z rows {2}, {1} (a review finding).
        a = SymplecticState((5,), (SymplecticRow("a1", (5,), ()),))
        b = SymplecticState((1,), (SymplecticRow("b1", (), (1,)),))
        ab = SymplecticState.direct_sum(a, b)
        self.assertEqual(ab.Q, (5, 1))
        css = ab.double()
        self.assertEqual(css.Q, (0, 1, 2, 3))
        self.assertEqual([r.support for r in css.sector_rows("X")], [(0,), (3,)])
        self.assertEqual([r.support for r in css.sector_rows("Z")], [(2,), (1,)])
        # The restriction recorded on the card: == is not a congruence for
        # sdouble. b + a has the same Q as a set but doubles differently.
        ba = SymplecticState.direct_sum(b, a)
        self.assertEqual(set(ba.Q), set(ab.Q))
        css_ba = ba.double()
        self.assertEqual([r.support for r in css_ba.sector_rows("X")], [(2,), (1,)])
        self.assertEqual([r.support for r in css_ba.sector_rows("Z")], [(0,), (3,)])

    def test_halve_refuses_a_paired_order_that_is_not_a_permutation(self):
        good = CodeState((0, 1, 2, 3),
                         (Row("a1", "X", (0, 1, 2, 3)), Row("b1", "Z", (0, 1, 2, 3))),
                         frozenset(("a1", "b1")))
        with self.assertRaises(NoDerivation):
            SymplecticState.halve(good, [(0, 1), (1, 2)])  # a label twice
        with self.assertRaises(NoDerivation):
            SymplecticState.halve(good, [(0, 1), (2, 5)])  # a label outside Q
        with self.assertRaises(Malformed):
            SymplecticState.halve(good, [(0, 1, 2)])       # not a pair

    def test_halve_checks_the_involution(self):
        css = CodeState((0, 1, 2, 3),
                        (Row("a1", "X", (0, 1)), Row("b1", "Z", (0, 1, 2, 3))),
                        frozenset(("a1", "b1")))
        with self.assertRaises(NoDerivation):
            SymplecticState.halve(css, [(0, 1), (2, 3)])   # pi(S_X) != S_Z
        good = CodeState((0, 1, 2, 3),
                         (Row("a1", "X", (0, 1, 2, 3)), Row("b1", "Z", (0, 1, 2, 3))),
                         frozenset(("a1", "b1")))
        with self.assertRaises(NoDerivation):
            SymplecticState.halve(good, [(0, 0), (1, 2)])  # fixed point
        with self.assertRaises(NoDerivation):
            SymplecticState.halve(good, [(0, 1)])          # does not cover Q
        with self.assertRaises(Malformed):
            SymplecticState.halve(good, "01,23")

    def test_dispatch(self):
        st = five_qubit_code()
        self.assertIs(apply_symplectic_operation(st, {"op": "SYM-SKIP"}), st)
        self.assertEqual(
            apply_symplectic_operation(st, {"op": "SYM-DELETE-CHECK", "row_id": "a2"}).k(), 2)
        with self.assertRaises(Malformed):
            apply_symplectic_operation(st, {"op": "C-ADD-CHECK"})


class SymplecticLedgerTests(unittest.TestCase):
    def test_witness_validation(self):
        st = five_qubit_code()
        self.assertTrue(validate_pauli_witness(st, (0,), (0, 2, 3), 3))  # Y0 Z2 Z3
        with self.assertRaises(NoDerivation):
            validate_pauli_witness(st, (0,), (), 1)        # anticommutes with a4
        with self.assertRaises(NoDerivation):
            validate_pauli_witness(st, (0, 1, 2), (), 3)   # anticommutes with a2
        with self.assertRaises(NoDerivation):
            validate_pauli_witness(st, (0, 3), (1, 2), 4)  # in the span
        with self.assertRaises(NoDerivation):
            validate_pauli_witness(st, (0,), (0, 2, 3), 4) # wrong weight

    def test_add_carries_lower_and_rebuilds_upper(self):
        st = SymplecticState((0, 1), (SymplecticRow("a1", (0, 1), (0, 1)),))
        ledger = SymplecticLedger(Interval(2, 2))
        ledger.record_witness(st, (0, 1), ())
        child = st.add_check((0, 1), ())
        out = ledger.propagate({"op": "SYM-ADD-CHECK"}, child)
        self.assertEqual((out.full.lower, out.full.upper), (2, None))

    def test_delete_resets_lower_and_carries_upper(self):
        st = five_qubit_code()
        ledger = SymplecticLedger(Interval(3, 3))
        out = ledger.propagate({"op": "SYM-DELETE-CHECK", "row_id": "a1"},
                               st.delete_check("a1"), parent_state=st)
        self.assertEqual((out.full.lower, out.full.upper), (0, 3))
        with self.assertRaises(Malformed):
            ledger.propagate({"op": "SYM-DELETE-CHECK", "row_id": "a1"},
                             st.delete_check("a1"))

    def test_delete_caps_upper_by_the_deleted_row_weight(self):
        # A review finding: Q = [0, 1], rows XX and ZZ (k = 0, d = +inf);
        # deleting XX gives [0, min(U, |XX|)] = [0, 2], not [0, inf].
        st = SymplecticState((0, 1), (SymplecticRow("a1", (0, 1), ()),
                                      SymplecticRow("a2", (), (0, 1))))
        ledger = SymplecticLedger(Interval(None, None))
        out = ledger.propagate({"op": "SYM-DELETE-CHECK", "row_id": "a1"},
                               st.delete_check("a1"), parent_state=st)
        self.assertEqual((out.full.lower, out.full.upper), (0, 2))

    def test_child_valid_witness_tightens_never_widens(self):
        st = five_qubit_code()
        ledger = SymplecticLedger(Interval(3, 3))
        ledger.record_witness(st, (0,), (0, 2, 3))
        child = st.delete_check("a1")
        out = ledger.propagate({"op": "SYM-DELETE-CHECK", "row_id": "a1"}, child,
                               parent_state=st)
        self.assertLessEqual(out.full.upper, 3)

    def test_direct_sum_takes_minima(self):
        left = SymplecticLedger(Interval(3, 3))
        right = SymplecticLedger(Interval(1, 2))
        out = SymplecticLedger.direct_sum(left, right)
        self.assertEqual((out.full.lower, out.full.upper), (1, 2))

    def test_double_maps_to_twice_the_upper_endpoint(self):
        st = five_qubit_code()
        ledger = SymplecticLedger(Interval(3, 3))
        css = st.double()
        out = ledger.double(st, css)
        self.assertEqual((out.full.lower, out.full.upper), (3, 6))
        for side in ("X", "Z"):
            self.assertEqual((out.sector[side].lower, out.sector[side].upper), (3, 6))

    def test_double_converts_witnesses(self):
        st = five_qubit_code()
        ledger = SymplecticLedger(Interval(3, 3))
        ledger.record_witness(st, (0,), (0, 2, 3))
        css = st.double()
        out = ledger.double(st, css)
        self.assertEqual(out.witnesses["X"][0]["support"], [0, 5, 7, 8])
        self.assertEqual(out.witnesses["Z"][0]["support"], [0, 2, 3, 5])
        self.assertEqual((out.full.lower, out.full.upper), (3, 4))

    def test_halve_maps_to_half_the_lower_endpoint(self):
        css = CodeState((0, 1, 2, 3),
                        (Row("a1", "X", (0, 1, 2, 3)), Row("b1", "Z", (0, 1, 2, 3))),
                        frozenset(("a1", "b1")))
        pairs = [(0, 1), (2, 3)]
        folded = SymplecticState.halve(css, pairs)
        parent = __import__("machine.priced_calculus", fromlist=["DistanceLedger"]).DistanceLedger(
            Interval(2, 2), {"X": Interval(2, 2), "Z": Interval(2, 2)}, {"X": [], "Z": []}, [])
        out = SymplecticLedger.halve(parent, css, folded, pairs)
        self.assertEqual((out.full.lower, out.full.upper), (1, 2))

    def test_halve_meets_the_three_parent_intervals(self):
        # spec/JUDGMENT_LAYER.md section 2o (ruling 6): d = d_X = d_Z on a
        # halving parent, so a sector endpoint tightens the full one.
        css = CodeState((0, 1, 2, 3),
                        (Row("a1", "X", (0, 1, 2, 3)), Row("b1", "Z", (0, 1, 2, 3))),
                        frozenset(("a1", "b1")))
        pairs = [(0, 1), (2, 3)]
        folded = SymplecticState.halve(css, pairs)
        ledger_cls = __import__("machine.priced_calculus", fromlist=["DistanceLedger"]).DistanceLedger
        parent = ledger_cls(Interval(0, None), {"X": Interval(2, None), "Z": Interval(0, 2)},
                            {"X": [], "Z": []}, [])
        out = SymplecticLedger.halve(parent, css, folded, pairs)
        self.assertEqual((out.full.lower, out.full.upper), (1, 2))

    def test_decide(self):
        ledger = SymplecticLedger(Interval(2, 4))
        self.assertEqual(ledger.decide(2), "certify")
        self.assertEqual(ledger.decide(5), "prune")
        self.assertEqual(ledger.decide(3), "re-measure")


if __name__ == "__main__":
    unittest.main()
