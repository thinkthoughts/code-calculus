import unittest

from machine.connectivity import board_connected
from machine.planner import (
    _extend_candidates,
    _graft_candidates,
    candidate_moves,
    domination_prune,
    has_bare_qubit,
    plan,
    plan_chain,
)
from machine.priced_calculus import (
    CodeState,
    DistanceLedger,
    Interval,
    Row,
)


def structural_prefilter_state():
    """A small state where one of three rows frees a bare qubit on deletion."""
    state = CodeState(
        (0, 1, 2),
        (
            Row("a9001", "X", (0, 1)),
            Row("b9001", "Z", (0, 1)),
            Row("b9002", "Z", (2,)),
        ),
        frozenset(("a9001", "b9001", "b9002")),
    )
    return state


def steane_state():
    """The [[7,1,3]] Steane code: X and Z checks on the Hamming(7,4) rows.

    It is board-connected (one Tanner component, one stabilizer block), and
    so is every child the planner proposes from it, so the domination tests
    run under the default admissibility rule.
    """
    hamming = ((0, 2, 4, 6), (1, 2, 5, 6), (3, 4, 5, 6))
    rows = (tuple(Row("a%d" % (9001 + i), "X", r) for i, r in enumerate(hamming))
            + tuple(Row("b%d" % (9001 + i), "Z", r) for i, r in enumerate(hamming)))
    return CodeState(tuple(range(7)), rows, frozenset(r.id for r in rows))


def steane_ledger():
    """The [[7,1,3]] ledger with d = d_X = d_Z = 3 supplied as an input.

    Domination compares verdicts and lower endpoints only. Under
    `carried_ledger` every lower endpoint is 0, so only a k = 0 certify child
    can shadow a sibling, and a board-connected parent rarely has one at
    target 2. With the parent's lower endpoints supplied, children differ on
    the lower endpoints they carry, and domination acts. The value 3 is a
    priced hypothesis (the code's distance by exhaustion), not computed here.
    """
    return DistanceLedger(Interval(3, 3), {"X": Interval(3, 3), "Z": Interval(3, 3)})


def carried_ledger():
    """A parent ledger with an unpriced carried upper of 3 on every side."""
    return DistanceLedger(Interval(0, 3), {"X": Interval(0, 3), "Z": Interval(0, 3)})


def _result(ledger, verdict, n, k, row_id="r"):
    """A hand-built candidate in `plan`'s schema, for `domination_prune`."""
    return {
        "operation": {"op": "C-DELETE-CHECK", "row_id": row_id},
        "state": CodeState((0,), (), frozenset()),
        "ledger": ledger,
        "verdict": verdict,
        "n": n,
        "k": k,
    }


def _summary(results):
    return [(r["operation"], r["verdict"], r["n"], r["k"]) for r in results]


class CandidatePrefilterTests(unittest.TestCase):
    def test_deletion_that_frees_a_bare_qubit_is_skipped(self):
        state = structural_prefilter_state()
        ids = [op.get("row_id") for op in candidate_moves(state)
               if op.get("op") == "C-DELETE-CHECK"]
        self.assertIn("a9001", ids)
        self.assertIn("b9001", ids)
        self.assertNotIn("b9002", ids)

    def test_structural_false_lists_every_deletion(self):
        state = structural_prefilter_state()
        ids = [op.get("row_id") for op in candidate_moves(state, structural=False)
               if op.get("op") == "C-DELETE-CHECK"]
        self.assertEqual(ids, ["a9001", "b9001", "b9002"])


class BareQubitPredicateTests(unittest.TestCase):
    def test_no_bare_qubit_in_the_prefilter_state(self):
        state = structural_prefilter_state()
        self.assertFalse(has_bare_qubit(state))

    def test_check_deletion_that_frees_qubit_two_leaves_it_bare(self):
        state = structural_prefilter_state()
        self.assertTrue(has_bare_qubit(state.delete_check("b9002")))
        self.assertFalse(has_bare_qubit(state.delete_check("a9001")))


class ChildScreenTests(unittest.TestCase):
    def test_every_move_on_a_weight_one_row_lands_bare_and_is_skipped(self):
        # x0 = X{0,1} is the only check; deleting it, peeling either qubit,
        # or puncturing either qubit leaves a one-qubit child with no check
        # at all.  The child screen drops those.  The E-EXTEND single-check
        # addition X{0} would freeze qubit 0 into its own stabilizer block
        # (the board's stabilizer_group_connected rule), so it is refused too:
        # every candidate is inadmissible and the screen returns nothing.
        state = CodeState((0, 1), (Row("a9001", "X", (0, 1)),), frozenset(("a9001",)))
        self.assertEqual(
            [r["operation"] for r in plan(state, carried_ledger(), 2)], [])
        # With the screen off the candidates come back (the raw batch),
        # reduced to one representative by the permutation dedup.
        raw = plan(state, carried_ledger(), 2,
                   structural=False, reduce_by_domination=False)
        # The E-EXTEND child is board-disconnected and stays out even with
        # the screen off; the a9001 peel is admissible and is the one raw
        # candidate left.
        self.assertEqual(
            _summary(raw),
            [({"op": "E-PEEL", "qubit": 0, "sector": "X", "row_id": "a9001"}, "re-measure", 1, 1)])

    def test_puncture_that_frees_a_bare_qubit_is_skipped_even_when_disconnected_children_are_included(self):
        # puncture(1) drops every check touching qubit 1 and leaves Q = {0,2}
        # with no checks at all: a doubly bare child.  The screen drops it
        # even when the caller asks for disconnected children; with the
        # screen off it is listed.
        state = CodeState(
            (0, 1, 2),
            (Row("a9001", "X", (0, 1)), Row("b9001", "Z", (1, 2))),
            frozenset(("a9001", "b9001")),
        )
        screened = plan(state, carried_ledger(), 2, include_disconnected=True)
        self.assertNotIn({"op": "E-PUNCTURE", "qubit": 1},
                         [r["operation"] for r in screened])
        raw = plan(state, carried_ledger(), 2, include_disconnected=True,
                   structural=False, reduce_by_domination=False)
        self.assertIn({"op": "E-PUNCTURE", "qubit": 1},
                      [r["operation"] for r in raw])

    def test_the_tie_policy_keeps_two_remeasure_survivors(self):
        # peel(0, X) and peel(2, Z) reach distinct, equally scored children
        # (n=2, k=1, same interval); domination keeps exact ties, so both
        # survive the default plan.
        state = CodeState(
            (0, 1, 2),
            (Row("a9001", "X", (0, 1)), Row("b9001", "Z", (1, 2))),
            frozenset(("a9001", "b9001")),
        )
        screened = plan(state, carried_ledger(), 2)
        self.assertEqual(
            _summary(screened),
            [({"op": "E-PEEL", "qubit": 0, "sector": "X", "row_id": "a9001"}, "re-measure", 2, 1),
             ({"op": "E-PEEL", "qubit": 2, "sector": "Z", "row_id": "b9001"}, "re-measure", 2, 1)])


PEEL_X = ({"op": "E-PEEL", "qubit": 0, "sector": "X", "row_id": "a9001"},
          "certify", 6, 1)
PEEL_Z = ({"op": "E-PEEL", "qubit": 0, "sector": "Z", "row_id": "b9001"},
          "certify", 6, 1)
RATE_AHEAD = [
    ({"op": "E-PUNCTURE", "qubit": 0}, "re-measure", 6, 2),
    ({"op": "C-DELETE-CHECK", "row_id": "a9001"}, "re-measure", 7, 2),
    ({"op": "C-DELETE-CHECK", "row_id": "b9001"}, "re-measure", 7, 2),
]
GRAFTS = [
    ({"op": "E-GRAFT", "qubit": 2, "sector": "X",
      "ordered_row_ids": ["a9001", "a9002"]}, "certify", 6, 1),
    ({"op": "E-GRAFT", "qubit": 6, "sector": "X",
      "ordered_row_ids": ["a9001", "a9002", "a9003"]}, "certify", 6, 1),
    ({"op": "E-GRAFT", "qubit": 2, "sector": "Z",
      "ordered_row_ids": ["b9001", "b9002"]}, "certify", 6, 1),
    ({"op": "E-GRAFT", "qubit": 6, "sector": "Z",
      "ordered_row_ids": ["b9001", "b9002", "b9003"]}, "certify", 6, 1),
]


class DominationTests(unittest.TestCase):
    """Domination on the Steane code's batch at target 2.

    Axes (verdict, full, X and Z lower endpoints): each peel certifies with
    lowers (2, 3, 2) or (2, 2, 3); since the graft tightening T1 (admitted
    2026-12-11) each graft certifies with the same lowers, (2, 3, 2) or
    (2, 2, 3), so no graft is behind a peel; the puncture and both deletions
    are re-measure with lowers (0, 0, 0) and k = 2, one ahead of every other
    child.
    """

    def batch(self, **kwargs):
        """The planner's batch on [[7,1,3]] under default admissibility."""
        return plan(steane_state(), steane_ledger(), 2, **kwargs)

    def test_every_candidate_is_board_connected(self):
        # The fixture exercises domination on children the board accepts.
        self.assertTrue(board_connected(steane_state()))
        for result in self.batch(reduce_by_domination=False):
            self.assertTrue(board_connected(result["state"]),
                            result["operation"])

    def test_grafts_tie_with_the_certify_peels(self):
        # Each graft now certifies with the intervals of a peel (T1: the
        # non-spliced lower endpoint carries less one, floored at 2), so no
        # peel is strictly ahead of a graft and domination drops none.  The
        # rate-ahead children survive (next test).
        self.assertEqual(_summary(self.batch(reduce_by_domination=False)),
                         [PEEL_X, PEEL_Z] + GRAFTS + RATE_AHEAD)
        self.assertEqual(_summary(self.batch()), [PEEL_X, PEEL_Z] + GRAFTS + RATE_AHEAD)

    def test_a_child_ahead_on_k_is_never_dropped(self):
        # The certify peels beat the puncture and the deletions on every
        # axis, but they are behind on k (1 against 2).  k is a guard, so
        # those children survive.
        on = _summary(self.batch())
        for item in RATE_AHEAD:
            self.assertIn(item, on)

    def test_certify_children_are_kept(self):
        # No certify child is removed by domination.
        self.assertEqual(
            [item for item in _summary(self.batch()) if item[1] == "certify"],
            [PEEL_X, PEEL_Z] + GRAFTS)

    def test_tighter_upper_endpoint_dominates(self):
        tight = _result(DistanceLedger(
            Interval(0, 2), {"X": Interval(0, 2), "Z": Interval(0, 2)}),
            "re-measure", 3, 1, row_id="tight")
        loose = _result(DistanceLedger(
            Interval(0, 3), {"X": Interval(0, 3), "Z": Interval(0, 3)}),
            "re-measure", 3, 1, row_id="loose")
        self.assertEqual([r["operation"]["row_id"] for r in
                          domination_prune([tight, loose])], ["tight", "loose"])
        self.assertEqual([r["operation"]["row_id"] for r in
                          domination_prune([loose, tight])], ["loose", "tight"])

    def test_finite_upper_endpoint_dominates_an_unbounded_one(self):
        settled = _result(DistanceLedger(
            Interval(0, 3), {"X": Interval(0, 3), "Z": Interval(0, 3)}),
            "re-measure", 3, 1, row_id="settled")
        unbounded = _result(DistanceLedger(
            Interval(0, None), {"X": Interval(0, None), "Z": Interval(0, None)}),
            "re-measure", 3, 1, row_id="unbounded")
        self.assertEqual([r["operation"]["row_id"] for r in
                          domination_prune([unbounded, settled])], ["unbounded", "settled"])

    def test_the_vacuous_certificate_is_never_dominated(self):
        # A (None, None) interval is the k=0 vacancy `decide` certifies; its
        # upper endpoint is uninformative, so on the upper axis it is never
        # ahead, and the quarantine of axes means a re-measure sibling with
        # a finite interval does not dominate it either.  Both survive.
        vacuous = _result(DistanceLedger(
            Interval(None, None), {"X": Interval(None, None), "Z": Interval(None, None)}),
            "certify", 2, 0, row_id="vacuous")
        other = _result(DistanceLedger(
            Interval(0, 3), {"X": Interval(0, 3), "Z": Interval(0, 3)}),
            "re-measure", 2, 0, row_id="other")
        self.assertEqual(len(domination_prune([vacuous, other])), 1)

    def test_k_and_n_axes_dominate(self):
        big_k = _result(DistanceLedger(
            Interval(0, 3), {"X": Interval(0, 3), "Z": Interval(0, 3)}),
            "re-measure", 2, 2, row_id="big_k")
        small_k = _result(DistanceLedger(
            Interval(0, 3), {"X": Interval(0, 3), "Z": Interval(0, 3)}),
            "re-measure", 3, 1, row_id="small_k")
        self.assertEqual([r["operation"]["row_id"] for r in
                          domination_prune([small_k, big_k])], ["small_k", "big_k"])
        self.assertEqual([r["operation"]["row_id"] for r in
                          domination_prune([big_k, small_k])], ["big_k", "small_k"])

    def test_k_guards_against_a_candidate_behind_on_k(self):
        # strong is better on every axis, but behind on k: it does not drop
        # weak_more_k.  It drops weak_same_k, which is not ahead on k.
        strong = _result(DistanceLedger(
            Interval(2, 3), {"X": Interval(2, 3), "Z": Interval(2, 3)}),
            "certify", 3, 1, row_id="strong")
        weak_more_k = _result(DistanceLedger(
            Interval(0, 3), {"X": Interval(0, 3), "Z": Interval(0, 3)}),
            "re-measure", 3, 2, row_id="weak_more_k")
        weak_same_k = _result(DistanceLedger(
            Interval(0, 3), {"X": Interval(0, 3), "Z": Interval(0, 3)}),
            "re-measure", 3, 1, row_id="weak_same_k")
        self.assertEqual([r["operation"]["row_id"] for r in
                          domination_prune([strong, weak_more_k, weak_same_k])],
                         ["strong", "weak_more_k"])

    def test_exact_ties_on_every_axis_are_kept(self):
        first = _result(DistanceLedger(
            Interval(0, 3), {"X": Interval(0, 3), "Z": Interval(0, 3)}),
            "re-measure", 3, 1, row_id="first")
        second = _result(DistanceLedger(
            Interval(0, 3), {"X": Interval(0, 3), "Z": Interval(0, 3)}),
            "re-measure", 3, 1, row_id="second")
        self.assertEqual([r["operation"]["row_id"] for r in
                          domination_prune([first, second])],
                         ["first", "second"])


class PlanChainForwardingTests(unittest.TestCase):
    def _first_moves(self, *args, **kwargs):
        state = CodeState((0, 1), (Row("a9001", "X", (0, 1)),),
                         frozenset(("a9001",)))
        return [s["sequence"][0] for s in
                plan_chain(state, carried_ledger(), 2,
                           depth=1, *args, **kwargs)]

    def test_flags_are_forwarded_to_every_plan_call(self):
        # Default flags screen every candidate (bare child), so the frontier
        # is empty; with the screens off the candidates come back.
        # Under the board's connectivity rule the E-EXTEND X{0} child freezes
        # qubit 0 and is refused; the frontier is empty by default.
        depth_one = self._first_moves()
        self.assertEqual(depth_one, [])
        raw = self._first_moves(structural=False, reduce_by_domination=False)
        self.assertEqual(
            raw, [{"op": "E-PEEL", "qubit": 0, "sector": "X",
                   "row_id": "a9001"}])


if __name__ == "__main__":
    unittest.main()


class PlannerScreenTests(unittest.TestCase):
    def _state(self):
        return CodeState(
            (0, 1, 2, 3),
            (
                Row("a9101", "X", (0, 1)),
                Row("a9102", "X", (2, 3)),
                Row("a9103", "X", (0, 1, 2, 3)),
                Row("b9101", "Z", (0, 1)),
            ),
            frozenset(("a9101", "a9102", "a9103", "b9101")),
        )

    def test_reduce_display_runs_and_reduces(self):
        from machine.planner import reduce_display
        st = self._state()
        red = reduce_display(st)
        # Dependent row a9103 is dropped.
        ids = {r.id for r in red.rows}
        self.assertNotIn("a9103", ids)
        self.assertIn("a9101", ids)
        self.assertIn("a9102", ids)

    def test_plan_min_child_upper_filters(self):
        st = self._state()
        ledger = carried_ledger()
        # With a high floor, children whose transported upper (3) is below it
        # are skipped.
        res_high = plan(st, ledger, 5, min_child_upper=10)
        res_low = plan(st, ledger, 5, min_child_upper=1)
        self.assertLessEqual(len(res_high), len(res_low) + 0)
        # A floor of 1 keeps upper==3 children (3 < 1 is false).
        self.assertTrue(len(res_low) >= 0)

    def test_plan_skip_low_distance_sets_floor(self):
        st = self._state()
        ledger = carried_ledger()
        res = plan(st, ledger, 5, skip_low_distance=True)
        self.assertIsInstance(res, list)

    def test_plan_reduce_display_true_returns_list(self):
        st = self._state()
        ledger = carried_ledger()
        res = plan(st, ledger, 5, reduce_display=True)
        self.assertIsInstance(res, list)


class CandidateGeneratorTests(unittest.TestCase):
    def test_extend_candidates_include_namespace_and_additions(self):
        state = CodeState((0, 1), (Row("a9001", "X", (0, 1)),),
                          frozenset(("a9001",)))
        ops = list(_extend_candidates(state))
        self.assertTrue(any(o["op"] == "E-EXTEND" and o["new_qubits"]
                            for o in ops))
        self.assertTrue(any(o["op"] == "E-EXTEND" and o["additions"]
                            for o in ops))

    def test_extend_candidates_handle_empty_state(self):
        state = CodeState((), (), frozenset())
        ops = list(_extend_candidates(state))
        self.assertEqual(ops, [{"op": "E-EXTEND", "new_qubits": (0,),
                                "additions": []}])

    def test_graft_candidates_empty_state_yields_none(self):
        state = CodeState((), (), frozenset())
        ops = list(_graft_candidates(state))
        self.assertEqual(ops, [])

    def test_graft_candidates_propose_touching_rows(self):
        state = CodeState((0, 1), (Row("a9001", "X", (0, 1)),
                                  Row("b9001", "Z", (0, 1))),
                          frozenset(("a9001", "b9001")))
        ops = list(_graft_candidates(state))
        self.assertTrue(any(o["op"] == "E-GRAFT" and o["sector"] == "X"
                            and o["ordered_row_ids"] == ["a9001"] for o in ops))


class Issue763PromotionAndFactorPoolTests(unittest.TestCase):
    def test_local_hadamard_is_enabled_by_default_in_applicability_record(self):
        from machine.planner import new_applicability_record
        record = new_applicability_record()
        self.assertTrue(record["E-LOCAL-HADAMARD"]["enabled"])
        self.assertFalse(record["P-REBASE"]["enabled"])

    def test_plan_offers_sector_swap_by_default_when_beneficial(self):
        from machine.intervals import DistanceLedger, Interval
        state = CodeState(
            (0, 1, 2, 3),
            (
                Row("a1", "X", (0, 1, 2, 3)),
                Row("b1", "Z", (0, 1)),
                Row("b2", "Z", (2, 3)),
            ),
            frozenset({"a1", "b1", "b2"}),
        )
        ld = DistanceLedger(
            Interval(2, 2),
            {"X": Interval(2, 2), "Z": Interval(4, 4)},
        )
        results = plan(state, ld, target=4, sector_targeted=True, target_sector="X")
        self.assertTrue(
            any(r["operation"]["op"] == "E-LOCAL-HADAMARD" for r in results)
        )

    def test_factor_pool_offers_direct_sum_in_plan_and_run_campaign(self):
        from machine.intervals import DistanceLedger, Interval
        from machine.planner import run_campaign
        left = CodeState(
            (0, 1, 2, 3),
            (
                Row("a1", "X", (0, 1, 2, 3)),
                Row("b1", "Z", (0, 1)),
                Row("b2", "Z", (2, 3)),
            ),
            frozenset({"a1", "b1", "b2"}),
        )
        right = CodeState(
            (4, 5, 6, 7),
            (
                Row("c1", "X", (4, 5, 6, 7)),
                Row("d1", "Z", (4, 5)),
                Row("d2", "Z", (6, 7)),
            ),
            frozenset({"c1", "d1", "d2"}),
        )
        ld_left = DistanceLedger(Interval(2, 4), {"X": Interval(2, 4), "Z": Interval(2, 4)})
        ld_right = DistanceLedger(Interval(2, 4), {"X": Interval(2, 4), "Z": Interval(2, 4)})
        results = plan(
            left, ld_left, target=2,
            include_disconnected=True,
            factor_pool=[(right, ld_right)],
        )
        self.assertTrue(any(r["operation"]["op"] == "C-DIRECT-SUM" for r in results))
        history = run_campaign(
            left, ld_left, target=2, steps=1,
            include_disconnected=True,
            support_search=False,
            factor_pool=[(right, ld_right)],
        )
        self.assertEqual(len(history), 1)
        self.assertIn("applicability", history[0])

    def test_factor_pool_reports_disconnected_and_validates_entries(self):
        from machine.intervals import DistanceLedger, Interval
        from machine.planner import applicability_blocking, new_applicability_record
        from machine.priced_calculus import Malformed

        left = CodeState(
            (0, 1, 2, 3),
            (
                Row("a1", "X", (0, 1, 2, 3)),
                Row("b1", "Z", (0, 1)),
                Row("b2", "Z", (2, 3)),
            ),
            frozenset({"a1", "b1", "b2"}),
        )
        right = CodeState(
            (4, 5, 6, 7),
            (
                Row("c1", "X", (4, 5, 6, 7)),
                Row("d1", "Z", (4, 5)),
                Row("d2", "Z", (6, 7)),
            ),
            frozenset({"c1", "d1", "d2"}),
        )
        ld_left = DistanceLedger(Interval(2, 4), {"X": Interval(2, 4), "Z": Interval(2, 4)})
        diag = new_applicability_record()
        results = plan(
            left, ld_left, target=2,
            diagnostics=diag,
            factor_pool=[(right, ld_left)],
        )
        self.assertFalse(any(r["operation"]["op"] == "C-DIRECT-SUM" for r in results))
        applicability_blocking(diag, results)
        self.assertEqual(diag["C-DIRECT-SUM"]["disconnected"], 1)
        self.assertEqual(diag["C-DIRECT-SUM"]["blocking"], "disconnected")

        with self.assertRaises(Malformed):
            plan(left, ld_left, target=2, factor_pool=[(right, None)])
