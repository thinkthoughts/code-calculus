"""Tests for presentation-space search."""

import unittest

from machine.intervals import DistanceLedger, Interval
from machine.layout_provider import PROVIDER_NAME, provide_layout
from machine.sequence import apply_operation
from machine.planner import (
    MOVE_FAMILIES,
    candidate_moves,
    new_applicability_record,
    plan,
    plan_chain,
    run_campaign,
)
from machine.presentation_search import (
    apply_presentation_move,
    derive_presentation_layout,
    max_row_weight,
    presentation_candidates,
    search_presentations,
    verify_presentation_preservation,
)
from machine.state import CodeState, Malformed, NoDerivation, Row


def _tighterable_fixture():
    """Connected [[6,2,2]] CSS code with a redundant-weight generating set (w=6 -> w=4).

    X checks: {0,1}, {0,1,2,3,4,5} (row 1 + row 0 = {2,3,4,5}, lowering w from 6 to 4).
    Z checks: {0,1,2,3}, {2,3,4,5} (weight 4, commuting with all X checks).
    """
    return CodeState(
        (0, 1, 2, 3, 4, 5),
        (
            Row("a1", "X", (0, 1)),
            Row("a2", "X", (0, 1, 2, 3, 4, 5)),
            Row("b1", "Z", (0, 1, 2, 3)),
            Row("b2", "Z", (2, 3, 4, 5)),
        ),
        frozenset({"a1", "a2", "b1", "b2"}),
    )


def _no_improvement_fixture():
    """[[4,2,2]] code with one X check and one Z check; no tighter presentation exists."""
    return CodeState(
        (0, 1, 2, 3),
        (
            Row("a1", "X", (0, 1, 2, 3)),
            Row("b1", "Z", (0, 1, 2, 3)),
        ),
        frozenset({"a1", "b1"}),
    )


class PresentationSearchTests(unittest.TestCase):
    def test_move_families_does_not_add_presentation(self):
        self.assertNotIn("presentation", MOVE_FAMILIES)

    def test_candidate_moves_default_off_and_opt_in_emits_admitted_ops(self):
        state = _tighterable_fixture()
        default_ops = list(candidate_moves(state))
        self.assertFalse(
            any(op.get("op") in ("P-REBASE", "C-COLUMN-CNOT") for op in default_ops),
            "presentation moves must be off by default",
        )
        opt_in_ops = list(candidate_moves(state, presentation=True))
        pres_ops = [op for op in opt_in_ops if op.get("op") in ("P-REBASE", "C-COLUMN-CNOT")]
        self.assertGreater(len(pres_ops), 0)
        for op in pres_ops:
            child = apply_operation(state, op)
            self.assertEqual(child.n(), state.n())
            self.assertEqual(child.k(), state.k())
            verify_presentation_preservation(state, child)

    def test_malformed_and_rowspace_changing_transforms_are_rejected(self):
        state = _no_improvement_fixture()
        # Non-square U
        with self.assertRaises(Malformed):
            apply_presentation_move(
                state,
                {"op": "C-COLUMN-CNOT", "U": [[1, 0], [0, 1]]},
            )
        # Singular U
        with self.assertRaises(NoDerivation):
            apply_presentation_move(
                state,
                {
                    "op": "C-COLUMN-CNOT",
                    "U": [[1, 0, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
                },
            )
        # Invertible column CNOT that changes the rowspace of [[4,2,2]]
        u_bad = [
            [1, 1, 0, 0],
            [0, 1, 0, 0],
            [0, 0, 1, 0],
            [0, 0, 0, 1],
        ]
        with self.assertRaises(NoDerivation):
            apply_presentation_move(
                state,
                {"op": "C-COLUMN-CNOT", "U": u_bad},
            )

    def test_layout_derivation_inherited_permuted_and_reprovisioned_branches(self):
        state = _no_improvement_fixture()
        parent_layout = provide_layout(state)

        # Branch 1: permutation (C-COLUMN-CNOT with swap matrix on [[4,2,2]]) -> permuted
        swap_u = [
            [0, 1, 0, 0],
            [1, 0, 0, 0],
            [0, 0, 1, 0],
            [0, 0, 0, 1],
        ]
        swap_op = {"op": "C-COLUMN-CNOT", "U": swap_u}
        swap_child = apply_presentation_move(state, swap_op)
        swap_info = derive_presentation_layout(state, swap_child, swap_op, parent_layout)
        self.assertEqual(swap_info["derivation"], "permuted")
        self.assertEqual(swap_info["provenance"]["method"], "permutation")
        self.assertEqual(swap_info["coordinates"][0], parent_layout["coordinates"][1])
        self.assertEqual(swap_info["coordinates"][1], parent_layout["coordinates"][0])

        # Branch 2: row mix (P-REBASE) with parent_layout -> inherited (same layout)
        tight_state = _tighterable_fixture()
        tight_layout = provide_layout(tight_state)
        mix_op = {
            "op": "P-REBASE",
            "sector": "X",
            "matrix": [[1, 0], [1, 1]],
        }
        mix_child = apply_presentation_move(tight_state, mix_op)
        inherited_info = derive_presentation_layout(
            tight_state, mix_child, mix_op, parent_layout=tight_layout
        )
        self.assertEqual(inherited_info["derivation"], "inherited")
        self.assertEqual(inherited_info["coordinates"], tight_layout["coordinates"])

        # Branch 3: row mix without parent_layout -> re-provisioned
        reprov_info = derive_presentation_layout(
            tight_state, mix_child, mix_op, parent_layout=None
        )
        self.assertEqual(reprov_info["derivation"], "re-provisioned")
        self.assertEqual(reprov_info["provenance"]["provider"], PROVIDER_NAME)
        self.assertIn("claim", reprov_info["provenance"])

    def test_plan_plan_chain_and_run_campaign_accept_presentation(self):
        state = _tighterable_fixture()
        ledger = DistanceLedger(
            Interval(2, 2),
            {"X": Interval(2, 2), "Z": Interval(2, 2)},
        )
        layout = provide_layout(state)
        cands = plan(
            state,
            ledger,
            2,
            presentation=True,
            layout=layout,
            objective="radius",
            reduce_by_domination=False,
        )
        pres_cands = [c for c in cands if c["operation"].get("op") in ("P-REBASE", "C-COLUMN-CNOT")]
        self.assertGreater(len(pres_cands), 0)
        for cand in pres_cands:
            self.assertEqual(cand["ledger"].full, ledger.full)
            self.assertEqual(cand["ledger"].sector["X"], ledger.sector["X"])
            self.assertEqual(cand["ledger"].sector["Z"], ledger.sector["Z"])
            self.assertIn("layout_info", cand)
            self.assertIn(cand["layout_info"]["derivation"], ("inherited", "permuted", "re-provisioned"))
            # Directly replayable via apply_operation
            replayed = apply_operation(state, cand["operation"])
            self.assertEqual(replayed.k(), state.k())

        chain_out = plan_chain(state, ledger, 2, depth=1, presentation=True, reduce_by_domination=False)
        self.assertTrue(
            any(entry["sequence"][0].get("op") in ("P-REBASE", "C-COLUMN-CNOT") for entry in chain_out)
        )

        # run_campaign must not fail with operation-failed when presentation=True
        history = run_campaign(state, ledger, 2, steps=1, presentation=True)
        self.assertNotEqual(history[-1].get("stop_reason"), "operation-failed")

    def test_search_finds_tighter_presentation_and_skips_swap_ties(self):
        state = _tighterable_fixture()
        self.assertEqual(max_row_weight(state), 6)
        ledger = DistanceLedger(
            Interval(2, 2),
            {"X": Interval(2, 2), "Z": Interval(2, 2)},
        )
        supplied_layout = {
            "coordinates": [[0, 0], [1, 0], [2, 0], [3, 0], [4, 0], [5, 0]],
            "layers": 1,
        }
        report = search_presentations(state, ledger, 2, layout=supplied_layout, budget=25)
        self.assertEqual(report["status"], "tighter-presentation-found")
        self.assertTrue(report["improved"])
        self.assertGreater(report["presentations_evaluated"], 0)
        self.assertLessEqual(report["presentations_evaluated"], 25)
        self.assertEqual(report["best_w"], 4)
        self.assertIsNotNone(report["best_move"])
        self.assertIn(report["best_move"]["op"], ("P-REBASE", "C-COLUMN-CNOT"))
        self.assertEqual(report["best_result"]["layout_info"]["derivation"], "inherited")
        self.assertEqual(report["budget"], 25)

        # Column swaps are skipped in search_presentations
        all_with_swaps = list(presentation_candidates(state, skip_column_swaps=False))
        no_swaps = list(presentation_candidates(state, skip_column_swaps=True))
        self.assertLessEqual(len(no_swaps), len(all_with_swaps))

    def test_search_reports_budget_qualified_negative_and_truncated(self):
        state = _no_improvement_fixture()
        ledger = DistanceLedger(
            Interval(2, 2),
            {"X": Interval(2, 2), "Z": Interval(2, 2)},
        )
        report = search_presentations(state, ledger, 2, budget=10)
        self.assertEqual(report["status"], "budget-qualified-negative")
        self.assertFalse(report["improved"])
        self.assertIsNone(report["best_move"])
        self.assertEqual(report["budget"], 10)
        self.assertFalse(report["truncated"])
        self.assertIn("budget-qualified", report["note"])
        self.assertIn("never a claim", report["note"])

        # Tight budget on tighterable fixture triggers truncated reporting
        tight = _tighterable_fixture()
        diag = new_applicability_record()
        list(candidate_moves(tight, presentation=True, presentation_budget=1, diagnostics=diag))
        self.assertTrue(diag["P-REBASE"].get("truncated"))

    def test_verifier_claimed_nkd_mismatch_is_refused(self):
        state = _no_improvement_fixture()
        with self.assertRaises(NoDerivation):
            verify_presentation_preservation(
                state,
                state,
                parent_claimed=(4, 2, 2),
                child_claimed=(4, 2, 3),
            )

    def test_report_can_omit_or_cap_the_candidate_payload(self):
        """include_candidates=False and top_k bound the serialized report."""
        state = _tighterable_fixture()
        ledger = DistanceLedger(
            Interval(2, 2),
            {"X": Interval(2, 2), "Z": Interval(2, 2)},
        )
        full = search_presentations(state, ledger, 2, budget=10)
        self.assertGreater(len(full["candidates"]), 0)
        compact = search_presentations(state, ledger, 2, budget=10,
                                       include_candidates=False)
        self.assertIsNone(compact["candidates"])
        self.assertEqual(compact["candidates_dropped"],
                         len(full["candidates"]))
        self.assertEqual(compact["presentations_evaluated"],
                         full["presentations_evaluated"])
        self.assertEqual(compact["best_w"], full["best_w"])
        capped = search_presentations(state, ledger, 2, budget=10, top_k=2)
        self.assertEqual(len(capped["candidates"]), 2)
        self.assertEqual(capped["candidates_dropped"],
                         len(full["candidates"]) - 2)
        # an improving candidate is never dropped: the best one is first
        if full["improved"]:
            self.assertEqual(capped["candidates"][0]["operation"],
                             full["best_move"])

    def test_column_automorphism_moves_matches_the_candidate_family(self):
        """The public enumerator finds what presentation_candidates yields."""
        from machine.presentation_search import column_automorphism_moves

        state = _no_improvement_fixture()
        public = column_automorphism_moves(state, include_swaps=True)
        family = [op for op in presentation_candidates(
            state, include_column_cnot=True, include_row_mix=False,
            skip_column_swaps=False)]
        self.assertEqual(len(public["moves"]), len(family))
        self.assertFalse(public["truncated"])
        self.assertEqual(public["pairs_scanned"], public["pairs_total"])
        for move in public["moves"]:
            self.assertEqual(move["op"], "C-COLUMN-CNOT")
            child = apply_operation(state, move)
            self.assertEqual(child.n(), state.n())

    def test_column_automorphism_moves_bounds_report_its_truncation(self):
        from machine.presentation_search import column_automorphism_moves

        state = _no_improvement_fixture()
        bounded = column_automorphism_moves(state, max_pairs=3)
        self.assertEqual(bounded["pairs_scanned"], 3)
        self.assertTrue(bounded["truncated"])
        self.assertEqual(bounded["pairs_total"], 4 * 3)
        budgeted = column_automorphism_moves(state, budget=0)
        self.assertEqual(budgeted["moves"], [])
        deadline = _past_deadline()
        timed = column_automorphism_moves(state, deadline=deadline)
        self.assertLessEqual(timed["pairs_scanned"], timed["pairs_total"])
        self.assertLess(timed["seconds"], 5.0)


def _past_deadline():
    import time
    return time.monotonic() - 0.001


if __name__ == "__main__":
    unittest.main()
