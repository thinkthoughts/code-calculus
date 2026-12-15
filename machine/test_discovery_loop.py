"""Regression tests for the discovery loop step and the oracle endpoint check.

Run with::

    python3 -m unittest machine.test_discovery_loop -v

Fixtures are valid CSS codes (``four_qubit_state``: k = 1, d_X = d_Z = 2, the
same code ``test_support_search`` uses).
"""

import json
import unittest
from unittest import mock

from machine.decision_router import DecisionRouter, FixedAllocationBaseline
from machine.discovery_export import state_digest
from machine.discovery_loop import (
    DISTANCE_REFUTED,
    NEGATIVE_RESULT_QUALIFICATION,
    bounded_search,
    discovery_step,
)
from machine.intervals import DistanceLedger, Interval
from machine.planner import plan
from machine.sequence import apply_operation
from machine.test_support_search import four_qubit_state, ledger


def _router():
    model = FixedAllocationBaseline()
    return DecisionRouter({model.name: model}, default=model.name)


def _verifier(state):
    # Z-side logical {0,2}: it commutes with the X row and lies outside the
    # span of the Z rows {0,1}, {2,3}, so it is a valid weight-2 witness
    # (matching exact d_Z = 2, see OracleEndpointTests).
    return {"passes": True, "distance": 2,
            "witnesses": {"Z": [0, 2]}, "source": "test verifier"}


def _certify_batch(state, ledger, target=None, **_kwargs):
    """A hand-built batch whose only candidate the bounds decide."""
    return [{
        "operation": {"op": "TEST-CERTIFY"},
        "state": state,
        "ledger": DistanceLedger(Interval(5, None), {"X": Interval(5, None),
                                                    "Z": Interval(5, None)}),
        "verdict": "certify",
        "n": state.n(),
        "k": state.k(),
    }]


def _strip_timing(record):
    record = json.loads(json.dumps(record))
    record.pop("compute_seconds")
    for cand in record["outcome"]["candidates"]:
        cand.pop("compute_seconds")
    return record


class DiscoveryStepTests(unittest.TestCase):
    def setUp(self):
        self.state = four_qubit_state()
        self.ledger = ledger(4)

    def test_decided_candidates_are_not_re_measured(self):
        calls = []

        def verifier(state):
            calls.append(state)
            return _verifier(state)

        with mock.patch("machine.discovery_loop.plan", side_effect=_certify_batch):
            result = discovery_step(self.state, self.ledger, _router(), target=2,
                                    budget=5, verifier=verifier)
        self.assertEqual(calls, [])
        self.assertEqual([c.action for c in result.candidates], ["decided-by-bounds"])

    def test_only_re_measure_candidates_call_the_verifier(self):
        calls = []

        def verifier(state):
            calls.append(state)
            return _verifier(state)

        result = discovery_step(self.state, self.ledger, _router(), target=2,
                                budget=10, verifier=verifier)
        re_measure = [c for c in result.export["candidates"] if c["verdict"] == "re-measure"]
        self.assertEqual(len(calls), len(re_measure))
        self.assertTrue(all(c.action == "verified" for c in result.candidates))

    def test_valid_witness_is_accepted_and_tightens_the_child(self):
        result = discovery_step(self.state, self.ledger, _router(), target=2,
                                budget=1, verifier=_verifier)
        step = result.candidates[0]
        self.assertEqual(step.action, "verified")
        self.assertEqual(step.feedback[0]["status"], "accepted")
        self.assertEqual(step.child_ledger.sector["Z"].upper, 2)
        self.assertLessEqual(step.child_ledger.full.upper, 2)
        # The lower endpoint is never raised by a verifier witness.
        self.assertEqual(step.child_ledger.full.lower, 0)

    def test_invalid_witness_is_rejected_and_not_trusted(self):
        def verifier(state):
            return {"passes": None, "distance": None,
                    "witnesses": {"X": [0, 1, 2, 9]}, "source": "bad verifier"}

        result = discovery_step(self.state, self.ledger, _router(), target=2,
                                budget=1, verifier=verifier)
        step = result.candidates[0]
        self.assertEqual(step.feedback[0]["status"], "rejected")
        # The ledger the planner produced, before feedback, is the reference.
        planner_child = next(r for r in plan(self.state, self.ledger, target=2)
                             if r["verdict"] == "re-measure")["ledger"]
        self.assertEqual(step.child_ledger.as_json(), planner_child.as_json())
        self.assertEqual(step.child_ledger.witnesses["X"], [])

    def test_verifier_contract_is_enforced(self):
        def verifier(state):
            return {"passes": True, "source": "missing keys"}

        with self.assertRaises(ValueError):
            discovery_step(self.state, self.ledger, _router(), target=2,
                           budget=1, verifier=verifier)

    def test_verifier_distance_must_be_nonnegative_integer(self):
        def verifier(state):
            return {"passes": True, "distance": -1, "witnesses": None, "source": "x"}

        with self.assertRaises(ValueError):
            discovery_step(self.state, self.ledger, _router(), target=2,
                           budget=1, verifier=verifier)

    def test_distance_outside_the_interval_is_flagged_not_repaired(self):
        def verifier(state):
            return {"passes": True, "distance": 5,
                    "witnesses": None, "source": "test verifier"}

        result = discovery_step(self.state, self.ledger, _router(), target=2,
                                budget=1, verifier=verifier)
        step = result.candidates[0]
        self.assertEqual(step.distance_check["before"], DISTANCE_REFUTED)
        self.assertEqual(step.distance_check["after"], DISTANCE_REFUTED)
        # The ledger is not repaired from the verifier's report.
        self.assertEqual(step.child_ledger.full.upper, 4)

    def test_verdict_after_feedback_is_recorded_beside_the_verdict(self):
        result = discovery_step(self.state, self.ledger, _router(), target=2,
                                budget=1, verifier=_verifier)
        step = result.candidates[0]
        self.assertEqual(step.verdict, "re-measure")
        self.assertEqual(step.verdict_after, step.child_ledger.decide(2))
        self.assertEqual(step.summary()["verdict_after"], step.verdict_after)

    def test_log_is_serializable_and_records_outcome(self):
        result = discovery_step(self.state, self.ledger, _router(), target=2,
                                budget=2, verifier=_verifier, step=7)
        record = result.log_record()
        json.dumps(record)
        self.assertEqual(record["step"], 7)
        self.assertEqual([c["id"] for c in record["outcome"]["candidates"]],
                         [c.id for c in result.candidates])

    def test_same_inputs_give_same_log(self):
        logs = [
            _strip_timing(discovery_step(self.state, self.ledger, _router(), target=2,
                                         budget=2, verifier=_verifier).log_record())
            for _ in range(2)
        ]
        self.assertEqual(logs[0], logs[1])


def _strip_search_timing(report):
    report = json.loads(json.dumps(report))
    for node in report["nodes"]:
        node.pop("compute_seconds")
    return report


def _exhaustive_reachable_digests(state, ld, target, depth):
    """Exhaustive BFS over non-pruned elementary moves up to ``depth``."""
    visited = {state_digest(state)}
    frontier = [(state, ld)]
    reached = set()
    for _ in range(depth):
        next_frontier = []
        for st, cur_ld in frontier:
            for cand in plan(st, cur_ld, target, structural=True, reduce_by_domination=False):
                if cand["verdict"] == "prune":
                    continue
                digest = state_digest(cand["state"])
                if digest in visited:
                    continue
                visited.add(digest)
                reached.add(digest)
                next_frontier.append((cand["state"], cand["ledger"]))
        frontier = next_frontier
    return reached


class BoundedSearchTests(unittest.TestCase):
    def setUp(self):
        self.state = four_qubit_state()
        self.ledger = ledger(4)

    def test_small_parent_matches_exhaustive_enumeration(self):
        expected = _exhaustive_reachable_digests(self.state, self.ledger, target=2, depth=2)
        result = bounded_search(
            {"four_qubit": (self.state, self.ledger)},
            _router(),
            target=2,
            depth=2,
            width=None,
            budget=20,
            verifier=_verifier,
            reduce_by_domination=False,
        )
        actual = {node.digest for node in result.nodes}
        self.assertEqual(actual, expected)
        # Every discovered sequence replays via machine.sequence.apply_operation.
        for node in result.nodes:
            replayed = self.state
            for op in node.sequence:
                replayed = apply_operation(replayed, op)
            self.assertEqual(state_digest(replayed), node.digest)

    def test_beam_width_and_limits_are_fixed_in_report(self):
        result = bounded_search(
            {"four_qubit": (self.state, self.ledger)},
            _router(),
            target=2,
            depth=2,
            width=1,
            budget=5,
            verifier=_verifier,
        )
        report = result.report()
        self.assertEqual(report["limits"], {"depth": 2, "width": 1, "budget": 5})
        for layer in report["layers"]:
            self.assertLessEqual(layer["kept"], 1)
        if len(report["layers"]) > 1:
            self.assertLessEqual(report["layers"][1]["expanded_from"], 1)

    def test_budget_exhaustion_and_negative_result_qualification(self):
        def failing_verifier(state):
            return {"passes": False, "distance": 2, "witnesses": None, "source": "test"}

        result = bounded_search(
            {"four_qubit": (self.state, self.ledger)},
            _router(),
            target=5,
            depth=2,
            width=2,
            budget=1,
            verifier=failing_verifier,
        )
        report = result.report()
        json.dumps(report)
        self.assertLessEqual(report["budget"]["used"], 1)
        self.assertEqual(report["budget"]["allocated"], 1)
        self.assertEqual(report["status"], "not-found-within-budget")
        self.assertFalse(report["found"])
        self.assertEqual(report["negative_result_qualification"], NEGATIVE_RESULT_QUALIFICATION)
        self.assertIn("proof of absence", report["negative_result_qualification"].lower())

    def test_never_writes_lower_bound_and_validates_witnesses(self):
        def bad_witness_verifier(state):
            return {"passes": None, "distance": None,
                    "witnesses": {"X": [0, 1, 2, 9]}, "source": "bad"}

        result = bounded_search(
            {"four_qubit": (self.state, self.ledger)},
            _router(),
            target=2,
            depth=1,
            width=2,
            budget=1,
            verifier=bad_witness_verifier,
        )
        verified = [n for n in result.nodes if n.action == "verified"]
        self.assertEqual(len(verified), 1)
        self.assertEqual(verified[0].feedback[0]["status"], "rejected")
        self.assertEqual(verified[0].ledger.full.lower, 0)

        good_result = bounded_search(
            {"four_qubit": (self.state, self.ledger)},
            _router(),
            target=2,
            depth=1,
            width=2,
            budget=1,
            verifier=_verifier,
        )
        good_verified = [n for n in good_result.nodes if n.action == "verified"]
        self.assertEqual(len(good_verified), 1)
        self.assertEqual(good_verified[0].feedback[0]["status"], "accepted")
        self.assertEqual(good_verified[0].ledger.full.lower, 0)
        self.assertLessEqual(good_verified[0].ledger.full.upper, 2)

    def test_reproducible_for_fixed_inputs_excluding_wall_clock(self):
        reports = [
            _strip_search_timing(
                bounded_search(
                    {"four_qubit": (self.state, self.ledger)},
                    _router(),
                    target=2,
                    depth=2,
                    width=2,
                    budget=3,
                    verifier=_verifier,
                ).report()
            )
            for _ in range(2)
        ]
        self.assertEqual(reports[0], reports[1])

    def test_multi_parent_exports_per_frontier_and_prunes_per_parent(self):
        from unittest.mock import patch
        import machine.discovery_loop as dl
        from machine.intervals import DistanceLedger, Interval
        from machine.state import CodeState, Row

        parent_a, ledger_a = self.state, self.ledger
        parent_b = CodeState(
            (0, 1, 2, 3, 4),
            (
                Row("p1", "X", (0, 1, 2, 3)),
                Row("q1", "Z", (0, 1)),
                Row("q2", "Z", (2, 3, 4)),
            ),
            frozenset({"p1", "q1", "q2"}),
        )
        ledger_b = DistanceLedger(
            Interval(1, 3), {"X": Interval(1, 3), "Z": Interval(1, 3)}
        )
        export_calls = []
        real_export = dl.export_batch

        def recording_export(p_state, p_ledger, cands, **kwargs):
            export_calls.append((dl.state_digest(p_state), p_ledger, len(cands)))
            return real_export(p_state, p_ledger, cands, **kwargs)

        with patch.object(dl, "export_batch", side_effect=recording_export):
            result = bounded_search(
                [("a", parent_a, ledger_a), ("b", parent_b, ledger_b)],
                _router(),
                target=3,
                depth=1,
                budget=0,
                verifier=_verifier,
            )
        self.assertGreaterEqual(len(export_calls), 2)
        seen_pairs = {(d, ld is ledger_a, ld is ledger_b) for d, ld, _ in export_calls}
        self.assertIn((dl.state_digest(parent_a), True, False), seen_pairs)
        self.assertIn((dl.state_digest(parent_b), False, True), seen_pairs)
        self.assertTrue(any(n.parent == "a" for n in result.nodes))
        self.assertTrue(any(n.parent == "b" for n in result.nodes))

    def test_replay_mismatch_and_error_recorded_without_aborting(self):
        from unittest.mock import patch
        import machine.discovery_loop as dl
        from machine.priced_calculus import NoDerivation

        real_apply = dl.apply_operation
        calls = {"n": 0}

        def flaky_apply(st, op):
            calls["n"] += 1
            if calls["n"] == 1:
                raise NoDerivation("simulated replay failure")
            if calls["n"] == 3:
                return st  # digest mismatch with planner's child
            return real_apply(st, op)

        with patch.object(dl, "apply_operation", side_effect=flaky_apply):
            result = bounded_search(
                {"root": (self.state, self.ledger)},
                _router(),
                target=2,
                depth=2,
                budget=0,
                verifier=_verifier,
            )
        report = result.report()
        self.assertEqual(len(report["replay_failures"]), 2)
        self.assertGreater(report["reachable_count"], 0)

    def test_found_does_not_trust_unchecked_verifier_passes(self):
        def optimistic_verifier(_st):
            return {
                "passes": True,
                "distance": 99,
                "witnesses": None,
                "source": "mock-unverified",
            }

        result = bounded_search(
            {"root": (self.state, self.ledger)},
            _router(),
            target=2,
            depth=1,
            budget=1,
            verifier=optimistic_verifier,
        )
        report = result.report()
        self.assertFalse(report["found"])
        self.assertEqual(report["status"], "not-found-within-budget")
        self.assertEqual(report["verifier_passed"], 1)


if __name__ == "__main__":
    unittest.main()
