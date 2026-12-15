"""Regression tests for the discovery export and the decision router.

Run with::

    python3 -m unittest machine.test_discovery_export -v
"""

import copy
import json
import unittest

from machine.decision_router import (
    DECISION_LOG_SCHEMA,
    DecisionModel,
    DecisionRouter,
    FixedAllocationBaseline,
    attach_outcome,
)
from machine.discovery_export import (
    SCHEMA_ID,
    SCHEMA_VERSION,
    candidate_id,
    export_batch,
    state_digest,
    validate_export,
)
from machine.planner import plan
from machine.priced_calculus import CodeState, Interval, Row
from machine.test_support_search import four_qubit_state, ledger


def _batch():
    state = four_qubit_state()
    parent = ledger(4)
    results = plan(state, parent, target=2)
    return state, parent, results


class ExportSchemaTests(unittest.TestCase):
    def test_export_validates_and_carries_plan_fields(self):
        state, ledger, results = _batch()
        doc = export_batch(state, ledger, results, run_label="unit")
        validate_export(doc)
        self.assertEqual(doc["schema"], SCHEMA_ID)
        self.assertEqual(doc["schema_version"], SCHEMA_VERSION)
        self.assertEqual(doc["run_label"], "unit")
        self.assertEqual(doc["parent"]["n"], state.n())
        self.assertEqual(doc["parent"]["k"], state.k())
        self.assertEqual(len(doc["candidates"]), len(results))

    def test_candidates_keep_planner_order_and_verdicts(self):
        state, ledger, results = _batch()
        doc = export_batch(state, ledger, results)
        for index, (cand, result) in enumerate(zip(doc["candidates"], results)):
            self.assertEqual(cand["id"], candidate_id(index))
            self.assertEqual(cand["rank"], index)
            self.assertEqual(cand["verdict"], result["verdict"])
            self.assertEqual(cand["n"], result["n"])
            self.assertEqual(cand["k"], result["k"])

    def test_interval_endpoints_are_copied_not_recomputed(self):
        state, ledger, results = _batch()
        doc = export_batch(state, ledger, results)
        self.assertEqual(doc["parent"]["ledger"]["d"], {"lower": 0, "upper": 4})
        for cand, result in zip(doc["candidates"], results):
            self.assertEqual(cand["ledger"]["d"], result["ledger"].full.as_json())
            self.assertEqual(cand["ledger"]["d_X"], result["ledger"].sector["X"].as_json())
            self.assertEqual(cand["ledger"]["d_Z"], result["ledger"].sector["Z"].as_json())

    def test_export_is_json_serializable_and_stable(self):
        state, ledger, results = _batch()
        first = json.dumps(export_batch(state, ledger, results), sort_keys=True)
        second = json.dumps(export_batch(state, ledger, results), sort_keys=True)
        self.assertEqual(first, second)

    def test_export_does_not_mutate_inputs(self):
        state, ledger, results = _batch()
        before = copy.deepcopy([r["verdict"] for r in results])
        before_state = state_digest(state)
        export_batch(state, ledger, results)
        self.assertEqual([r["verdict"] for r in results], before)
        self.assertEqual(state_digest(state), before_state)

    def test_costs_are_recorded_not_computed(self):
        state, ledger, results = _batch()
        doc = export_batch(state, ledger, results, costs={candidate_id(0): 1.5})
        self.assertEqual(doc["candidates"][0]["compute_seconds"], 1.5)
        self.assertIsNone(doc["candidates"][1]["compute_seconds"])

    def test_rejects_bad_costs(self):
        state, ledger, results = _batch()
        for bad in (-1.0, float("nan"), float("inf"), True, "3"):
            with self.subTest(cost=bad), self.assertRaises(ValueError):
                export_batch(state, ledger, results, costs={candidate_id(0): bad})

    def test_rejects_unknown_verdict_at_export(self):
        state, ledger, results = _batch()
        results = copy.deepcopy(results)
        results[0]["verdict"] = "certified"
        with self.assertRaises(ValueError):
            export_batch(state, ledger, results)


class ValidatorTests(unittest.TestCase):
    def setUp(self):
        state, ledger, results = _batch()
        self.doc = export_batch(state, ledger, results)

    def test_rejects_wrong_schema_version(self):
        doc = copy.deepcopy(self.doc)
        doc["schema_version"] = "9.9.9"
        with self.assertRaises(ValueError):
            validate_export(doc)

    def test_rejects_wrong_schema_id(self):
        doc = copy.deepcopy(self.doc)
        doc["schema"] = "something-else"
        with self.assertRaises(ValueError):
            validate_export(doc)

    def test_rejects_reordered_or_renamed_candidates(self):
        doc = copy.deepcopy(self.doc)
        if len(doc["candidates"]) < 2:
            self.skipTest("fixture batch too small to reorder")
        doc["candidates"].reverse()
        with self.assertRaises(ValueError):
            validate_export(doc)

    def test_rejects_bad_interval_endpoint(self):
        doc = copy.deepcopy(self.doc)
        doc["parent"]["ledger"]["d"]["upper"] = -2
        with self.assertRaises(ValueError):
            validate_export(doc)
        doc["parent"]["ledger"]["d"]["upper"] = 2.5
        with self.assertRaises(ValueError):
            validate_export(doc)

    def test_rejects_bool_as_count(self):
        doc = copy.deepcopy(self.doc)
        doc["parent"]["ledger"]["witness_counts"]["X"] = True
        with self.assertRaises(ValueError):
            validate_export(doc)

    def test_rejects_unknown_verdict(self):
        doc = copy.deepcopy(self.doc)
        doc["candidates"][0]["verdict"] = "uncertain"
        with self.assertRaises(ValueError):
            validate_export(doc)


class StateDigestTests(unittest.TestCase):
    def test_digest_tracks_content(self):
        state = four_qubit_state()
        same = CodeState(state.Q, tuple(state.rows), frozenset(state.used))
        self.assertEqual(state_digest(state), state_digest(same))
        changed = CodeState(
            state.Q,
            (Row("a1", "X", (0, 1)),) + tuple(state.rows[1:]),
            frozenset(state.used),
        )
        self.assertNotEqual(state_digest(state), state_digest(changed))


class BaselineAndRouterTests(unittest.TestCase):
    def setUp(self):
        state, ledger, results = _batch()
        self.doc = export_batch(state, ledger, results)
        self.router = DecisionRouter({FixedAllocationBaseline.name: FixedAllocationBaseline()},
                                     default=FixedAllocationBaseline.name)

    def test_baseline_reproduces_planner_order(self):
        decision = self.router.decide(self.doc, budget=2)
        self.assertEqual(decision.selected, [c["id"] for c in self.doc["candidates"][:2]])

    def test_baseline_budget_zero_abstains(self):
        decision = self.router.decide(self.doc, budget=0)
        self.assertTrue(decision.abstained)
        self.assertEqual(decision.selected, [])

    def test_router_does_not_alter_export_or_verdicts(self):
        before = copy.deepcopy(self.doc)
        self.router.decide(self.doc, budget=len(self.doc["candidates"]))
        self.assertEqual(self.doc, before)

    def test_probabilities_sum_to_one(self):
        decision = self.router.decide(self.doc, budget=1)
        if self.doc["candidates"]:
            self.assertAlmostEqual(sum(decision.probabilities.values()), 1.0)

    def test_log_record_is_serializable_and_carries_digests(self):
        decision = self.router.decide(self.doc, budget=1, step=3)
        attach_outcome(decision, {"candidate": decision.selected[0], "verified": "certify"})
        record = decision.as_log_record()
        json.dumps(record)
        self.assertEqual(record["schema"], DECISION_LOG_SCHEMA)
        self.assertEqual(record["step"], 3)
        self.assertEqual(record["parent_digest"], self.doc["parent"]["digest"])
        self.assertEqual(record["outcome"]["verified"], "certify")
        self.assertGreaterEqual(record["compute_seconds"], 0.0)

    def test_router_rejects_unknown_backend(self):
        with self.assertRaises(ValueError):
            self.router.decide(self.doc, budget=1, backend="nope")

    def test_router_requires_registered_default(self):
        with self.assertRaises(ValueError):
            DecisionRouter({}, default="missing")


class _Misbehaving(DecisionModel):
    name = "misbehaving"
    version = "0"

    def __init__(self, choice_result=None, score_value=0.0):
        self._choice_result = choice_result
        self._score_value = score_value

    def score(self, candidate, parent):
        return self._score_value

    def choice(self, export, budget):
        if self._choice_result is not None:
            return self._choice_result
        return super().choice(export, budget)


class BackendContractTests(unittest.TestCase):
    def setUp(self):
        state, ledger, results = _batch()
        self.doc = export_batch(state, ledger, results)

    def _router(self, model):
        return DecisionRouter({model.name: model}, default=model.name)

    def test_rejects_id_outside_export(self):
        with self.assertRaises(ValueError):
            self._router(_Misbehaving(choice_result=["c9999"])).decide(self.doc, budget=1)

    def test_rejects_over_budget_selection(self):
        ids = [c["id"] for c in self.doc["candidates"]]
        if len(ids) < 2:
            self.skipTest("need two candidates")
        with self.assertRaises(ValueError):
            self._router(_Misbehaving(choice_result=ids[:2])).decide(self.doc, budget=1)

    def test_rejects_duplicate_selection(self):
        cid = self.doc["candidates"][0]["id"]
        with self.assertRaises(ValueError):
            self._router(_Misbehaving(choice_result=[cid, cid])).decide(self.doc, budget=2)

    def test_rejects_non_finite_score(self):
        with self.assertRaises(ValueError):
            self._router(_Misbehaving(score_value=float("nan"))).decide(self.doc, budget=1)

    def test_rejects_bool_score(self):
        with self.assertRaises(ValueError):
            self._router(_Misbehaving(score_value=True)).decide(self.doc, budget=1)

    def test_attach_outcome_rejects_non_json(self):
        decision = self._router(FixedAllocationBaseline()).decide(self.doc, budget=1)
        with self.assertRaises(TypeError):
            attach_outcome(decision, {"bad": object()})


if __name__ == "__main__":
    unittest.main()
