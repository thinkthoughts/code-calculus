"""Fast regression tests for post-v0.3.2 discovery features."""

import inspect
import unittest
from unittest import mock

from machine.constructors import (
    construct,
    lift_clifford_image_witnesses,
    lift_quotient_witnesses,
    sample_factor_sharing_polynomials,
)
from machine.decision_router import DecisionRouter, FixedAllocationBaseline
from machine.discovery_loop import discovery_step
from machine.experiments.challenge_verifier_adapter import (
    make_challenge_verifier,
    state_to_challenge_doc,
)
from machine.intervals import DistanceLedger, Interval
from machine.oracle_endpoint_check import check_endpoints_against_oracle
from machine.planner import bounded_sector_search, plan
from machine.priced_calculus import CodeState, Malformed, Row, apply_operation
from machine.test_relabel_quotient_decouple import QuotientTests, DecoupleTests, state_of


def _router():
    model = FixedAllocationBaseline()
    return DecisionRouter({model.name: model}, default=model.name)


class ConstructLedgerAndUnknownTests(unittest.TestCase):
    def test_distance_ledger_unknown(self):
        ledger = DistanceLedger.unknown()
        self.assertEqual(ledger.full, Interval(0, None))
        self.assertEqual(ledger.sector["X"], Interval(0, None))
        self.assertEqual(ledger.sector["Z"], Interval(0, None))
        self.assertEqual(ledger.witnesses, {"X": [], "Z": []})
        self.assertEqual(ledger.conditions, [])

    def test_construct_always_returns_ledger(self):
        res = construct({"constructor": "L-HGP", "H1": [[1, 1]], "H2": [[1, 1]]})
        self.assertIn("ledger", res)
        self.assertEqual(res["ledger"].full, Interval(0, None))


class WitnessLiftingTests(unittest.TestCase):
    def test_clifford_image_witness_lifting(self):
        H = [[0, 1], [1, 0]]
        I = [[1, 0], [0, 1]]
        spec = {
            "constructor": "L-CLIFFORD-IMAGE",
            "n": 4,
            "block_size": 1,
            "stabilizers": ["XXXX", "ZZZZ"],
            "cliffords": [I, I, I, I],
        }
        res = construct(dict(spec, lift_witnesses=True))
        self.assertTrue(res["lifted_witnesses"]["X"] or res["lifted_witnesses"]["Z"])
        self.assertIsNotNone(res["ledger"].full.upper)

        direct = lift_clifford_image_witnesses(
            4, 1, ["XXXX", "ZZZZ"], [I, I, I, I],
            parent_witnesses=["XXII", "ZZII"],
        )
        self.assertTrue(direct["X"])
        self.assertTrue(direct["Z"])
        self.assertEqual(H[0], [0, 1])

    def test_quotient_witness_lifting(self):
        qt = QuotientTests()
        qt.setUp()
        action = [qt.shift(0), qt.shift(2)]
        res = construct({
            "constructor": "A-QUOTIENT",
            "state": qt.state,
            "action": action,
            "lift_witnesses": True,
        })
        self.assertTrue(res["lifted_witnesses"]["X"])
        self.assertTrue(res["lifted_witnesses"]["Z"])
        self.assertEqual(res["ledger"].full.upper, 2)

        direct = lift_quotient_witnesses(qt.state, action)
        self.assertTrue(direct["X"])
        self.assertTrue(direct["Z"])


class FactorSharingPolynomialTests(unittest.TestCase):
    def test_samples_k_ge_2_for_various_P(self):
        for P in (7, 12, 15):
            sample = sample_factor_sharing_polynomials(P, min_k=2, seed=P, max_weight=6)
            res = construct({
                "constructor": "L-GROUP-ALGEBRA",
                "P": sample["P"],
                "f": sample["f"],
                "g": sample["g"],
            })
            self.assertGreaterEqual(res["k"], 2)
            self.assertGreaterEqual(res["k"], sample["min_k"])
            self.assertIn("ledger", res)


class OptInPlannerEnumerationTests(unittest.TestCase):
    def test_opt_in_quotient_enumeration(self):
        qt = QuotientTests()
        qt.setUp()
        ledger = DistanceLedger.unknown()
        # Default plan does not emit A-QUOTIENT.
        default_ops = [r["operation"].get("op") for r in plan(qt.state, ledger, target=2)]
        self.assertNotIn("A-QUOTIENT", default_ops)

        # Opt-in quotient_actions emits A-QUOTIENT. Domination is off: since
        # T1 (admitted 2026-12-11) the grafts certify target 2 and dominate the
        # re-measure quotient.
        action = [qt.shift(0), qt.shift(2)]
        with_q = plan(qt.state, ledger, target=2, quotient_actions=[action],
                      reduce_by_domination=False)
        q_cands = [r for r in with_q if r["operation"].get("op") == "A-QUOTIENT"]
        self.assertTrue(q_cands)
        self.assertEqual(q_cands[0]["n"], qt.state.n() // 2)

        # bounded_sector_search also supports opt-in quotient_actions.
        bss = bounded_sector_search(
            qt.state, ledger, "X", target=2, budget=32,
            quotient_actions=[action],
        )
        self.assertTrue(any(
            c["constructor"] == "A-QUOTIENT" and c["derived"]
            for c in bss["constructor_candidates"]
        ))

    def test_opt_in_decouple_enumeration(self):
        import random
        dt = DecoupleTests()
        base, _goal, _tau, op = dt.instance(random.Random(832), periods=(2, 2))
        parent = state_of(base)
        ledger = DistanceLedger.unknown()

        default_ops = [r["operation"].get("op") for r in plan(parent, ledger, target=2)]
        self.assertNotIn("E-DECOUPLE", default_ops)

        with_d = plan(parent, ledger, target=2, decouple_ops=[op])
        d_cands = [r for r in with_d if r["operation"].get("op") == "E-DECOUPLE"]
        self.assertTrue(d_cands)

        bss = bounded_sector_search(
            parent, ledger, "X", target=2, budget=32,
            decouple_ops=[op],
        )
        self.assertIsNotNone(bss["stop_reason"])


class DiscoveryCampaignAndAdapterTests(unittest.TestCase):
    def test_verifier_annotation_and_from_challenge_k(self):
        sig = inspect.signature(discovery_step)
        self.assertIn("verifier", sig.parameters)
        self.assertIsNot(sig.parameters["verifier"].annotation, inspect.Parameter.empty)

        with self.assertRaises(Malformed):
            CodeState.from_challenge({"n": 2, "checks": {"X": [[0, 1]], "Z": []}})

    def test_post_v032_discovery_campaign_and_oracle_check(self):
        sample = sample_factor_sharing_polynomials(7, min_k=2, seed=1, max_weight=4)
        res = construct({
            "constructor": "L-GROUP-ALGEBRA",
            "P": sample["P"],
            "f": sample["f"],
            "g": sample["g"],
        })
        state = res["state"]
        ledger = res["ledger"]

        # P-RELABEL preserves n and k.
        relabeled = apply_operation(state, {
            "op": "P-RELABEL",
            "mapping": {q: state.Q[(i + 1) % len(state.Q)]
                        for i, q in enumerate(state.Q)},
        })
        self.assertEqual(relabeled.n(), state.n())
        self.assertEqual(relabeled.k(), state.k())

        # Challenge verifier adapter with mocked heuristic_distance & sat_certify.
        # The fakes follow the real board contract (qldpc-challenge
        # verify/heuristic_distance.py and verify/sat_certify.py): both read
        # the claim from doc["distance"]["d"] and report per-side blocks.
        class _FakeHeuristic:
            @staticmethod
            def estimate(doc):
                int(doc["distance"]["d"])
                return {"d_heuristic": 2, "verdict": "corroborated",
                        "sides": {"Z": {"lightest_found": 2, "witness": [0, 1]}}}

        class _FakeSat:
            @staticmethod
            def certify(doc):
                d = int(doc["distance"]["d"])
                return {"d": d, "d_exact": True,
                        "sides": {"X": {"value": d, "exact": True, "status": "UNSAT"},
                                  "Z": {"value": d, "exact": True, "status": "UNSAT"}}}

        verifier = make_challenge_verifier(
            target=2, use_sat_certify=True,
            heuristic_module=_FakeHeuristic, sat_module=_FakeSat,
        )
        doc = state_to_challenge_doc(state)
        self.assertEqual(doc["n"], state.n())
        self.assertEqual(doc["k"], state.k())

        step = discovery_step(state, ledger, _router(), target=2, budget=2,
                              verifier=verifier)
        self.assertTrue(step.candidates)
        for cand in step.candidates:
            report = check_endpoints_against_oracle(cand.child_state, cand.child_ledger)
            self.assertIn(report["status"], ("consistent", "not-checked"))

        # Graceful fallback when optional packages are absent.
        # Whether the board's modules are importable depends on the machine
        # (and on test order), so make them absent instead of assuming it.
        with mock.patch(
                "machine.experiments.challenge_verifier_adapter._load_optional",
                return_value=None):
            fallback_verifier = make_challenge_verifier(heuristic_module=None,
                                                        use_sat_certify=False)
        out = fallback_verifier(state)
        self.assertIsNone(out["passes"])
        self.assertIsNone(out["distance"])


if __name__ == "__main__":
    unittest.main()
