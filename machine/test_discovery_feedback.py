"""Policy feedback and shared verifier budgets in the discovery loop.

``discovery_step``, ``bounded_search`` and ``seed_discovery_loop`` pass each
verification outcome to the decision policy (``observe_outcome``), so a
learning policy changes its later choices; ``spend_shared_budget`` splits one
verifier budget across groups of parents. Search control only: verdicts,
ledgers and recorded outcomes are the same with and without feedback.
"""

import json
import unittest

from machine.decision_router import DecisionModel, DecisionRouter, FixedAllocationBaseline
from machine.discovery_loop import (
    bounded_search,
    discovery_step,
    interleave_queues,
    prepare_batch,
    spend_shared_budget,
    verify_queue_item,
)
from machine.experiments.decision_router_benchmark import UCBDecisionModel, run_benchmark
from machine.intervals import DistanceLedger
from machine.seeder import _four_two_two, seed_discovery_loop
from machine.test_support_search import four_qubit_state, ledger


def _failing_verifier(_state):
    return {"passes": False, "distance": None, "witnesses": None, "source": "test"}


def _peel_reward(cand, _entry):
    return 1.0 if cand["operation"]["op"] == "E-PEEL" else 0.0


def _ucb_router():
    ucb = UCBDecisionModel()
    return ucb, DecisionRouter({"ucb": ucb, "fixed": FixedAllocationBaseline()},
                               default="ucb")


def _ops(export, ids):
    by_id = {c["id"]: c["operation"]["op"] for c in export["candidates"]}
    return [by_id[cid] for cid in ids]


class _NoObservePolicy(DecisionModel):
    """A policy without ``observe_outcome``: feedback must leave it alone."""

    name = "no-observe"
    version = "0"

    def score(self, candidate, parent):
        return -float(candidate["rank"])


class DiscoveryStepFeedbackTests(unittest.TestCase):
    def setUp(self):
        self.state = four_qubit_state()
        self.ledger = ledger(4)

    def _two_steps(self, feedback):
        ucb, router = _ucb_router()
        picks = []
        for step in range(2):
            res = discovery_step(self.state, self.ledger, router, target=2, budget=1,
                                 verifier=_failing_verifier, step=step,
                                 feedback=feedback)
            picks.append(_ops(res.export, res.decision.selected))
        return ucb, picks

    def test_learning_policy_changes_its_choice_after_feedback(self):
        ucb, picks = self._two_steps(feedback=True)
        # Both arms are unseen at first; the batch order breaks the tie.
        # The failed C-DELETE-CHECK call scores 0, so the next step tries E-PEEL.
        self.assertEqual(picks, [["C-DELETE-CHECK"], ["E-PEEL"]])
        self.assertEqual(ucb.total_pulls, 2)

    def test_without_feedback_the_policy_does_not_learn(self):
        ucb, picks = self._two_steps(feedback=False)
        self.assertEqual(picks, [["C-DELETE-CHECK"], ["C-DELETE-CHECK"]])
        self.assertEqual(ucb.total_pulls, 0)

    def test_policy_without_observe_outcome_still_works(self):
        policy = _NoObservePolicy()
        router = DecisionRouter({policy.name: policy}, default=policy.name)
        res = discovery_step(self.state, self.ledger, router, target=2, budget=1,
                             verifier=_failing_verifier)
        self.assertEqual(res.decision.selected, ["c0000"])
        self.assertFalse(router.observe(res.export, res.decision))

    def test_observe_kwargs_reach_the_policy(self):
        ucb, router = _ucb_router()
        discovery_step(self.state, self.ledger, router, target=2, budget=2,
                       verifier=_failing_verifier,
                       observe_kwargs={"reward_fn": _peel_reward})
        rewards = {arm[0]: ucb.arm_rewards[arm] for arm in ucb.arm_pulls}
        self.assertEqual(rewards, {"C-DELETE-CHECK": 0.0, "E-PEEL": 1.0})

    def test_feedback_does_not_change_the_log(self):
        logs = []
        for feedback in (True, False):
            _ucb, router = _ucb_router()
            res = discovery_step(self.state, self.ledger, router, target=2, budget=2,
                                 verifier=_failing_verifier, feedback=feedback)
            record = json.loads(json.dumps(res.log_record()))
            record.pop("compute_seconds")
            for cand in record["outcome"]["candidates"]:
                cand.pop("compute_seconds")
            logs.append(record)
        self.assertEqual(logs[0], logs[1])

    def test_each_step_is_observed_once(self):
        ucb, router = _ucb_router()
        steps = 3
        pulls = 0
        for step in range(steps):
            res = discovery_step(self.state, self.ledger, router, target=2, budget=2,
                                 verifier=_failing_verifier, step=step)
            pulls += len(res.decision.outcome["candidates"])
        self.assertEqual(ucb.observations, steps)
        self.assertEqual(ucb.total_pulls, pulls)


class DecisionRouterBenchmarkFeedbackTests(unittest.TestCase):
    def test_benchmark_observes_each_ucb_step_once(self):
        ucb = UCBDecisionModel()
        report = run_benchmark(rounds=2, budget=2, ucb_model=ucb)
        steps = report["backends"]["ucb"]["steps"]
        self.assertEqual(steps, 4)
        # One observation per UCB step: a manual observe_outcome after
        # discovery_step (which already feeds the record) would double this.
        self.assertEqual(ucb.observations, steps)
        self.assertEqual(report["ucb_observations"], steps)


class BoundedSearchFeedbackTests(unittest.TestCase):
    def _search(self, feedback):
        four = four_qubit_state()
        four_two_two = _four_two_two()
        ucb, router = _ucb_router()
        result = bounded_search(
            [("four", four, ledger(4)),
             ("four-two-two", four_two_two, DistanceLedger.for_constructed(four_two_two))],
            router, target=2, depth=1, budget=3, verifier=_failing_verifier,
            feedback=feedback, observe_kwargs={"reward_fn": _peel_reward})
        verified = [(n.parent, n.sequence[-1]["op"]) for n in result.nodes
                    if n.action == "verified"]
        return ucb, result, verified

    def test_later_frontier_state_uses_earlier_feedback(self):
        ucb, result, verified = self._search(feedback=True)
        self.assertEqual(result.budget_used, 3)
        # The first parent spends two calls on both arms; E-PEEL was rewarded,
        # so the last call, on the second parent, goes to E-PEEL.
        self.assertEqual(verified, [("four", "C-DELETE-CHECK"), ("four", "E-PEEL"),
                                    ("four-two-two", "E-PEEL")])
        self.assertEqual(ucb.total_pulls, 3)

    def test_without_feedback_the_choice_stays_in_batch_order(self):
        ucb, _result, verified = self._search(feedback=False)
        self.assertEqual(verified[-1], ("four-two-two", "C-DELETE-CHECK"))
        self.assertEqual(ucb.total_pulls, 0)

    def test_report_is_unchanged_by_feedback(self):
        def strip(report):
            report = json.loads(json.dumps(report))
            for node in report["nodes"]:
                node.pop("compute_seconds")
                node.pop("sequence")
                node.pop("state_digest")
            return report
        fixed = FixedAllocationBaseline()
        reports = []
        for feedback in (True, False):
            router = DecisionRouter({fixed.name: fixed}, default=fixed.name)
            res = bounded_search({"four": (four_qubit_state(), ledger(4))}, router,
                                 target=2, depth=2, budget=4,
                                 verifier=_failing_verifier, feedback=feedback)
            reports.append(strip(res.report()))
        self.assertEqual(reports[0], reports[1])


def _family(name, size):
    cands = [{"id": "c%d" % i, "rank": i, "verdict": "re-measure",
              "operation": {"op": "C-DELETE-CHECK"}} for i in range(size)]
    export = {"parent": {"digest": "digest-" + name}, "candidates": cands}
    return {"group": name, "export": export,
            "queue": [(c, {"index": i}) for i, c in enumerate(cands)]}


class SpendSharedBudgetTests(unittest.TestCase):
    def _run(self, rewarding):
        def run(batch, cand, _payload):
            return {"reward": 1.0 if batch["group"] in rewarding else 0.0}
        return run

    def _router(self):
        ucb = UCBDecisionModel(arm_fn=lambda cand, parent: (parent["digest"],))
        return ucb, DecisionRouter({"ucb": ucb}, default="ucb")

    def test_round_robin_splits_equally_and_passes_on_unused_share(self):
        queues = interleave_queues([_family("A", 10), _family("B", 10), _family("C", 1)])
        _ucb, router = self._router()
        calls = spend_shared_budget(queues, router, budget=9, run=self._run(set()),
                                    group_order=["A", "B", "C"])
        groups = [c["group"] for c in calls]
        self.assertEqual({g: groups.count(g) for g in "ABC"}, {"A": 4, "B": 4, "C": 1})
        self.assertEqual([c["call"] for c in calls], list(range(9)))
        # The budget never exceeds the pool.
        self.assertEqual(len(spend_shared_budget(queues, router, budget=50,
                                                 run=self._run(set()))), 21)

    def test_policy_allocation_moves_calls_toward_rewarding_group(self):
        queues = interleave_queues([_family("A", 40), _family("B", 40)])
        reward = {"reward_fn": lambda _c, entry: entry["reward"]}
        _ucb, router = self._router()
        learned = spend_shared_budget(queues, router, budget=30, run=self._run({"B"}),
                                      allocation="policy", observe_kwargs=reward)
        self.assertGreater(sum(c["group"] == "B" for c in learned), 20)
        _ucb, router = self._router()
        blind = spend_shared_budget(queues, router, budget=30, run=self._run({"B"}),
                                    allocation="policy", feedback=False)
        self.assertEqual(sum(c["group"] == "B" for c in blind), 15)

    def test_rejects_bad_arguments(self):
        queues = interleave_queues([_family("A", 2)])
        _ucb, router = self._router()
        with self.assertRaises(ValueError):
            spend_shared_budget(queues, router, budget=1, run=self._run(set()),
                                allocation="greedy")
        with self.assertRaises(ValueError):
            spend_shared_budget(queues, router, budget=1, run=self._run(set()),
                                group_order=["B"])
        with self.assertRaises(ValueError):
            spend_shared_budget(queues, router, budget=-1, run=self._run(set()))

    def test_verify_queue_item_runs_the_loop_verification(self):
        state, ld = four_qubit_state(), ledger(4)
        fixed = FixedAllocationBaseline()
        router = DecisionRouter({fixed.name: fixed}, default=fixed.name)
        batch = dict(prepare_batch(state, ld, router, target=2), group="four")
        self.assertEqual([c["id"] for c, _ in batch["queue"]], ["c0000", "c0001"])
        calls = spend_shared_budget(interleave_queues([batch]), router, budget=1,
                                    run=verify_queue_item(_failing_verifier))
        self.assertEqual(len(calls), 1)
        self.assertEqual(calls[0]["outcome"]["action"], "verified")
        self.assertEqual([s.id for s in batch["steps"]], ["c0000"])


CONSTRUCTORS = ("L-HGP", "L-GROUP-ALGEBRA", "L-BRUHAT", "L-MONOMIAL", "L-BOOTSTRAP")


class SeedDiscoveryLoopFeedbackTests(unittest.TestCase):
    def _loop(self, router, **kwargs):
        return seed_discovery_loop(router, target=2, verifier=_failing_verifier,
                                   constructors=CONSTRUCTORS, seed=99,
                                   limit_per_constructor=1, **kwargs)

    def test_per_parent_feedback_reaches_the_policy(self):
        selections = {}
        for feedback in (True, False):
            ucb, router = _ucb_router()
            runs = self._loop(router, budget=1, feedback=feedback)
            selections[feedback] = [
                _ops(r["step_result"].export, r["step_result"].decision.selected)
                for r in runs]
            # Two seeded parents (L-GROUP-ALGEBRA, L-BRUHAT) have no candidate.
            called = sum(1 for picks in selections[feedback] if picks)
            self.assertEqual(called, 3)
            self.assertEqual(ucb.total_pulls, called if feedback else 0)
        # With every call failing, later parents move away from the arms
        # already tried; without feedback they repeat the prior's choice.
        self.assertNotEqual(selections[True], selections[False])

    def test_shared_budget_is_one_budget_across_constructors(self):
        fixed = FixedAllocationBaseline()
        router = DecisionRouter({fixed.name: fixed}, default=fixed.name)
        runs = self._loop(router, budget=7, budget_scope="shared")
        self.assertEqual(len(runs), 5)
        calls = runs[0]["budget_calls"]
        self.assertEqual(len(calls), 7)
        self.assertEqual(sorted(c for r in runs for c in r["calls"]), list(range(7)))
        # Round-robin over constructors in seeding order; L-GROUP-ALGEBRA and
        # L-BRUHAT have no candidate, so their share passes to the others.
        self.assertEqual([c["group"] for c in calls],
                         ["L-HGP", "L-MONOMIAL", "L-BOOTSTRAP"] * 2 + ["L-HGP"])
        for run in runs:
            verified = [s for s in run["step_result"].candidates if s.action == "verified"]
            self.assertEqual(len(verified), len(run["calls"]))
            outcome = run["step_result"].decision.outcome
            self.assertEqual(len(outcome["candidates"]), len(run["step_result"].candidates))
            json.dumps(run["step_result"].decision.as_log_record())

    def test_shared_policy_allocation_learns_and_is_deterministic(self):
        def go():
            ucb = UCBDecisionModel(arm_fn=lambda cand, parent: (parent["digest"],))
            router = DecisionRouter({"fixed": FixedAllocationBaseline(), "ucb": ucb},
                                    default="fixed")
            runs = self._loop(router, budget=8, budget_scope="shared",
                              allocation="policy", allocation_backend="ucb")
            return ucb, [(c["group"], c["id"]) for c in runs[0]["budget_calls"]]
        ucb, first = go()
        _ucb, second = go()
        self.assertEqual(first, second)
        self.assertEqual(ucb.total_pulls, 8)

    def test_default_is_per_parent(self):
        fixed = FixedAllocationBaseline()
        router = DecisionRouter({fixed.name: fixed}, default=fixed.name)
        runs = self._loop(router, budget=2)
        self.assertNotIn("budget_calls", runs[0])
        with self.assertRaises(Exception):
            self._loop(router, budget=2, budget_scope="global")


if __name__ == "__main__":
    unittest.main()
