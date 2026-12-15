"""Yield-weighted allocation for the frontier search.

Offline and fast: a stub search replays fixed outcomes instead of running the
witness search, and a stub verifier passes exactly the candidates the stub
marks promising. One test runs the real evaluation on the [[72, 12, 6]]
bivariate bicycle code to check that the policy leaves statuses and points
alone. Allocation is search control, so these tests pin which source and which
parents a round gets, never a candidate's distance.
"""

import json
import unittest

from machine.frontier_search import FrontierSearch
from machine.test_frontier_search import BB72, _built
from machine.yield_allocation import (
    YieldAllocation, board_strictly_advanced, candidate_move, make_allocation)

BOARD = [(100, 4, 10, 6)]
TIE = (100, 4, 10, 6)        # equal to the board entry: not an advance
ADVANCE = (90, 4, 10, 6)     # fewer qubits: a strict advance


class _StubSearch(FrontierSearch):
    """Replays ``candidate["outcome"] = (status, point)`` as the evaluation."""

    def evaluate(self, candidate, deadline=None):
        stats = self.stats[candidate["source"]]
        status, point = candidate["outcome"]
        stats["evaluated"] += 1
        candidate.update({"point": point, "d_upper": point[2], "d_status": "upper bound"})
        if self.verifier is not None and status in ("promising", "refuted"):
            stats["verified"] += 1
            candidate["verifier"] = self.verifier(candidate)
        stats[status] += 1
        return status


def _stub_gate(candidate):
    """Passes exactly what the stub marks promising."""
    status, point = candidate["outcome"]
    return {"passes": status == "promising", "d": point[2], "tier": "stub"}


class _Cycle:
    """An endless source whose candidates replay ``outcomes`` in turn."""

    def __init__(self, name, outcomes, provenance=None):
        self.name = name
        self.outcomes = list(outcomes)
        self.provenance = provenance or {"constructor": name}
        self.count = 0
        self.beams = []

    def propose(self, budget, *, beam, rng):
        self.beams.append([entry.get("label") for entry in beam])
        out = []
        for _ in range(budget):
            outcome = self.outcomes[self.count % len(self.outcomes)]
            self.count += 1
            out.append({"source": self.name, "state": None, "ledger": None,
                        "provenance": dict(self.provenance), "outcome": outcome})
        return out


def _sources():
    # "tie" passes the gate every time but only ties the board; "adv" passes
    # half the time and every pass strictly advances it.
    tie = _Cycle("tie", [("promising", TIE)])
    adv = _Cycle("adv", [("promising", ADVANCE), ("refuted", (90, 4, 8, 6))])
    return [tie, adv]


def _run(allocation, *, rounds=40, seed=0):
    search = _StubSearch(BOARD, _sources(), verifier=_stub_gate, patience=10**6,
                         seed=seed, allocation=allocation)
    return search.run(rounds=rounds, per_round=2)


def _counts(report):
    counts = {}
    for record in report["rounds"]:
        counts[record["source"]] = counts.get(record["source"], 0) + 1
    return counts


class HelperTests(unittest.TestCase):

    def test_a_tie_is_not_an_advance(self):
        self.assertFalse(board_strictly_advanced(TIE, BOARD))
        self.assertTrue(board_strictly_advanced(ADVANCE, BOARD))
        self.assertFalse(board_strictly_advanced((90, 4, None, 6), BOARD))

    def test_move_and_family_from_provenance(self):
        policy = YieldAllocation()
        seed = {"label": "parent-0", "provenance": None}
        bb = {"label": "abc", "provenance": {"constructor": "L-GROUP-ALGEBRA"}}
        child = {"label": "def", "provenance": {"operation": {"op": "C-DELETE-CHECK"},
                                                "parent": "abc"}}
        policy._learn_beam([seed, bb, child])
        self.assertEqual(policy.families, {"parent-0": "seed", "abc": "L-GROUP-ALGEBRA",
                                           "def": "L-GROUP-ALGEBRA"})
        candidate = {"source": "unary", "provenance": {"operation": {"op": "E-PEEL"},
                                                       "parent": "def"}}
        self.assertEqual(candidate_move(candidate), "E-PEEL")
        self.assertEqual(policy.candidate_family(candidate), "L-GROUP-ALGEBRA")
        self.assertEqual(policy.candidate_family(
            {"provenance": {"parent": "never-seen"}}), "unknown")
        self.assertEqual(policy.candidate_family(
            {"provenance": {"operation": "A-PRODUCT", "factors": ("a", "b")}}),
            "factor-library")
        self.assertEqual(candidate_move({"source": "s", "provenance": {}}), "s")
        self.assertEqual(policy.candidate_family({"provenance": {}}), "none")

    def test_make_allocation(self):
        self.assertIsNone(make_allocation("source-ucb"))
        self.assertIsNone(make_allocation(None))
        self.assertIsInstance(make_allocation("yield"), YieldAllocation)
        with self.assertRaises(ValueError):
            make_allocation("thompson")
        with self.assertRaises(ValueError):
            YieldAllocation(parent_feed=0)


class AllocationTests(unittest.TestCase):

    def test_default_is_unchanged(self):
        report = _run(None)
        self.assertNotIn("allocation", report)
        # The default rule rewards the screen's promising share, so the
        # source that only ties the board gets most rounds.
        counts = _counts(report)
        self.assertGreater(counts["tie"], counts["adv"])

    def test_yield_shifts_rounds_to_the_advancing_arm(self):
        report = _run(YieldAllocation())
        counts = _counts(report)
        self.assertGreater(counts["adv"], 2 * counts["tie"])
        arms = {(a["source"], a["move"], a["family"]): a
                for a in report["allocation"]["arms"]}
        tie, adv = arms[("tie", "tie", "none")], arms[("adv", "adv", "none")]
        self.assertEqual(tie["gate_pass_rate"], 1.0)
        self.assertEqual(tie["advanced"], 0)
        self.assertEqual(adv["gate_pass_rate"], 0.5)
        self.assertEqual(adv["advance_rate"], 0.5)
        self.assertEqual(adv["gated_advance_rate"], 0.5)

    def test_report_lists_per_arm_stats(self):
        report = _run(YieldAllocation(), rounds=6)
        json.dumps(report)
        allocation = report["allocation"]
        self.assertEqual(allocation["policy"], "yield")
        for arm in allocation["arms"]:
            for key in ("source", "move", "family", "proposed", "pulls", "gated",
                        "gate_passed", "advanced", "gate_pass_rate",
                        "gated_advance_rate", "advance_rate"):
                self.assertIn(key, arm)
        self.assertEqual(sum(a["pulls"] for a in allocation["arms"]),
                         sum(s["evaluated"] for s in report["sources"].values()))

    def test_without_a_gate_the_screen_and_the_snapshot_set_the_reward(self):
        search = _StubSearch(BOARD, _sources(), patience=10**6,
                             allocation=YieldAllocation())
        report = search.run(rounds=20, per_round=2)
        arms = {a["source"]: a for a in report["allocation"]["arms"]}
        self.assertEqual(arms["tie"]["gated"], 0)
        self.assertEqual(arms["tie"]["advanced"], 0)
        self.assertEqual(arms["adv"]["advance_rate"], 0.5)

    def test_deterministic_under_a_fixed_seed(self):
        first, second = _run(YieldAllocation(), seed=7), _run(YieldAllocation(), seed=7)
        self.assertEqual(first["rounds"], second["rounds"])
        self.assertEqual(first["allocation"], second["allocation"])
        self.assertEqual(first["promising"], second["promising"])

    def test_parents_of_the_advancing_family_are_fed_first(self):
        # One unary-like source on a beam of two families: children of the
        # "good" family strictly advance, children of the "bad" family tie.
        class _Unary(_Cycle):
            def propose(self, budget, *, beam, rng):
                self.beams.append([entry["label"] for entry in beam])
                out = []
                for entry in beam:
                    point = ADVANCE if entry["family"] == "good" else TIE
                    out.append({"source": self.name, "state": None, "ledger": None,
                                "provenance": {"operation": {"op": "C-DELETE-CHECK"},
                                               "parent": entry["label"]},
                                "outcome": ("promising", point)})
                return out[:budget]

        source = _Unary("unary", [])
        parents = [{"state": None, "ledger": None, "point": (100, 4, 10, 6),
                    "label": label, "family": family}
                   for label, family in (("p-bad", "bad"), ("p-good", "good"))]
        policy = YieldAllocation(parent_feed=1)
        search = _StubSearch(BOARD, [source], beam=2, verifier=_stub_gate,
                             patience=10**6, allocation=policy)
        search.beam = parents  # stub parents carry no state to fingerprint
        # Keep the seed parents: promising finds would otherwise evict them.
        search._offer_to_beam = lambda candidate, promising: None
        search.run(rounds=6, per_round=1)
        # Both families are tried once (untried families first, in beam
        # order), then the advancing family is the one fed.
        self.assertEqual(source.beams[:2], [["p-bad"], ["p-good"]])
        self.assertTrue(all(beam == ["p-good"] for beam in source.beams[2:]))
        self.assertEqual(policy.families, {"p-bad": "bad", "p-good": "good"})

    def test_real_evaluation_is_untouched(self):
        def gate(state, ledger):
            return {"d": 6, "passes": True, "tier": "stub"}
        gate.takes_ledger = True
        outcomes = []
        for allocation in (None, YieldAllocation()):
            search = FrontierSearch([(1, 1, 1, 1)], [_Cycle("s", [])], verifier=gate,
                                    allocation=allocation)
            candidate = dict(_built(BB72), source="s")
            status = search.evaluate(candidate)
            if allocation is not None:
                allocation.observe(search, candidate, status)
            outcomes.append((status, candidate["point"], candidate["d_status"]))
        self.assertEqual(outcomes[0], outcomes[1])
        self.assertEqual(outcomes[0][0], "promising")
        arm = allocation.report()["arms"][0]
        self.assertEqual((arm["gated"], arm["gate_passed"], arm["advanced"]), (1, 1, 1))


if __name__ == "__main__":
    unittest.main()
