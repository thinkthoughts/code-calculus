"""Lower endpoints in the frontier search: seeding from a parent pool, the
report fields, and the ``contradicted`` status.

Offline, on the parent-pool fixture. The lower endpoints here are supplied
inputs (the fixture's declared tiers); these tests pin how the search
carries and reports them, not their truth.
"""

import os
import pickle
import random
import tempfile
import types
import unittest
from unittest import mock

from machine.candidate_store import CandidateStore
from machine.constructor_samplers import ConstructorSource
from machine.discovery_sources import UnarySource
from machine.frontier_search import FrontierSearch
from machine.intervals import DistanceLedger, Interval, NoDerivation
from machine.search_lower_bounds import (
    CLOSED, CONFLICT, PoolSeeds, closed_interval, has_lower, lower_fields,
    witness_clashes)
from machine.verification_ladder import deep_check

POOL = os.path.join(os.path.dirname(__file__), "fixtures", "qldpc_parent_pool.json")
SEARCH = {"budget": 64, "max_weight": 3, "information_set_trials": 40}
# Nothing here dominates [[10, 2, 3]] at weight 4.
BOARD = [(10, 2, 2, 4), (40, 2, 9, 8)]


class _Once:

    def __init__(self, name, candidates):
        self.name = name
        self.candidates = list(candidates)

    def propose(self, budget, *, beam, rng):
        out, self.candidates = self.candidates[:budget], self.candidates[budget:]
        return out


def _seed(slug="10-2-3-b"):
    return PoolSeeds(POOL).load(slug)


def _candidate(ledger=None, source="fixed"):
    seed = _seed()
    return {"source": source, "state": seed["state"],
            "ledger": seed["ledger"] if ledger is None else ledger,
            "provenance": {"parent": "codes/10-2-3-b.json"}}


FALSE_INPUT = "a deliberately false test input"


def _false_ledger(lower=5, upper=None, source=FALSE_INPUT):
    """A ledger claiming ``d >= lower`` (for the [[10, 2, 3]] code, false
    at the default)."""
    interval = Interval(lower, upper)
    return DistanceLedger(interval, {"X": interval, "Z": interval}, None,
                          [{"cell": "input lower bound", "property": "d",
                            "source": source}])


def _search(candidates, **kwargs):
    kwargs.setdefault("confirm", False)
    return FrontierSearch(BOARD, [_Once("fixed", candidates)], search=SEARCH, **kwargs)


class SeedTests(unittest.TestCase):

    def test_a_certified_tier_is_read_as_a_supplied_lower_bound(self):
        pool = PoolSeeds(POOL)
        exact = pool.load("10-2-3-b")
        self.assertEqual((exact["ledger"].full.lower, exact["ledger"].full.upper), (3, 3))
        self.assertEqual(exact["tier"], "exact")
        partial = pool.load("31-15-3-b")
        self.assertEqual(partial["ledger"].full.lower, 2)
        uncertified = pool.load("26-18-1")
        self.assertEqual(uncertified["ledger"].full.lower, 0)
        self.assertFalse(has_lower(uncertified["ledger"]))
        self.assertIsNone(pool.load("not-in-the-pool"))
        report = pool.report()
        self.assertEqual((report["loaded"], report["with_lower_endpoint"],
                          report["missing"]), (3, 2, 1))
        self.assertEqual(report["by_tier"],
                         {"exact": 1, "lower_bounded": 1, "upper_bound": 1})

    def test_the_basis_names_the_input(self):
        fields = lower_fields(_seed()["ledger"], 3)
        self.assertEqual((fields["d_lower"], fields["d_lower_X"], fields["d_lower_Z"]),
                         (3, 3, 3))
        self.assertEqual(fields["d_interval"], CLOSED + " (tier exact)")
        self.assertTrue(any("10-2-3-b" in str(item.get("source"))
                            for item in fields["d_lower_basis"]))
        self.assertEqual(lower_fields(_seed()["ledger"], 2)["d_lower_conflict"], CONFLICT)
        self.assertEqual(lower_fields(_seed("26-18-1")["ledger"], 1), {})

    def test_unary_children_keep_the_transported_lower_endpoint(self):
        children = UnarySource().propose(200, beam=[_seed()], rng=random.Random(0))
        carried = [c for c in children if has_lower(c["ledger"])]
        self.assertTrue(carried)
        self.assertLess(len(carried), len(children))
        for child in children:
            # The record of how the endpoints moved goes with a carried one.
            self.assertEqual("lower_transport" in child["provenance"],
                             has_lower(child["ledger"]))
        moved = carried[0]["provenance"]["lower_transport"]
        self.assertEqual(moved["d"]["parent"], 3)
        self.assertEqual(moved["d"]["child"], carried[0]["ledger"].full.lower)

    def test_a_seed_without_a_pool_has_no_lower_endpoint_or_field(self):
        seed = _seed()
        plain = dict(_candidate(DistanceLedger.for_constructed(seed["state"])))
        report = _search([plain]).run(rounds=1, per_round=1)
        self.assertEqual(len(report["promising"]), 1)
        self.assertFalse(any(key.startswith("d_lower") or key == "d_interval"
                             for key in report["promising"][0]))
        self.assertNotIn("contradicted", report)


class ReportTests(unittest.TestCase):

    def test_a_find_reports_its_lower_endpoint_and_inputs(self):
        report = _search([_candidate()]).run(rounds=1, per_round=1)
        (find,) = report["promising"]
        self.assertEqual((find["d"], find["d_lower"]), (3, 3))
        self.assertEqual(find["d_interval"],
                         "closed relative to the listed inputs (tier exact)")
        self.assertTrue(find["d_lower_basis"])
        self.assertEqual(find["d_status"], "upper bound")

    def test_the_interval_names_the_tier_or_cell_it_rests_on(self):
        self.assertEqual(closed_interval(_seed("31-15-3-b")["ledger"]),
                         CLOSED + " (tier lower_bounded)")
        self.assertEqual(closed_interval(_false_ledger(3)), CLOSED + " (supplied input)")
        cells = ConstructorSource("L-HGP", range(40, 120, 2), BOARD, read_cells=True)
        (cand,) = cells.propose(1, beam=[], rng=random.Random(2))
        self.assertEqual(closed_interval(cand["ledger"]), CLOSED + " (conditional cell)")

    def test_the_store_keeps_the_lower_endpoint(self):
        with tempfile.TemporaryDirectory() as directory:
            store = CandidateStore(os.path.join(directory, "c.jsonl"))
            _search([_candidate()], store=store).run(rounds=1, per_round=1)
            (record,) = store.finds()
            self.assertEqual(record["d_lower"], 3)
            self.assertTrue(record["d_lower_basis"])

    def test_constructor_cells_are_read_only_when_asked(self):
        sizes = range(40, 120, 2)
        plain = ConstructorSource("L-HGP", sizes, BOARD).propose(
            4, beam=[], rng=random.Random(2))
        self.assertTrue(plain)
        self.assertFalse(any(has_lower(c["ledger"]) for c in plain))
        cells = ConstructorSource("L-HGP", sizes, BOARD, read_cells=True).propose(
            4, beam=[], rng=random.Random(2))
        self.assertEqual([c["state"].n() for c in cells], [c["state"].n() for c in plain])
        self.assertTrue(all(has_lower(c["ledger"]) for c in cells))
        for cand in cells:
            (cell,) = [c for c in cand["ledger"].conditions if "L-HGP" in c.get("cell", "")]
            self.assertEqual(cell["status"], "conditional")


class ContradictionTests(unittest.TestCase):

    def test_a_witness_below_a_carried_lower_endpoint_is_contradicted(self):
        search = _search([_candidate(_false_ledger())])
        report = search.run(rounds=1, per_round=1)
        stats = report["sources"]["fixed"]
        self.assertEqual((stats["contradicted"], stats["refused"], stats["promising"]),
                         (1, 0, 0))
        self.assertEqual(report["promising"], [])
        (entry,) = report["contradicted"]
        self.assertEqual((entry["n"], entry["k"]), (10, 2))
        record = entry["contradiction"]
        self.assertEqual(record["stage"], "search")
        self.assertIn({"property": "d", "lower": 5, "witness_upper": 3}, record["clashes"])
        self.assertIn("false test input", str(record["basis"]))

    def test_a_true_lower_endpoint_is_not_contradicted(self):
        search = _search([_candidate()])
        report = search.run(rounds=1, per_round=1)
        self.assertNotIn("contradicted", report)
        self.assertNotIn("contradicted", report["sources"]["fixed"])

    def test_a_refusal_for_another_reason_stays_refused(self):
        search = _search([_candidate(DistanceLedger.for_constructed(_seed()["state"]))])
        with mock.patch("machine.planner.tighten_ledger_with_search",
                        side_effect=NoDerivation("some other premise")):
            report = search.run(rounds=1, per_round=1)
        self.assertEqual(report["sources"]["fixed"]["refused"], 1)
        self.assertNotIn("contradicted", report)

    def test_a_contradiction_at_confirmation_does_not_stay_promising(self):
        # The first search sees only a weight-9 witness; the confirmation's
        # transport then refuses, and the probe shows a weight-3 witness.
        state = _seed()["state"]
        nine = _false_ledger(5, 9)
        three = DistanceLedger(Interval(0, 3), {"X": Interval(0, 3), "Z": Interval(0, 3)})
        search = _search([_candidate(_false_ledger())], confirm={"budget": 1})
        with mock.patch("machine.planner.tighten_ledger_with_search",
                        side_effect=[(nine, {}), NoDerivation("contradicted"),
                                     (three, {})]):
            report = search.run(rounds=1, per_round=1)
        self.assertEqual(report["promising"], [])
        self.assertEqual(report["contradicted"][0]["contradiction"]["stage"], "confirm")
        self.assertEqual(state.n(), report["contradicted"][0]["n"])

    def test_the_store_records_a_contradicted_candidate(self):
        with tempfile.TemporaryDirectory() as directory:
            store = CandidateStore(os.path.join(directory, "c.jsonl"))
            _search([_candidate(_false_ledger())], store=store).run(rounds=1, per_round=1)
            (record,) = store._latest.values()
            self.assertEqual(record["status"], "contradicted")
            self.assertEqual(record["contradiction"]["stage"], "search")
            self.assertEqual(record["d_lower"], 5)

    def test_clashes_need_a_validated_witness(self):
        seed = _seed()
        witness = {"X": tuple(seed["ledger"].witnesses["X"][0]["support"])}
        clashes = witness_clashes(seed["state"], _false_ledger(), witness)
        self.assertTrue(clashes)
        self.assertTrue(all(c["witness_upper"] == 3 and c["lower"] == 5 for c in clashes))
        self.assertEqual(witness_clashes(seed["state"], seed["ledger"], witness), [])
        # A support that is not a logical validates nothing and clashes with nothing.
        self.assertEqual(witness_clashes(seed["state"], _false_ledger(), {"X": (0,)}), [])

    def test_a_deep_check_witness_below_a_lower_endpoint_counts(self):
        seed = _seed()
        support = tuple(seed["ledger"].witnesses["X"][0]["support"])
        candidate = dict(_candidate(_false_ledger(5, 9)), point=(10, 2, 9, 4),
                         d_status="upper bound")
        search = types.SimpleNamespace(
            stats={"fixed": {"deep_checked": 0, "lowered_on_deep_check": 0,
                             "refuted_on_deep_check": 0}},
            deep_verifier=lambda state, ledger, d: {"witnesses": {"X": support}},
            min_distance=2, board=BOARD, occupied=set(), deep_refuted=[],
            contradicted=[])
        status = deep_check(search, candidate, [])
        # The lighter witness is not ignored: the point drops to its weight.
        self.assertEqual(candidate["point"][2], 3)
        self.assertEqual(status, "promising")
        self.assertEqual(candidate["contradiction"]["stage"], "deep")
        self.assertEqual(search.contradicted, [candidate])



def _other(lower=2, source=FALSE_INPUT):
    """The [[31, 15, 3]] pool code with a lower endpoint from ``source``."""
    state = _seed("31-15-3-b")["state"]
    return {"source": "fixed", "state": state,
            "ledger": _false_ledger(lower, source=source),
            "provenance": {"parent": "codes/31-15-3-b.json"}}


class WithdrawalTests(unittest.TestCase):
    """A contradicted input is not used again in the same run."""

    def test_a_later_candidate_on_a_contradicted_input_loses_its_endpoint(self):
        search = _search([_candidate(_false_ledger()), _other()])
        report = search.run(rounds=2, per_round=1)
        stats = report["sources"]["fixed"]
        self.assertEqual((stats["contradicted"], stats["lower_withdrawn"]), (1, 1))
        (find,) = report["promising"]
        self.assertEqual(find["n"], 31)
        # Searched with every lower endpoint withdrawn: no d_lower, no interval.
        self.assertNotIn("d_lower", find)
        self.assertNotIn("d_interval", find)
        (group,) = report["contradicted_inputs"]
        self.assertEqual(group["input"]["source"], FALSE_INPUT)
        self.assertEqual((group["first_stage"], group["children_withdrawn"]), ("search", 1))
        (listed,) = group["candidates"]
        self.assertEqual((listed["n"], listed["other_inputs"]), (10, 0))

    def test_an_unrelated_input_is_kept(self):
        search = _search([_candidate(_false_ledger()), _other(source="another input")])
        report = search.run(rounds=2, per_round=1)
        self.assertNotIn("lower_withdrawn", report["sources"]["fixed"])
        (find,) = report["promising"]
        self.assertEqual(find["d_lower"], 2)
        self.assertEqual(report["contradicted_inputs"][0]["children_withdrawn"], 0)

    def test_an_earlier_find_on_a_contradicted_input_is_flagged(self):
        search = _search([_other(), _candidate(_false_ledger())])
        report = search.run(rounds=2, per_round=1)
        (find,) = report["promising"]
        self.assertEqual(find["d_lower"], 2)
        self.assertNotIn("d_interval", find)
        self.assertEqual(find["d_lower_contradicted_inputs"][0]["source"], FALSE_INPUT)

    def test_the_contradicted_inputs_survive_a_checkpoint(self):
        with tempfile.TemporaryDirectory() as directory:
            path = os.path.join(directory, "run.ckpt")
            first = _search([_candidate(_false_ledger())])
            log = first.run(rounds=1, per_round=1)["rounds"]
            first.save_checkpoint(path, log)
            with open(path, "rb") as fh:
                self.assertIn("contradicted_inputs", pickle.load(fh))
            second = _search([_other()])
            resumed = second.resume(path)
            report = second.run(rounds=2, per_round=1, log=resumed["log"])
            self.assertEqual(report["sources"]["fixed"]["lower_withdrawn"], 1)
            self.assertEqual(report["contradicted_inputs"][0]["children_withdrawn"], 1)


if __name__ == "__main__":
    unittest.main()
