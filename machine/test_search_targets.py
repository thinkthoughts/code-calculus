"""Goal-directed frontier search: target parsing, thresholds, screening,
aiming and ordering.

Offline, with in-memory codes and stub sources. Search control only: these
tests pin which candidates are searched, in what order, and what the
report says, never a distance.
"""

import random
import unittest

from machine.constructors import construct
from machine.discovery_sources import FactorSource
from machine.frontier_search import FrontierSearch, _beam_order
from machine.intervals import DistanceLedger
from machine.neighbourhood_source import NeighbourhoodSource, rebuild_parent
from machine.neighbourhood_source import DEFAULT_CHUNK
from machine.search_targets import (
    OFF_TARGET_SAMPLE, Target, TargetSet, headroom_order, note_off_target, parse_target,
    reach_threshold)
from machine.state import Malformed
from machine.test_frontier_search import BB72, _built, _exact_ledger, _rep_code
from machine.test_neighbourhood_source import bb72_entry, meta_entry
from machine.test_search_checkpoint import SPECS

QUICK = {"budget": 1, "max_weight": 1, "information_set_trials": 8}


class _Once:

    def __init__(self, name, candidates):
        self.name = name
        self.candidates = list(candidates)

    def propose(self, budget, *, beam, rng):
        out, self.candidates = self.candidates[:budget], self.candidates[budget:]
        for c in out:
            c["source"] = self.name
        return out


def _small(index, source="fixed"):
    state = construct(SPECS[index])["state"]
    return {"source": source, "state": state,
            "ledger": DistanceLedger.for_constructed(state), "provenance": {}}


class ParseTests(unittest.TestCase):

    def test_a_target_reads_back(self):
        target = parse_target("w<=8, n=240:320, d>=26, k>=4")
        self.assertEqual((target.n, target.k_min, target.w_max, target.d_min),
                         ((240, 320), 4, 8, 26))
        self.assertEqual(target.spec(), "n=240:320,k>=4,w<=8,d>=26")
        self.assertEqual(parse_target(target.spec()).spec(), target.spec())
        self.assertEqual(parse_target("n=72").n, (72, 72))
        self.assertEqual(parse_target("n=200:").n, (200, None))
        self.assertEqual(parse_target("n=:90,name=small").name, "small")

    def test_a_bad_target_is_refused(self):
        for text in ("n=300:200", "k<=4", "w>=8", "q=3", "n=abc", "k>=0"):
            with self.assertRaises(Malformed, msg=text):
                parse_target(text)
        with self.assertRaises(Malformed):
            TargetSet([])
        with self.assertRaises(Malformed):
            TargetSet(["n=10:20,name=a", "n=30:40,name=a"])


class ThresholdTests(unittest.TestCase):

    board = [(72, 12, 6, 6), (72, 8, 8, 6), (90, 8, 10, 6)]

    def test_the_threshold_is_the_board_or_the_floor(self):
        self.assertEqual(reach_threshold(72, 12, 6, self.board), 7)
        self.assertEqual(reach_threshold(72, 9, 6, self.board), 7)
        self.assertEqual(reach_threshold(72, 4, 6, self.board), 9)
        self.assertEqual(reach_threshold(60, 2, 6, self.board), 1)
        target = parse_target("n=60:100,k>=4,w<=6,d>=8")
        self.assertEqual(target.threshold(72, 12, 6, self.board), 8)   # floor
        self.assertEqual(target.threshold(90, 4, 6, self.board), 11)   # board

    def test_a_point_counts_against_its_easiest_target(self):
        targets = TargetSet(["n=60:80,k>=10,w<=6,name=rate",
                             "n=60:80,k>=4,w<=6,d>=10,name=distance"])
        self.assertEqual([t.name for t in targets.matching(72, 12, 6)],
                         ["rate", "distance"])
        self.assertEqual(targets.threshold(72, 12, 6, self.board), 7)
        self.assertEqual(targets.threshold(72, 4, 6, self.board), 10)
        self.assertIsNone(targets.threshold(72, 4, 7, self.board))
        self.assertEqual(targets.headroom((72, 12, 9, 6), self.board), 2)
        self.assertEqual(targets.headroom((72, 4, 9, 6), self.board), -1)
        self.assertIsNone(targets.headroom((72, 12, None, 6), self.board))
        self.assertIsNone(targets.headroom((72, 12, 9, 8), self.board))
        self.assertEqual(sorted([None, 3, -1, 0], key=headroom_order), [3, 0, -1, None])


class ScreenTests(unittest.TestCase):

    # Nothing on this board matches BB72 at d >= 5.
    board = [(72, 12, 4, 6), (18, 4, 20, 6)]

    def test_off_target_candidates_are_not_searched(self):
        candidates = [_built(BB72), _small(0)]
        search = FrontierSearch(self.board, [_Once("fixed", candidates)], confirm=False,
                                search=QUICK, targets=["n=60:80,k>=8,w<=6"])
        report = search.run(rounds=1, per_round=2)
        stats = report["sources"]["fixed"]
        self.assertEqual((stats["off_target"], stats["evaluated"], stats["promising"]),
                         (1, 1, 1))
        small = candidates[1]["state"]
        self.assertEqual(stats["off_target_points"],
                         {"n=%d k=%d w=%d" % (small.n(), small.k(), small.w()): 1})
        self.assertEqual(candidates[1]["ladder"], [])   # no stage was entered
        (target,) = report["targets"]
        self.assertEqual((target["in_target"], target["reached"]), (1, 1))
        self.assertEqual(target["best"][:2], [72, 12])
        self.assertGreaterEqual(report["promising"][0]["headroom"], 0)

    def test_a_target_floor_turns_a_find_into_below_target(self):
        search = FrontierSearch(self.board, [_Once("fixed", [_built(BB72)])],
                                confirm=False, search=QUICK,
                                targets=["n=60:80,k>=8,w<=6,d>=40"])
        report = search.run(rounds=1, per_round=1)
        self.assertEqual(report["promising"], [])
        self.assertEqual(report["sources"]["fixed"]["below_target"], 1)
        self.assertEqual(report["targets"][0]["below_target"], 1)
        self.assertEqual(report["targets"][0]["reached"], 0)

    def test_a_lowering_stage_can_put_a_find_below_target(self):
        # The gate answers d = 5: below the floor of 6, though the board
        # would still take it.
        gate = lambda state: {"passes": True, "d": 5, "tier": "upper_bound"}
        search = FrontierSearch(self.board, [_Once("fixed", [_built(BB72)])],
                                confirm=False, search=QUICK, verifier=gate,
                                targets=["n=60:80,k>=8,w<=6,d>=6"])
        report = search.run(rounds=1, per_round=1)
        self.assertEqual(report["promising"], [])
        self.assertEqual(report["sources"]["fixed"]["below_target"], 1)

    def test_without_targets_nothing_changes(self):
        def run(**kwargs):
            search = FrontierSearch(self.board, [_Once("fixed", [_built(BB72), _small(0)])],
                                    confirm=False, search=QUICK, **kwargs)
            report = search.run(rounds=1, per_round=2)
            for stats in report["sources"].values():
                stats.pop("seconds"), stats.pop("promising_per_hour")
            return report
        report = run()
        self.assertNotIn("targets", report)
        self.assertNotIn("headroom", report["promising"][0])
        self.assertNotIn("off_target", report["sources"]["fixed"])
        self.assertEqual(report, run())


class OrderTests(unittest.TestCase):

    def test_headroom_orders_the_beam_after_the_promising_flag(self):
        entries = [
            {"promising": False, "point": (72, 12, 6, 6), "headroom": 1},
            {"promising": True, "point": (72, 2, 3, 6), "headroom": -2},
            {"promising": False, "point": (72, 2, 3, 6), "headroom": 4},
            {"promising": False, "point": (72, 12, 9, 6), "headroom": None},
        ]
        order = sorted(entries, key=_beam_order)
        self.assertEqual([e["headroom"] for e in order], [-2, 4, 1, None])

    def test_without_headroom_the_order_is_by_merit(self):
        entries = [{"promising": False, "point": (72, 2, 3, 6)},
                   {"promising": False, "point": (72, 12, 6, 6)},
                   {"promising": True, "point": (72, 1, 2, 6)}]
        order = sorted(entries, key=_beam_order)
        self.assertEqual([e["point"][1] for e in order], [1, 12, 2])


class AimTests(unittest.TestCase):

    def _factors(self):
        out = []
        for dx, dz, n in ((3, 3, 3), (2, 2, 2)):
            state = _rep_code("X", n)
            out.append({"state": state, "ledger": _exact_ledger(1, n), "label": "rep%d" % n})
        state = _rep_code("Z", 3)
        out.append({"state": state, "ledger": _exact_ledger(3, 1), "label": "repZ3"})
        return out

    def test_the_factor_source_keeps_only_pairs_predicted_on_target(self):
        board = [(400, 1, 1, 1)]
        whole = FactorSource(self._factors(), board, max_n=400)
        whole_queue = whole._predictions()
        self.assertTrue(whole_queue)
        sizes = sorted({entry[1] for entry in whole_queue})
        lo = hi = sizes[-1]
        aimed = FactorSource(self._factors(), board, max_n=400)
        aimed.set_targets(TargetSet(["n=%d:%d" % (lo, hi)]))
        queue = aimed._predictions()
        self.assertTrue(queue)
        self.assertTrue(all(entry[1] == lo for entry in queue))
        self.assertEqual(aimed.off_target_pairs, len(whole_queue) - len(queue))
        diagnostics = aimed.diagnostics()
        self.assertEqual(diagnostics["off_target_pairs"], aimed.off_target_pairs)
        self.assertEqual(sum(diagnostics["off_target_points"].values()),
                         aimed.off_target_pairs)
        self.assertNotIn("n=%d " % lo, " ".join(diagnostics["off_target_points"]))
        aimed._queue = queue
        with self.assertRaises(Malformed):
            aimed.set_targets(TargetSet(["n=1:2"]))

    def test_the_neighbourhood_skips_parents_and_uses_the_target_threshold(self):
        parents = [rebuild_parent(bb72_entry(), "72-12-6")[0],
                   rebuild_parent(meta_entry(), "42-2-3")[0]]
        board = [(72, 12, 6, 6), (42, 2, 3, 5)]
        source = NeighbourhoodSource(parents, board, chunk=4000, prune=False)
        source.set_targets(TargetSet(["n=60:80,k>=10,w<=6,d>=8"]))
        self.assertEqual(source._done, {1})
        self.assertEqual(source.stats[parents[1]["family"]]["parent_off_target"], 1)
        out = source.propose(10 ** 6, beam=[], rng=random.Random(0))
        self.assertTrue(source.exhausted())
        self.assertTrue(out)
        for cand in out:
            state = cand["state"]
            self.assertEqual(state.n(), 72)
            self.assertGreaterEqual(state.k(), 10)
            self.assertLessEqual(state.w(), 6)
        stats = source.stats["bivariate-bicycle"]
        self.assertGreater(stats["off_target"], 0)
        # Where the off-target neighbours landed, at most OFF_TARGET_SAMPLE
        # distinct points plus "other", summing to the count.
        points = stats["off_target_points"]
        self.assertEqual(sum(points.values()), stats["off_target"])
        self.assertLessEqual(len(set(points) - {"other"}), OFF_TARGET_SAMPLE)
        self.assertTrue(all(key == "other" or key.startswith("n=72 ") for key in points))

    def test_the_prune_reads_the_target_floor(self):
        parent = rebuild_parent(bb72_entry(), "72-12-6")[0]
        board = [(72, 12, 2, 6)]   # a low board: the plain prune keeps neighbours
        plain = NeighbourhoodSource([parent], board, chunk=200,
                                    prune_kwargs={"schedule": [12, 48]})
        plain_out = plain.propose(50, beam=[], rng=random.Random(4))
        aimed = NeighbourhoodSource([parent], board, chunk=200,
                                    prune_kwargs={"schedule": [12, 48]})
        aimed.set_targets(TargetSet(["n=72,k>=1,d>=12"]))
        aimed_out = aimed.propose(50, beam=[], rng=random.Random(4))
        # A floor above every neighbour's distance prunes what the board kept.
        self.assertGreater(len(plain_out), len(aimed_out))
        for cand in aimed_out:
            self.assertGreaterEqual(cand["provenance"]["reach"]["d_star"], 12)



class OffTargetSampleTests(unittest.TestCase):

    def test_the_sample_keeps_the_first_points_and_counts_the_rest(self):
        points = {}
        for n in range(OFF_TARGET_SAMPLE + 3):
            note_off_target(points, 100 + n, 2, 6)
        note_off_target(points, 100, 2, 6)
        self.assertEqual(points["n=100 k=2 w=6"], 2)
        self.assertEqual(points["other"], 3)
        self.assertEqual(len(points), OFF_TARGET_SAMPLE + 1)
        self.assertEqual(sum(points.values()), OFF_TARGET_SAMPLE + 4)

    def test_the_default_chunk_is_the_campaign_setting(self):
        self.assertEqual(DEFAULT_CHUNK, 32)
        parent = rebuild_parent(bb72_entry(), "72-12-6")[0]
        self.assertEqual(NeighbourhoodSource([parent], []).chunk, 32)


if __name__ == "__main__":
    unittest.main()
