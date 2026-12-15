"""Multi-step lineage in the frontier search: lineage records, the depth
cap, neighbourhood adoption of finds, and factor-library growth.

Offline, with in-memory codes and stub sources. Search control only: these
tests pin which states the search builds on and what it records about how
it reached them.
"""

import collections
import os
import random
import tempfile
import unittest

from machine.candidate_store import CandidateStore
from machine.discovery_sources import FactorSource
from machine.frontier_search import FrontierSearch
from machine.intervals import DistanceLedger
from machine.neighbourhood_source import NeighbourhoodSource, rebuild_parent
from machine.search_lineage import Lineage, depth, parent_labels
from machine.state import Malformed
from machine.test_frontier_search import BB72, _built, _exact_ledger, _rep_code
from machine.test_neighbourhood_source import bb72_entry
from machine.constructors import construct
from machine.test_search_checkpoint import SPECS, _timeless

QUICK = {"budget": 1, "max_weight": 1, "information_set_trials": 8}
LOW_BOARD = [(72, 12, 2, 6)]   # BB72's one-move neighbours mostly clear it


def _small(index):
    state = construct(SPECS[index])["state"]
    return {"source": "fixed", "state": state,
            "ledger": DistanceLedger.for_constructed(state), "provenance": {}}


class _Chain:
    """Proposes, from the best kept state, the next code of a fixed list,
    naming that state as the parent: a stand-in for a beam-reading move."""

    def __init__(self, codes, name="chain"):
        self.name = name
        self.codes = list(codes)

    def propose(self, budget, *, beam, rng):
        if not self.codes or not beam:
            return []
        state = self.codes.pop(0)
        return [{"source": self.name, "state": state,
                 "ledger": DistanceLedger.for_constructed(state),
                 "provenance": {"operation": "test-move", "parent": beam[0]["label"]}}]


class LabelTests(unittest.TestCase):

    def test_parent_labels_read_every_form(self):
        self.assertEqual(parent_labels({"parent": "a", "cover_of": "b"}), ["a", "b"])
        self.assertEqual(parent_labels({"factors": ("f", None, "g")}), ["f", "g"])
        self.assertEqual(parent_labels({"parent": "a", "factors": ["a", "c"]}), ["a", "c"])
        self.assertEqual(parent_labels(None), [])

    def test_the_deepest_known_parent_is_followed(self):
        lineage = Lineage()
        lineage.add_root("seed")
        shallow = {"root": "seed", "steps": [{"move": "x"}]}
        deep = {"root": "seed", "steps": [{"move": "x"}, {"move": "y"}]}
        lineage.keep("p", shallow)
        lineage.keep("q", deep)
        candidate = dict(_built(BB72, "factor"),
                         provenance={"constructor": "A-PRODUCT", "factors": ("p", "q")})
        record = lineage.of(candidate)
        self.assertEqual(record["root"], "seed")
        self.assertEqual(depth(record), 3)
        self.assertEqual(record["steps"][-1]["parents"], ["p", "q"])
        self.assertEqual(record["steps"][-1]["move"], "A-PRODUCT")
        unknown = lineage.of(dict(candidate, provenance={"factors": ("u", "v")}))
        self.assertEqual((unknown["root"], depth(unknown)), (["u", "v"], 1))


class EngineTests(unittest.TestCase):

    board = [(72, 12, 4, 6), (40, 4, 30, 6)]

    def _search(self, **kwargs):
        seed = _built(BB72)
        seed["label"] = "seed"
        codes = [_small(i)["state"] for i in range(4)]
        return FrontierSearch(self.board, [_Chain(codes)], parents=[seed], confirm=False,
                              search=QUICK, patience=10 ** 6, beam=1, **kwargs)

    def test_each_move_extends_the_lineage_of_the_state_it_read(self):
        search = self._search(lineage=True)
        seen = []
        evaluate = search.evaluate
        search.evaluate = lambda c: (seen.append(c), evaluate(c))[1]
        search.run(rounds=4, per_round=1)
        self.assertEqual([c["lineage"]["root"] for c in seen], ["seed"] * 4)
        # The beam holds one state, the latest kept: each move reads it.
        depths = [depth(c["lineage"]) for c in seen]
        self.assertEqual(depths[0], 1)
        self.assertEqual(depths, sorted(depths))
        kept = [c for c in seen if c["status"] in ("promising", "dominated", "occupied")]
        self.assertTrue(kept)
        for candidate in seen:
            steps = candidate["lineage"]["steps"]
            self.assertEqual(steps[-1]["move"], "test-move")
            self.assertEqual(steps[-1]["n"], candidate["state"].n())

    def test_the_depth_cap_screens_before_the_search(self):
        search = self._search(lineage=True, max_depth=1)
        seen = []
        evaluate = search.evaluate
        search.evaluate = lambda c: (seen.append(c), evaluate(c))[1]
        report = search.run(rounds=4, per_round=1)
        deep = [c for c in seen if depth(c["lineage"]) > 1]
        self.assertTrue(deep)
        self.assertTrue(all(c["status"] == "too deep" and c["ladder"] == [] for c in deep))
        self.assertEqual(report["sources"]["chain"]["too_deep"], len(deep))

    def test_a_find_reports_its_lineage_and_the_store_keeps_it(self):
        with tempfile.TemporaryDirectory() as directory:
            store = CandidateStore(os.path.join(directory, "c.jsonl"))
            seed = _built(BB72)
            seed["label"] = "seed"
            board = [(18, 2, 2, 6)]   # the small code is a find here
            search = FrontierSearch(board, [_Chain([_small(0)["state"]])], parents=[seed],
                                    confirm=False, search=QUICK, lineage=True, store=store)
            report = search.run(rounds=1, per_round=1)
            (find,) = report["promising"]
            self.assertEqual((find["depth"], find["lineage"]["root"]), (1, "seed"))
            (record,) = store.finds()
            self.assertEqual(record["lineage"], find["lineage"])

    def test_without_lineage_nothing_changes(self):
        report = self._search().run(rounds=2, per_round=1)
        self.assertTrue(all("lineage" not in p and "depth" not in p
                            for p in report["promising"]))
        with self.assertRaises(Malformed):
            self._search(max_depth=2)


def _neighbourhood_search(**kwargs):
    parent = rebuild_parent(bb72_entry(), "72-12-6")[0]
    source = NeighbourhoodSource([parent], LOW_BOARD, chunk=64, adopt_finds=True,
                                 max_adopted=2, prune_kwargs={"schedule": [12]})
    return FrontierSearch(LOW_BOARD, [source], confirm=False, search=QUICK,
                          patience=10 ** 6, seed=1, lineage=True, **kwargs)


class AdoptionTests(unittest.TestCase):

    def test_a_find_becomes_a_parent_and_its_neighbours_are_two_moves_deep(self):
        search = _neighbourhood_search()
        seen = []
        evaluate = search.evaluate
        search.evaluate = lambda c: (seen.append(c), evaluate(c))[1]
        search.run(rounds=20, per_round=4)
        source = search.sources["neighbourhood"]
        self.assertTrue(1 <= len(source._adopted) <= 2)
        self.assertEqual(len(source.parents), 1 + len(source._adopted))
        adopted = {label for label, *_ in source._adopted}
        by_depth = collections.Counter(depth(c["lineage"]) for c in seen)
        self.assertGreater(by_depth[2], 0)
        for candidate in seen:
            if depth(candidate["lineage"]) == 2:
                self.assertIn(candidate["provenance"]["parent"], adopted)
                self.assertEqual(candidate["lineage"]["root"], "codes/72-12-6.json")
                self.assertEqual(candidate["provenance"]["parent_family"],
                                 "bivariate-bicycle")
        self.assertEqual(source.report()["adopted"], len(source._adopted))

    def test_a_resumed_run_with_adoptions_equals_an_uninterrupted_one(self):
        with tempfile.TemporaryDirectory() as directory:
            path = os.path.join(directory, "run.ckpt")
            straight = _neighbourhood_search().run(rounds=16, per_round=4)
            first = _neighbourhood_search()
            first.run(rounds=8, per_round=4, checkpoint=path)
            self.assertTrue(first.sources["neighbourhood"]._adopted)
            second = _neighbourhood_search()
            resumed = second.resume(path)
            report = second.run(rounds=8, per_round=4, log=resumed["log"])
            self.assertEqual(_timeless(report), _timeless(straight))
            self.assertEqual(len(second.sources["neighbourhood"].parents),
                             len(first.sources["neighbourhood"].parents)
                             + len(second.sources["neighbourhood"]._adopted)
                             - len(first.sources["neighbourhood"]._adopted))

    def test_made_holds_only_what_adoption_could_still_read(self):
        # Unbounded adoption, so `_made` is never cleared wholesale: only the
        # beam filter bounds it.
        search = _neighbourhood_search()
        source = search.sources["neighbourhood"]
        source.max_adopted = None
        sizes = []
        propose = source.propose

        def watched(budget, *, beam=None, **kwargs):
            out = propose(budget, beam=beam, **kwargs)
            labels = {entry.get("label") for entry in beam}
            fresh = len(out)
            self.assertLessEqual(len(source._made), len(labels) + fresh)
            sizes.append(len(source.checkpoint_state()["made"]))
            return out

        source.propose = watched
        search.run(rounds=30, per_round=4)
        self.assertEqual(len(sizes), 30)
        self.assertLessEqual(max(sizes), search.beam_size + 4)
        # The remembered labels are this call's neighbours or still in the beam.
        in_beam = {entry.get("label") for entry in search.beam}
        stale = set(source._made) - in_beam
        self.assertLessEqual(len(stale), 4)

    def test_made_is_cleared_once_adoption_is_full(self):
        search = _neighbourhood_search()
        source = search.sources["neighbourhood"]
        source.max_adopted = 1
        search.run(rounds=20, per_round=4)
        self.assertEqual(len(source._adopted), 1)
        self.assertEqual(source.checkpoint_state()["made"], {})


class GrowTests(unittest.TestCase):

    def _factors(self):
        return [{"state": _rep_code("X", 3), "ledger": _exact_ledger(1, 3), "label": "rep3"},
                {"state": _rep_code("Z", 3), "ledger": _exact_ledger(3, 1), "label": "repZ3"}]

    def test_promising_small_finds_join_the_library(self):
        board = [(1000, 1, 1, 1)]
        source = FactorSource(self._factors(), board, max_n=400, grow=True, grow_max_n=20)
        source.propose(0, beam=[], rng=random.Random(0))
        before = len(source._queue)
        small = _small(0)
        beam = [
            {"state": small["state"], "ledger": _exact_ledger(2, 2), "label": "find1",
             "promising": True, "point": (18, 4, 2, 6)},
            {"state": _small(1)["state"], "ledger": _exact_ledger(2, 2), "label": "kept",
             "promising": False, "point": (18, 4, 2, 6)},
            {"state": _built(BB72)["state"], "ledger": _exact_ledger(6, 6),
             "label": "big", "promising": True, "point": (72, 12, 6, 6)},
        ]
        source.propose(0, beam=beam, rng=random.Random(0))
        self.assertEqual([f["label"] for f in source.factors], ["rep3", "repZ3", "find1"])
        self.assertGreater(len(source._queue), before)
        self.assertTrue(any(2 in (entry[2], entry[3]) for entry in source._queue))
        self.assertEqual(source._queue, sorted(source._queue))
        # Offered again, nothing is added twice.
        size = len(source._queue)
        source.propose(0, beam=beam, rng=random.Random(0))
        self.assertEqual((len(source.factors), len(source._queue)), (3, size))

    def test_without_grow_the_library_is_fixed(self):
        source = FactorSource(self._factors(), [(1000, 1, 1, 1)], max_n=400)
        beam = [{"state": _small(0)["state"], "ledger": _exact_ledger(2, 2),
                 "label": "find1", "promising": True, "point": (18, 4, 2, 6)}]
        source.propose(0, beam=beam, rng=random.Random(0))
        self.assertEqual(len(source.factors), 2)


if __name__ == "__main__":
    unittest.main()
