"""Long runs of the frontier search: checkpoints, time caps, the candidate
store and the refine mode.

Offline, with small in-memory parents and stub sources. These tests pin
search control: a resumed run equals an uninterrupted one, a time cap loses
no neighbour and stops no source, and the store holds what was evaluated.
"""

import json
import os
import random
import tempfile
import unittest
from unittest import mock

from machine import neighbourhood_source
from machine.candidate_store import CandidateStore
from machine.constructors import construct
from machine.frontier_search import FrontierSearch, refine_search
from machine.intervals import DistanceLedger
from machine.neighbourhood_source import NeighbourhoodSource, rebuild_parent
from machine.search_checkpoint import CheckpointMismatch, search_signature
from machine.state import Malformed
from machine.test_frontier_search import BB72, _Fixed, _built
from machine.test_neighbourhood_source import bb72_entry, meta_entry
from machine.test_planner_reach import toric
from machine.yield_allocation import YieldAllocation

QUICK = {"budget": 1, "max_weight": 1, "information_set_trials": 8}
BOARD = [(72, 12, 6, 6), (72, 8, 8, 6), (42, 2, 3, 5)]

# Small connected two-block codes with k = 4, built by index.
SPECS = [{"constructor": "L-GROUP-ALGEBRA", "group": list(group), "a": a, "b": b}
         for group, a, b in (
             ((3, 3), [(0, 0), (0, 2), (1, 1)], [(0, 0), (2, 2), (1, 1)]),
             ((3, 3), [(0, 0), (0, 1), (1, 1)], [(0, 0), (1, 1), (2, 2)]),
             ((4, 3), [(0, 0), (3, 2), (2, 1)], [(0, 0), (1, 1), (0, 2)]),
             ((4, 3), [(0, 0), (2, 2), (0, 1)], [(0, 0), (2, 1), (3, 2)]),
             ((5, 3), [(0, 0), (1, 1), (1, 2)], [(0, 0), (1, 2), (3, 1)]),
             ((5, 3), [(0, 0), (4, 2), (0, 1)], [(0, 0), (2, 2), (1, 1)]),
         )]


class _Indexed:
    """Builds ``SPECS`` in order; its position is one declared attribute."""

    checkpoint_attrs = ("position",)

    def __init__(self, name="indexed"):
        self.name = name
        self.position = 0

    def propose(self, budget, *, beam, rng):
        out = []
        while self.position < len(SPECS) and len(out) < budget:
            spec = SPECS[self.position]
            self.position += 1
            state = construct(spec)["state"]
            if state.k() < 1:
                continue
            out.append({"source": self.name, "state": state,
                        "ledger": DistanceLedger.for_constructed(state),
                        "provenance": {"constructor": "L-GROUP-ALGEBRA", "spec": spec}})
        return out

    def exhausted(self):
        return self.position >= len(SPECS)


class _Undeclared(_Indexed):
    """The same source without a declared position: it starts over."""

    checkpoint_attrs = None

    def __init__(self):
        super().__init__("undeclared")


class _Once:
    """Hands out fixed candidates once."""

    def __init__(self, name, candidates):
        self.name = name
        self.candidates = list(candidates)

    def propose(self, budget, *, beam, rng):
        out, self.candidates = self.candidates[:budget], self.candidates[budget:]
        return out


def _parents():
    return [rebuild_parent(bb72_entry(), "72-12-6")[0],
            rebuild_parent(meta_entry(), "42-2-3")[0]]


def _neighbourhood_search(**kwargs):
    source = NeighbourhoodSource(_parents(), BOARD, chunk=24,
                                 prune_kwargs={"schedule": [12]})
    return FrontierSearch(BOARD, [source, _Indexed()], confirm=False, search=QUICK,
                          patience=10 ** 6, seed=3, **kwargs)


def _timeless(report):
    """A report without its wall-clock fields."""
    out = json.loads(json.dumps(report, default=str))
    for stats in out["sources"].values():
        stats.pop("seconds")
        stats.pop("promising_per_hour")
        stats.pop("stage_seconds", None)  # wall-clock, like seconds
    for entry in out.get("promising", ()):
        for stage in entry.get("ladder") or ():
            stage.pop("seconds", None)
    return out


class CheckpointTests(unittest.TestCase):

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        self.path = os.path.join(self.dir.name, "search.ckpt")

    def _resumed_equals_straight(self, **kwargs):
        straight = _neighbourhood_search(**{k: v() for k, v in kwargs.items()})
        expected = straight.run(rounds=8, per_round=3)
        first = _neighbourhood_search(**{k: v() for k, v in kwargs.items()})
        first.run(rounds=4, per_round=3, checkpoint=self.path)
        # A new process: everything is rebuilt, then restored from the file.
        second = _neighbourhood_search(**{k: v() for k, v in kwargs.items()})
        resumed = second.resume(self.path)
        self.assertEqual(len(resumed["log"]), 4)
        self.assertEqual(resumed["restarted_sources"], [])
        report = second.run(rounds=4, per_round=3, log=resumed["log"])
        self.assertEqual(_timeless(report), _timeless(expected))
        self.assertEqual(second.seen, straight.seen)
        self.assertEqual(second.rng.getstate(), straight.rng.getstate())
        return report

    def test_a_resumed_run_equals_an_uninterrupted_one(self):
        report = self._resumed_equals_straight()
        self.assertEqual(len(report["rounds"]), 8)
        self.assertGreater(report["sources"]["neighbourhood"]["evaluated"], 0)

    def test_the_allocation_policy_is_restored(self):
        report = self._resumed_equals_straight(allocation=YieldAllocation)
        self.assertTrue(report["allocation"]["arms"])

    def test_the_checkpoint_is_rewritten_whole(self):
        search = _neighbourhood_search()
        search.run(rounds=2, per_round=2, checkpoint=self.path)
        self.assertEqual(os.listdir(self.dir.name), ["search.ckpt"])

    def test_a_search_built_differently_is_refused(self):
        _neighbourhood_search().run(rounds=1, per_round=2, checkpoint=self.path)
        source = NeighbourhoodSource(_parents(), BOARD, chunk=24)
        other_board = FrontierSearch(BOARD + [(90, 8, 10, 6)], [source, _Indexed()],
                                     confirm=False, search=QUICK, seed=3)
        with self.assertRaises(CheckpointMismatch) as caught:
            other_board.resume(self.path)
        self.assertIn("board", str(caught.exception))
        other_sources = FrontierSearch(BOARD, [_Indexed()], confirm=False, search=QUICK)
        with self.assertRaises(CheckpointMismatch):
            other_sources.resume(self.path)

    def test_a_source_with_a_different_parent_set_is_refused(self):
        _neighbourhood_search().run(rounds=1, per_round=2, checkpoint=self.path)
        source = NeighbourhoodSource(_parents()[:1], BOARD, chunk=24)
        search = FrontierSearch(BOARD, [source, _Indexed()], confirm=False,
                                search=QUICK, seed=3)
        with self.assertRaises(Malformed):
            search.resume(self.path)

    def test_a_source_without_a_position_starts_over_as_duplicates(self):
        first = FrontierSearch(BOARD, [_Undeclared()], confirm=False, search=QUICK,
                               patience=10 ** 6)
        first.run(rounds=1, per_round=3, checkpoint=self.path)
        evaluated = first.stats["undeclared"]["evaluated"]
        second = FrontierSearch(BOARD, [_Undeclared()], confirm=False, search=QUICK,
                                patience=10 ** 6)
        resumed = second.resume(self.path)
        self.assertEqual(resumed["restarted_sources"], ["undeclared"])
        second.run(rounds=1, per_round=3, log=resumed["log"])
        stats = second.stats["undeclared"]
        # The source proposed its first codes again; none was evaluated twice.
        self.assertEqual(stats["evaluated"], evaluated)
        self.assertEqual(stats["duplicate"], stats["proposed"] - 3)
        self.assertGreater(stats["duplicate"], 0)

    def test_the_signature_is_stable_across_instances(self):
        self.assertEqual(search_signature(_neighbourhood_search()),
                         search_signature(_neighbourhood_search()))

    def test_a_patience_stopped_source_resumes_under_a_larger_patience(self):
        def build(patience):
            # The same candidate three times: promising, then duplicates
            # (dry rounds that keep proposing, so patience is the stop).
            src = _Fixed("good", [_built(BB72), _built(BB72), _built(BB72)])
            return FrontierSearch([(13, 1, 3, 4)], [src],
                                  patience=patience, confirm=False, search=QUICK, seed=3)

        first = build(1)
        first.step(1)
        first.step(1)  # a duplicate: dry_rounds=1 stops it at patience=1
        stats = first.stats["good"]
        self.assertTrue(stats["stopped"])
        self.assertEqual(stats["stop_reason"], "patience")
        first.save_checkpoint(self.path)

        resumed = build(100)
        resumed.resume(self.path)
        stats = resumed.stats["good"]
        self.assertFalse(stats["stopped"])
        self.assertIsNone(stats["stop_reason"])
        self.assertEqual(stats["dry_rounds"], 1)
        self.assertIsNotNone(resumed.step(1))

        same = build(1)
        same.resume(self.path)
        self.assertTrue(same.stats["good"]["stopped"])
        self.assertIsNone(same.step(1))

    def test_rebind_across_a_moved_board_drops_dominated_finds(self):
        def build(board):
            return FrontierSearch(board, [_Fixed("good", [_built(BB72)])],
                                  patience=10, confirm=False, search=QUICK, seed=3)

        first = build([(13, 1, 3, 4)])
        first.run(rounds=1, per_round=1, checkpoint=self.path)
        self.assertEqual(len(first.found), 1)

        moved_board = [(72, 12, 7, 6)]  # dominates the [[72,12,6]] find
        with self.assertRaises(CheckpointMismatch):
            build(moved_board).resume(self.path)

        rebound = build(moved_board)
        result = rebound.resume(self.path, rebind=True)
        self.assertEqual(result["rebound"]["dropped"]["found"], 1)
        self.assertEqual(rebound.found, [])
        self.assertEqual(rebound.stats["good"]["proposed"], 1)
        self.assertIsNotNone(rebound.step(1))
        self.assertEqual(rebound.report()["rebound"]["dropped"]["found"], 1)

    def test_the_signature_distinguishes_witness_backends(self):
        def backend_a(state, side, *, trials, seed, stop_at):
            return None, 0

        backend_a.name = "backend-a"

        def backend_b(state, side, *, trials, seed, stop_at):
            return None, 0

        backend_b.name = "backend-b"
        sig_a = search_signature(_neighbourhood_search(witness_backend=backend_a))
        sig_b = search_signature(_neighbourhood_search(witness_backend=backend_b))
        sig_none = search_signature(_neighbourhood_search())
        self.assertNotEqual(sig_a, sig_b)
        self.assertNotEqual(sig_a, sig_none)
        self.assertEqual(sig_a["witness_backend"], "backend-a")


class _FakeClock:
    """A clock that advances one unit each time it is read."""

    def __init__(self):
        self.now = 0

    def monotonic(self):
        self.now += 1
        return self.now


def _handed_out(candidates):
    return [(tuple(c["provenance"]["presentation"]["a"]),
             tuple(c["provenance"]["presentation"]["b"])) for c in candidates]


class TimeCapTests(unittest.TestCase):

    def _source(self):
        return NeighbourhoodSource(_parents()[:1], BOARD, chunk=40, prune=False)

    def test_a_deadline_loses_no_neighbour(self):
        whole = self._source()
        expected = _handed_out(whole.propose(10 ** 6, beam=[], rng=random.Random(1)))
        self.assertTrue(whole.exhausted())
        capped = self._source()
        got = []
        rng = random.Random(1)
        with mock.patch.object(neighbourhood_source, "time", _FakeClock()) as clock:
            calls = 0
            while not capped.exhausted():
                calls += 1
                # Each call is cut off a few neighbours in, mid-chunk.
                out = capped.propose(10 ** 6, beam=[], rng=rng, deadline=clock.now + 9)
                got.extend(_handed_out(out))
                self.assertTrue(capped.timed_out or capped.exhausted())
        self.assertGreater(calls, 3)
        self.assertEqual(sorted(map(repr, got)), sorted(map(repr, expected)))
        self.assertEqual(capped.stats["bivariate-bicycle"]["enumerated"],
                         whole.stats["bivariate-bicycle"]["enumerated"])

    def test_a_round_cut_short_does_not_stop_the_source(self):
        search = FrontierSearch(BOARD, [self._source()], confirm=False, search=QUICK,
                                patience=1)
        record = search.step(4, deadline=0.0)   # already past
        self.assertEqual({k: record[k] for k in ("source", "proposed", "promising",
                                                 "timed_out", "deferred")},
                         {"source": "neighbourhood", "proposed": 0,
                          "promising": 0, "timed_out": True, "deferred": 0})
        self.assertEqual(record["stage_seconds"]["propose"], 0.0)
        self.assertGreaterEqual(record["stage_seconds"]["search"], 0)
        stats = search.stats["neighbourhood"]
        self.assertFalse(stats["stopped"])
        self.assertEqual(stats["dry_rounds"], 0)
        self.assertEqual(stats["timed_out_rounds"], 1)
        # The same source, uncapped, proposes on the next round.
        self.assertGreater(search.step(4)["proposed"], 0)

    def test_run_stops_when_its_time_is_up(self):
        search = FrontierSearch(BOARD, [self._source()], confirm=False, search=QUICK)
        report = search.run(rounds=None, per_round=4, seconds=0)
        self.assertEqual(report["rounds"], [])
        with self.assertRaises(Malformed):
            search.run(rounds=None, per_round=4)

    def test_a_default_run_reports_no_new_key(self):
        search = FrontierSearch(BOARD, [_Indexed()], confirm=False, search=QUICK)
        report = search.run(rounds=2, per_round=2)
        self.assertNotIn("store", report)
        self.assertTrue(all(set(r) == {"source", "proposed", "promising"}
                            for r in report["rounds"]))
        self.assertNotIn("timed_out_rounds", report["sources"]["indexed"])


class StoreTests(unittest.TestCase):

    # Nothing here dominates BB72 at d >= 5; the small codes are dominated.
    board = [(72, 12, 4, 6), (18, 4, 20, 6)]

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        self.path = os.path.join(self.dir.name, "candidates.jsonl")

    def _search(self, store, **kwargs):
        sources = [_Once("fixed", [_built(BB72, "fixed")]), _Indexed()]
        return FrontierSearch(self.board, sources, confirm=False, search=QUICK,
                              patience=10 ** 6, store=store, **kwargs)

    def test_every_evaluated_candidate_is_stored(self):
        store = CandidateStore(self.path, run="one")
        search = self._search(store)
        report = search.run(rounds=4, per_round=3)
        evaluated = sum(s["evaluated"] for s in search.stats.values())
        self.assertEqual(len(store), evaluated)
        self.assertEqual(report["store"]["candidates"], evaluated)
        self.assertEqual(sum(report["store"]["by_status"].values()), evaluated)
        finds = store.finds()
        self.assertEqual([(f["n"], f["k"]) for f in finds], [(72, 12)])
        document = CandidateStore.document(finds[0])
        self.assertEqual(document["distance"]["d"], finds[0]["d"])
        qubits = {q for rows in document["checks"].values() for row in rows for q in row}
        self.assertEqual(qubits, set(range(72)))
        self.assertEqual(sum(len(rows) for rows in document["checks"].values()), 72 - 12)
        with self.assertRaises(KeyError):
            CandidateStore.document(next(r for r in store._latest.values()
                                         if r["status"] != "promising"))

    def test_the_file_is_the_store(self):
        store = CandidateStore(self.path)
        self._search(store).run(rounds=4, per_round=3)
        with open(self.path, "a") as fh:
            fh.write('{"digest": "cut off mid-wr')   # a killed writer
        again = CandidateStore(self.path)
        self.assertEqual(again.digests(), store.digests())
        self.assertEqual(again.skipped_lines, 1)
        self.assertEqual(again.finds(), store.finds())

    def test_a_record_after_a_cut_line_starts_a_new_line(self):
        state = _built(BB72, "fixed")["state"]
        CandidateStore(self.path).record({"digest": "a", "state": state}, "dominated")
        with open(self.path, "a") as fh:
            fh.write('{"digest": "cut off mid-wr')   # a killed writer
        CandidateStore(self.path).record({"digest": "b", "state": state}, "dominated")
        again = CandidateStore(self.path)
        self.assertEqual(again.digests(), {"a", "b"})
        self.assertEqual(again.skipped_lines, 1)

    def test_skip_stored_survives_a_resume(self):
        checkpoint = os.path.join(self.dir.name, "search.ckpt")
        # A checkpoint written before the store held anything.
        self._search(None).save_checkpoint(checkpoint, [])
        self._search(CandidateStore(self.path)).run(rounds=4, per_round=3)
        store = CandidateStore(self.path)
        stored = len(store)
        search = self._search(store, skip_stored=True)
        search.resume(checkpoint)
        self.assertLessEqual(store.digests(), search.seen)
        search.run(rounds=4, per_round=3)
        self.assertEqual(sum(s["evaluated"] for s in search.stats.values()), 0)
        self.assertEqual(sum(s["duplicate"] for s in search.stats.values()), stored)

    def test_a_later_run_skips_what_is_stored(self):
        self._search(CandidateStore(self.path)).run(rounds=4, per_round=3)
        store = CandidateStore(self.path)
        stored = len(store)
        search = self._search(store, skip_stored=True)
        search.run(rounds=4, per_round=3)
        self.assertEqual(sum(s["evaluated"] for s in search.stats.values()), 0)
        self.assertEqual(sum(s["duplicate"] for s in search.stats.values()), stored)
        self.assertEqual(len(store), stored)
        # Without skip_stored the same store does not hide anything.
        fresh = self._search(CandidateStore(self.path))
        fresh.run(rounds=4, per_round=3)
        self.assertEqual(sum(s["evaluated"] for s in fresh.stats.values()), stored)

    def test_a_deferred_deep_check_revises_the_stored_find(self):
        store = CandidateStore(self.path)
        search = self._search(store, deep_verifier=lambda state, ledger, d: {"d": 2},
                              deep_mode="deferred")
        search.run(rounds=4, per_round=3)
        digest = store.finds()[0]["digest"]
        changes = search.deep_check_pending()
        self.assertEqual([c["status"] for c in changes], ["refuted on deep check"])
        self.assertEqual(store.finds(), [])
        record = store.get(digest)
        self.assertEqual(record["status"], "refuted on deep check")
        self.assertTrue(record["revision"])
        self.assertEqual(record["d"], 2)
        self.assertEqual(CandidateStore(self.path).get(digest), record)


class RefineTests(unittest.TestCase):

    def test_refine_is_the_engine_on_one_code_with_unary_moves(self):
        state = toric(3)
        parent = {"state": state, "ledger": DistanceLedger.for_constructed(state)}
        search = refine_search([(18, 2, 3, 4)], parent, search=QUICK, confirm=False,
                               patience=10 ** 6, seed=1)
        self.assertEqual(list(search.sources), ["unary"])
        self.assertEqual(search.beam_size, 1)
        report = search.run(rounds=2, per_round=6)
        self.assertEqual(len(search.beam), 1)
        self.assertGreater(report["sources"]["unary"]["proposed"], 0)


if __name__ == "__main__":
    unittest.main()
