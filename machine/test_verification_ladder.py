"""The verification ladder of the frontier search.

Offline. The real evaluation runs on the [[72, 12, 6]] bivariate bicycle code
and a few toric codes with stub gates and stub deep verifiers; the deferred
deep check and the reward rule run on a stub search that replays fixed
outcomes up to the gate and then runs the real deep stage. The ladder is
search control, so these tests pin statuses, counters and records, and that
no stage ever raises a ``d`` or moves a ledger without a validated witness.
"""

import contextlib
import io
import json
import os
import random
import sys
import tempfile
import textwrap
import time
import unittest
from types import SimpleNamespace

from machine.challenge_gate import (
    challenge_deep_verifier, challenge_gate_verifier, read_deep_report)
from machine.constructors import construct
from machine.frontier_search import DEFAULT_CONFIRM, FrontierSearch
from machine.intervals import DistanceLedger
from machine.state import Malformed
from machine.test_frontier_search import BB72, _built, _Fixed
from machine.test_planner_reach import toric
from machine.verification_ladder import (
    DEEP_REFUTED, DEFERRED, LadderRecorder, deep_check, scaled_confirm)
from machine.witness_search import information_set_witness
from machine.yield_allocation import YieldAllocation

LIGHT = {"budget": 1, "max_weight": 1, "information_set_trials": 40,
         "information_set_seed": 1}
"""A confirmation small enough for a test that is not about it."""


def _gate(state, ledger):
    return {"d": ledger.full.upper, "passes": True, "tier": "stub", "failed": []}


_gate.takes_ledger = True


def _bb72(**kwargs):
    return dict(_built(BB72), source="s", **kwargs)


def _search(board, **kwargs):
    kwargs.setdefault("confirm", LIGHT)
    return FrontierSearch(board, [_Fixed("s", [])], **kwargs)


def _stages(candidate):
    return [(stage["stage"], stage["outcome"], stage["d"]) for stage in candidate["ladder"]]


# -- defaults -----------------------------------------------------------------

def _stats(rounds, proposed, duplicate, evaluated, occupied, promising):
    """A source's stats as the report writes them, keys in its order."""
    return {"rounds": rounds, "proposed": proposed, "disconnected": 0,
            "duplicate": duplicate, "refused": 0, "inadmissible": 0,
            "evaluated": evaluated, "unmeasured": 0, "below_min_distance": 0,
            "dominated": 0, "occupied": occupied, "superseded": 0,
            "lowered_on_confirm": 0, "refuted_on_confirm": 0, "rejected": 0,
            "promising": promising, "verified": promising, "refuted": 0,
            "stopped": True, "stop_reason": "proposed nothing", "dry_rounds": 1}


# The report of `_default_run(_gate)` on the commit before the ladder, keys
# in the order it was written (seconds and promising_per_hour left out).
PINNED = {
    "sources": {"small": _stats(3, 4, 1, 3, 1, 2), "bb": _stats(2, 1, 0, 1, 0, 1)},
    "rounds": [{"source": "small", "proposed": 2, "promising": 1},
               {"source": "bb", "proposed": 1, "promising": 1},
               {"source": "bb", "proposed": 0, "promising": 0},
               {"source": "small", "proposed": 2, "promising": 1},
               {"source": "small", "proposed": 0, "promising": 0}],
    "promising": [
        {"source": "small", "n": 18, "k": 2, "d": 3, "w": 4,
         "d_status": "gate passed (stub)", "provenance": {"constructor": "toric"},
         "verifier": {"d": 3, "passes": True, "tier": "stub", "failed": []}},
        {"source": "bb", "n": 72, "k": 12, "d": 6, "w": 6,
         "d_status": "gate passed (stub)", "provenance": {"constructor": "L-GROUP-ALGEBRA"},
         "verifier": {"d": 6, "passes": True, "tier": "stub", "failed": []}},
        {"source": "small", "n": 32, "k": 2, "d": 4, "w": 4,
         "d_status": "gate passed (stub)", "provenance": {"constructor": "toric"},
         "verifier": {"d": 4, "passes": True, "tier": "stub", "failed": []}}],
    "note": ("d is an upper bound from witness search unless d_status "
             "is 'verified'; a promising candidate is a prediction"),
}


def _state(state, **provenance):
    return {"state": state, "ledger": DistanceLedger.for_constructed(state),
            "provenance": provenance}


def _default_sources():
    rep3 = [[1, 1, 0], [0, 1, 1]]
    hgp = construct({"constructor": "L-HGP", "H1": rep3, "H2": rep3})["state"]
    return [_Fixed("small", [_state(toric(3), constructor="toric"),
                             _state(hgp, constructor="L-HGP"),
                             _state(toric(3), constructor="toric"),
                             _state(toric(4), constructor="toric")]),
            _Fixed("bb", [_state(construct(BB72)["state"], constructor="L-GROUP-ALGEBRA")])]


def _default_run(verifier, **kwargs):
    search = FrontierSearch([(13, 1, 3, 4), (40, 2, 4, 4)], _default_sources(),
                            verifier=verifier, seed=3, **kwargs)
    report = search.run(rounds=5, per_round=2)
    for stats in report["sources"].values():
        del stats["seconds"], stats["promising_per_hour"]
    return search, report


class DefaultTests(unittest.TestCase):

    def test_the_default_report_is_unchanged(self):
        search, report = _default_run(_gate)
        self.assertEqual(report, PINNED)
        self.assertEqual(json.dumps(report), json.dumps(PINNED))   # and key order
        # The search draws nothing itself: its generator is as it was seeded.
        self.assertEqual(search.rng.getstate(), random.Random(3).getstate())
        self.assertEqual(search.confirm, DEFAULT_CONFIRM)

    def test_without_a_verifier_too(self):
        _, report = _default_run(None)
        expected = [dict(entry, d_status="upper bound", verifier=None)
                    for entry in PINNED["promising"]]
        self.assertEqual(report["promising"], expected)
        self.assertEqual(sorted(report), ["note", "promising", "rounds", "sources"])
        self.assertEqual(sorted(report["sources"]["bb"]), sorted(PINNED["sources"]["bb"]))

    def test_candidates_carry_the_record_and_the_report_shows_it_on_request(self):
        search, report = _default_run(_gate, ladder=True)
        self.assertEqual(search.ladder_stages, ("search", "confirm", "gate"))
        for entry in report["promising"]:
            self.assertEqual([s["stage"] for s in entry["ladder"]],
                             ["search", "confirm", "gate"])
            self.assertEqual(entry["highest_stage"], "gate")
            for stage in entry["ladder"]:
                # A verifier stage also records the weight it reported.
                self.assertEqual(sorted(set(stage) - {"found"}),
                                 ["d", "outcome", "seconds", "stage", "trials"])
                self.assertEqual((stage["outcome"], stage["d"]), ("passed", entry["d"]))
        self.assertEqual([s["trials"] for s in report["promising"][0]["ladder"]],
                         [32, 2000, None])
        self.assertEqual(report["ladder"]["stages"], ["search", "confirm", "gate"])
        self.assertEqual(report["ladder"]["confirm"], "flat")
        self.assertNotIn("deep_refuted", report)
        # Apart from the added keys the report is the default one.
        for entry in report["promising"]:
            del entry["ladder"], entry["highest_stage"]
        del report["ladder"]
        self.assertEqual(report, PINNED)
        json.dumps(report)

    def test_a_stage_that_ends_a_candidate_is_recorded_with_its_status(self):
        search = _search([(70, 12, 6, 6)])
        candidate = _bb72()
        self.assertEqual(search.evaluate(candidate), "dominated")
        self.assertEqual(_stages(candidate), [("search", "dominated", 6)])
        self.assertIsNone(candidate["highest_stage"])
        duplicate = _bb72()
        self.assertEqual(search.evaluate(duplicate), "duplicate")
        self.assertEqual(duplicate["ladder"], [])

    def test_a_gate_that_does_not_answer_is_not_survived(self):
        search = _search([(1, 1, 1, 1)], verifier=lambda state: None)
        candidate = _bb72()
        self.assertEqual(search.evaluate(candidate), "promising")
        self.assertEqual(_stages(candidate)[-1], ("gate", "no answer", 6))
        self.assertEqual(candidate["highest_stage"], "confirm")
        refuting = _search([(72, 12, 5, 6)], verifier=lambda state: {"d": 5})
        candidate = _bb72()
        self.assertEqual(refuting.evaluate(candidate), "refuted")
        self.assertEqual(candidate["ladder"][-1]["found"], 5)
        self.assertEqual(_stages(candidate)[-1], ("gate", "refuted", 6))


# -- scaled confirmation ------------------------------------------------------


class ScaledConfirmTests(unittest.TestCase):

    def test_it_is_the_flat_default_at_small_sizes(self):
        self.assertEqual(scaled_confirm()(72, 12, 6, 6, [(1, 1, 1, 1)]), DEFAULT_CONFIRM)

    def test_trials_grow_with_n_and_with_the_board_threshold(self):
        confirm = scaled_confirm()

        def trials(n, board):
            return confirm(n, 8, 6, 30, board)["information_set_trials"]

        low, high = [(50, 8, 9, 6)], [(50, 8, 23, 6)]     # d* = 10 and d* = 24
        self.assertEqual(trials(100, low), 2000)
        self.assertGreater(trials(252, low), 2 * trials(100, low))
        self.assertGreater(trials(310, low), trials(252, low))
        self.assertGreater(trials(252, high), 2 * trials(252, low))
        self.assertEqual(trials(10**4, high), 80000)             # the cap
        self.assertEqual(scaled_confirm(cap=500)(252, 8, 6, 30, high)
                         ["information_set_trials"], 500)
        self.assertEqual(scaled_confirm(base=10, seed=7)(100, 8, 6, 30, low),
                         {"budget": 1, "max_weight": 1, "information_set_trials": 10,
                          "information_set_seed": 7})

    def test_the_search_asks_the_rule_per_candidate(self):
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])], confirm="scaled")
        candidate = _bb72()
        self.assertEqual(search.evaluate(candidate), "promising")
        self.assertEqual(candidate["ladder"][1]["trials"], 2000)
        self.assertTrue(search.report_ladder)
        self.assertEqual(search.report()["ladder"]["confirm"], "scaled")

        asked = []

        def rule(n, k, w, d_upper, board):
            asked.append((n, k, w, d_upper, board))
            return dict(LIGHT, information_set_trials=7)

        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])], confirm=rule)
        candidate = _bb72()
        search.evaluate(candidate)
        self.assertEqual(asked, [(72, 12, 6, 6, [(1, 1, 1, 1)])])
        self.assertEqual(candidate["ladder"][1]["trials"], 7)
        self.assertEqual(search.report()["ladder"]["confirm"], "custom")
        with self.assertRaises(Malformed):
            FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])], confirm="deeper")
        self.assertEqual(_search([(1, 1, 1, 1)], confirm=False).ladder_stages, ("search",))


# -- the deep check -----------------------------------------------------------


def _heavy_and_light(state):
    """Per sector, a lightest logical and a heavier one of the same class."""
    heavy, light = {}, {}
    for side in ("X", "Z"):
        light[side] = information_set_witness(state, side, trials=16)[0]
        row = next(r for r in state.sector_rows(side)
                   if not set(r.support) & set(light[side]))
        heavy[side] = tuple(sorted(set(light[side]) ^ set(row.support)))
    return heavy, light


class DeepCheckTests(unittest.TestCase):

    def test_a_lighter_logical_that_the_board_dominates_refutes(self):
        search = _search([(72, 12, 5, 6)], verifier=_gate,
                         deep_verifier=lambda state, ledger, d: 5)
        candidate = _bb72()
        self.assertEqual(search.evaluate(candidate), DEEP_REFUTED)
        self.assertEqual(DEEP_REFUTED, "refuted on deep check")
        stats = search.stats["s"]
        self.assertEqual((stats["deep_checked"], stats["refuted_on_deep_check"],
                          stats["lowered_on_deep_check"], stats["promising"]), (1, 1, 0, 0))
        self.assertEqual(candidate["d_status"], "refuted by deep check")
        self.assertEqual(candidate["point"], (72, 12, 5, 6))
        self.assertEqual(candidate["deep_distance"], 5)
        # A number without a witness changes no ledger.
        self.assertEqual(candidate["d_upper"], 6)
        self.assertEqual(candidate["ledger"].full.upper, 6)
        self.assertEqual(_stages(candidate)[-1], ("deep", DEEP_REFUTED, 5))
        self.assertEqual(candidate["highest_stage"], "gate")
        self.assertEqual(search.deep_refuted, [candidate])
        report = search.report()
        self.assertEqual(report["promising"], [])
        self.assertEqual([(c["d"], c["found"]) for c in report["deep_refuted"]], [(5, 5)])
        self.assertEqual(report["sources"]["s"]["refuted_on_deep_check"], 1)
        json.dumps(report)

    def test_a_lowered_point_that_still_qualifies_stays_promising(self):
        search = _search([(1, 1, 1, 1)], verifier=_gate,
                         deep_verifier=lambda state, ledger, d: {"d": 5, "trials": 77})
        candidate = _bb72()
        self.assertEqual(search.evaluate(candidate), "promising")
        self.assertEqual(candidate["point"], (72, 12, 5, 6))
        self.assertEqual(candidate["d_status"],
                         "lowered by deep check (no witness in ledger)")
        self.assertEqual(candidate["ledger"].full.upper, 6)
        stats = search.stats["s"]
        self.assertEqual((stats["lowered_on_deep_check"], stats["refuted_on_deep_check"],
                          stats["promising"]), (1, 0, 1))
        self.assertEqual(_stages(candidate)[-1], ("deep", "lowered", 5))
        self.assertEqual(candidate["ladder"][-1]["trials"], 77)
        self.assertEqual(candidate["highest_stage"], "deep")
        search._record_find(candidate)
        entry = search.report()["promising"][0]
        self.assertEqual((entry["d"], entry["highest_stage"], entry["deep_checked"]),
                         (5, "deep", True))
        self.assertEqual(entry["deep"], {"d": 5, "trials": 77})

    def test_an_answer_above_the_witness_raises_nothing(self):
        for answer in (9, 6, {"d": 9}):
            search = _search([(1, 1, 1, 1)], deep_verifier=lambda state, ledger, d: answer)
            candidate = _bb72()
            self.assertEqual(search.evaluate(candidate), "promising")
            self.assertEqual((candidate["point"][2], candidate["d_upper"]), (6, 6))
            self.assertEqual(candidate["d_status"], "upper bound")
            self.assertEqual(_stages(candidate)[-1], ("deep", "passed", 6))
            self.assertEqual(search.stats["s"]["lowered_on_deep_check"], 0)

    def test_no_answer_is_not_survival(self):
        for answer in (None, {"d": None, "witnesses": {}}):
            search = _search([(1, 1, 1, 1)], deep_verifier=lambda state, ledger, d: answer)
            candidate = _bb72()
            self.assertEqual(search.evaluate(candidate), "promising")
            self.assertEqual(_stages(candidate)[-1], ("deep", "no answer", 6))
            self.assertEqual(candidate["highest_stage"], "confirm")
            self.assertEqual(search.stats["s"]["deep_checked"], 1)

    def test_a_validated_witness_lowers_the_ledger_through_the_transport(self):
        seen = []
        state = construct(BB72)["state"]
        heavy, light = _heavy_and_light(state)

        def deep(state, ledger, d):
            seen.append(d)
            return {"d": 6, "witnesses": light}

        deep.trials = 123
        # The search itself finds nothing lighter than the heavy witnesses.
        weak = {"budget": 1, "max_weight": 1, "information_set_trials": 0}
        search = _search([(1, 1, 1, 1)], search=weak, confirm=False, deep_verifier=deep)
        candidate = _bb72()
        candidate["ledger"] = candidate["ledger"].propagate(
            {"op": "C-SKIP"}, state, observations=heavy)
        claimed = candidate["ledger"].full.upper
        lower = candidate["ledger"].full.lower
        self.assertGreater(claimed, 6)
        self.assertEqual(search.evaluate(candidate), "promising")
        self.assertEqual(seen, [claimed])
        self.assertEqual(candidate["point"], (72, 12, 6, 6))
        self.assertEqual(candidate["d_status"], "lowered by deep check")
        self.assertEqual((candidate["d_upper"], candidate["ledger"].full.upper), (6, 6))
        self.assertEqual(candidate["ledger"].full.lower, lower)   # never raised
        self.assertEqual(candidate["ladder"][-1]["trials"], 123)
        self.assertEqual(search.ladder_stages, ("search", "deep"))

    def test_a_witness_the_transport_refuses_never_reaches_the_ledger(self):
        state = construct(BB72)["state"]
        _, light = _heavy_and_light(state)
        stabilizer = tuple(state.sector_rows("X")[0].support)   # not a logical
        answer = {"d": 4, "witnesses": {"X": stabilizer, "Z": light["Z"]}}
        search = _search([(1, 1, 1, 1)], deep_verifier=lambda state, ledger, d: answer)
        candidate = _bb72()
        self.assertEqual(search.evaluate(candidate), "promising")
        # The number is recorded and lowers the point; the ledger keeps the
        # weight of its own validated witnesses.
        self.assertEqual(candidate["point"][2], 4)
        self.assertEqual(candidate["deep_distance"], 4)
        self.assertEqual(candidate["ledger"].full.upper, 6)
        self.assertEqual(candidate["d_status"],
                         "lowered by deep check (no witness in ledger)")

    def test_deep_mode_is_checked_and_inline_is_the_default(self):
        with self.assertRaises(Malformed):
            _search([(1, 1, 1, 1)], deep_mode="later")
        search = _search([(1, 1, 1, 1)], deep_verifier=lambda state, ledger, d: d)
        self.assertEqual(search.deep_mode, "inline")
        self.assertEqual(search.ladder_stages, ("search", "confirm", "deep"))
        self.assertEqual(search.rng.getstate(), random.Random(0).getstate())
        # Without a deep verifier there is nothing to run later.
        self.assertEqual(_search([(1, 1, 1, 1)]).deep_check_pending(), [])


# -- deadlines in the ladder ----------------------------------------------------


def _toric3_candidate():
    return dict(_state(toric(3), constructor="toric"), source="s")


def _expiring_deep(fast):
    """A deep verifier that sleeps until its deadline and expires, unless
    ``fast["on"]`` (then it answers the claimed ``d`` at once)."""

    def deep(state, ledger, d, deadline=None):
        if fast["on"]:
            return d
        time.sleep(max(0.0, deadline - time.monotonic()))
        raise TimeoutError("slow deep check")

    deep.takes_deadline = True
    return deep


class DeadlineTests(unittest.TestCase):
    def test_a_slow_deep_verifier_defers_without_counting_the_check(self):
        fast = {"on": False}
        search = _search([(1, 1, 1, 1)], verifier=_gate,
                         deep_verifier=_expiring_deep(fast))
        candidate = _toric3_candidate()
        started = time.monotonic()
        status = search.evaluate(candidate, deadline=started + 1.5)
        elapsed = time.monotonic() - started
        self.assertEqual(status, DEFERRED)
        self.assertEqual(DEFERRED, "deferred")
        self.assertLess(elapsed, 6.5)          # deadline plus generous slack
        self.assertEqual(candidate["pending_stage"], "deep")
        self.assertEqual(search.deadline_pending, [candidate])
        self.assertFalse(candidate.get("deep_checked"))
        stats = search.stats["s"]
        self.assertEqual((stats["verified"], stats["deep_checked"],
                          stats["promising"]), (1, 0, 0))

        fast["on"] = True
        records = search.evaluate_pending()
        self.assertEqual(records, [{"source": "s", "stage": "deep",
                                    "status": "promising"}])
        self.assertTrue(candidate["deep_checked"])
        self.assertEqual((stats["deep_checked"], stats["promising"]), (1, 1))

    def test_deep_check_pending_stops_at_a_deadline(self):
        fast = {"on": False}
        search = _search([(1, 1, 1, 1)], verifier=_gate,
                         deep_verifier=_expiring_deep(fast), deep_mode="deferred")
        candidate = _toric3_candidate()
        self.assertEqual(search.evaluate(candidate), "promising")
        search._record_find(candidate)
        self.assertEqual(search.deep_check_pending(deadline=0.0), [])
        self.assertEqual(search.found, [candidate])

        changes = search.deep_check_pending(deadline=time.monotonic() + 1.0)
        self.assertEqual([c["status"] for c in changes], [DEFERRED])
        self.assertEqual(search.found, [candidate])
        self.assertFalse(candidate.get("deep_checked"))
        self.assertEqual(search.stats["s"]["deep_checked"], 0)

        fast["on"] = True
        changes = search.deep_check_pending()
        self.assertEqual([c["status"] for c in changes], ["promising"])
        self.assertTrue(candidate["deep_checked"])
        self.assertEqual(search.stats["s"]["deep_checked"], 1)


# -- deferred deep checks and the reward --------------------------------------

BOARD = [(100, 50, 10, 6)]


def _point(index, d):
    """Points that never dominate one another, whatever their ``d``; the
    board dominates one exactly when ``d <= 10``."""
    return (100 + index, 4 + index, d, 6)


class _Replay(FrontierSearch):
    """Replays ``candidate["point"]`` as a gate-passed evaluation, then runs
    the real deep stage. A candidate's ``state`` is its name."""

    def _evaluate(self, candidate, ladder, deadline=None):
        stats = self.stats[candidate["source"]]
        stats["evaluated"] += 1
        ladder.enter("search")
        candidate.update({"d_upper": candidate["point"][2], "d_status": "upper bound",
                          "digest": candidate["state"]})
        if self.verifier is not None:
            ladder.enter("gate")
            stats["verified"] += 1
            candidate["verifier"] = self.verifier(candidate)
        if self.deep_verifier is not None and self.deep_mode == "inline":
            ladder.enter("deep")
            found = [c["point"] for c in self.found]
            if deep_check(self, candidate, found, deadline=deadline) == DEEP_REFUTED:
                return DEEP_REFUTED
        stats["promising"] += 1
        return "promising"


class _Named:
    """Hands out candidates ``(name, point)`` in order, one per call."""

    def __init__(self, name, items):
        self.name = name
        self.items = list(items)

    def propose(self, budget, *, beam, rng):
        out, self.items = self.items[:budget], self.items[budget:]
        return [{"source": self.name, "state": name, "ledger": None, "point": point,
                 "provenance": {"constructor": self.name}} for name, point in out]


def _passing(candidate):
    return {"passes": True, "d": candidate["point"][2], "tier": "stub"}


def _answers(table):
    def deep(state, ledger, d):
        return table.get(state, d)
    return deep


def _two_sources():
    # "hollow" claims more and is refuted by the deep check every time;
    # "solid" claims less and survives.
    hollow = _Named("hollow", [("h%d" % i, _point(i, 14)) for i in range(4)])
    solid = _Named("solid", [("s%d" % i, _point(10 + i, 12)) for i in range(4)])
    return [hollow, solid], {"h%d" % i: 9 for i in range(4)}


def _replay(mode, allocation, *, rounds=12, table=None, sources=None):
    default_sources, default_table = _two_sources()
    search = _Replay(BOARD, sources or default_sources, verifier=_passing, patience=10**6,
                     beam=16, deep_verifier=_answers(default_table if table is None else table),
                     deep_mode=mode, allocation=allocation)
    report = search.run(rounds=rounds, per_round=1)
    return search, report


def _arms(policy):
    return {arm["source"]: arm for arm in policy.report()["arms"]}


class DeferredTests(unittest.TestCase):

    def test_deferred_finds_are_revised_when_the_check_runs(self):
        search, report = _replay("deferred", None)
        self.assertEqual(len(search.found), 8)
        self.assertEqual(report["ladder"]["deep_pending"], 8)
        self.assertEqual(report["ladder"]["deep_mode"], "deferred")
        self.assertEqual(search.stats["hollow"]["deep_checked"], 0)
        self.assertEqual(search.stats["hollow"]["promising"], 4)
        self.assertTrue(all(entry["promising"] for entry in search.beam))

        first = search.deep_check_pending(limit=3)
        self.assertEqual(len(first), 3)
        self.assertEqual(search.report()["ladder"]["deep_pending"], 5)
        changes = first + search.deep_check_pending()
        self.assertEqual(len(changes), 8)
        self.assertEqual(search.deep_check_pending(), [])

        refuted = [c for c in changes if c["status"] == DEEP_REFUTED]
        self.assertEqual([(c["source"], c["d_before"], c["d"], c["found"], c["outcome"])
                          for c in refuted], [("hollow", 14, 9, 9, DEEP_REFUTED)] * 4)
        self.assertEqual({c["outcome"] for c in changes if c["status"] == "promising"},
                         {"passed"})
        self.assertEqual({c["source"] for c in search.found}, {"solid"})
        self.assertEqual([c["state"] for c in search.deep_refuted],
                         ["h0", "h1", "h2", "h3"])
        hollow, solid = search.stats["hollow"], search.stats["solid"]
        self.assertEqual((hollow["promising"], hollow["refuted_on_deep_check"],
                          hollow["deep_checked"]), (0, 4, 4))
        self.assertEqual((solid["promising"], solid["refuted_on_deep_check"],
                          solid["deep_checked"]), (4, 0, 4))
        flags = {entry["label"]: (entry["promising"], entry["point"][2])
                 for entry in search.beam}
        self.assertEqual(flags["h0"], (False, 9))
        self.assertEqual(flags["s0"], (True, 12))
        # Refuted states sort behind the finds that stand.
        self.assertEqual([e["promising"] for e in search.beam], [True] * 4 + [False] * 4)
        report = search.report()
        self.assertEqual(len(report["promising"]), 4)
        self.assertEqual(len(report["deep_refuted"]), 4)
        for entry in report["promising"]:
            self.assertEqual([s["stage"] for s in entry["ladder"]],
                             ["search", "gate", "deep"])
            self.assertEqual(entry["highest_stage"], "deep")
        json.dumps(report)

    def test_deferred_ends_where_inline_does(self):
        inline, _ = _replay("inline", None)
        deferred, _ = _replay("deferred", None)
        deferred.deep_check_pending()
        self.assertEqual([c["state"] for c in inline.found],
                         [c["state"] for c in deferred.found])
        for name in ("hollow", "solid"):
            for key in ("promising", "deep_checked", "refuted_on_deep_check"):
                self.assertEqual(inline.stats[name][key], deferred.stats[name][key])

    def test_a_find_displaced_by_a_refuted_one_returns(self):
        source = _Named("s", [("a", (100, 5, 12, 6)), ("b", (100, 5, 14, 6))])
        search, _ = _replay("deferred", None, sources=[source], table={"b": 9})
        # "b" displaced "a" from the frontier of finds.
        self.assertEqual([c["state"] for c in search.found], ["b"])
        self.assertEqual(search.stats["s"]["promising"], 2)
        changes = search.deep_check_pending()
        self.assertEqual([(c["status"], c["restored"]) for c in changes],
                         [(DEEP_REFUTED, [[100, 5, 12, 6]]), ("promising", [])])
        self.assertEqual([c["state"] for c in search.found], ["a"])
        self.assertTrue(search.found[0]["deep_checked"])
        self.assertEqual(search.evicted, [])
        self.assertEqual(search.stats["s"]["promising"], 1)

    def test_a_lowered_find_keeps_what_it_still_dominates(self):
        source = _Named("s", [("a", (100, 5, 12, 6)), ("b", (100, 5, 14, 6))])
        search, _ = _replay("deferred", None, sources=[source], table={"b": 13})
        changes = search.deep_check_pending()
        self.assertEqual([(c["status"], c["outcome"], c["d"], c["restored"])
                          for c in changes], [("promising", "lowered", 13, [])])
        self.assertEqual([c["point"] for c in search.found], [(100, 5, 13, 6)])
        self.assertEqual([(a["state"], b["state"]) for a, b in search.evicted],
                         [("b", "a")])
        # Lowered below what it displaced, "b" stays a prediction at the
        # lower d, and "a" returns and takes its place on the frontier.
        source = _Named("s", [("a", (100, 5, 12, 6)), ("b", (100, 5, 14, 6))])
        search, _ = _replay("deferred", None, sources=[source], table={"b": 11})
        changes = search.deep_check_pending()
        self.assertEqual([(c["status"], c["outcome"], c["restored"]) for c in changes],
                         [("promising", "lowered", [[100, 5, 12, 6]]),
                          ("promising", "passed", [])])
        self.assertEqual([c["state"] for c in search.found], ["a"])
        self.assertEqual([(a["state"], b["state"]) for a, b in search.evicted],
                         [("a", "b")])


class RewardTests(unittest.TestCase):

    def test_inline_rewards_only_what_survived_the_deep_check(self):
        policy = YieldAllocation(reward="deepest")
        _replay("inline", policy)
        arms = _arms(policy)
        hollow, solid = arms["hollow"], arms["solid"]
        self.assertEqual((hollow["pulls"], hollow["gate_passed"], hollow["advanced"]),
                         (4, 0, 0))
        self.assertEqual((hollow["deep_checked"], hollow["deep_survived"],
                          hollow["revoked"]), (4, 0, 0))
        self.assertEqual((solid["advanced"], solid["deep_checked"],
                          solid["deep_survived"], solid["deep_survival_rate"]),
                         (4, 4, 4, 1.0))
        self.assertEqual(policy.report()["reward_rule"], "deepest")

    def test_a_deferred_refutation_takes_the_reward_back(self):
        policy = YieldAllocation(reward="deepest")
        search, _ = _replay("deferred", policy)
        before = _arms(policy)
        # Until the deep check runs, the gate pass is what there is.
        self.assertEqual((before["hollow"]["advanced"], before["hollow"]["deep_checked"]),
                         (4, 0))
        search.deep_check_pending()
        arms = _arms(policy)
        hollow, solid = arms["hollow"], arms["solid"]
        self.assertEqual((hollow["advanced"], hollow["revoked"], hollow["deep_checked"],
                          hollow["deep_survived"]), (0, 4, 4, 0))
        self.assertEqual((solid["advanced"], solid["revoked"], solid["deep_checked"],
                          solid["deep_survived"]), (4, 0, 4, 4))
        self.assertEqual(hollow["advance_rate"], 0.0)
        # The same counts as when the check ran inline.
        inline = YieldAllocation(reward="deepest")
        _replay("inline", inline)
        for name in ("hollow", "solid"):
            for key in ("pulls", "advanced", "deep_checked", "deep_survived"):
                self.assertEqual(arms[name][key], _arms(inline)[name][key])
        self.assertEqual(policy._awaiting, {})

    def test_lowered_but_advancing_keeps_its_reward_and_silence_loses_it(self):
        source = _Named("s", [("low", _point(0, 14)), ("mute", _point(1, 14)),
                              ("tie", _point(2, 14))])
        policy = YieldAllocation(reward="deepest")
        search, _ = _replay("deferred", policy, sources=[source],
                            table={"low": 12, "mute": None, "tie": 10})
        self.assertEqual(_arms(policy)["s"]["advanced"], 3)
        changes = search.deep_check_pending()
        self.assertEqual([c["outcome"] for c in changes],
                         ["lowered", "no answer", DEEP_REFUTED])
        arm = _arms(policy)["s"]
        self.assertEqual((arm["advanced"], arm["revoked"], arm["deep_checked"],
                          arm["deep_survived"]), (1, 2, 3, 1))

    def test_the_default_reward_follows_the_deep_verifier(self):
        # With a deep verifier the default resolves to "deepest": a find the
        # deep check refutes is not counted as a success.
        for mode in ("inline", "deferred"):
            policy = YieldAllocation()
            self.assertIsNone(policy.reward)
            search, _ = _replay(mode, policy)
            self.assertEqual(policy.reward, "deepest")
            search.deep_check_pending()
            explicit = YieldAllocation(reward="deepest")
            search, _ = _replay(mode, explicit)
            search.deep_check_pending()
            self.assertEqual(policy.report(), explicit.report())
            self.assertEqual(_arms(policy)["hollow"]["advanced"], 0)
        # Without one it resolves to the gate rule.
        policy = YieldAllocation()
        self.assertEqual(policy.resolve_reward(SimpleNamespace(deep_verifier=None)),
                         "gate")
        # An explicit rule is kept.
        policy = YieldAllocation(reward="gate")
        self.assertEqual(policy.resolve_reward(SimpleNamespace(deep_verifier=object())),
                         "gate")

    def test_the_gate_rule_is_unchanged(self):
        with self.assertRaises(ValueError):
            YieldAllocation(reward="deeper")
        policy = YieldAllocation(reward="gate")
        search, _ = _replay("deferred", policy)
        before = policy.report()
        search.deep_check_pending()
        self.assertEqual(policy.report(), before)
        self.assertNotIn("reward_rule", before)
        self.assertEqual(sorted(before["arms"][0]),
                         ["advance_rate", "advanced", "family", "gate_pass_rate",
                          "gate_passed", "gated", "gated_advance_rate", "move",
                          "proposed", "pulls", "source"])
        self.assertEqual(_arms(policy)["hollow"]["advanced"], 4)

    def test_deterministic(self):
        def run():
            policy = YieldAllocation(reward="deepest")
            search, report = _replay("deferred", policy)
            changes = search.deep_check_pending()
            report = search.report(report["rounds"])
            for stats in report["sources"].values():
                del stats["seconds"], stats["promising_per_hour"]
            for entry in report["promising"] + report["deep_refuted"]:
                for stage in entry["ladder"]:
                    del stage["seconds"]
            return json.dumps([report, changes], sort_keys=True)
        self.assertEqual(run(), run())


# -- the record and the challenge adapter -------------------------------------


class RecorderTests(unittest.TestCase):

    def test_stages_close_in_order_and_time_is_measured(self):
        ticks = iter(range(100))
        candidate = {"point": (10, 1, 5, 4)}
        ladder = LadderRecorder(candidate, clock=lambda: next(ticks))
        ladder.enter("search", trials=3)
        ladder.enter("confirm", trials=9)
        candidate["point"] = (10, 1, 4, 4)
        ladder.finish("promising")
        self.assertEqual(candidate["ladder"], [
            {"stage": "search", "outcome": "passed", "d": 5, "trials": 3, "seconds": 1},
            {"stage": "confirm", "outcome": "lowered", "d": 4, "trials": 9, "seconds": 1}])
        self.assertEqual(candidate["highest_stage"], "confirm")
        again = LadderRecorder(candidate, resume=True, clock=lambda: next(ticks))
        again.enter("deep")
        candidate["deep_distance"] = 3
        again.finish(DEEP_REFUTED)
        self.assertEqual(len(candidate["ladder"]), 3)
        self.assertEqual(candidate["ladder"][-1]["found"], 3)
        self.assertEqual(candidate["highest_stage"], "confirm")
        LadderRecorder(candidate)
        self.assertEqual((candidate["ladder"], candidate["highest_stage"]), ([], None))


_FAKE_ESTIMATE = '''
try:
    import gf2_fast as _fast
except ImportError:
    _fast = None


def estimate(doc, trials=20000, seed=0, fast_trials=400000, **kwargs):
    assert fast_trials > trials
    if seed == 1:
        return {"d_heuristic": 4, "verdict": "corroborated", "trials": fast_trials,
                "sides": {"X": {"lightest_found": 4}, "Z": {"lightest_found": 4}}}
    return {"d_heuristic": 3, "verdict": "refuted", "trials": fast_trials,
            "sides": {"X": {"lightest_found": 3, "witness": [0, 1, 2]},
                      "Z": {"lightest_found": 4}}}
'''


_FAKE_CERTIFY = '''
import json, os

def certify(doc, trials=200000, seed=0):
    claimed = int(doc["distance"]["d"])
    assert sorted(doc["checks"]) == ["X", "Z"] and doc["n"] == 72
    lighter = sorted(doc["checks"]["X"][0])[:claimed - 2]
    return {"claimed_d": claimed, "d_heuristic": claimed - 2, "verdict": "refuted",
            "seed": seed, "methods": {
                "ris": {"d": claimed - 1, "verdict": "refuted", "trials": trials + seed,
                        "sides": {"X": {"lightest_found": claimed - 1,
                                        "witness": list(range(claimed - 1))},
                                  "Z": {"lightest_found": claimed + 3}}},
                "syndrome_decoder": {"d": claimed - 2, "verdict": "refuted",
                                     "trials": 1, "sides": {
                                         "X": {"lightest_found": claimed - 2,
                                               "witness": lighter}}}}}
'''


_CHECKOUT = os.environ.get("QLDPC_CHALLENGE_DIR")


class ChallengeDeepVerifierTests(unittest.TestCase):

    def test_reads_the_certify_result(self):
        state = construct(BB72)["state"]
        labels = list(state.Q)
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "verify"))
            with open(os.path.join(root, "verify", "heuristic_certify.py"), "w") as fh:
                fh.write(textwrap.dedent(_FAKE_CERTIFY))
            verify = challenge_deep_verifier(root, trials=40, seed=2)
            self.assertEqual(verify.trials, 40)
            answer = verify(state, DistanceLedger.for_constructed(state), 6)
            self.assertEqual(os.listdir(os.path.join(root, "verify")),
                             ["heuristic_certify.py"])     # nothing written there
            with open(os.path.join(root, "verify", "heuristic_certify.py"), "w") as fh:
                fh.write("def certify(doc, trials, seed):\n    raise RuntimeError\n")
            self.assertIsNone(verify(state, None, 6))
        self.assertEqual((answer["d"], answer["verdict"], answer["trials"]),
                         (4, "refuted", 42))
        self.assertEqual(answer["methods"], {
            "ris": {"d": 5, "verdict": "refuted"},
            "syndrome_decoder": {"d": 4, "verdict": "refuted"}})
        # The lightest support per sector, in the state's own labels.
        first_row = sorted(labels.index(q) for q in state.sector_rows("X")[0].support)
        self.assertEqual(answer["witnesses"], {"X": tuple(labels[i] for i in first_row[:4])})
        with self.assertRaises(FileNotFoundError):
            challenge_deep_verifier("/nonexistent", trials=1)

    def test_the_accelerated_engine_runs_estimate_and_needs_the_extension(self):
        state = toric(3)
        labels = list(state.Q)
        with tempfile.TemporaryDirectory() as root:
            directory = os.path.join(root, "verify")
            os.makedirs(directory)
            with open(os.path.join(directory, "heuristic_distance.py"), "w") as fh:
                fh.write(textwrap.dedent(_FAKE_ESTIMATE))
            with self.assertRaises(FileNotFoundError) as missing:  # no built extension
                challenge_deep_verifier(root, trials=50000, engine="accelerated")
            self.assertIn(sys.executable, str(missing.exception))
            wrong_abi = os.path.join(directory, "gf2_fast.cpython-399-x86_64-linux-gnu.so")
            open(wrong_abi, "w").close()
            with self.assertRaises(FileNotFoundError):      # wrong-interpreter extension
                challenge_deep_verifier(root, trials=50000, engine="accelerated")
            os.remove(wrong_abi)
            open(os.path.join(directory, "gf2_fast.py"), "w").close()
            with self.assertRaises(Malformed):              # below the python budget
                challenge_deep_verifier(root, trials=20000, engine="accelerated")
            with self.assertRaises(Malformed):
                challenge_deep_verifier(root, trials=50000, engine="fast")
            verify = challenge_deep_verifier(root, trials=50000, engine="accelerated")
            self.assertEqual((verify.trials, verify.engine), (50000, "accelerated"))
            answer = verify(state, DistanceLedger.for_constructed(state), 4)
            no_witness_verify = challenge_deep_verifier(
                root, trials=50000, seed=1, engine="accelerated")
            no_witness = no_witness_verify(state, DistanceLedger.for_constructed(state), 4)
            self.assertEqual(sorted(os.listdir(directory)),
                             ["gf2_fast.py", "heuristic_distance.py"])
        self.assertEqual((answer["d"], answer["verdict"], answer["trials"]), (3, "refuted", 50000))
        self.assertEqual(answer["witnesses"], {"X": tuple(labels[:3])})
        self.assertEqual((no_witness["d"], no_witness["verdict"]), (4, "corroborated"))
        self.assertEqual(no_witness["witnesses"], {})       # no side improved, no witness

    def test_a_report_without_methods_is_no_distance(self):
        self.assertEqual(read_deep_report({"verdict": "inconclusive"}, []),
                         {"d": None, "verdict": "inconclusive", "witnesses": {},
                          "trials": None, "methods": {}})

    def test_in_the_search_an_unvalidated_number_only_lowers_the_point(self):
        # The fake script's supports are not logicals, so the transport
        # refuses them and only the number is recorded.
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "verify"))
            with open(os.path.join(root, "verify", "heuristic_certify.py"), "w") as fh:
                fh.write(textwrap.dedent(_FAKE_CERTIFY))
            search = _search([(72, 12, 5, 6)],
                             deep_verifier=challenge_deep_verifier(root, trials=40))
            candidate = _bb72()
            self.assertEqual(search.evaluate(candidate), DEEP_REFUTED)
        self.assertEqual(candidate["ledger"].full.upper, 6)
        self.assertEqual(candidate["ladder"][-1]["trials"], 40)
        self.assertEqual(candidate["ladder"][-1]["found"], 4)

    @unittest.skipUnless(_CHECKOUT and os.path.isfile(
        os.path.join(_CHECKOUT, "verify", "heuristic_certify.py")),
        "set QLDPC_CHALLENGE_DIR to a qldpc-challenge checkout")
    def test_the_challenge_script_corroborates_the_bb72_distance(self):
        try:
            import numpy  # noqa: F401  (the challenge's search needs it)
        except ImportError:
            self.skipTest("numpy is not installed")
        verify = challenge_deep_verifier(_CHECKOUT, trials=60)
        search = _search([(1, 1, 1, 1)], deep_verifier=verify)
        candidate = _bb72()
        self.assertEqual(search.evaluate(candidate), "promising")
        self.assertEqual(candidate["deep"]["d"], 6)
        self.assertEqual(candidate["point"][2], 6)
        self.assertEqual(_stages(candidate)[-1], ("deep", "passed", 6))
        # Its witnesses are logicals: the transport took them.
        for support in candidate["deep"]["witnesses"].values():
            self.assertGreaterEqual(len(support), 6)


_FAKE_GATE = '''
import json, sys
BASE_MAX_N = 700
MAX_N = 1000
EXT_MAX_CHECK_WEIGHT = 8
EXT_MAX_D = 40
MAX_CHECK_WEIGHT = 32
if __name__ == "__main__":
    doc = json.load(open(sys.argv[1]))
    print(json.dumps({"ok": True, "checks": [], "earned_distance": {
        "d": {"value": doc["distance"]["d"], "tier": "upper_bound"}}}))
'''

_ECHO_CERTIFY = '''
def certify(doc, trials=200000, seed=0):
    d = int(doc["distance"]["d"])
    return {"verdict": "corroborated", "methods": {"ris": {
        "d": d, "verdict": "corroborated", "trials": trials, "sides": {}}}}
'''


_SLOW_GATE = '''
import time
time.sleep(60)
'''

_SLOW_CERTIFY = '''
import time


def certify(doc, trials=200000, seed=0):
    time.sleep(60)
'''


class DeadlineSubprocessTests(unittest.TestCase):
    """The challenge verifiers thread a round deadline to their subprocess
    timeout: with a script that sleeps far past it (and construction
    timeouts of 900s / none), the round still returns near the deadline."""

    def test_the_gate_deadline_bounds_its_subprocess(self):
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "verify"))
            with open(os.path.join(root, "verify", "qldpc_verify.py"), "w") as fh:
                fh.write(textwrap.dedent(_SLOW_GATE))
            gate = challenge_gate_verifier(root, timeout=900)
            self.assertTrue(gate.takes_deadline)
            candidate = _toric3_candidate()
            search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [candidate])],
                                    confirm=LIGHT, verifier=gate)
            started = time.monotonic()
            record = search.step(1, deadline=started + 2.0)
            elapsed = time.monotonic() - started
        self.assertGreaterEqual(elapsed, 1.5)
        self.assertLess(elapsed, 7.0)
        self.assertEqual(candidate["pending_stage"], "gate")
        self.assertEqual(candidate["status"], "deferred")
        self.assertEqual(record["deferred"], 1)
        self.assertGreaterEqual(record["stage_seconds"]["gate"], 1.0)
        self.assertEqual(search.stats["s"]["verified"], 0)

    def test_the_deep_deadline_bounds_its_subprocess(self):
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "verify"))
            for name, body in (("qldpc_verify.py", _FAKE_GATE),
                               ("heuristic_certify.py", _SLOW_CERTIFY)):
                with open(os.path.join(root, "verify", name), "w") as fh:
                    fh.write(textwrap.dedent(body))
            deep = challenge_deep_verifier(root, trials=40)
            self.assertTrue(deep.takes_deadline)
            candidate = _toric3_candidate()
            search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [candidate])],
                                    confirm=LIGHT,
                                    verifier=challenge_gate_verifier(root),
                                    deep_verifier=deep)
            started = time.monotonic()
            record = search.step(1, deadline=started + 2.5)
            elapsed = time.monotonic() - started
        self.assertGreaterEqual(elapsed, 2.0)
        self.assertLess(elapsed, 7.5)
        self.assertEqual(candidate["pending_stage"], "deep")
        self.assertEqual(record["deferred"], 1)
        self.assertFalse(candidate.get("deep_checked"))
        self.assertEqual((search.stats["s"]["verified"],
                          search.stats["s"]["deep_checked"]), (1, 0))


class RunScriptTests(unittest.TestCase):
    """`machine/experiments/frontier_search_run.py` with the ladder flags, on
    a one-entry board and a stand-in checkout whose scripts pass everything."""

    def _run(self, root, *flags):
        from machine.experiments import frontier_search_run
        out = os.path.join(root, "report.json")
        with contextlib.redirect_stderr(io.StringIO()):
            frontier_search_run.main([
                "--board", os.path.join(root, "codes"), "--sources", "unary",
                "--parents", "18-2-3", "--rounds", "2", "--per-round", "4",
                "--output", out, *flags])
        with open(out) as fh:
            return json.load(fh)

    def test_the_flags_configure_the_ladder(self):
        from machine.challenge_gate import candidate_document
        from machine.planner import tighten_ledger_with_search
        state = toric(3)
        ledger, _ = tighten_ledger_with_search(
            state, DistanceLedger.for_constructed(state), budget=8, max_weight=1,
            information_set_trials=8)
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "verify"))
            os.makedirs(os.path.join(root, "codes"))
            for name, body in (("qldpc_verify.py", _FAKE_GATE),
                               ("heuristic_certify.py", _ECHO_CERTIFY)):
                with open(os.path.join(root, "verify", name), "w") as fh:
                    fh.write(textwrap.dedent(body))
            with open(os.path.join(root, "codes", "18-2-3.json"), "w") as fh:
                json.dump(candidate_document(state, ledger), fh)
            plain = self._run(root, "--gate", root)
            report = self._run(root, "--gate", root, "--confirm", "scaled",
                               "--deep-trials", "7", "--deep-mode", "deferred",
                               "--allocation", "yield")
            with self.assertRaises(SystemExit):
                self._run(root, "--deep-trials", "7")
        self.assertNotIn("ladder", plain)
        self.assertNotIn("ladder", plain["promising"][0])
        self.assertEqual(report["ladder"]["stages"], ["search", "confirm", "gate", "deep"])
        self.assertEqual((report["ladder"]["confirm"], report["ladder"]["deep_mode"],
                          report["ladder"]["deep_pending"]), ("scaled", "deferred", 0))
        self.assertEqual(report["allocation"]["reward_rule"], "deepest")
        self.assertTrue(report["promising"])
        self.assertEqual(len(report["deep_revisions"]), len(report["promising"]))
        for entry, plain_entry in zip(report["promising"], plain["promising"]):
            self.assertEqual(entry["highest_stage"], "deep")
            self.assertEqual(entry["ladder"][-1]["trials"], 7)
            # The ladder changes no find here: the same points as without it.
            self.assertEqual([entry[key] for key in "nkdw"],
                             [plain_entry[key] for key in "nkdw"])


if __name__ == "__main__":
    unittest.main()
