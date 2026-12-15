"""Candidate sources and the frontier search.

Offline: the boards are small lists of ``(n, k, d, w)`` points. The search
is search control, so these tests pin its bookkeeping (screens, statuses,
source choice, stopping) and that ``d`` stays an upper bound unless a
verifier answers.
"""

import json
import random
import time
import unittest

from machine.compositional_pool import predict_concat_params, predict_product_params
from machine.constructors import construct
from machine.discovery_sources import FactorSource, TwoBlockSource, UnarySource
from machine.frontier_search import FrontierSearch, state_fingerprint
from machine.intervals import DistanceLedger
from machine.intervals import Interval
from machine.priced_calculus import Malformed
from machine.state import CodeState, Row
from machine.symplectic_calculus import SymplecticRow, SymplecticState
from machine.test_planner_reach import toric
from machine.witness_search import information_set_witness

# The [[72, 12, 6]] bivariate bicycle code.
BB72 = {"constructor": "L-GROUP-ALGEBRA", "group": [6, 6],
        "a": [(3, 0), (0, 1), (0, 2)], "b": [(0, 3), (1, 0), (2, 0)]}


def _built(spec, source="test"):
    state = construct(spec)["state"]
    return {"source": source, "state": state,
            "ledger": DistanceLedger.for_constructed(state), "provenance": {}}


class _Fixed:
    """A source that hands out a fixed list once."""

    def __init__(self, name, candidates):
        self.name = name
        self.candidates = list(candidates)

    def propose(self, budget, *, beam, rng):
        out, self.candidates = self.candidates[:budget], self.candidates[budget:]
        for c in out:
            c["source"] = self.name
        return out


def _rep_code(sector, n=3):
    """The repetition code of length ``n`` with checks in one sector."""
    rows = tuple(Row(("a" if sector == "X" else "b") + str(i + 1), sector, (i, i + 1))
                 for i in range(n - 1))
    return CodeState(tuple(range(n)), rows, frozenset(r.id for r in rows))


def _toric_candidate(side=3, source="s"):
    state = toric(side)
    return {"source": source, "state": state,
            "ledger": DistanceLedger.for_constructed(state), "provenance": {}}


def _exact_ledger(dx, dz):
    return DistanceLedger(Interval(min(dx, dz), min(dx, dz)),
                          {"X": Interval(dx, dx), "Z": Interval(dz, dz)})


class SectorPredictionTests(unittest.TestCase):
    """Predictions bound each sector, not the product of full distances."""

    def test_unbalanced_factors_are_not_underestimated(self):
        from machine.oracle import exact_distances
        from machine.constructors import css_tensor_product
        a, b = _rep_code("Z"), _rep_code("X")          # (d_X, d_Z) = (3, 1), (1, 3)
        la, lb = _exact_ledger(3, 1), _exact_ledger(1, 3)
        child, _ = css_tensor_product(a, b)
        exact = exact_distances(child)["d"]
        self.assertEqual(exact, 3)
        self.assertEqual(predict_product_params(a, la, b, lb)[2], 3)
        self.assertGreaterEqual(predict_concat_params(a, la, b, lb)[2], 3)

    def test_no_sector_endpoint_predicts_nothing(self):
        a = _rep_code("Z")
        unknown = DistanceLedger.for_constructed(a)
        self.assertIsNone(predict_product_params(a, unknown, a, unknown)[2])

    def test_equivalent_factors_are_kept_once(self):
        a = _rep_code("Z")
        relabeled = CodeState((0, 1, 2), (Row("b1", "Z", (0, 2)), Row("b2", "Z", (1, 2))),
                              frozenset({"b1", "b2"}))
        factors = [{"state": a, "ledger": _exact_ledger(3, 1), "label": "a"},
                   {"state": relabeled, "ledger": _exact_ledger(3, 1), "label": "b"}]
        source = FactorSource(factors, [(1000, 1, 1, 99)])
        self.assertEqual([f["label"] for f in source.factors], ["a"])


class FingerprintTests(unittest.TestCase):
    """`state_fingerprint` on both sorts."""

    def _css(self):
        return CodeState((0, 1, 2),
                         (Row("a1", "X", (0, 1)), Row("b1", "Z", (1, 2))),
                         frozenset(("a1", "b1")))

    def _sym(self):
        return SymplecticState(
            (0, 1, 2, 3, 4),
            (SymplecticRow("a1", (0, 3), (1, 2)),
             SymplecticRow("a2", (1, 4), (2, 3)),
             SymplecticRow("a3", (0, 2), (3, 4)),
             SymplecticRow("a4", (1, 3), (0, 4))))

    def test_css_digest_is_unchanged(self):
        # Pinned before the stabilizer-sort branch existed: CSS checkpoint
        # and candidate-store digests must not move.
        self.assertEqual(state_fingerprint(self._css()),
                         "6a400fe5d72f1b241465ea7c9e83ffe1f9317343ba1990e030930b975649698f")

    def test_stabilizer_rows_up_to_row_order(self):
        state = self._sym()
        reordered = SymplecticState(state.Q, tuple(reversed(state.rows)),
                                    state.used)
        self.assertEqual(state_fingerprint(state), state_fingerprint(reordered))

    def test_stabilizer_written_q_order_matters(self):
        # `sdouble` reads the written order of Q (spec/STATE_MODEL.md §7.3),
        # so written-order variants must not dedup to one fingerprint.
        forward = SymplecticState((0, 1), (SymplecticRow("a1", (0,), ()),),
                                  frozenset(("a1",)))
        swapped = SymplecticState((1, 0), (SymplecticRow("a1", (0,), ()),),
                                  frozenset(("a1",)))
        self.assertNotEqual(state_fingerprint(forward), state_fingerprint(swapped))

    def test_sorts_have_disjoint_digests_including_empty(self):
        self.assertNotEqual(
            state_fingerprint(SymplecticState((0, 1), (), frozenset())),
            state_fingerprint(CodeState((0, 1), (), frozenset())))


class TwoBlockSourceTests(unittest.TestCase):

    def test_samples_have_logicals_and_are_deterministic(self):
        board = [(72, 12, 6, 6)]
        a = TwoBlockSource([24, 30, 36], board).propose(4, beam=[], rng=random.Random(5))
        b = TwoBlockSource([24, 30, 36], board).propose(4, beam=[], rng=random.Random(5))
        self.assertTrue(a)
        self.assertEqual([state_fingerprint(c["state"]) for c in a],
                         [state_fingerprint(c["state"]) for c in b])
        for c in a:
            self.assertGreaterEqual(c["state"].k(), 1)
            self.assertIn(c["state"].n(), (24, 30, 36))
            self.assertEqual(c["ledger"].full.upper, None)  # [0, +inf) until searched

    def test_sparse_lengths_weigh_more_and_sizes_are_checked(self):
        source = TwoBlockSource([24, 30], [(24, 2, 4, 6)] * 3)
        self.assertLess(source.weights[0], source.weights[1])
        with self.assertRaises(Malformed):
            TwoBlockSource([7], [])


class FactorSourceTests(unittest.TestCase):

    def _factor(self, spec, label):
        built = _built(spec)
        return {"state": built["state"], "ledger": built["ledger"], "label": label}

    def test_builds_products_and_runs_out(self):
        rep3 = [[1, 1, 0], [0, 1, 1]]
        factor = self._factor({"constructor": "L-HGP", "H1": rep3, "H2": rep3}, "hgp3")
        source = FactorSource([factor], [(1000, 1, 1, 99)], operations=["A-PRODUCT"])
        out = source.propose(5, beam=[], rng=random.Random(0))
        self.assertEqual(len(out), 1)
        self.assertEqual(out[0]["provenance"]["operation"]["op"], "A-PRODUCT")
        self.assertTrue(source.exhausted())

    def test_a_dominated_prediction_is_not_built(self):
        rep3 = [[1, 1, 0], [0, 1, 1]]
        factor = self._factor({"constructor": "L-HGP", "H1": rep3, "H2": rep3}, "hgp3")
        tightened = dict(factor, ledger=factor["ledger"].propagate(
            {"op": "C-SKIP"}, factor["state"], observations={
                side: list(information_set_witness(factor["state"], side, trials=8)[0])
                for side in "XZ"}))
        # Any product of [[13,1,3]] with itself is dominated by this point.
        source = FactorSource([tightened], [(1, 9, 99, 1)], operations=["A-PRODUCT"])
        self.assertEqual(source.propose(5, beam=[], rng=random.Random(0)), [])


class UnarySourceTests(unittest.TestCase):

    def test_children_of_the_beam(self):
        state = toric(3)
        beam = [{"state": state, "ledger": DistanceLedger.for_constructed(state),
                 "label": "toric3"}]
        out = UnarySource({"E-PEEL": True}).propose(3, beam=beam, rng=random.Random(0))
        self.assertTrue(out)
        for c in out:
            self.assertEqual(c["provenance"]["operation"]["op"], "E-PEEL")
            self.assertEqual(c["provenance"]["parent"], "toric3")


class FrontierSearchTests(unittest.TestCase):

    def test_statuses(self):
        bb = _built(BB72)
        dup = _built(BB72)
        disconnected = _built({"constructor": "L-HGP", "H1": [[1, 1]], "H2": [[1, 1]]})
        disconnected["state"] = construct({"constructor": "A-DOUBLE", "state": toric(2),
                                           "wiring": {}})["state"]
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])])
        for c in (bb, dup, disconnected):
            c["source"] = "s"
        statuses = [search.evaluate(c) for c in (bb, dup, disconnected)]
        self.assertEqual(statuses, ["promising", "duplicate", "disconnected"])
        self.assertEqual(bb["d_upper"], 6)
        self.assertEqual(bb["d_status"], "upper bound")

        for board, expected in (([(70, 12, 6, 6)], "dominated"),
                                ([(72, 12, 6, 8)], "occupied")):
            fresh = _built(BB72)
            search = FrontierSearch(board, [_Fixed("s", [])])
            self.assertEqual(search.evaluate(dict(fresh, source="s")), expected)

    def test_a_verifier_can_refute(self):
        search = FrontierSearch([(72, 12, 5, 6)], [_Fixed("s", [])],
                                verifier=lambda state: {"d": 5})
        candidate = dict(_built(BB72), source="s")
        self.assertEqual(search.evaluate(candidate), "refuted")
        self.assertEqual(search.stats["s"]["refuted"], 1)

    def test_a_failed_gate_is_never_promising(self):
        def gate(answer):
            def verify(state, ledger):
                return answer
            verify.takes_ledger = True
            return verify
        refuting = {"d": 5, "passes": False, "tier": None,
                    "failed": ["distance_not_refuted"]}
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])], verifier=gate(refuting))
        candidate = dict(_built(BB72), source="s")
        self.assertEqual(search.evaluate(candidate), "refuted")
        self.assertEqual(candidate["d_status"], "refuted by gate")
        self.assertEqual(search.stats["s"]["promising"], 0)
        failing = {"d": None, "passes": False, "tier": None, "failed": ["schema_valid"]}
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])], verifier=gate(failing))
        self.assertEqual(search.evaluate(dict(_built(BB72), source="s")), "rejected")

    def test_a_verifier_answer_equal_to_the_witness_is_verified(self):
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])],
                                verifier=lambda state: 6)
        candidate = dict(_built(BB72), source="s")
        self.assertEqual(search.evaluate(candidate), "promising")
        self.assertEqual(candidate["d_status"], "verified")
        above = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])],
                               verifier=lambda state: 9)
        candidate = dict(_built(BB72), source="s")
        above.evaluate(candidate)
        self.assertEqual(candidate["d_status"], "verifier disagrees with witness")
        self.assertEqual(candidate["point"][2], 6)

    def test_no_witness_is_counted_as_unmeasured(self):
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])],
                                search={"budget": 1, "max_weight": 1,
                                        "information_set_trials": 0})
        self.assertEqual(search.evaluate(dict(_built(BB72), source="s")), "unmeasured")
        self.assertEqual(search.stats["s"]["unmeasured"], 1)
        self.assertEqual(search.stats["s"]["dominated"], 0)

    def test_untried_sources_first_and_dry_sources_stop(self):
        dry = _Fixed("dry", [dict(_built({"constructor": "L-HGP", "H1": [[1, 1, 0], [0, 1, 1]],
                                          "H2": [[1, 1, 0], [0, 1, 1]]}))])
        good = _Fixed("good", [_built(BB72)])
        # The board holds the HGP point, so the "dry" source yields nothing.
        search = FrontierSearch([(13, 1, 3, 4)], [dry, good], patience=1)
        report = search.run(rounds=10, per_round=1)
        self.assertEqual([r["source"] for r in report["rounds"]][:2], ["dry", "good"])
        self.assertTrue(report["sources"]["dry"]["stopped"])
        self.assertEqual(report["sources"]["good"]["promising"], 1)
        self.assertEqual(report["promising"][0]["d"], 6)
        json.dumps(report)

    def test_a_step_loop_logs_progress_from_the_record_alone(self):
        # A driver calling `step` in its own loop logs round,
        # elapsed time and per-source proposals without private state.
        hgp = {"constructor": "L-HGP", "H1": [[1, 1, 0], [0, 1, 1]],
               "H2": [[1, 1, 0], [0, 1, 1]]}
        dry = _Fixed("dry", [_built(hgp), _built(hgp)])
        good = _Fixed("good", [_built(BB72)])
        search = FrontierSearch([(13, 1, 3, 4)], [dry, good], patience=1)
        lines = []
        while True:
            record = search.step(1, progress=True)
            if record is None:
                break
            last = record
            proposals = {name: s["proposed"] for name, s in record["per_source"].items()}
            lines.append(json.dumps({"round": record["round"],
                                     "elapsed": record["elapsed"],
                                     "seconds": record["seconds"],
                                     "source": record["source"],
                                     "proposals": proposals}))
        logged = [json.loads(line) for line in lines]
        self.assertEqual([r["round"] for r in logged], list(range(1, len(logged) + 1)))
        self.assertEqual([r["source"] for r in logged][:2], ["dry", "good"])
        self.assertEqual(logged[0]["proposals"], {"dry": 1, "good": 0})
        self.assertEqual(logged[1]["proposals"], {"dry": 1, "good": 1})
        elapsed = [r["elapsed"] for r in logged]
        self.assertEqual(elapsed, sorted(elapsed))
        for r in logged:
            self.assertGreaterEqual(r["seconds"], 0)
        # The last record's counters agree with the report's.
        report = search.report()
        for name, counts in last["per_source"].items():
            self.assertEqual(counts, {key: report["sources"][name][key]
                                      for key in ("rounds", "proposed", "promising",
                                                  "stopped")})

    def test_run_logs_the_same_record_shape_as_step(self):
        search = FrontierSearch([(13, 1, 3, 4)], [_Fixed("good", [_built(BB72)])])
        report = search.run(rounds=3, per_round=1, progress=True)
        self.assertTrue(report["rounds"])
        for index, record in enumerate(report["rounds"], 1):
            self.assertEqual(record["round"], index)
            self.assertEqual(set(record) - {"timed_out"},
                             {"source", "proposed", "promising", "seconds",
                              "round", "elapsed", "per_source", "stage_seconds"})
        self.assertEqual(report["rounds"][-1]["per_source"]["good"]["proposed"], 1)
        json.dumps(report)

    def test_without_progress_the_record_is_unchanged(self):
        search = FrontierSearch([(13, 1, 3, 4)], [_Fixed("good", [_built(BB72)])])
        self.assertEqual(set(search.step(1)), {"source", "proposed", "promising"})
        self.assertEqual(search.progress()["round"], 1)
        self.assertEqual(search.progress()["per_source"]["good"]["proposed"], 1)
        # Without progress the stats stay free of wall-clock fields too
        # (the default report is pinned unchanged in
        # test_verification_ladder).
        self.assertNotIn("stage_seconds", search.stats["good"])

    def test_progress_records_carry_per_stage_seconds(self):
        search = FrontierSearch([(13, 1, 3, 4)], [_Fixed("good", [_built(BB72)])])
        record = search.step(1, progress=True)
        self.assertEqual(set(record["stage_seconds"]),
                         {"propose", "search", "confirm", "gate", "deep"})
        for value in record["stage_seconds"].values():
            self.assertGreaterEqual(value, 0)
        totals = search.stats["good"]["stage_seconds"]
        self.assertGreaterEqual(totals["propose"], record["stage_seconds"]["propose"])
        self.assertGreaterEqual(totals["search"], record["stage_seconds"]["search"])

    def test_witness_backend_reaches_search_and_confirm_stages(self):
        calls = []

        def backend(state, side, *, trials, seed, stop_at):
            calls.append((side, trials, seed, stop_at))
            return information_set_witness(state, side, trials=trials, seed=seed,
                                           stop_at=stop_at)

        backend.name = "fake-accel"
        search = FrontierSearch(
            [(13, 1, 3, 4)], [_Fixed("good", [_built(BB72)])],
            confirm={"budget": 1, "max_weight": 1, "information_set_trials": 24,
                     "information_set_seed": 1},
            witness_backend=backend)
        report = search.run(rounds=1, per_round=1)
        self.assertEqual(report["sources"]["good"]["promising"], 1)
        self.assertEqual(report["witness_backend"], "fake-accel")
        tried = {trials for _side, trials, _seed, _stop in calls}
        self.assertIn(32, tried)   # DEFAULT_SEARCH information-set trials
        self.assertIn(24, tried)   # the confirm config's trials

        # Without an opt-in cap the configured confirmation depth
        # stands for an injected backend (50000 recorded); the fake
        # delegates at a small internal budget to keep the test fast.
        calls2 = []

        def recording_backend(state, side, *, trials, seed, stop_at):
            calls2.append((side, trials, seed, stop_at))
            return information_set_witness(
                state, side, trials=min(trials, 64), seed=seed, stop_at=stop_at)

        recording_backend.name = "recording"
        confirm_cfg = {"budget": 1, "max_weight": 1,
                       "information_set_trials": 50000, "information_set_seed": 9}
        plain = FrontierSearch(
            [(13, 1, 3, 4)], [_Fixed("good", [_built(BB72)])],
            confirm=dict(confirm_cfg), witness_backend=recording_backend)
        report = plain.run(rounds=1, per_round=1)
        confirm_calls = [t for _s, t, seed, _stop in calls2 if seed == 9]
        self.assertTrue(confirm_calls)
        self.assertTrue(all(t == 50000 for t in confirm_calls))
        self.assertNotIn("confirm_backend_cap", report)
        self.assertNotIn("confirm_backend_cap", report["rounds"][0])

        # Opt-in: confirmation trials are capped, and the cap is
        # recorded on the candidate, the round record, and the report.
        calls2.clear()
        capped = FrontierSearch(
            [(13, 1, 3, 4)], [_Fixed("good", [_built(BB72)])],
            confirm=dict(confirm_cfg), witness_backend=recording_backend,
            confirm_backend_cap=2000)
        report = capped.run(rounds=1, per_round=1)
        confirm_calls = [t for _s, t, seed, _stop in calls2 if seed == 9]
        self.assertTrue(all(t == 2000 for t in confirm_calls))
        self.assertEqual(report["confirm_backend_cap"], 2000)
        self.assertEqual(report["rounds"][0]["confirm_backend_cap"], 2000)
        self.assertEqual(capped.found[0].get("confirm_capped"), 2000)

    def test_an_empty_source_reports_why_it_stopped(self):
        # A-QUOTIENT and L-CLIFFORD-IMAGE run alone evaluated nothing, with
        # no word on why.
        from machine.composite_sources import CliffordImageSource, QuotientSource
        # Not CSS after any single-qubit Cliffords: XZZX on four qubits has
        # an anticommuting pair at every local frame (the [[5,1,3]] code).
        five = {"name": "5-1-3", "n": 5, "code_type": "stabilizer", "checks": {"S": [
            {"X": [0, 3], "Z": [1, 2]}, {"X": [1, 4], "Z": [2, 3]},
            {"X": [0, 2], "Z": [3, 4]}, {"X": [1, 3], "Z": [0, 4]}]}}
        big = dict(five, name="big", n=500)
        search = FrontierSearch([(13, 1, 3, 4)],
                                [QuotientSource(), CliffordImageSource([five, big])])
        report = search.run(rounds=4, per_round=2)
        quotient = report["sources"]["A-QUOTIENT"]
        self.assertEqual(quotient["evaluated"], 0)
        self.assertEqual(quotient["stop_reason"], "proposed nothing")
        self.assertEqual(quotient["diagnostics"]["beam_empty"], 1)
        self.assertEqual(quotient["diagnostics"]["parents_considered"], 0)
        clifford = report["sources"]["L-CLIFFORD-IMAGE"]
        self.assertEqual(clifford["stop_reason"], "proposed nothing")
        self.assertEqual(clifford["diagnostics"]["above_max_n"], 1)
        self.assertEqual(clifford["diagnostics"]["checked"], 1)
        self.assertEqual(clifford["diagnostics"]["no_lc_image"], 1)
        json.dumps(report)

    def test_quotient_diagnostics_count_the_parents(self):
        from machine.composite_sources import QuotientSource
        source = QuotientSource(max_parent_n=50)
        bb = _built(BB72)
        beam = [{"state": bb["state"], "ledger": bb["ledger"], "label": "bb72"}]
        source.propose(4, beam=beam, rng=None)
        counts = source.diagnostics()
        self.assertEqual(counts["parents_considered"], 1)
        self.assertEqual(counts["parent_too_large"], 1)
        source.max_parent_n = 400
        source.propose(4, beam=beam + beam, rng=None)
        counts = source.diagnostics()
        self.assertEqual(counts["parents_considered"], 3)
        self.assertEqual(counts["parent_already_tried"], 1)

    def test_quotient_does_not_propose_a_disconnected_child(self):
        from unittest import mock
        from machine.composite_sources import QuotientSource
        bb = _built(BB72)
        beam = [{"state": bb["state"], "ledger": bb["ledger"], "label": "bb72"}]
        rows = (Row("x1", "X", (0, 1)), Row("x2", "X", (2, 3)))
        split = CodeState((0, 1, 2, 3), rows, frozenset({"x1", "x2"}))
        source = QuotientSource()
        with mock.patch("machine.planner.quotient_candidate_specs",
                        return_value=[{"action": [{}, {}]}]), \
             mock.patch("machine.composite_sources.construct",
                        return_value={"state": split}):
            self.assertEqual(source.propose(4, beam=beam, rng=None), [])
        counts = source.diagnostics()
        self.assertEqual(counts["disconnected"], 1)
        self.assertEqual(counts["proposed"], 0)

    # The pair, constructor and two-block lift sources leave a
    # disconnected child out of `propose()` too, and count it apart from
    # ``k_zero``.

    @staticmethod
    def _split():
        """A ``k = 2`` state with two components, which the board refuses."""
        rows = (Row("x1", "X", (0, 1)), Row("x2", "X", (2, 3)))
        return CodeState((0, 1, 2, 3), rows, frozenset({"x1", "x2"}))

    def _assert_counted_disconnected(self, source, proposed):
        self.assertEqual(proposed, [])
        counts = source.diagnostics()
        self.assertGreaterEqual(counts["disconnected"], 1)
        self.assertEqual((counts["k_zero"], counts["proposed"]), (0, 0))

    def test_pullback_does_not_propose_a_disconnected_child(self):
        from unittest import mock
        from machine.composite_sources import PullbackSource
        factor = {"state": _rep_code("X"), "label": "rep"}
        source = PullbackSource([factor, dict(factor, label="rep2")])
        classes = [{0, 1, 2}]
        with mock.patch.object(PullbackSource, "_partitions", return_value=[classes]), \
             mock.patch.object(PullbackSource, "_best_match",
                               return_value=((2, 4), classes, classes)), \
             mock.patch("machine.composite_sources.construct",
                        return_value={"state": self._split()}):
            out = source.propose(4, beam=[], rng=random.Random(0))
        self._assert_counted_disconnected(source, out)

    def test_pushout_does_not_propose_a_disconnected_child(self):
        from unittest import mock
        from machine.composite_sources import PushoutSource
        factor = {"state": _rep_code("X"), "label": "rep"}
        source = PushoutSource([factor, dict(factor, label="rep2")])
        with mock.patch("machine.composite_sources.construct",
                        return_value={"state": self._split()}):
            out = source.propose(4, beam=[], rng=random.Random(0))
        self._assert_counted_disconnected(source, out)

    def test_glue_does_not_propose_a_disconnected_child(self):
        from unittest import mock
        from machine.composite_sources import GlueSource
        rep = _rep_code("X")
        factors = [{"state": rep, "ledger": DistanceLedger.for_constructed(rep),
                    "label": label} for label in ("a", "b")]
        # No seam check: the glue is the direct sum, which has two components.
        for carry in (False, True):
            source = GlueSource(factors, carry_lower=carry)
            with mock.patch("machine.compositional_pool.propose_seam_checks",
                            return_value=[[]]):
                out = source.propose(4, beam=[], rng=random.Random(0))
            self._assert_counted_disconnected(source, out)
            self.assertEqual("glue_lower_bounds" in source.diagnostics(), carry)

    def test_constructor_source_does_not_propose_a_disconnected_child(self):
        from unittest import mock
        from machine.constructor_samplers import ConstructorSource
        draws = iter(range(1000))
        source = ConstructorSource("L-TEST", [4], [], max_tries=2,
                                   sample=lambda rng, n: {"draw": next(draws)})
        with mock.patch("machine.constructor_samplers.construct",
                        return_value={"state": self._split()}):
            out = source.propose(2, beam=[], rng=random.Random(0))
        self._assert_counted_disconnected(source, out)
        self.assertEqual(source.diagnostics()["disconnected"], 4)

    def test_two_block_lift_does_not_propose_a_disconnected_child(self):
        from unittest import mock
        from machine.designed_samplers import TwoBlockLiftSource
        bb = _built(BB72)
        beam = [{"state": bb["state"], "label": "bb72", "provenance": {"spec": BB72}}]
        source = TwoBlockLiftSource()
        with mock.patch("machine.designed_samplers.construct",
                        return_value={"state": self._split()}):
            out = source.propose(4, beam=beam, rng=random.Random(0))
        self._assert_counted_disconnected(source, out)

    def test_the_new_counts_are_checkpointed(self):
        from machine.composite_sources import GlueSource, PullbackSource, PushoutSource
        from machine.constructor_samplers import ConstructorSource
        from machine.designed_samplers import TwoBlockLiftSource
        from machine.search_checkpoint import component_state
        factors = [{"state": _rep_code("X"), "label": "rep"}]
        for source in (PullbackSource(factors), PushoutSource(factors),
                       GlueSource(factors), ConstructorSource("L-HGP", [40], []),
                       TwoBlockLiftSource()):
            _, state = component_state(source)
            self.assertEqual(state["counts"]["disconnected"], 0, source.name)

    def test_the_report_keeps_only_the_frontier_of_finds(self):
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])])
        weak = {"point": (80, 12, 6, 8), "source": "s"}
        search._record_find(weak)
        strong = dict(_built(BB72), source="s")
        self.assertEqual(search.evaluate(strong), "promising")
        search._record_find(strong)
        self.assertEqual([c["point"] for c in search.found], [(72, 12, 6, 6)])
        # The same point again (here the same code, past the duplicate
        # screen) is superseded.
        again = dict(_built(BB72), source="s")
        search.seen.clear()
        self.assertEqual(search.evaluate(again), "superseded")

    def test_confirmation_lowers_an_overestimated_distance(self):
        candidate = dict(_built(BB72), source="s")
        state = candidate["state"]
        heavy = {}
        for side in ("X", "Z"):
            # A lightest logical plus a disjoint stabilizer row: still a
            # logical of the same class, twice as heavy.
            light = information_set_witness(state, side, trials=16)[0]
            row = next(r for r in state.sector_rows(side)
                       if not set(r.support) & set(light))
            heavy[side] = sorted(set(light) ^ set(row.support))
        candidate["ledger"] = candidate["ledger"].propagate(
            {"op": "C-SKIP"}, state, observations=heavy)
        weak = {"budget": 1, "max_weight": 1, "information_set_trials": 0}
        unconfirmed = FrontierSearch([(72, 12, 6, 6)], [_Fixed("s", [])], search=weak,
                                     confirm=False)
        self.assertEqual(unconfirmed.evaluate(dict(candidate)), "promising")
        search = FrontierSearch([(72, 12, 6, 6)], [_Fixed("s", [])], search=weak)
        self.assertEqual(search.evaluate(candidate), "refuted on confirmation")
        self.assertEqual(candidate["point"][2], 6)
        self.assertEqual(search.stats["s"]["refuted_on_confirm"], 1)

    def test_a_slow_verifier_is_deferred_not_refuted_and_resumed(self):
        # A verifier that takes the deadline sleeps until it
        # and expires (as a killed subprocess would); the round returns
        # near the deadline, the candidate is pending at the gate, and
        # `evaluate_pending` finishes it there.
        fast = {"on": False}

        def verify(state, ledger, deadline=None):
            if fast["on"]:
                return {"d": ledger.full.upper, "passes": True,
                        "tier": "stub", "failed": []}
            time.sleep(max(0.0, deadline - time.monotonic()))
            raise TimeoutError("slow gate")

        verify.takes_ledger = True
        verify.takes_deadline = True
        candidate = _toric_candidate()
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [candidate])],
                                confirm=False, verifier=verify)
        started = time.monotonic()
        record = search.step(1, deadline=started + 2.0)
        elapsed = time.monotonic() - started
        self.assertLess(elapsed, 7.0)          # deadline plus generous slack
        self.assertEqual((record["proposed"], record["promising"],
                          record["deferred"]), (1, 0, 1))
        self.assertTrue(record["timed_out"])
        self.assertGreaterEqual(record["stage_seconds"]["propose"], 0)
        self.assertGreaterEqual(record["stage_seconds"]["search"], 0)
        self.assertGreaterEqual(record["stage_seconds"]["gate"], 1.0)
        self.assertEqual(candidate["status"], "deferred")
        self.assertEqual(candidate["pending_stage"], "gate")
        self.assertEqual(search.deadline_pending, [candidate])
        stats = search.stats["s"]
        self.assertEqual((stats["evaluated"], stats["verified"],
                          stats["promising"], stats["deferred"]), (1, 0, 0, 1))
        report = search.report()
        self.assertEqual(report["deadline_pending"][0]["pending_stage"], "gate")
        self.assertEqual(report["deadline_pending"][0]["point"], [18, 2, 3, 4])
        json.dumps(report)

        fast["on"] = True
        records = search.evaluate_pending()
        self.assertEqual(records, [{"source": "s", "stage": "gate",
                                    "status": "promising"}])
        self.assertEqual(search.deadline_pending, [])
        self.assertNotIn("pending_stage", candidate)
        self.assertEqual(search.found, [candidate])
        self.assertEqual((stats["verified"], stats["promising"]), (1, 1))
        self.assertNotIn("deadline_pending", search.report())

    def test_an_instantly_expiring_verifier_is_attempted_once_per_call(self):
        def verify(state, ledger, deadline=None):
            raise TimeoutError("expired at once")

        verify.takes_ledger = True
        verify.takes_deadline = True
        candidate = _toric_candidate()
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [candidate])],
                                confirm=False, verifier=verify)
        record = search.step(1, deadline=time.monotonic() + 30)
        self.assertEqual(record["deferred"], 1)
        started = time.monotonic()
        records = search.evaluate_pending(deadline=started + 30)
        self.assertLess(time.monotonic() - started, 5)
        self.assertEqual(records, [{"source": "s", "stage": "gate",
                                    "status": "deferred"}])
        self.assertEqual(search.deadline_pending, [candidate])
        self.assertEqual(search.stats["s"]["deferred"], 2)

    def test_a_deadline_between_candidates_defers_the_rest(self):
        candidates = [_toric_candidate(3), _toric_candidate(4), _built(BB72)]
        search = FrontierSearch([(1, 1, 1, 1)],
                                [_Fixed("s", candidates)], confirm=False)
        record = search.step(3, deadline=time.monotonic() - 1)   # already past
        self.assertEqual((record["proposed"], record["promising"],
                          record["deferred"]), (3, 0, 3))
        self.assertEqual(record["stage_seconds"],
                         {"propose": record["stage_seconds"]["propose"], "search": 0.0,
                          "confirm": 0.0, "gate": 0.0, "deep": 0.0})
        self.assertGreaterEqual(record["stage_seconds"]["propose"], 0)
        self.assertEqual(search.deadline_pending, candidates)
        self.assertTrue(all(c["pending_stage"] == "search" for c in candidates))
        self.assertEqual(search.stats["s"]["evaluated"], 0)
        self.assertEqual(search.stats["s"]["deferred"], 3)

        records = search.evaluate_pending()
        self.assertEqual([r["status"] for r in records], ["promising"] * 3)
        self.assertEqual(len(search.found), 3)
        self.assertEqual(search.deadline_pending, [])

    def test_a_stage_past_the_deadline_defers_the_next_stage(self):
        # The confirmation itself cannot be interrupted (pure Python), so
        # the round overruns by that stage alone; the gate, which would
        # start past the deadline, never runs.
        from unittest import mock
        import machine.planner as planner
        real = planner.tighten_ledger_with_search
        calls = {"n": 0}

        def slow_confirm(state, ledger, **config):
            calls["n"] += 1
            if calls["n"] == 2:      # the confirmation, not the search
                time.sleep(2.0)
            return real(state, ledger, **config)

        small = {"budget": 1, "max_weight": 1, "information_set_trials": 8}
        gated = []

        def gate(state, ledger):
            gated.append(state)
            return {"d": ledger.full.upper, "passes": True,
                    "tier": "stub", "failed": []}

        gate.takes_ledger = True
        candidate = _toric_candidate()
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [candidate])],
                                search=small, confirm=small, verifier=gate)
        started = time.monotonic()
        with mock.patch.object(planner, "tighten_ledger_with_search", slow_confirm):
            record = search.step(1, deadline=started + 0.8)
        elapsed = time.monotonic() - started
        self.assertGreaterEqual(elapsed, 2.0)
        self.assertLess(elapsed, 5.8)
        self.assertEqual(gated, [])
        self.assertEqual(candidate["pending_stage"], "gate")
        self.assertEqual(record["deferred"], 1)
        self.assertGreaterEqual(record["stage_seconds"]["confirm"], 2.0)
        self.assertEqual(search.stats["s"]["verified"], 0)

        records = search.evaluate_pending()
        self.assertEqual(records[0]["status"], "promising")
        self.assertEqual(len(gated), 1)

    def test_run_round_seconds_bounds_the_evaluation_tail(self):
        def verify(state, ledger, deadline=None):
            time.sleep(max(0.0, deadline - time.monotonic()))
            raise TimeoutError("slow gate")

        verify.takes_ledger = True
        verify.takes_deadline = True
        candidate = _toric_candidate()
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [candidate])],
                                confirm=False, verifier=verify)
        started = time.monotonic()
        report = search.run(rounds=1, per_round=1, round_seconds=1.5)
        self.assertLess(time.monotonic() - started, 6.5)
        record = report["rounds"][0]
        self.assertEqual(record["deferred"], 1)
        self.assertEqual(set(record["stage_seconds"]),
                         {"propose", "search", "confirm", "gate", "deep"})
        for seconds in record["stage_seconds"].values():
            self.assertGreaterEqual(seconds, 0)
        self.assertEqual(report["deadline_pending"][0]["pending_stage"], "gate")
        json.dumps(report)

    def test_deferred_candidates_survive_a_checkpoint(self):
        import os
        import tempfile
        candidate = _toric_candidate()
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [candidate])],
                                confirm=False)
        search.step(1, deadline=time.monotonic() - 1)
        self.assertEqual(len(search.deadline_pending), 1)
        with tempfile.TemporaryDirectory() as root:
            path = os.path.join(root, "search.ckpt")
            search.save_checkpoint(path)
            fresh = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])],
                                   confirm=False)
            fresh.resume(path)
        self.assertEqual([c["pending_stage"] for c in fresh.deadline_pending],
                         ["search"])
        records = fresh.evaluate_pending()
        self.assertEqual(records[0]["status"], "promising")
        self.assertEqual(len(fresh.found), 1)

    def test_no_deadline_record_is_unchanged_and_nothing_pends(self):
        search = FrontierSearch([(1, 1, 1, 1)],
                                [_Fixed("s", [_toric_candidate()])], confirm=False)
        record = search.step(1)
        self.assertEqual(set(record), {"source", "proposed", "promising"})
        self.assertEqual(search.deadline_pending, [])
        self.assertNotIn("deferred", search.stats["s"])
        self.assertNotIn("deadline_pending", search.report())

    def test_distance_floor(self):
        search = FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", [])], min_distance=7)
        self.assertEqual(search.evaluate(dict(_built(BB72), source="s")),
                         "below min distance")

    def test_needs_a_board_and_distinct_sources(self):
        with self.assertRaises(Malformed):
            FrontierSearch([], [_Fixed("s", [])])
        with self.assertRaises(Malformed):
            FrontierSearch([(1, 1, 1, 1)], [_Fixed("s", []), _Fixed("s", [])])


if __name__ == "__main__":
    unittest.main()
