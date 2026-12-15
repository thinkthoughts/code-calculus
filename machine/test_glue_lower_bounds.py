"""`DistanceLedger.glue_lower_bounds` and the opt-in lower endpoints of
`composite_sources.GlueSource`.

The lower endpoints here rest on supplied inputs (the parent-pool fixture's
declared tiers, or hand-written test ledgers); these tests pin how they are
transported to a glue child, not their truth. No seam certificate is made
anywhere: `DistanceLedger.glue` still refuses without one.
"""

import contextlib
import io
import json
import os
import random
import tempfile
import unittest

from machine.challenge_gate import candidate_document
from machine.composite_sources import GlueSource, glue_child_ledger
from machine.compositional_pool import propose_seam_checks, relabel_disjoint
from machine.frontier_search import FrontierSearch
from machine.intervals import GLUE_LOWER_CONDITION, DistanceLedger, Interval
from machine.search_lower_bounds import PoolSeeds, has_lower
from machine.state import CodeState, Malformed, NoDerivation

POOL = os.path.join(os.path.dirname(__file__), "fixtures", "qldpc_parent_pool.json")
SLUGS = ("10-2-3-b", "26-18-1", "31-15-3-b")
SEARCH = {"budget": 64, "max_weight": 3, "information_set_trials": 40}
# Nothing here dominates a [[20, 3, 3]] or [[41, 16, 3]] glue child.
BOARD = [(10, 2, 2, 4), (40, 2, 9, 8)]


def _pool():
    pool = PoolSeeds(POOL)
    return {slug: pool.load(slug) for slug in SLUGS}


def _lowers(ledger):
    return (ledger.full.lower, ledger.sector["X"].lower, ledger.sector["Z"].lower)


def _min_lower(a, b):
    if a is None:
        return b
    if b is None:
        return a
    return min(a, b)


def _expected(left, right):
    return tuple(_min_lower(x, y) for x, y in zip(_lowers(left), _lowers(right)))


def _pairs(factors):
    """Every glue child the source's own seam proposals give, per ordered pair
    of distinct entries: ``(left, right, right_ledger, seams, child)``."""
    out = []
    for i, left in enumerate(factors):
        for right_e in factors[i + 1:]:
            right, right_ledger, _ = relabel_disjoint(left["state"], right_e["state"],
                                                      right_e["ledger"])
            for seams in propose_seam_checks(left["state"], right, max_seam_checks=2,
                                             left_ledger=left["ledger"],
                                             right_ledger=right_ledger):
                try:
                    child = left["state"].glue(right, seam_checks=seams)
                except NoDerivation:
                    continue
                out.append((left, right, right_ledger, seams, child))
    return out


def _factors():
    seeds = _pool()
    # Two copies of the exact-tier code, so a pair has a nonzero lower
    # endpoint on both sides.
    return [seeds["10-2-3-b"], dict(seeds["10-2-3-b"], label="10-2-3-b-copy"),
            seeds["26-18-1"], seeds["31-15-3-b"]]


def _four_two_two():
    """The [[4, 2, 2]] code on qubits 0..3, and a copy relabeled apart."""
    a = CodeState((0, 1, 2, 3), (), frozenset())
    a = a.add_check("X", [0, 1, 2, 3]).add_check("Z", [0, 1, 2, 3])
    b, _, _ = relabel_disjoint(a, a)
    return a, b


def _sourced(state, witnesses, lower=2, upper=2):
    ledger = DistanceLedger(Interval(lower, upper),
                            {"X": Interval(lower, upper), "Z": Interval(lower, upper)},
                            None,
                            [{"cell": "input lower bound", "property": "d",
                              "source": "a test input"}])
    for side, support in witnesses:
        ledger.record_witness(state, side, support, source="test witness")
    return ledger


class GlueLowerBoundsTests(unittest.TestCase):

    def test_lower_endpoints_are_the_minimum_of_the_factors(self):
        checked = 0
        for left, right, right_ledger, seams, child in _pairs(_factors()):
            merged = left["ledger"].glue_lower_bounds(right_ledger, left["state"], right,
                                                      seams, child)
            self.assertEqual(_lowers(merged), _expected(left["ledger"], right_ledger))
            checked += 1
        self.assertGreaterEqual(checked, 10)

    def test_no_certificate_is_needed_and_the_condition_says_so(self):
        seeds = _pool()
        left = seeds["10-2-3-b"]
        right, right_ledger, _ = relabel_disjoint(left["state"], left["state"],
                                                  left["ledger"])
        seams = propose_seam_checks(left["state"], right, left_ledger=left["ledger"],
                                    right_ledger=right_ledger)[0]
        child = left["state"].glue(right, seam_checks=seams)
        merged = left["ledger"].glue_lower_bounds(right_ledger, left["state"], right,
                                                  seams, child)
        self.assertEqual(_lowers(merged), (3, 3, 3))
        (cell,) = [c for c in merged.conditions if c.get("cell", "").startswith(
            "E-GLUE lower endpoints")]
        self.assertEqual(cell, GLUE_LOWER_CONDITION)
        self.assertEqual(cell["status"], "structural")
        self.assertFalse(cell["admitted_evaluation"])
        self.assertIn("not an admitted E-GLUE evaluation", cell["note"])
        # The factors' own inputs stay in the basis.
        self.assertEqual(sum("10-2-3-b" in str(c.get("source")) for c in merged.conditions),
                         2)
        # The admitted evaluation is unchanged: still refused without one.
        with self.assertRaises(NoDerivation):
            left["ledger"].glue(right_ledger, child_state=child)

    def test_a_witness_that_anticommutes_with_a_seam_check_is_dropped(self):
        a, b = _four_two_two()
        left = _sourced(a, [("X", (0, 1)), ("Z", (0, 1))])
        right = _sourced(b, [("X", (4, 5)), ("Z", (4, 6))])
        # The X seam check meets Z witness {0, 1} in one qubit and {4, 6} in two.
        seams = [("X", (0, 2, 4, 6))]
        child = a.glue(b, seam_checks=seams)
        merged = left.glue_lower_bounds(right, a, b, seams, child)
        self.assertEqual([w["support"] for w in merged.witnesses["Z"]], [[4, 6]])
        self.assertEqual(sorted(w["support"] for w in merged.witnesses["X"]),
                         [[0, 1], [4, 5]])
        self.assertEqual((merged.sector["Z"].lower, merged.sector["Z"].upper), (2, 2))

    def test_a_child_that_is_not_this_glue_is_refused(self):
        a, b = _four_two_two()
        left = _sourced(a, [])
        right = _sourced(b, [])
        seams = [("X", (0, 2, 4, 6))]
        child = a.glue(b, seam_checks=seams)
        # Another seam list, no seam, or swapped factors: not this child.
        for other_seams in ([("X", (0, 1, 4, 5))], []):
            with self.assertRaises(NoDerivation):
                left.glue_lower_bounds(right, a, b, other_seams, child)
        with self.assertRaises(NoDerivation):
            left.glue_lower_bounds(right, a, b, seams, CodeState.direct_sum(a, b))
        # A child state is required, and must be a CodeState.
        with self.assertRaises(Malformed):
            left.glue_lower_bounds(right, a, b, seams, None)
        # A seam that is not a (sector, support) pair is malformed.
        with self.assertRaises(Malformed):
            left.glue_lower_bounds(right, a, b, ["X"], child)
        # The matching child is accepted.
        self.assertEqual(_lowers(left.glue_lower_bounds(right, a, b, seams, child)),
                         (2, 2, 2))

    def test_a_lower_endpoint_above_a_surviving_witness_is_refused(self):
        # A false input: d >= 3 for a [[4, 2, 2]] factor whose weight-2 Z
        # witness {0, 2} meets the seam check evenly and survives in the
        # child, so the transported interval is empty: no derivation.
        a, b = _four_two_two()
        false = _sourced(a, [("Z", (0, 2))], lower=3, upper=None)
        right = _sourced(b, [], lower=3, upper=None)
        child = a.glue(b, seam_checks=[("X", (0, 2, 4, 6))])
        with self.assertRaises(NoDerivation):
            false.glue_lower_bounds(right, a, b, [("X", (0, 2, 4, 6))], child)
        ledger, info = glue_child_ledger(a, false, b, right,
                                         [("X", (0, 2, 4, 6))], child)
        self.assertIsNone(ledger)
        self.assertTrue(info["lower_fallback"].startswith("refused"))


class GlueSourceTests(unittest.TestCase):

    def test_the_direct_sum_route_agrees_with_glue_lower_bounds(self):
        agreed = 0
        for left, right, right_ledger, seams, child in _pairs(_factors()):
            ledger, info = glue_child_ledger(left["state"], left["ledger"], right,
                                             right_ledger, seams, child)
            self.assertIsNotNone(ledger, info)
            cross = left["ledger"].glue_lower_bounds(right_ledger, left["state"], right,
                                                     seams, child)
            self.assertEqual(_lowers(ledger), _lowers(cross))
            # The upper endpoints agree too: the same factor witnesses survive.
            self.assertEqual((ledger.full.upper, ledger.sector["X"].upper,
                              ledger.sector["Z"].upper),
                             (cross.full.upper, cross.sector["X"].upper,
                              cross.sector["Z"].upper))
            self.assertEqual(info["lower_derivation"],
                             "C-DIRECT-SUM + C-ADD-CHECK x %d" % len(seams))
            agreed += 1
        self.assertGreaterEqual(agreed, 10)

    def test_a_route_that_reaches_another_state_falls_back(self):
        (left, right, right_ledger, seams, _child), *_ = _pairs(_factors())
        other = left["state"].glue(right, seam_checks=seams[:1] if len(seams) > 1 else [])
        ledger, info = glue_child_ledger(left["state"], left["ledger"], right,
                                         right_ledger, seams, other)
        self.assertIsNone(ledger)
        self.assertIn("differ", info["lower_fallback"])

    def test_the_routes_agree_when_the_full_lower_endpoint_is_below_the_sectors(self):
        # Sector lower endpoints above the full one: both routes raise the
        # full lower endpoint to the sector minimum (d = min(d_X, d_Z)).
        a, b = _four_two_two()
        cases = [((0, 2, 2), (0, 2, 2)), ((0, 2, 3), (1, 3, 2)), ((None, 2, 2), (0, 1, 4))]
        for seams in ([("X", (0, 2, 4, 6))], [("Z", (0, 1, 4, 5))], []):
            child = CodeState.direct_sum(a, b)
            for sector, support in seams:
                child = child.add_check(sector, list(support))
            for lows in cases:
                left, right = (DistanceLedger(Interval(f, None),
                                              {"X": Interval(x, None),
                                               "Z": Interval(z, None)})
                               for f, x, z in lows)
                ledger, info = glue_child_ledger(a, left, b, right, seams, child)
                self.assertIsNotNone(ledger, info)
                cross = left.glue_lower_bounds(right, a, b, seams, child)
                self.assertEqual(_lowers(ledger), _lowers(cross), (lows, seams))
                lx, lz = (_min_lower(left.sector[s].lower, right.sector[s].lower)
                          for s in ("X", "Z"))
                self.assertEqual(ledger.full.lower, min(lx, lz))

    def test_children_carry_the_minimum_of_the_factors_lower_endpoints(self):
        factors = _factors()
        source = GlueSource(factors, carry_lower=True)
        children = source.propose(100, beam=[], rng=random.Random(0))
        self.assertGreaterEqual(len(children), 10)
        by_label = {f["label"]: f["ledger"] for f in factors}
        for child in children:
            prov = child["provenance"]
            left, right = (by_label[label] for label in prov["factors"])
            self.assertEqual(_lowers(child["ledger"]), _expected(left, right))
            self.assertEqual(prov["lower_derivation"],
                             "C-DIRECT-SUM + C-ADD-CHECK x %d" % prov["seams"])
            (cell,) = [c for c in child["ledger"].conditions
                       if c.get("cell", "").startswith("E-GLUE child")]
            self.assertFalse(cell["admitted_evaluation"])
        self.assertTrue(any(has_lower(c["ledger"]) for c in children))
        counts = source.diagnostics()["glue_lower_bounds"]
        self.assertEqual(counts["carried"], len(children))
        self.assertEqual((counts["fallback_rows_differ"], counts["fallback_refused"]),
                         (0, 0))

    def test_the_default_source_is_unchanged(self):
        factors = _factors()
        plain = GlueSource(factors).propose(100, beam=[], rng=random.Random(0))
        carried = GlueSource(factors, carry_lower=True).propose(
            100, beam=[], rng=random.Random(0))
        self.assertEqual([c["state"] for c in plain], [c["state"] for c in carried])
        for child in plain:
            ledger = child["ledger"]
            self.assertEqual((ledger.full.lower, ledger.full.upper), (0, None))
            self.assertEqual(set(child["provenance"]), {"constructor", "seams", "factors"})
        # Every pair source now reports its screen counts; only
        # the lower-endpoint counts are left to ``carry_lower``.
        self.assertNotIn("glue_lower_bounds", GlueSource(factors).diagnostics())
        self.assertEqual(GlueSource(factors).checkpoint_attrs,
                         ("pairs", "shuffled", "counts"))


class FrontierSearchTests(unittest.TestCase):

    def _report(self, carry):
        seeds = _pool()
        factors = [seeds["10-2-3-b"], dict(seeds["10-2-3-b"], label="10-2-3-b-copy")]
        search = FrontierSearch(BOARD, [GlueSource(factors, carry_lower=carry)],
                                search=SEARCH, confirm=False)
        return search.run(rounds=1, per_round=4)

    def test_a_glue_child_reports_its_lower_endpoint(self):
        report = self._report(True)
        self.assertTrue(report["promising"])
        for find in report["promising"]:
            self.assertEqual((find["d_lower"], find["d_lower_X"], find["d_lower_Z"]),
                             (3, 3, 3))
            self.assertEqual(find["provenance"]["lower_derivation"][:12], "C-DIRECT-SUM")
            self.assertTrue(any("10-2-3-b" in str(c.get("source"))
                                for c in find["d_lower_basis"]))
        self.assertNotIn("contradicted", report)
        self.assertIn("glue_lower_bounds", report["sources"]["E-GLUE"]["diagnostics"])

    def test_without_the_option_no_lower_endpoint_is_reported(self):
        report = self._report(False)
        self.assertTrue(report["promising"])
        for find in report["promising"]:
            self.assertFalse(any(key.startswith("d_lower") for key in find))
        self.assertNotIn("glue_lower_bounds", report["sources"]["E-GLUE"]["diagnostics"])


class RunnerTests(unittest.TestCase):

    def _run(self, root, *flags):
        from machine.experiments import frontier_search_run
        out = os.path.join(root, "report.json")
        with contextlib.redirect_stderr(io.StringIO()):
            frontier_search_run.main([
                "--board", os.path.join(root, "codes"), "--sources", "E-GLUE",
                "--parent-pool", POOL, "--factor-max-n", "40", "--rounds", "1",
                "--per-round", "4", "--output", out, *flags])
        with open(out) as fh:
            return json.load(fh)

    def test_the_flag_turns_the_lower_endpoints_on(self):
        seeds = _pool()
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "codes"))
            for slug in ("10-2-3-b", "31-15-3-b"):
                with open(os.path.join(root, "codes", slug + ".json"), "w") as fh:
                    json.dump(candidate_document(seeds[slug]["state"],
                                                 seeds[slug]["ledger"]), fh)
            plain = self._run(root)
            carried = self._run(root, "--glue-lower-bounds")
        self.assertNotIn("glue_lower_bounds", plain["sources"]["E-GLUE"]["diagnostics"])
        counts = carried["sources"]["E-GLUE"]["diagnostics"]["glue_lower_bounds"]
        self.assertGreater(counts["carried"], 0)
        finds = carried["promising"] + carried.get("contradicted", [])
        self.assertTrue(finds)
        self.assertTrue(all(find.get("d_lower") == 2 for find in carried["promising"]))
        self.assertFalse(any("d_lower" in find for find in plain["promising"]))


if __name__ == "__main__":
    unittest.main()
