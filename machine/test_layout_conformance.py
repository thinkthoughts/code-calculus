"""Conformance entry point for the layout cells.

The cells are `spec/JUDGMENT_LAYER.md` section 2d.5, transcribed in
`machine/semantics.json` under `layout_cells`; the harness is
`machine/experiments/layout_conformance_harness.py`. The honesty tests here
pin the section 2d.3 predicate the harness and the consumer share.
"""

import json
import os
import random
import sys
import unittest
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
EXP = os.path.join(HERE, "experiments")
for path in (EXP, HERE):
    if path not in sys.path:
        sys.path.insert(0, path)

import layout_conformance_harness as harness  # noqa: E402
from machine.priced_calculus import (  # noqa: E402
    CodeState,
    DistanceLedger,
    child_layout,
    export_challenge_entry,
    honest_rescale,
    interaction_radius_squared,
    layout_honest,
    layout_honesty_report,
    layout_is_honest,
    locality_class,
    radius_decimal,
    run_sequence,
)


class LayoutConformanceTests(unittest.TestCase):
    def test_seeded_graft_increases_the_radius_within_the_factor_of_two(self):
        # The naive non-increase is false and the factor-of-two bound holds:
        # the one example the suite always carries, checked on exact squares.
        state, layout, layers = harness.seeded_graft_increase_case()
        parent_sq = harness.radius_sq(layout, state)
        child = state.graft(0, "X", ["a1", "a2"])
        child_sq = harness.radius_sq(harness.restrict(layout, child), child)
        self.assertEqual(parent_sq, Fraction(5))
        self.assertEqual(child_sq, Fraction(16))
        self.assertGreater(child_sq, parent_sq)
        self.assertLessEqual(child_sq, 4 * parent_sq)
        self.assertTrue(harness.honest(harness.restrict(layout, child), layers))

    def test_small_random_run_has_no_violations(self):
        rng = random.Random(20261110)
        total = 0
        for index in range(25):
            n = rng.randint(3, 5)
            state = harness.random_state(rng, list(range(n)))
            layers = 1 + index % 2
            layout = harness.random_layout(rng, state.Q, layers, dishonest=index % 5 == 4)
            violations, _coverage = harness.run_case(rng, state, layout, layers)
            self.assertEqual(violations, [], violations[:3])
            total += len(violations)
        self.assertEqual(total, 0)

    def test_suite_transits_every_move_and_observes_every_non_transfer_case(self):
        report = harness.run_suite(cases=60, seed=7)
        self.assertEqual(report["total_violations"], 0, report["violation_shapes"][:3])
        self.assertEqual(report["moves_never_transited"], [])
        self.assertEqual(report["required_observations_missing"], [])
        # Both directions of P-REBASE occur, so no monotone cell could hold.
        self.assertGreaterEqual(report["coverage"]["rebase_increases"], 1)
        self.assertGreaterEqual(report["coverage"]["rebase_decreases"], 1)


class HonestyPredicateTests(unittest.TestCase):
    """Section 2d.3: at most `layers` qubits per site, distinct sites >= 1 apart."""

    def test_two_qubits_on_one_site_are_honest_in_two_layers_only(self):
        coordinates = [[0, 0], [0, 0], [1, 0]]
        self.assertTrue(layout_is_honest(coordinates, 2))
        self.assertFalse(layout_is_honest(coordinates, 1))

    def test_sites_closer_than_one_are_dishonest_exactly(self):
        self.assertFalse(layout_is_honest([[0, 0], ["0.5", 0]], 1))
        self.assertFalse(layout_is_honest([[0, 0], [0.999, 0]], 2))
        self.assertTrue(layout_is_honest([[0, 0], [1, 0]], 1))
        # Three-dimensional sites and exact rational strings are read exactly.
        self.assertTrue(layout_is_honest([[0, 0, 0], ["0.6", "0.8", 0]], 1))
        self.assertFalse(layout_is_honest([[0, 0, 0], ["0.6", "0.7", 0]], 1))

    def test_malformed_input_is_dishonest_rather_than_raising(self):
        self.assertFalse(layout_is_honest([[0, 0], None], 1))
        self.assertFalse(layout_is_honest([[0, 0], ["x", 0]], 1))
        self.assertFalse(layout_is_honest([[0, 0]], 0))
        self.assertFalse(layout_is_honest([[0, 0]], True))

    def test_document_honesty_reads_the_layer_count(self):
        document = {"n": 3, "locality": {"coordinates": [[0, 0], [0, 0], [1, 0]],
                                         "layers": 2}}
        self.assertTrue(layout_honest(document))
        document["locality"]["layers"] = 1
        self.assertFalse(layout_honest(document))
        document["locality"]["layers"] = 0
        self.assertFalse(layout_honest(document))
        del document["locality"]["layers"]
        self.assertFalse(layout_honest(document))
        self.assertTrue(layout_honest({"n": 3}))

    def test_a_bilayer_code_with_shared_sites_receives_the_bilayer_class(self):
        # Before 2026-11-10 the consumer read this layout as dishonest and
        # assigned `unrestricted`; section 2d.3 allows two qubits per site in
        # two layers, and the radius sqrt(2) is under the bilayer cap.
        document = {
            "schema_version": "0.5", "name": "bilayer", "code_type": "CSS",
            "n": 4, "k": 2,
            "checks": {"X": [[0, 1, 2]], "Z": [[1, 2, 3]]},
            "distance": {"d": 1,
                         "X": {"value": 1, "confidence": "upper_bound", "witness": [0]},
                         "Z": {"value": 1, "confidence": "upper_bound", "witness": [3]}},
            "provenance": {"authors": ["test"], "construction": "fixture",
                           "date": "2026-11-10", "origin": "submission"},
            "locality": {"coordinates": [[0, 0], [0, 0], [1, 1], [1, 1]], "layers": 2},
        }
        CodeState.from_challenge(document)
        _state, _ledger, trace = run_sequence(document, [{"op": "C-SKIP"}])
        self.assertEqual(trace[0]["locality_class"], "local-2d-bilayer")
        self.assertEqual(locality_class(Fraction(2), 2), "local-2d-bilayer")


# The offending pair measured on the challenge parents: two
# float sites whose float spacing reads just under 1 and whose exact
# squared spacing is also just under 1, so the exact section 2d.3 verdict
# is dishonest while the board's float band (1 - 1e-9) still admits it.
FLOAT_NOISE_COORDINATES = [[5.0, 5.196152422706632], [4.5, 6.06217782649107]]


class LayoutTransportExactnessTests(unittest.TestCase):
    def test_child_layout_preserves_a_decimal_string_coordinate_exactly(self):
        parent = {
            "schema_version": "0.5", "name": "string transport", "code_type": "CSS",
            "n": 4, "k": 2,
            "checks": {"X": [[0, 1]], "Z": [[0, 1]]},
            "distance": {"d": 1,
                         "X": {"value": 1, "confidence": "upper_bound", "witness": [2]},
                         "Z": {"value": 1, "confidence": "upper_bound", "witness": [2]}},
            "provenance": {"authors": ["test"], "construction": "fixture",
                           "date": "2026-12-13", "origin": "submission"},
            "locality": {"coordinates": [["0.1", 0], [1, 0], [2, 0], [3, 0]],
                         "layers": 1},
        }
        state = CodeState.from_challenge(parent)
        layout = child_layout(parent, state)
        # Exact transport: "0.1" travels as Fraction(1, 10), not through
        # the binary64 nearest to 0.1.
        self.assertEqual(layout["coordinates"][0], [Fraction(1, 10), Fraction(0)])
        self.assertIsInstance(layout["coordinates"][0][0], Fraction)
        self.assertNotEqual(layout["coordinates"][0][0], Fraction(0.1))


class FloatNoiseDiagnosticAndRescaleTests(unittest.TestCase):
    """Sections 2d.3-2d.4 as amended: the exact predicate is
    untouched; the diagnostic reports the float band and the rescale
    repairs a supplied layout consumer-side."""

    def test_float_noise_pair_is_dishonest_exactly_but_within_the_band(self):
        coordinates = FLOAT_NOISE_COORDINATES
        self.assertFalse(layout_is_honest(coordinates, 1))
        report = layout_honesty_report(coordinates, 1)
        self.assertFalse(report["exact_honest"])
        self.assertTrue(report["within_float_noise"])
        self.assertLess(report["min_spacing_float"], 1.0)
        self.assertGreaterEqual(report["min_spacing_float"], 1.0 - 1e-9)
        exact_squared = Fraction(report["min_spacing_squared_exact"])
        self.assertLess(exact_squared, 1)
        self.assertGreaterEqual(
            exact_squared, Fraction(10 ** 9 - 1, 10 ** 9) ** 2)
        self.assertEqual(report["offending_pairs"], [coordinates])
        self.assertEqual(report["occupancy_violations"], [])
        json.dumps(report)  # the report is JSON-serializable as returned

    def test_spacing_below_the_band_is_not_float_noise(self):
        report = layout_honesty_report([[0, 0], [0.999, 0]], 1)
        self.assertFalse(report["exact_honest"])
        self.assertFalse(report["within_float_noise"])
        self.assertEqual(report["offending_pairs"], [[[0, 0], [0.999, 0]]])

    def test_malformed_input_reports_dishonest_rather_than_raising(self):
        for coordinates, layers in [
                ([[0, 0], None], 1), ([[0, 0], ["x", 0]], 1), (None, 1),
                ("not points", 1), ([[0, 0], [1, 0]], 0),
                ([[0, 0], [1, 0]], True)]:
            report = layout_honesty_report(coordinates, layers)
            self.assertFalse(report["exact_honest"], (coordinates, layers))

    def test_occupancy_violation_is_reported_and_unrepairable_by_scaling(self):
        coordinates = [[0, 0], [0, 0], [2, 0]]
        report = layout_honesty_report(coordinates, 1)
        self.assertFalse(report["exact_honest"])
        self.assertEqual(len(report["occupancy_violations"]), 1)
        self.assertEqual(report["occupancy_violations"][0]["count"], 2)
        self.assertIsNone(honest_rescale(coordinates, 1))
        # The same layout in two layers is honest and needs no scale.
        self.assertEqual(honest_rescale(coordinates, 2)[1], Fraction(1))

    def test_honest_rescale_is_exact_minimal_and_scales_the_radius(self):
        coordinates = FLOAT_NOISE_COORDINATES
        scaled, factor = honest_rescale(coordinates, 1)
        self.assertEqual(factor, Fraction(1000000001, 1000000000))
        self.assertTrue(layout_is_honest(scaled, 1))
        # Minimal on the 1e-9 grid: one grid step less is the identity
        # scale, which is exactly dishonest on this pair.
        previous = factor - Fraction(1, 10 ** 9)
        self.assertEqual(previous, Fraction(1))
        self.assertFalse(layout_is_honest(
            [[previous * value for value in point] for point in coordinates], 1))
        # Every distance scales by the factor, so the squared radius
        # scales by its square, exactly.
        supports = [[0, 1]]
        self.assertEqual(
            interaction_radius_squared(scaled, supports),
            factor ** 2 * interaction_radius_squared(coordinates, supports))
        # An already-honest layout is returned at factor 1.
        self.assertEqual(honest_rescale([[0, 0], [1, 0]], 1)[1], Fraction(1))


def _float_noise_parent():
    return {
        "schema_version": "0.5", "name": "float-noise fixture", "code_type": "CSS",
        "n": 5, "k": 3,
        "checks": {"X": [[0, 1]], "Z": [[2, 3]]},
        "distance": {"d": 1,
                     "X": {"value": 1, "confidence": "upper_bound", "witness": [4]},
                     "Z": {"value": 1, "confidence": "upper_bound", "witness": [4]}},
        "provenance": {"authors": ["test"], "construction": "fixture",
                       "date": "2026-12-13", "origin": "submission"},
        "locality": {"coordinates": [list(point) for point in FLOAT_NOISE_COORDINATES]
                     + [[10.0, 0.0], [12.0, 0.0], [14.0, 0.0]],
                     "layers": 1},
    }


class RepairExportTests(unittest.TestCase):
    def _export(self, parent, **kwargs):
        state = CodeState.from_challenge(parent)
        ledger = DistanceLedger.from_challenge(state, parent, None)
        return export_challenge_entry(
            parent, state, ledger, "layout probe", "probe", "2026-12-13", **kwargs)

    def test_repair_export_emits_honest_json_numbers_with_recomputed_radius(self):
        parent = _float_noise_parent()
        default = self._export(parent)
        repaired = self._export(parent, repair_float_noise=True)
        # Default off: the inherited layout is exported unchanged.
        self.assertEqual(default["locality"]["coordinates"],
                         parent["locality"]["coordinates"])
        self.assertNotIn("rescaled", default["provenance"]["notes"])
        self.assertFalse(layout_is_honest(
            default["locality"]["coordinates"], default["locality"]["layers"]))
        # Repaired: plain JSON numbers, exactly honest as emitted, with
        # the factor named in the provenance and the claim recomputed on
        # the emitted coordinates.
        for exported in (default, repaired):
            json.dumps(exported)
            for point in exported["locality"]["coordinates"]:
                for value in point:
                    self.assertIsInstance(value, (int, float))
                    self.assertNotIsInstance(value, bool)
        self.assertTrue(layout_is_honest(
            repaired["locality"]["coordinates"], repaired["locality"]["layers"]))
        self.assertIn("1000000001/1000000000", repaired["provenance"]["notes"])
        self.assertIn("1.000000001", repaired["provenance"]["notes"])
        self.assertIn("rescaled", repaired["provenance"]["notes"])
        supports = repaired["checks"]["X"] + repaired["checks"]["Z"]
        self.assertEqual(
            repaired["locality"]["interaction_radius"],
            radius_decimal(interaction_radius_squared(
                repaired["locality"]["coordinates"], supports), 4))
        self.assertGreater(repaired["locality"]["interaction_radius"],
                           default["locality"]["interaction_radius"])

    def test_repair_flag_on_an_honest_layout_changes_nothing(self):
        parent = _float_noise_parent()
        parent["locality"]["coordinates"] = [[0.0, 0.0], [1.0, 0.0], [2.0, 0.0],
                                             [4.0, 0.0], [6.0, 0.0]]
        repaired = self._export(parent, repair_float_noise=True)
        self.assertEqual(repaired["locality"]["coordinates"],
                         parent["locality"]["coordinates"])
        self.assertNotIn("rescaled", repaired["provenance"]["notes"])


if __name__ == "__main__":
    unittest.main()
