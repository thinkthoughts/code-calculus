"""Constructor samplers and the qldpc-challenge gate verifier.

The samplers must build codes that pass `construct`'s premises at board
sizes, and the gate verifier must read the challenge verifier's report the
way the board does. The gate tests run a stand-in ``qldpc_verify.py`` so
they need no challenge checkout.
"""

import json
import os
import random
import tempfile
import textwrap
import unittest

from machine.challenge_gate import (
    candidate_document,
    challenge_gate_verifier,
    read_gate_report,
)
from machine.constructor_samplers import (
    SAMPLERS,
    ConstructorSource,
    classical_distance,
    nullspace,
    quasi_cyclic,
)
from machine.constructors import construct
from machine.intervals import DistanceLedger
from machine.planner import tighten_ledger_with_search

BB72 = {"constructor": "L-GROUP-ALGEBRA", "group": [6, 6],
        "a": [(3, 0), (0, 1), (0, 2)], "b": [(0, 3), (1, 0), (2, 0)]}


class HelperTests(unittest.TestCase):

    def test_nullspace_and_classical_distance(self):
        hamming = [[1, 0, 1, 0, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 0, 0, 1, 1, 1, 1]]
        basis = nullspace(hamming, 7)
        self.assertEqual(len(basis), 4)
        for x in basis:
            self.assertTrue(all(sum(a * b for a, b in zip(row, x)) % 2 == 0
                                for row in hamming))
        self.assertEqual(classical_distance(hamming, 7), 3)
        self.assertIsNone(classical_distance([[1, 0], [0, 1]], 2))

    def test_quasi_cyclic_blocks(self):
        matrix = quasi_cyclic(3, [[[1], [0, 2]]])
        self.assertEqual(matrix[0], [0, 1, 0, 1, 0, 1])
        self.assertEqual(len(matrix), 3)


class SamplerTests(unittest.TestCase):

    # Codes with a logical are rare for these samplers (see their docstrings);
    # every other sampler must build some within a few draws.
    RARE = {"L-BRUHAT"}
    # Every built draw of these samplers observed here is a code the board's
    # connectivity rule refuses (lengths 60 to 200: `L-MAPPING-CONE` 220 of 220
    # at seeds 0 to 3, `PP-SCALE` 46 of 46 at seeds 0 to 5), so the source
    # now proposes none of them; the frontier search dropped each one before.
    DISCONNECTED = {"L-MAPPING-CONE", "PP-SCALE"}

    def test_every_sampler_builds_codes_with_logicals(self):
        from machine.connectivity import board_connected
        for name in SAMPLERS:
            rare = name in self.RARE
            source = ConstructorSource(
                name, range(60, 200, 6), [], max_tries=2 if rare else 20
            )
            out = source.propose(1 if rare else 3, beam=[], rng=random.Random(11))
            if name in self.DISCONNECTED:
                self.assertEqual(out, [], name)
                self.assertGreater(source.diagnostics()["disconnected"], 0, name)
            elif not rare:
                self.assertTrue(out, name)
            for candidate in out:
                state = candidate["state"]
                state.validate()
                self.assertTrue(board_connected(state), name)
                self.assertGreaterEqual(state.k(), 1, name)
                self.assertEqual(candidate["provenance"]["constructor"], name)
                self.assertIsNone(candidate["ledger"].full.upper)

    def test_specs_are_not_repeated_and_unknown_constructors_refused(self):
        source = ConstructorSource("L-LIFTED", [60], [])
        rng = random.Random(3)
        first = source.propose(4, beam=[], rng=rng)
        second = source.propose(4, beam=[], rng=rng)
        specs = [repr(c["provenance"]["spec"]) for c in first + second]
        self.assertEqual(len(specs), len(set(specs)))
        from machine.priced_calculus import Malformed
        with self.assertRaises(Malformed):
            ConstructorSource("X-GAUGING", [60], [])


class GateTests(unittest.TestCase):

    def test_board_limits_are_read_from_the_checkout(self):
        from machine.challenge_gate import board_limits_from_checkout
        from machine.frontier_search import BOARD_LIMITS
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "verify"))
            with open(os.path.join(root, "verify", "qldpc_verify.py"), "w") as fh:
                fh.write("BASE_MAX_N = 700\nMAX_N = 1_000\nEXT_MAX_CHECK_WEIGHT = 8\n"
                         "EXT_MAX_D = 40\n# limits\nMAX_CHECK_WEIGHT = 32\n")
            self.assertEqual(board_limits_from_checkout(root), BOARD_LIMITS)
            with open(os.path.join(root, "verify", "qldpc_verify.py"), "w") as fh:
                fh.write("BASE_MAX_N = 700\n")
            with self.assertRaises(ValueError):
                board_limits_from_checkout(root)

    @unittest.skipUnless(os.environ.get("QLDPC_CHALLENGE_DIR"),
                         "set QLDPC_CHALLENGE_DIR to a qldpc-challenge checkout")
    def test_board_limits_match_the_challenge_verifier(self):
        # Drift check: BOARD_LIMITS mirrors the verifier's constants.
        from machine.challenge_gate import board_limits_from_checkout
        from machine.frontier_search import BOARD_LIMITS
        self.assertEqual(board_limits_from_checkout(os.environ["QLDPC_CHALLENGE_DIR"]),
                         BOARD_LIMITS)

    def _bb72(self):
        state = construct(BB72)["state"]
        ledger, _ = tighten_ledger_with_search(
            state, DistanceLedger.for_constructed(state), budget=8, max_weight=1,
            information_set_trials=8)
        return state, ledger

    def test_candidate_document(self):
        state, ledger = self._bb72()
        doc = candidate_document(state, ledger)
        self.assertEqual((doc["n"], doc["k"], doc["distance"]["d"]), (72, 12, 6))
        self.assertEqual(doc["provenance"]["origin"], "submission")
        self.assertEqual(len(doc["distance"]["X"]["witness"]), 6)
        with self.assertRaises(ValueError):
            candidate_document(state, DistanceLedger.for_constructed(state))

    def test_read_gate_report(self):
        passing = {"ok": True, "checks": [{"check": "schema_valid", "ok": True}],
                   "earned_distance": {"d": {"value": 6, "tier": "upper_bound"}}}
        self.assertEqual(read_gate_report(passing),
                         {"d": 6, "passes": True, "tier": "upper_bound", "failed": []})
        refuted = {"ok": False, "checks": [
            {"check": "distance_not_refuted", "ok": False,
             "detail": "RIS found weight-4 logical"}],
            "earned_distance": {"d": {"value": 6, "tier": "upper_bound"}}}
        self.assertEqual(read_gate_report(refuted)["d"], 4)
        self.assertFalse(read_gate_report(refuted)["passes"])

    def test_verifier_runs_the_challenge_script(self):
        state, ledger = self._bb72()
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "verify"))
            with open(os.path.join(root, "verify", "qldpc_verify.py"), "w") as fh:
                fh.write(textwrap.dedent('''
                    import json, sys
                    doc = json.load(open(sys.argv[1]))
                    print(json.dumps({"ok": True, "checks": [],
                        "earned_distance": {"d": {"value": doc["distance"]["d"],
                                                  "tier": "upper_bound"}}}))
                '''))
            verify = challenge_gate_verifier(root)
            self.assertTrue(verify.takes_ledger)
            self.assertEqual(verify(state, ledger),
                             {"d": 6, "passes": True, "tier": "upper_bound", "failed": []})
            self.assertIsNone(verify(state, DistanceLedger.for_constructed(state)))
        with self.assertRaises(FileNotFoundError):
            challenge_gate_verifier("/nonexistent")


class CompositeSourceTests(unittest.TestCase):
    """Quotients, Clifford images, pullbacks, pushouts and glues."""

    def _factors(self):
        from machine.test_planner_reach import toric
        states = [toric(2), toric(3), construct({"constructor": "L-HGP",
                  "H1": [[1, 1, 0], [0, 1, 1]], "H2": [[1, 1, 0], [0, 1, 1]]})["state"]]
        return [{"state": s, "ledger": DistanceLedger.for_constructed(s), "label": str(i)}
                for i, s in enumerate(states)]

    def test_quotient_uses_the_constructor_symmetry(self):
        from machine.composite_sources import QuotientSource
        result = construct(BB72)
        beam = [{"state": result["state"], "ledger": DistanceLedger.for_constructed(result["state"]),
                 "symmetry": result["symmetry"], "label": "bb72"}]
        out = QuotientSource().propose(4, beam=beam, rng=random.Random(0))
        self.assertTrue(out)
        for c in out:
            self.assertLess(c["state"].n(), 72)
            self.assertGreaterEqual(c["state"].k(), 1)

    def test_clifford_image_of_a_css_entry_written_as_stabilizer(self):
        from machine.composite_sources import CliffordImageSource
        steane = {"name": "steane", "n": 7, "code_type": "stabilizer", "checks": {"S": [
            {"X": [3, 4, 5, 6]}, {"X": [1, 2, 5, 6]}, {"X": [0, 2, 4, 6]},
            {"Z": [3, 4, 5, 6]}, {"Z": [1, 2, 5, 6]}, {"Z": [0, 2, 4, 6]}]}}
        source = CliffordImageSource([steane])
        out = source.propose(2, beam=[], rng=random.Random(0))
        self.assertEqual([(c["state"].n(), c["state"].k()) for c in out], [(7, 1)])
        self.assertTrue(source.exhausted())

    def test_pair_sources_build_children(self):
        from machine.composite_sources import GlueSource, PullbackSource, PushoutSource
        for cls in (PullbackSource, PushoutSource, GlueSource):
            source = cls(self._factors())
            out = source.propose(3, beam=[], rng=random.Random(1))
            for c in out:
                c["state"].validate()
                self.assertGreaterEqual(c["state"].k(), 1, cls.name)
                self.assertIsNone(c["ledger"].full.upper)


if __name__ == "__main__":
    unittest.main()
