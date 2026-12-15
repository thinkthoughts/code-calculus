"""Coset witness search and its export fallback.

The enumeration in `export_challenge_entry` cannot reach logicals of a large
code (weight-ordered supports under a fixed budget). These tests mock that
enumeration to find nothing, so the only route to a witness is the coset
search, and check that the exported witness is valid in the state.
"""

import copy
import json
import os
import unittest
from unittest import mock

from machine.intervals import validate_witness
from machine.parent_pool import ledger_from_record
from machine.priced_calculus import export_challenge_entry
from machine.witness_search import (
    coset_generators,
    coset_witness,
    information_set_witness,
)

HERE = os.path.dirname(os.path.abspath(__file__))
FIXTURE = os.path.join(HERE, "fixtures", "qldpc_16_6_4_parent.json")


def _parent():
    with open(FIXTURE) as fh:
        record = json.load(fh)
    state, ledger = ledger_from_record(record)
    return record, state, ledger


class CosetWitnessTest(unittest.TestCase):

    def test_witness_validates_for_both_sectors(self):
        _, state, _ = _parent()
        for side in ("X", "Z"):
            support = coset_witness(state, side, iterations=3000)
            self.assertIsNotNone(support)
            validate_witness(state, side, support, len(support))

    def test_no_logical_class_gives_none(self):
        _, state, _ = _parent()
        with mock.patch("machine.witness_search.coset_generators",
                        return_value=([], [])):
            self.assertIsNone(coset_witness(state, "X", iterations=10))

    def test_reps_are_valid_logical_classes(self):
        _, state, _ = _parent()
        reps, _ = coset_generators(state, "X")
        self.assertEqual(len(reps), 6)  # k = 6 on [[16,6,4]]
        for rep in reps:
            support = tuple(q for q in state.Q if rep >> q & 1)
            validate_witness(state, "X", support, len(support))


def _open_repetition(length):
    """Open repetition-code checks: length - 1 rows, full rank."""
    return [[1 if c in (r, r + 1) else 0 for c in range(length)]
            for r in range(length - 1)]


class SingleLogicalAnnealTest(unittest.TestCase):
    """With k = 1 a representative move often lands in the stabilizer class.

    The hypergraph product of the open rep(7) code with itself is
    [[85, 1, 7]]. Without rejecting trivial-class moves the anneal spent most
    of its steps among stabilizers and returned weight 12 in the X sector.
    """

    def test_rep7_hgp_witness_reaches_distance(self):
        from machine.constructors import hypergraph_product
        H = _open_repetition(7)
        state, _ = hypergraph_product(H, H)
        self.assertEqual(len(state.Q), 85)
        for side in ("X", "Z"):
            reps, _ = coset_generators(state, side)
            self.assertEqual(len(reps), 1)
            support = coset_witness(state, side)
            self.assertIsNotNone(support)
            validate_witness(state, side, support, len(support))
            self.assertEqual(len(support), 7, side)


class ExportFallbackTest(unittest.TestCase):

    def test_export_succeeds_when_enumeration_finds_nothing(self):
        record, state, ledger = _parent()
        record = dict(record, provenance={"construction": "fixture",
                                          "origin": "test",
                                          "model": "test", "date": "2026-12-04"})
        ledger = copy.deepcopy(ledger)
        ledger.witnesses = {"X": [], "Z": []}
        with mock.patch("machine.planner.tighten_ledger_with_search",
                        side_effect=lambda st, lg, **kw: (lg, {})):
            entry = export_challenge_entry(
                record, state, ledger, "fallback", "test", "2026-12-04")
        for side in ("X", "Z"):
            witness = entry["distance"][side]["witness"]
            self.assertTrue(witness)



class InformationSetWitnessTest(unittest.TestCase):
    """Information-set sampling over the logical cosets of one sector."""

    def test_rep7_hgp_reaches_distance_in_both_sectors(self):
        from machine.constructors import hypergraph_product
        H = _open_repetition(7)
        state, _ = hypergraph_product(H, H)
        for side in ("X", "Z"):
            support, run = information_set_witness(state, side, trials=16)
            validate_witness(state, side, support, len(support))
            self.assertEqual(len(support), 7, side)
            self.assertLessEqual(run, 16)

    def test_agrees_with_the_oracle_on_random_small_codes(self):
        import random
        from machine.oracle import exact_distances
        from machine.test_support_search import random_css
        rng = random.Random(4120)
        checked = 0
        for _ in range(120):
            state = random_css(rng, rng.randint(2, 8))
            exact = exact_distances(state)
            for side in ("X", "Z"):
                support, _ = information_set_witness(state, side, trials=24)
                if exact[side] is None:
                    self.assertIsNone(support)
                    continue
                validate_witness(state, side, support, len(support))
                self.assertGreaterEqual(len(support), exact[side])
                self.assertEqual(len(support), exact[side])
                checked += 1
        self.assertGreater(checked, 60)

    def test_zero_trials_and_determinism(self):
        _, state, _ = _parent()
        self.assertEqual(information_set_witness(state, "X", trials=0), (None, 0))
        self.assertEqual(information_set_witness(state, "Z", trials=5, seed=3),
                         information_set_witness(state, "Z", trials=5, seed=3))
        with self.assertRaises(ValueError):
            information_set_witness(state, "X", trials=-1)

    def test_stop_at_ends_the_search_early(self):
        _, state, _ = _parent()
        support, run = information_set_witness(state, "X", trials=50, stop_at=16)
        self.assertIsNotNone(support)
        self.assertEqual(run, 1)

    def test_backend_receives_the_contract_and_its_witness_is_validated(self):
        _, state, _ = _parent()
        calls = []

        def backend(st, side, *, trials, seed, stop_at):
            calls.append((side, trials, seed, stop_at))
            support, _run = information_set_witness(st, side, trials=trials,
                                                    seed=seed, stop_at=stop_at)
            # Deliberately unsorted, with an inflated run count: the
            # wrapper sorts and caps at the budget.
            return tuple(reversed(support)), 10 ** 9

        backend.name = "fake-accel"
        support, run = information_set_witness(state, "X", trials=24, seed=5,
                                               stop_at=3, backend=backend)
        self.assertEqual(calls, [("X", 24, 5, 3)])
        self.assertEqual(run, 24)
        self.assertEqual(list(support), sorted(support))
        validate_witness(state, "X", support, len(support))
        from machine.witness_search import witness_backend_name
        self.assertEqual(witness_backend_name(backend), "fake-accel")
        self.assertEqual(witness_backend_name(None), "python")

    def test_backend_invalid_support_is_dropped_and_zero_trials_skips_it(self):
        _, state, _ = _parent()

        def bogus(st, side, *, trials, seed, stop_at):
            if trials == 0:
                raise AssertionError("must not be called with zero trials")
            return (10 ** 6,), trials

        self.assertEqual(information_set_witness(state, "X", trials=0, backend=bogus),
                         (None, 0))
        self.assertEqual(information_set_witness(state, "X", trials=7, backend=bogus),
                         (None, 7))


if __name__ == "__main__":
    unittest.main()
