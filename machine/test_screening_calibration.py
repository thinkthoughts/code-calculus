"""The screening-calibration measurement (offline, fake backend)."""

import contextlib
import io
import json
import os
import tempfile
import unittest
from unittest import mock

from machine.constructors import construct
from machine.experiments import screening_calibration as calibration
from machine.experiments.screening_calibration import (
    _band,
    measure_backends,
    measure_sector,
    read_backend_rows,
    run_backend_calibration,
    summarize_backends,
)
from machine.witness_search import information_set_witness

BB72 = {"constructor": "L-GROUP-ALGEBRA", "group": [6, 6],
        "a": [(3, 0), (0, 1), (0, 2)], "b": [(0, 3), (1, 0), (2, 0)]}


class MeasureSectorTests(unittest.TestCase):

    def test_bands(self):
        self.assertEqual(_band(100), "100-199")
        self.assertEqual(_band(250), "200-299")
        self.assertEqual(_band(600), "450-600")
        self.assertEqual(_band(50), "other")

    def test_measure_with_the_pure_sampler(self):
        state = construct(BB72)["state"]
        measured = measure_sector(
            state, "X", backend=None, schedule_trials=16,
            confirm_trials=64, reference_trials=256, seed=3)
        self.assertEqual(set(measured["weights"]),
                         {"schedule", "confirm", "reference"})
        # The reference is the deepest search: nothing measured deeper
        # than it, and overstatement agrees with the weights.
        for label in ("schedule", "confirm"):
            weight = measured["weights"][label]
            reference = measured["weights"]["reference"]
            expected = reference is not None and (weight is None or weight > reference)
            self.assertEqual(measured["overstated"][label], expected)
        support, _run = information_set_witness(state, "X", trials=64, seed=3)
        self.assertIsNotNone(support)


class FakeDem:
    """A backend whose searches are the pure sampler's, with the calls logged."""

    name = "fake"

    def __init__(self):
        self.both, self.single = [], []

    def __call__(self, state, side, *, trials, seed, stop_at=None):
        self.single.append(trials)
        return information_set_witness(state, side, trials=min(trials, 40),
                                       seed=seed, stop_at=stop_at)

    def prune_both(self, state, d_star, *, trials, seed):
        self.both.append(trials)
        support, _ = information_set_witness(state, "X", trials=min(trials, 40),
                                             seed=seed)
        return ({"X": support} if support else {}), trials


class CompareBackendsTests(unittest.TestCase):

    def setUp(self):
        self.state = construct(BB72)["state"]

    def test_the_reference_is_deeper_than_every_search(self):
        dem = FakeDem()
        row = measure_backends(self.state, 7, dem=dem, seed=3)
        depth = sum(calibration.depth_schedule(72, 7))
        for cells in row["sectors"].values():
            deepest = max(c["trials"] for label, c in cells.items()
                          if label != "reference")
            self.assertEqual(cells["reference"]["trials"], 2 * deepest)
            self.assertEqual(cells["pure"]["trials"], depth)
            self.assertEqual(cells["prune@1"]["trials"], depth)
        # The both-sectors call runs at the multiple asked for, whatever
        # fraction `reach_prune` applies.
        self.assertEqual(dem.both, [int(depth * m)
                                    for m in calibration.PRUNE_MULTIPLIERS])
        for side, cells in row["sectors"].items():
            for cell in cells.values():
                self.assertGreaterEqual(cell["weight"], row["best"][side])
        json.dumps(row)
        self.assertNotIn("pure", measure_backends(
            self.state, 7, dem=dem, pure=False)["sectors"]["X"])

    def _row(self, parent, best, d_star, weights, drops):
        return {"parent": parent, "neighbour": 0, "band": "100-199",
                "d_star": d_star, "best": {"X": best, "Z": best},
                "sectors": {side: {label: {"trials": 1, "weight": w, "cpu": 1.0}
                                   for label, w in weights.items()}
                            for side in ("X", "Z")},
                "drops": {m: {"trials": 1, "drop": d, "cpu": 1.0}
                          for m, d in drops.items()}}

    def test_summary(self):
        rows = [
            self._row("a", 8, 9, {"pure": 8, "prune@1": 10}, {"1": False, "2": True}),
            self._row("b", 9, 9, {"prune@1": 9}, {"1": False, "2": False}),
            self._row("c", 8, 9, {"prune@1": None}, {"1": True, "2": True})]
        summary = summarize_backends(rows)
        self.assertEqual(summary["overstated"], {
            "pure": (0, 2, 2.0), "prune@1": (4, 6, 6.0)})
        self.assertEqual(summary["drops"], {
            "both@1": (1, 2, 3.0), "both@2": (2, 2, 3.0), "pure": (1, 2, 2.0)})

    def test_shards_resume_and_merge(self):
        parents = [{"slug": "p%d" % i} for i in range(3)]
        with tempfile.TemporaryDirectory() as root, \
                mock.patch.object(calibration, "board_entries", lambda d: []), \
                mock.patch.object(calibration, "reach_threshold", lambda *a: 7), \
                mock.patch.object(calibration, "sample_parents",
                                  lambda d, count: parents), \
                mock.patch.object(calibration, "candidate_states",
                                  lambda parent, count: [self.state] * count):
            paths = [os.path.join(root, "s%d.jsonl" % i) for i in range(2)]
            for i, path in enumerate(paths):
                run_backend_calibration(root, FakeDem(), path, per_parent=2,
                                        pure_per_parent=1, shard=(i, 2))
            _config, rows = read_backend_rows(paths)
            self.assertEqual(sorted((r["parent"], r["neighbour"]) for r in rows),
                             [(p["slug"], c) for p in parents for c in range(2)])
            self.assertEqual({r["neighbour"] for r in rows
                              if "pure" in r["sectors"]["X"]}, {0})
            # An interrupted shard measures only what is missing.
            with open(paths[0], encoding="utf-8") as fh:
                lines = fh.read().splitlines()
            with open(paths[0], "w", encoding="utf-8") as fh:
                fh.write("\n".join(lines[:-1]) + "\n")
            dem = FakeDem()
            run_backend_calibration(root, dem, paths[0], per_parent=2,
                                    pure_per_parent=1, shard=(0, 2))
            self.assertEqual(len(dem.both), len(calibration.PRUNE_MULTIPLIERS))
            self.assertEqual(len(read_backend_rows(paths)[1]), 6)
            with self.assertRaises(ValueError):
                read_backend_rows([paths[0], paths[0]])
            with self.assertRaises(ValueError):
                run_backend_calibration(root, dem, paths[0], per_parent=1)
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(calibration.main(["--summarize"] + paths), 0)
            self.assertIn("both@0.5", out.getvalue())

    def test_bad_arguments_are_refused(self):
        for argv in (["--compare-backends", "--board", "b", "--gate", "g"],
                     ["--compare-backends", "--board", "b", "--output", "o"],
                     ["--board", "b", "--shard", "2/2"],
                     ["--board", "b", "--shard", "x"], []):
            with self.subTest(argv), self.assertRaises(SystemExit), \
                    contextlib.redirect_stderr(io.StringIO()):
                calibration.main(argv)


if __name__ == "__main__":
    unittest.main()
