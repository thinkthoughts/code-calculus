"""The challenge verifier adapter speaks the board modules' real contract.

`make_challenge_verifier` (machine/experiments/challenge_verifier_adapter.py)
was written against stub modules and crashed on the board's own
``heuristic_distance.estimate`` (``KeyError: 'distance'``): both board
verifiers read the claim from ``doc["distance"]["d"]`` and report per-side
blocks, not ``distance``/``witnesses``. The stub tests here mirror that
contract; the last class runs the real module when ``QLDPC_CHALLENGE_DIR``
names a checkout and numpy is installed.
"""

import importlib
import importlib.util
import os
import sys
import tempfile
import unittest

from machine.challenge_gate import challenge_witness_backend, make_dem_witness_backend
from machine.experiments.challenge_verifier_adapter import (
    make_challenge_verifier,
    state_to_challenge_doc,
)
from machine.intervals import validate_witness
from machine.oracle import exact_distances
from machine.seeder import seed_parents


def _sheaf_18():
    """The `[[18,2,3]]` `L-SHEAF` seed: small enough for the oracle."""
    parents = seed_parents(constructors=["L-SHEAF"], limit_per_constructor=2)
    state = parents[1]["state"]
    assert (state.n(), state.k()) == (18, 2)
    return state


class _Heuristic:
    """`estimate` as the board defines it; records the claims it was given."""

    def __init__(self, d, sides):
        self.d, self.sides, self.claims = d, sides, []

    def estimate(self, doc, **_kw):
        self.claims.append(int(doc["distance"]["d"]))
        return {"d_heuristic": self.d, "sides": self.sides}


class _Sat:
    """`certify` as the board defines it: per-side status, `d_exact`."""

    def __init__(self, statuses, witness=None):
        self.statuses, self.witness, self.claims = statuses, witness, []

    def certify(self, doc, **_kw):
        d = int(doc["distance"]["d"])
        self.claims.append(d)
        sides = {}
        for side, status in self.statuses.items():
            sides[side] = {"value": d, "exact": status == "UNSAT",
                           "status": status}
            if status == "SAT":
                sides[side]["witness"] = self.witness
        return {"d": d, "sides": sides,
                "d_exact": all(s == "UNSAT" for s in self.statuses.values())}


class StubContractTests(unittest.TestCase):
    def setUp(self):
        self.state = _sheaf_18()
        self.qs = list(self.state.Q)

    def test_doc_carries_the_claim_only_when_given(self):
        self.assertNotIn("distance", state_to_challenge_doc(self.state))
        self.assertEqual(state_to_challenge_doc(self.state, 3)["distance"],
                         {"d": 3})

    def test_heuristic_witnesses_are_read_from_sides(self):
        h = _Heuristic(3, {"X": {"lightest_found": 3, "witness": [0, 1, 2]}})
        out = make_challenge_verifier(heuristic_module=h)(self.state)
        self.assertEqual(h.claims, [self.state.n()])  # vacuous claim
        self.assertEqual(out["distance"], 3)
        self.assertEqual(out["witnesses"], {"X": self.qs[:3]})
        self.assertIsNone(out["passes"])

    def test_target_is_the_claim_and_a_lighter_find_fails_it(self):
        h = _Heuristic(2, {"Z": {"lightest_found": 2, "witness": [4, 5]}})
        out = make_challenge_verifier(target=3, heuristic_module=h)(self.state)
        self.assertEqual(h.claims, [3])
        self.assertIs(out["passes"], False)

    def test_weight_without_witness_still_bounds_the_distance(self):
        h = _Heuristic(4, {})
        out = make_challenge_verifier(heuristic_module=h)(self.state)
        self.assertEqual(out["distance"], 4)
        self.assertIsNone(out["witnesses"])

    def test_sat_unsat_at_target_passes(self):
        h = _Heuristic(3, {"X": {"lightest_found": 3, "witness": [0, 1, 2]}})
        s = _Sat({"X": "UNSAT", "Z": "UNSAT"})
        out = make_challenge_verifier(target=3, heuristic_module=h,
                                      sat_module=s)(self.state)
        self.assertEqual(s.claims, [3])
        self.assertIs(out["passes"], True)
        self.assertIn("sat_certify.certify", out["source"])

    def test_sat_without_target_certifies_the_heuristic_weight(self):
        h = _Heuristic(3, {"X": {"lightest_found": 3, "witness": [0, 1, 2]}})
        s = _Sat({"X": "UNSAT", "Z": "UNSAT"})
        out = make_challenge_verifier(heuristic_module=h,
                                      sat_module=s)(self.state)
        self.assertEqual(s.claims, [3])
        self.assertIsNone(out["passes"])
        self.assertTrue(out["source"].endswith("+exact"))

    def test_sat_refutation_fails_and_keeps_its_witness(self):
        h = _Heuristic(None, {})
        s = _Sat({"X": "SAT"}, witness=[6, 7])
        out = make_challenge_verifier(target=3, heuristic_module=h,
                                      sat_module=s)(self.state)
        self.assertIs(out["passes"], False)
        self.assertEqual(out["distance"], 2)
        self.assertEqual(out["witnesses"], {"X": [self.qs[6], self.qs[7]]})

    def test_a_raising_heuristic_is_recorded_not_raised(self):
        class Broken:
            @staticmethod
            def estimate(doc, **_kw):
                raise RuntimeError("boom")

        out = make_challenge_verifier(target=3, heuristic_module=Broken)(self.state)
        self.assertIsNone(out["passes"])
        self.assertIsNone(out["distance"])
        self.assertIn("heuristic_distance.estimate:error:RuntimeError", out["source"])

    def test_a_raising_certifier_is_recorded_not_raised(self):
        class Broken:
            @staticmethod
            def certify(doc, **_kw):
                raise ValueError("pairing set spans 1 of 2 logical classes")

        h = _Heuristic(3, {"X": {"lightest_found": 3, "witness": [0, 1, 2]}})
        out = make_challenge_verifier(target=3, heuristic_module=h,
                                      sat_module=Broken)(self.state)
        self.assertIsNone(out["passes"])
        self.assertEqual(out["distance"], 3)
        self.assertIn("sat_certify.certify:error:ValueError", out["source"])

    def test_sat_is_skipped_once_the_heuristic_refutes_the_target(self):
        h = _Heuristic(2, {"Z": {"lightest_found": 2, "witness": [4, 5]}})
        s = _Sat({"X": "UNSAT", "Z": "UNSAT"})
        out = make_challenge_verifier(target=3, heuristic_module=h,
                                      sat_module=s)(self.state)
        self.assertEqual(s.claims, [])
        self.assertIs(out["passes"], False)
        self.assertNotIn("sat_certify", out["source"])

    def test_sat_timeout_decides_nothing(self):
        h = _Heuristic(None, {})
        s = _Sat({"X": "TIMEOUT", "Z": "TIMEOUT"})
        out = make_challenge_verifier(target=3, heuristic_module=h,
                                      sat_module=s)(self.state)
        self.assertIsNone(out["passes"])
        self.assertIsNone(out["distance"])


@unittest.skipUnless(importlib.util.find_spec("numpy") is not None,
                     "numpy is not installed")
class DemWitnessBackendTests(unittest.TestCase):
    """The gf2_fast DEM kernel behind the witness-backend contract.

    numpy is optional (``machine/requirements.txt`` does not list it): the
    accelerated path in ``machine.challenge_gate`` imports it only when used.
    """

    def test_backend_relabels_the_accelerator_support(self):
        import numpy as np

        state = _sheaf_18()
        n = state.n()
        seen = {}

        class FakeFast:
            def dem_rand_witness(self, H, L, trials, seed, pair_depth, threads):
                seen["H"] = H
                seen["L"] = L
                seen["args"] = (trials, seed, pair_depth, threads)
                return 2, [2, 0]

        def logical_basis(a, b):
            seen["logical_basis_shapes"] = (a.shape, b.shape)
            return np.zeros((1, n), dtype=np.int8)

        def matrix(supports, rows_n):
            return np.zeros((1, rows_n), dtype=np.int8)

        backend = make_dem_witness_backend(FakeFast(), logical_basis, matrix)
        self.assertEqual(backend.name, "gf2_fast(dem)")
        support, run = backend(state, "X", trials=100, seed=7, stop_at=2)
        self.assertEqual(support, (state.Q[2], state.Q[0]))
        self.assertEqual(run, 100)
        self.assertEqual(seen["args"], (100, 7, 8, 8))
        self.assertEqual(seen["H"].shape, (1, n))
        self.assertEqual(seen["L"].shape, (1, n))

    def test_backend_caches_matrices_per_state_and_passes_threads(self):
        import numpy as np

        state = _sheaf_18()
        n = state.n()
        counts = {"matrix": 0, "logical": 0, "threads": None}

        class FakeFast:
            def dem_rand_witness(self, H, L, trials, seed, pair_depth, threads):
                counts["threads"] = threads
                return 2, [0, 1]

        def logical_basis(a, b):
            counts["logical"] += 1
            return np.zeros((1, n), dtype=np.int8)

        def matrix(supports, rows_n):
            counts["matrix"] += 1
            return np.zeros((1, rows_n), dtype=np.int8)

        backend = make_dem_witness_backend(FakeFast(), logical_basis, matrix,
                                           threads=3)
        backend(state, "X", trials=10, seed=1)
        backend(state, "X", trials=20, seed=2)
        backend(state, "Z", trials=10, seed=1)
        self.assertEqual(counts["matrix"], 2)    # HX, HZ built once
        self.assertEqual(counts["logical"], 2)   # one basis per side
        self.assertEqual(counts["threads"], 3)

    def test_prune_both_uses_distance_rand_witness_with_stop_below(self):
        import numpy as np

        state = _sheaf_18()
        n = state.n()
        seen = {}

        class FakeFast:
            def distance_rand_witness(self, hx, hz, trials, seed, pair_depth,
                                      threads, stop_below):
                seen["args"] = (trials, pair_depth, threads, stop_below)
                return 2, "Z", [2, 0]

        def matrix(supports, rows_n):
            return np.zeros((1, rows_n), dtype=np.int8)

        backend = make_dem_witness_backend(FakeFast(), lambda a, b: None, matrix,
                                           threads=3)
        witnesses, run = backend.prune_both(state, 7, trials=100, seed=5)
        self.assertEqual(seen["args"], (100, 8, 3, 7))
        self.assertEqual(witnesses, {"Z": (state.Q[2], state.Q[0])})
        self.assertEqual(run, 100)

    def test_backend_without_logicals_returns_none_without_calling(self):
        import numpy as np

        state = _sheaf_18()

        class ExplodingFast:
            def dem_rand_witness(self, *args):
                raise AssertionError("must not be called")

        backend = make_dem_witness_backend(
            ExplodingFast(),
            lambda a, b: np.zeros((0, state.n()), dtype=np.int8),
            lambda supports, rows_n: np.zeros((1, rows_n), dtype=np.int8))
        self.assertEqual(backend(state, "Z", trials=10, seed=1), (None, 0))

    def test_factory_refuses_a_checkout_without_the_accelerator(self):
        with tempfile.TemporaryDirectory() as root:
            verify = os.path.join(root, "verify")
            os.makedirs(verify)
            with open(os.path.join(verify, "heuristic_distance.py"), "w") as fh:
                fh.write("_fast = None\n")
            with self.assertRaises(FileNotFoundError):
                challenge_witness_backend(root)


_CHECKOUT = os.environ.get("QLDPC_CHALLENGE_DIR")
_VERIFY = os.path.join(_CHECKOUT, "verify") if _CHECKOUT else None
_REAL = bool(
    _VERIFY
    and os.path.exists(os.path.join(_VERIFY, "heuristic_distance.py"))
    and importlib.util.find_spec("numpy") is not None)


@unittest.skipUnless(_REAL, "needs QLDPC_CHALLENGE_DIR with verify/ and numpy")
class RealBoardModuleTests(unittest.TestCase):
    """The board's own `heuristic_distance` through the adapter."""

    @classmethod
    def setUpClass(cls):
        # Import the board's module without leaving it importable by name:
        # a later test in the same process asks `_load_optional` for
        # "heuristic_distance" and must not find it (CI ran both files in one
        # xdist worker). Snapshot sys.path and sys.modules, restore both.
        path_before = list(sys.path)
        modules_before = set(sys.modules)

        def _restore():
            sys.path[:] = path_before
            for name in set(sys.modules) - modules_before:
                del sys.modules[name]

        cls.addClassCleanup(_restore)
        sys.path.insert(0, _VERIFY)
        cls.module = importlib.import_module("heuristic_distance")

    def test_real_estimate_runs_and_its_witnesses_validate(self):
        state = _sheaf_18()
        exact = exact_distances(state)["d"]
        verifier = make_challenge_verifier(
            heuristic_module=self.module,
            heuristic_kwargs={"trials": 400, "seed": 0, "fast_trials": 0,
                              "fold_trials": 0})
        out = verifier(state)
        self.assertEqual(out["source"], "heuristic_distance.estimate")
        self.assertIsNotNone(out["distance"])
        self.assertGreaterEqual(out["distance"], exact)
        self.assertTrue(out["witnesses"])
        for side, labels in out["witnesses"].items():
            self.assertTrue(validate_witness(state, side, labels, len(labels)))

    def test_dem_backend_finds_validating_witnesses(self):
        if getattr(self.module, "_fast", None) is None:
            self.skipTest("gf2_fast is not built for this interpreter")
        state = _sheaf_18()
        backend = challenge_witness_backend(_CHECKOUT)
        for side in ("X", "Z"):
            support, run = backend(state, side, trials=2000, seed=7)
            self.assertIsNotNone(support, side)
            self.assertEqual(run, 2000)
            validate_witness(state, side, support, len(support))


if __name__ == "__main__":
    unittest.main()
