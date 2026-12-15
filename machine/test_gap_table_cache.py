"""The GAP table cache of the neighbourhood source."""

import os
import tempfile
import unittest
from unittest import mock

from machine import neighbourhood_source as ns

Z3 = [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
Z2 = [[0, 1], [1, 0]]
# Latin square with identity 0 that is not associative: (1*1)*2 = 2*2 = 3,
# 1*(1*2) = 1*3 = 4.
NON_GROUP = [[0, 1, 2, 3, 4],
             [1, 2, 3, 4, 0],
             [2, 4, 3, 0, 1],
             [3, 0, 4, 1, 2],
             [4, 3, 0, 2, 1]]


class GapTableCacheTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = tmp.name
        self.gap = mock.patch.object(ns, "gap_available", return_value=True)
        for patch in (mock.patch.dict(os.environ, {"CODE_CALCULUS_GAP_CACHE": self.dir}),
                      mock.patch.dict(ns._GAP_CACHE, clear=True),
                      mock.patch.dict(ns._GAP_SOURCE, clear=True),
                      mock.patch.dict(ns._GAP_VERSION, {"version": "4.15.1"}, clear=True),
                      self.gap):
            patch.start()
            self.addCleanup(patch.stop)

    def _write(self, version, name, text):
        path = os.path.join(self.dir, "gap-" + version)
        os.makedirs(path, exist_ok=True)
        with open(os.path.join(path, name), "w") as fh:
            fh.write(text)

    def test_one_process_for_the_batch_and_none_after(self):
        with mock.patch.object(ns, "_run_gap",
                               return_value=({(2, 1): Z2, (3, 1): Z3}, "4.15.1")) as run:
            ns.prefetch_gap_tables([(3, 1), (2, 1), (3, 1)])
            self.assertEqual(run.call_count, 1)
            ns._GAP_CACHE.clear()  # a new process
            ns.prefetch_gap_tables([(2, 1), (3, 1)])
            self.assertEqual(ns.gap_smallgroup_table(3, 1), Z3)
            self.assertEqual(run.call_count, 1)
        self.assertEqual(sorted(os.listdir(os.path.join(self.dir, "gap-4.15.1"))),
                         ["2-1.json", "3-1.json"])

    def test_a_bad_cache_file_is_rebuilt(self):
        self._write("4.15.1", "3-1.json", "[[0, 1], [1, 0]]")
        with mock.patch.object(ns, "_run_gap", return_value=({(3, 1): Z3}, "4.15.1")) as run:
            self.assertEqual(ns.gap_smallgroup_table(3, 1), Z3)
        self.assertEqual(run.call_count, 1)
        self.assertEqual(ns._cached_table(3, 1), (Z3, "4.15.1"))

    def test_a_failure_is_not_written_to_disk(self):
        with mock.patch.object(ns, "_run_gap", return_value=({}, "4.15.1")):
            self.assertIsNone(ns.gap_smallgroup_table(3, 1))
        self.assertEqual(os.listdir(self.dir), [])

    def test_another_gap_version_is_not_read(self):
        self._write("4.12.2", "3-1.json", "[[0, 1, 2], [1, 2, 0], [2, 0, 1]]")
        self.assertEqual(ns._cached_table(3, 1), (None, None))
        with mock.patch.object(ns, "_run_gap", return_value=({(3, 1): Z3}, "4.15.1")) as run:
            self.assertEqual(ns.gap_smallgroup_table(3, 1), Z3)
        self.assertEqual(run.call_count, 1)

    def test_without_gap_the_newest_cached_version_is_read(self):
        self._write("4.9.3", "3-1.json", "[[0, 1, 2], [1, 2, 0], [2, 0, 1]]")
        self._write("4.12.2", "3-1.json", "[[0, 1, 2], [1, 2, 0], [2, 0, 1]]")
        with mock.patch.object(ns, "gap_available", return_value=False), \
                mock.patch.dict(ns._GAP_VERSION, {"version": None}):
            self.assertEqual(ns._cached_table(3, 1), (Z3, "4.12.2"))

    def test_a_non_associative_table_is_not_written(self):
        self.assertTrue(ns._plausible_table(NON_GROUP, 5))
        self.assertFalse(ns._associative(NON_GROUP))
        self.assertTrue(ns._associative(Z3))
        with mock.patch.object(ns, "_run_gap", return_value=({(5, 1): NON_GROUP}, "4.15.1")):
            ns.gap_smallgroup_table(5, 1)
        self.assertFalse(os.path.exists(os.path.join(self.dir, "gap-4.15.1", "5-1.json")))

    def test_an_unknown_version_is_not_written(self):
        with mock.patch.dict(ns._GAP_VERSION, {"version": None}), \
                mock.patch.object(ns, "_run_gap", return_value=({(3, 1): Z3}, None)):
            self.assertEqual(ns.gap_smallgroup_table(3, 1), Z3)
        self.assertEqual(os.listdir(self.dir), [])

    def test_provenance_counts_each_source(self):
        self._write("4.15.1", "2-1.json", "[[0, 1], [1, 0]]")
        with mock.patch.object(ns, "_run_gap", return_value=({(3, 1): Z3}, "4.15.1")):
            ns.prefetch_gap_tables([(2, 1), (3, 1), (5, 1)])
            ns.gap_smallgroup_table(5, 1)
        report = ns.gap_table_provenance([(2, 1), (3, 1), (5, 1)])
        self.assertEqual((report["from_cache"], report["from_gap"], report["unavailable"]),
                         (1, 1, 1))
        self.assertEqual(report["tables"]["2-1"], ["cache", "4.15.1"])
        self.assertEqual(report["tables"]["3-1"], ["gap", "4.15.1"])
        self.assertEqual(report["tables"]["5-1"][0], "unavailable")
        self.assertEqual(report["cache_dir"], self.dir)
        self.assertEqual(report["gap_version"], "4.15.1")


if __name__ == "__main__":
    unittest.main()
