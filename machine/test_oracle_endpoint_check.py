"""Regression tests for the oracle endpoint check.

Run with::

    python3 -m unittest machine.test_oracle_endpoint_check -v
"""

import unittest

from machine.intervals import DistanceLedger, Interval
from machine.oracle_endpoint_check import (
    ENDPOINT_CONSISTENT,
    ENDPOINT_NOT_CHECKED,
    ENDPOINT_REFUTED,
    check_endpoints_against_oracle,
)
from machine.priced_calculus import CodeState, Row
from machine.test_support_search import four_qubit_state, ledger


def _one_qubit_free():
    """k = 1, d = 1: no rows, the single qubit is a logical."""
    return CodeState((0,), (), frozenset())


def _one_qubit_x():
    """k = 0: the row X_0 fixes the only qubit, so there is no logical."""
    return CodeState((0,), (Row("a1", "X", (0,)),), frozenset({"a1"}))


class OracleEndpointTests(unittest.TestCase):
    def test_exact_values_consistent_with_transported_interval(self):
        report = check_endpoints_against_oracle(four_qubit_state(), ledger(4))
        self.assertEqual(report["status"], ENDPOINT_CONSISTENT)
        self.assertEqual(report["fields"]["d"]["exact"], 2)
        self.assertEqual(report["fields"]["Z"]["exact"], 2)

    def test_lower_bound_above_exact_is_refuted(self):
        bad = DistanceLedger(Interval(3, None), {"X": Interval(0, None),
                                                "Z": Interval(0, None)})
        report = check_endpoints_against_oracle(four_qubit_state(), bad)
        self.assertEqual(report["status"], ENDPOINT_REFUTED)
        self.assertEqual(report["fields"]["d"]["status"], ENDPOINT_REFUTED)

    def test_upper_bound_below_exact_is_refuted(self):
        bad = DistanceLedger(Interval(0, 1), {"X": Interval(0, 1), "Z": Interval(0, 1)})
        report = check_endpoints_against_oracle(four_qubit_state(), bad)
        self.assertEqual(report["status"], ENDPOINT_REFUTED)

    def test_infinite_lower_endpoint_is_refuted_when_a_logical_exists(self):
        # A review finding: an infinite lower endpoint certifies every target, so a
        # finite exact distance must be refuted, not passed as unconstrained.
        inf = DistanceLedger(Interval(None, None),
                             {"X": Interval(None, None), "Z": Interval(None, None)})
        report = check_endpoints_against_oracle(_one_qubit_free(), inf)
        self.assertEqual(report["status"], ENDPOINT_REFUTED)
        self.assertEqual({f["status"] for f in report["fields"].values()}, {ENDPOINT_REFUTED})

    def test_finite_upper_endpoint_is_refuted_when_no_logical_exists(self):
        # A review finding: a finite upper endpoint needs a witness, and a code with
        # no logical has none.
        fin = DistanceLedger(Interval(0, 1), {"X": Interval(0, 1), "Z": Interval(0, 1)})
        report = check_endpoints_against_oracle(_one_qubit_x(), fin)
        self.assertEqual(report["status"], ENDPOINT_REFUTED)

    def test_no_logical_with_infinite_upper_is_consistent(self):
        inf = DistanceLedger(Interval(0, None), {"X": Interval(0, None), "Z": Interval(0, None)})
        report = check_endpoints_against_oracle(_one_qubit_x(), inf)
        self.assertEqual(report["status"], ENDPOINT_CONSISTENT)
        self.assertEqual({f["status"] for f in report["fields"].values()}, {"no-logical"})

    def test_above_ceiling_is_not_checked(self):
        report = check_endpoints_against_oracle(four_qubit_state(), ledger(4), max_n=3)
        self.assertEqual(report["status"], ENDPOINT_NOT_CHECKED)
        self.assertEqual(report["fields"], {})


if __name__ == "__main__":
    unittest.main()
