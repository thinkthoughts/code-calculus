"""Smoke tests for the stdStab-1 small-campaigns experiment.

The experiment itself (`machine/experiments/stdstab_small_campaigns.py`)
is a report script, not a CI harness; these tests pin the pieces it
reuses (the five-qubit seed distance, the brute-force halving-data count
at $n=4$) and that its frontier/planner probes always record an outcome
string, whatever the current code does.
"""

import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
EXP = os.path.join(HERE, "experiments")
for path in (EXP, HERE):
    if path not in sys.path:
        sys.path.insert(0, path)

import stdstab_small_campaigns as campaigns  # noqa: E402


class SmallCampaignSmokeTests(unittest.TestCase):

    def test_five_qubit_seed_distance(self):
        state = campaigns.five_qubit()
        state.validate()
        d, witness = campaigns.pauli_distance(state)
        self.assertEqual(d, 3)
        self.assertIsNotNone(witness)

    def test_brute_force_pi_count_at_n4(self):
        # Both sector spaces of the [[4,2,2]] fixture are spanned by
        # (1111), so every paired order admits a halving.
        self.assertEqual(len(campaigns.brute_pi(campaigns.css_422())), 24)

    def test_probes_record_an_outcome_each(self):
        out = campaigns.probes()
        self.assertEqual(set(out), {
            "state_fingerprint", "bounded_support_search",
            "move_family_X-SYMPLECTIC-DOUBLE"})
        for value in out.values():
            self.assertIsInstance(value, str)
            self.assertTrue(value)


if __name__ == "__main__":
    unittest.main()
