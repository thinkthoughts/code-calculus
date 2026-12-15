"""The `A-CONCAT` conditional cell requires an explicit ``k_in``.

``k_in`` is the inner code's logical count (spec/OPERATIONAL_SEMANTICS.md
§4.45 item 3; spec/JUDGMENT_LAYER.md §2g.1). The cell used to read a
missing ``k_in`` as 1. With outer ``10-2-3-b`` and inner ``[[4,2,2]]``
(``k_in = 2``) and the parents' sector lower endpoints 3 and 2 supplied,
that gave the lower endpoint ``3 * 2 = 6`` for a child of distance 4.
A validated weight-4 witness caught it there; without a witness it would
have stood. The fact is recorded in the decision log (2026-12-07); it was
found by the search lower-bound audit of 2026-12-06 (fact 5).
"""

import json
import os
import unittest

from machine.constructors import construct, lift_concat_witnesses
from machine.intervals import DistanceLedger
from machine.oracle import exact_distances
from machine.state import CodeState, Malformed, NoDerivation

FIXTURE = os.path.join(os.path.dirname(__file__), "fixtures", "qldpc_10_2_3_b.json")
FOUR_TWO_TWO = {"n": 4, "k": 2, "checks": {"X": [[0, 1, 2, 3]], "Z": [[0, 1, 2, 3]]}}
SOURCE = "10-2-3-b has d_X = d_Z = 3; [[4,2,2]] has d_X = d_Z = 2"


def _parents():
    with open(FIXTURE) as handle:
        outer = CodeState.from_challenge(json.load(handle))
    inner = CodeState.from_challenge(FOUR_TWO_TWO)
    labels = list(outer.Q)
    groups = [tuple(labels[i:i + 2]) for i in range(0, len(labels), 2)]
    return outer, inner, groups


def _cell(**extra):
    cell = {"constructor": "A-CONCAT", "source": SOURCE,
            "d_out_X": 3, "d_out_Z": 3, "d_in_X": 2, "d_in_Z": 2}
    cell.update(extra)
    return cell


def _interval(ledger, key):
    interval = ledger.full if key == "d" else ledger.sector[key]
    return interval.lower, interval.upper


class ConcatKInRequiredTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.outer, cls.inner, cls.groups = _parents()
        built = construct({"constructor": "A-CONCAT", "outer": cls.outer,
                           "inner": cls.inner, "groups": cls.groups})
        cls.child = built["state"]
        cls.lifted = lift_concat_witnesses(cls.outer, cls.inner, cls.groups,
                                           state=cls.child)

    def test_child_parameters_and_exact_distance(self):
        self.assertEqual(self.inner.k(), 2)
        self.assertEqual((len(self.child.Q), self.child.k()), (20, 2))
        exact = exact_distances(self.child)
        self.assertEqual((exact["X"], exact["Z"]), (4, 4))

    def test_cell_without_k_in_is_refused_without_a_witness(self):
        # The hazard: no witness to contradict the old default's bound of 6.
        with self.assertRaises(Malformed):
            DistanceLedger.for_constructed(self.child, constructor_cell=_cell())

    def test_cell_without_k_in_is_refused_with_witnesses(self):
        with self.assertRaises(Malformed):
            DistanceLedger.for_constructed(self.child, witnesses=self.lifted,
                                           constructor_cell=_cell())

    def test_correct_k_in_gives_the_sound_interval(self):
        ledger = DistanceLedger.for_constructed(self.child, witnesses=self.lifted,
                                                constructor_cell=_cell(k_in=2))
        exact = exact_distances(self.child)
        for key in ("X", "Z", "d"):
            self.assertEqual(_interval(ledger, key), (4, 4))
        # No lower endpoint exceeds a validated witness or the exact distance.
        for key in ("X", "Z"):
            weights = [len(w["support"]) for w in self.lifted[key]]
            self.assertTrue(weights)
            self.assertLessEqual(ledger.sector[key].lower, min(weights))
            self.assertLessEqual(ledger.sector[key].lower, exact[key])

    def test_wrong_k_in_against_a_witness_has_no_derivation(self):
        # k_in = 1 gives 3 * 2 = 6 > the validated weight-4 lifts.
        with self.assertRaises(NoDerivation):
            DistanceLedger.for_constructed(self.child, witnesses=self.lifted,
                                           constructor_cell=_cell(k_in=1))

    def test_construct_refuses_a_k_in_that_disagrees_with_the_inner_code(self):
        for wrong in (1, 3):
            with self.assertRaises(Malformed):
                construct({"constructor": "A-CONCAT", "outer": self.outer,
                           "inner": self.inner, "groups": self.groups,
                           "constructor_cell": _cell(k_in=wrong)})

    def test_construct_refuses_a_cell_without_k_in(self):
        with self.assertRaises(Malformed):
            construct({"constructor": "A-CONCAT", "outer": self.outer,
                       "inner": self.inner, "groups": self.groups,
                       "constructor_cell": _cell()})

    def test_construct_with_the_inner_k_gives_the_sound_interval(self):
        built = construct({"constructor": "A-CONCAT", "outer": self.outer,
                           "inner": self.inner, "groups": self.groups,
                           "lift_witnesses": True,
                           "constructor_cell": _cell(k_in=self.inner.k())})
        for key in ("X", "Z", "d"):
            self.assertEqual(_interval(built["ledger"], key), (4, 4))


if __name__ == "__main__":
    unittest.main()
