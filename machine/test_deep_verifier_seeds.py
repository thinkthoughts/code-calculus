"""Multi-seed deep checks and witness attachment in `challenge_deep_verifier`."""

import os
import tempfile
import textwrap
import unittest

from machine.challenge_gate import (attach_deep_witnesses, challenge_deep_verifier,
                                    combine_deep_reports)
from machine.constructors import construct
from machine.intervals import DistanceLedger, Interval
from machine.state import Malformed
from machine.test_frontier_search import BB72
from machine.witness_search import information_set_witness


def _answer(d, verdict, witnesses=None, trials=10, methods=None):
    return {"d": d, "verdict": verdict, "witnesses": dict(witnesses or {}),
            "trials": trials,
            "methods": methods or {"ris": {"d": d, "verdict": verdict}}}


class CombineTests(unittest.TestCase):

    def test_a_refuting_seed_decides_and_the_lightest_weight_wins(self):
        out = combine_deep_reports([
            (0, _answer(12, "corroborated", {"X": (1, 2, 3)}, trials=10)),
            (1, _answer(9, "refuted", {"X": (4, 5), "Z": (6,)}, trials=20)),
        ])
        self.assertEqual(out["verdict"], "refuted")
        self.assertEqual(out["d"], 9)
        self.assertEqual(out["witnesses"], {"X": (4, 5), "Z": (6,)})
        self.assertEqual(out["trials"], 30)
        self.assertEqual(out["methods"], {"ris": {"d": 9, "verdict": "refuted"}})
        self.assertEqual([r["seed"] for r in out["seed_reports"]], [0, 1])
        self.assertEqual(out["seed_reports"][0]["verdict"], "corroborated")

    def test_corroborated_only_when_every_seed_answered_and_corroborated(self):
        both = combine_deep_reports([(0, _answer(12, "corroborated")),
                                     (1, _answer(12, "corroborated"))])
        self.assertEqual(both["verdict"], "corroborated")
        one_silent = combine_deep_reports([(0, _answer(12, "corroborated")), (1, None)])
        self.assertEqual(one_silent["verdict"], "inconclusive")
        self.assertEqual(one_silent["seed_reports"][1], {"seed": 1, "answered": False})
        mixed = combine_deep_reports([(0, _answer(12, "corroborated")),
                                      (1, _answer(None, "inconclusive"))])
        self.assertEqual(mixed["verdict"], "inconclusive")
        self.assertEqual(mixed["d"], 12)

    def test_no_seed_answered_gives_no_answer(self):
        self.assertIsNone(combine_deep_reports([(0, None), (1, None)]))

    def test_combining_never_raises_a_weight(self):
        for weights in ([5, 7], [7, 5], [None, 6], [6, None]):
            pairs = [(i, _answer(w, "inconclusive")) for i, w in enumerate(weights)]
            found = [w for w in weights if w is not None]
            self.assertEqual(combine_deep_reports(pairs)["d"], min(found))


class AttachTests(unittest.TestCase):

    def setUp(self):
        self.state = construct(BB72)["state"]
        support, _ = information_set_witness(self.state, "X", trials=200, seed=3)
        self.assertIsNotNone(support)
        self.support = tuple(sorted(support))

    def test_a_valid_witness_is_attached_through_record_witness(self):
        ledger = DistanceLedger.for_constructed(self.state)
        answer = attach_deep_witnesses({"witnesses": {"X": self.support}, "trials": 5},
                                       self.state, ledger, source="test")
        self.assertEqual(answer["witnesses_attached"], ["X"])
        self.assertEqual(answer["witnesses_dropped"], 0)
        self.assertEqual(answer["witnesses_conflicting"], {})
        self.assertEqual([w["support"] for w in ledger.witnesses["X"]],
                         [list(self.support)])

    def test_an_invalid_support_is_dropped_and_counted(self):
        ledger = DistanceLedger.for_constructed(self.state)
        row = tuple(sorted(self.state.sector_rows("X")[0].support))   # a stabilizer
        answer = attach_deep_witnesses({"witnesses": {"X": row}}, self.state, ledger,
                                       source="test")
        self.assertEqual(answer["witnesses_dropped"], 1)
        self.assertEqual(answer["witnesses_attached"], [])
        self.assertEqual(ledger.witnesses["X"], [])

    def test_a_witness_below_a_carried_lower_endpoint_is_not_written(self):
        weight = len(self.support)
        ledger = DistanceLedger(Interval(weight + 1, None),
                                {"X": Interval(weight + 1, None),
                                 "Z": Interval(weight + 1, None)})
        answer = attach_deep_witnesses({"witnesses": {"X": self.support}}, self.state,
                                       ledger, source="test")
        self.assertEqual(answer["witnesses_conflicting"], {"X": self.support})
        self.assertEqual(ledger.witnesses["X"], [])


# A stand-in for the checkout's `certify`: seed 0 corroborates the claim,
# seed 1 refutes it with WITNESS (document indices), seed 2 crashes.
_SEEDED_CERTIFY = '''
WITNESS = %r

def certify(doc, trials=200000, seed=0):
    claimed = int(doc["distance"]["d"])
    if seed == 2:
        raise RuntimeError("no answer")
    if seed == 0:
        return {"verdict": "corroborated", "methods": {
            "ris": {"d": claimed, "verdict": "corroborated", "trials": trials,
                    "sides": {}}}}
    return {"verdict": "refuted", "methods": {
        "ris": {"d": len(WITNESS), "verdict": "refuted", "trials": trials,
                "sides": {"X": {"witness": list(WITNESS)}}}}}
'''


class SeededVerifierTests(unittest.TestCase):

    def setUp(self):
        self.state = construct(BB72)["state"]
        support, _ = information_set_witness(self.state, "X", trials=200, seed=3)
        labels = list(self.state.Q)
        self.support = tuple(sorted(support))
        self.indices = sorted(labels.index(q) for q in support)
        self.root = tempfile.TemporaryDirectory()
        self.addCleanup(self.root.cleanup)
        os.makedirs(os.path.join(self.root.name, "verify"))
        with open(os.path.join(self.root.name, "verify", "heuristic_certify.py"), "w") as fh:
            fh.write(textwrap.dedent(_SEEDED_CERTIFY % (self.indices,)))

    def test_one_seed_corroborates_and_another_refutes(self):
        verify = challenge_deep_verifier(self.root.name, trials=40, seeds=[0, 1])
        claimed = len(self.support) + 4
        answer = verify(self.state, None, claimed)
        self.assertEqual(answer["verdict"], "refuted")
        self.assertEqual(answer["d"], len(self.support))
        self.assertEqual(answer["witnesses"], {"X": self.support})
        self.assertEqual([(r["seed"], r["verdict"]) for r in answer["seed_reports"]],
                         [(0, "corroborated"), (1, "refuted")])
        self.assertEqual(answer["trials"], 80)

    def test_a_seed_that_does_not_answer_keeps_the_answer_inconclusive(self):
        verify = challenge_deep_verifier(self.root.name, trials=40, seeds=[0, 2])
        answer = verify(self.state, None, 6)
        self.assertEqual(answer["verdict"], "inconclusive")
        self.assertEqual(answer["seed_reports"][1], {"seed": 2, "answered": False})

    def test_the_default_runs_one_seed_and_adds_no_seed_reports(self):
        verify = challenge_deep_verifier(self.root.name, trials=40, seed=1)
        answer = verify(self.state, DistanceLedger.for_constructed(self.state), 10)
        self.assertNotIn("seed_reports", answer)
        self.assertNotIn("witnesses_attached", answer)
        self.assertEqual(answer["verdict"], "refuted")

    def test_attach_witnesses_records_them_on_the_ledger(self):
        ledger = DistanceLedger.for_constructed(self.state)
        verify = challenge_deep_verifier(self.root.name, trials=40, seeds=[0, 1],
                                         attach_witnesses=True)
        answer = verify(self.state, ledger, 10)
        self.assertEqual(answer["witnesses_attached"], ["X"])
        self.assertEqual([w["support"] for w in ledger.witnesses["X"]],
                         [list(self.support)])
        unattached = DistanceLedger.for_constructed(self.state)
        challenge_deep_verifier(self.root.name, trials=40, seeds=[0, 1])(
            self.state, unattached, 10)
        self.assertEqual(unattached.witnesses["X"], [])

    def test_seeds_are_checked(self):
        for bad in ([], [0, 0], [True], ["1"], 3):
            with self.assertRaises(Malformed):
                challenge_deep_verifier(self.root.name, trials=40, seeds=bad)


if __name__ == "__main__":
    unittest.main()
