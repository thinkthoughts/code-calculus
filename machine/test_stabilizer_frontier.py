"""Stabilizer-sort frontier wiring (line ``stdStab-1``).

Pauli witness search against the exhaustive oracle (soundness and recall),
challenge ingestion and export, halving-data supply against a brute-force
premise check, the stabilizer move source and its transports, the
sort-aware frontier search (connectivity, boards, lower endpoints,
checkpoints, gate documents), and two end-to-end runs: a stabilizer-seeded
campaign and CSS -> `X-SYMPLECTIC-HALVE` -> stabilizer mutation ->
`X-SYMPLECTIC-DOUBLE` -> CSS. Exact distances come from the oracles of
`machine/experiments/symplectic_conformance_harness.py` and
`machine/oracle.py`; agreement is a test, never a lower bound.
"""

import itertools
import json
import os
import random
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
EXP = os.path.join(HERE, "experiments")
for path in (os.path.dirname(HERE), EXP):
    if path not in sys.path:
        sys.path.insert(0, path)

from machine import symplectic_calculus as sc  # noqa: E402
from machine import pauli_search as ps  # noqa: E402
from machine.board import stabilizer_board_entries  # noqa: E402
from machine.challenge_gate import candidate_document, challenge_gate_verifier  # noqa: E402
from machine.discovery_sources import UnarySource  # noqa: E402
from machine.frontier_search import FrontierSearch, state_fingerprint  # noqa: E402
from machine.halving_data import find_halving_pairs  # noqa: E402
from machine.intervals import DistanceLedger, Interval  # noqa: E402
from machine.oracle import exact_distances  # noqa: E402
from machine.planner import plan  # noqa: E402
from machine.search_lower_bounds import has_lower, lower_fields, withdraw_lower  # noqa: E402
from machine.search_targets import parse_target  # noqa: E402
from machine.stabilizer_source import StabilizerSource, relabel_apart  # noqa: E402
from machine.state import CodeState, Malformed, NoDerivation, Row  # noqa: E402
import symplectic_conformance_harness as harness  # noqa: E402

pauli_distance = harness.pauli_distance

FIVE_QUBIT_DOC = {
    "code_type": "stabilizer", "n": 5, "k": 1,
    "checks": {"S": [{"X": [0, 1, 2, 3], "Z": [1, 2]}, {"X": [1, 2, 3, 4], "Z": [2, 3]},
                     {"X": [0, 2, 3, 4], "Z": [3, 4]}, {"X": [0, 1, 3, 4], "Z": [0, 4]}]},
    "distance": {"d": 3, "P": {"value": 3, "confidence": "upper_bound",
                               "witness": {"X": [1], "Z": [3, 4]}}},
}


def five_qubit():
    return sc.SymplecticState.from_challenge(FIVE_QUBIT_DOC)


def fresh():
    return sc.SymplecticLedger(Interval(0, None))


def css_422():
    return CodeState((0, 1, 2, 3),
                     (Row("a1", "X", (0, 1, 2, 3)), Row("a2", "Z", (0, 1, 2, 3))),
                     frozenset(("a1", "a2")))


def contains(interval, exact):
    if exact is None:
        return interval.upper is None
    return (interval.lower or 0) <= exact and (interval.upper is None
                                               or exact <= interval.upper)


def random_states(count, seed=7, sizes=(3, 7)):
    rng = random.Random(seed)
    for _ in range(count):
        n = rng.randint(*sizes)
        yield sc.random_stabilizer_state(rng, range(n))


class PauliSearchTests(unittest.TestCase):

    def test_enumeration_is_exact_against_the_oracle(self):
        for state in random_states(60):
            exact, _ = pauli_distance(state)
            record = ps.bounded_pauli_search(state, max_weight=state.n(), budget=10 ** 6)
            found = record["witnesses"]["P"]
            if exact is None:
                self.assertIsNone(found)
                continue
            self.assertEqual(found["value"], exact)
            self.assertEqual(record["by_sector"]["P"]["exhaustive_weight"], exact - 1)
            sc.validate_pauli_witness(state, found["x"], found["z"], found["value"])

    def test_information_set_sound_and_recalls_on_the_harness_distribution(self):
        hits = total = 0
        for index, state in enumerate(random_states(120, seed=11)):
            exact, _ = pauli_distance(state)
            pair, _ = ps.pauli_information_set_witness(state, trials=40, seed=index)
            if exact is None:
                self.assertIsNone(pair)
                continue
            self.assertIsNotNone(pair)
            weight = len(set(pair[0]) | set(pair[1]))
            # Soundness: every emitted witness validates, so weight >= d.
            sc.validate_pauli_witness(state, pair[0], pair[1], weight)
            self.assertGreaterEqual(weight, exact)
            total += 1
            hits += weight == exact
        # Recall on this distribution (measured 1.0 when written).
        self.assertGreaterEqual(hits / total, 0.95)

    def test_logical_basis_has_2k_classes(self):
        for state in random_states(30, seed=3):
            self.assertEqual(len(ps.pauli_logical_basis(state)), 2 * state.k())

    def test_tighten_moves_only_the_upper_endpoint(self):
        state = five_qubit()
        ledger, record = ps.tighten_pauli_ledger_with_search(
            state, sc.SymplecticLedger(Interval(2, None)), max_weight=3, budget=4096)
        self.assertEqual((ledger.full.lower, ledger.full.upper), (2, 3))
        self.assertEqual(record["heuristic_outcome"]["claim_shape"], "probabilistic")

    def test_witness_below_a_carried_lower_endpoint_is_no_derivation(self):
        with self.assertRaises(NoDerivation):
            ps.tighten_pauli_ledger_with_search(
                five_qubit(), sc.SymplecticLedger(Interval(4, None)), max_weight=3)

    def test_css_only_search_keys_are_malformed(self):
        with self.assertRaises(Malformed):
            ps.tighten_pauli_ledger_with_search(five_qubit(), fresh(), sectors=("X",))

    def test_backend_is_recorded_as_not_used(self):
        _, record = ps.tighten_pauli_ledger_with_search(
            five_qubit(), fresh(), max_weight=1, information_set_trials=4,
            information_set_backend=lambda *a, **k: (None, 0))
        self.assertIn("backend_not_used", record["information_set"])

    def test_connectivity_screen(self):
        state = five_qubit()
        self.assertTrue(ps.pauli_board_connected(state))
        right, _ = relabel_apart(state, fresh(), state.Q, state.used)
        total = sc.SymplecticState.direct_sum(state, right)
        self.assertFalse(ps.pauli_board_connected(total))


class ChallengeTests(unittest.TestCase):

    def test_ingest_export_round_trip(self):
        state = five_qubit()
        self.assertEqual((state.n(), state.k(), state.w()), (5, 1, 4))
        self.assertEqual(state.to_challenge_checks(), FIVE_QUBIT_DOC["checks"])
        again = sc.SymplecticState.from_challenge(dict(FIVE_QUBIT_DOC,
                                                       checks=state.to_challenge_checks()))
        self.assertEqual(state_fingerprint(again), state_fingerprint(state))

    def test_dependent_rows_are_dropped(self):
        rows = FIVE_QUBIT_DOC["checks"]["S"]
        product = {"X": sorted(set(rows[0]["X"]) ^ set(rows[1]["X"])),
                   "Z": sorted(set(rows[0]["Z"]) ^ set(rows[1]["Z"]))}
        doc = dict(FIVE_QUBIT_DOC, checks={"S": rows + [product]})
        self.assertEqual(len(sc.SymplecticState.from_challenge(doc).rows), 4)

    def test_refusals(self):
        for doc in (dict(FIVE_QUBIT_DOC, k=2),
                    dict(FIVE_QUBIT_DOC, checks={"S": [{"X": [0]}, {"Z": [0]}]}, n=1, k=0),
                    {"n": 4, "k": 2, "checks": {"X": [[0, 1, 2, 3]], "Z": [[0, 1, 2, 3]]}},
                    dict(FIVE_QUBIT_DOC, checks={"S": [{"X": [7]}]})):
            with self.assertRaises(Malformed):
                sc.SymplecticState.from_challenge(doc)

    def test_ledger_reads_only_the_witness(self):
        state = five_qubit()
        ledger = sc.SymplecticLedger.from_challenge(state, FIVE_QUBIT_DOC)
        self.assertEqual((ledger.full.lower, ledger.full.upper), (0, 3))
        bad = dict(FIVE_QUBIT_DOC, distance={"d": 1, "P": {"value": 1,
                                                           "witness": {"X": [0]}}})
        with self.assertRaises(Malformed):
            sc.SymplecticLedger.from_challenge(state, bad)
        with self.assertRaises(Malformed):
            sc.SymplecticLedger.from_challenge(state, FIVE_QUBIT_DOC, lower_bound=3)
        supplied = sc.SymplecticLedger.from_challenge(state, FIVE_QUBIT_DOC,
                                                      lower_bound=3, source="test")
        self.assertEqual(supplied.full.lower, 3)
        self.assertEqual(supplied.conditions[-1]["cell"], "input lower bound")

    def test_gate_document_is_a_stabilizer_entry(self):
        state = five_qubit()
        ledger = sc.SymplecticLedger.from_challenge(state, FIVE_QUBIT_DOC)
        document = candidate_document(state, ledger)
        self.assertEqual(document["code_type"], "stabilizer")
        self.assertEqual(document["checks"], FIVE_QUBIT_DOC["checks"])
        self.assertEqual(document["distance"]["P"]["value"], 3)
        with self.assertRaises(ValueError):
            candidate_document(state, fresh())

    @unittest.skipUnless(os.environ.get("QLDPC_CHALLENGE_DIR"),
                         "QLDPC_CHALLENGE_DIR names no qldpc-challenge checkout")
    def test_gate_runs_the_challenge_verifier(self):
        state = five_qubit()
        ledger = sc.SymplecticLedger.from_challenge(state, FIVE_QUBIT_DOC)
        answer = challenge_gate_verifier(os.environ["QLDPC_CHALLENGE_DIR"])(state, ledger)
        self.assertIsNotNone(answer)
        self.assertTrue(answer["passes"], answer)
        self.assertEqual(answer["d"], 3)

    def test_stabilizer_board_reads_pauli_weight(self):
        board = stabilizer_board_entries([dict(FIVE_QUBIT_DOC), {"n": 4, "k": 2, "distance": {"d": 2},
                                          "checks": {"X": [[0, 1, 2, 3]], "Z": [[0, 1, 2, 3]]}}])
        self.assertEqual(board, [(5, 1, 3, 4)])


def _involutions(labels):
    if not labels:
        yield []
        return
    first, rest = labels[0], labels[1:]
    for index, partner in enumerate(rest):
        for tail in _involutions(rest[:index] + rest[index + 1:]):
            yield [(first, partner)] + tail


class HalvingDataTests(unittest.TestCase):

    def _admissible(self, css, pairs):
        try:
            sc.SymplecticState.halve(css, pairs)
            return True
        except NoDerivation:
            return False

    def test_finder_agrees_with_brute_force_premise_checks(self):
        rng = random.Random(5)
        checked = 0
        for _ in range(40):
            stab = sc.random_stabilizer_state(rng, range(rng.randint(2, 4)))
            double = stab.double()
            perm = list(double.Q)
            rng.shuffle(perm)
            rows = tuple(Row(r.id, r.sector, tuple(sorted(perm[q] for q in r.support)))
                         for r in double.rows)
            for css in (double, CodeState(double.Q, rows, double.used)):
                pairs, record = find_halving_pairs(css, budget=10 ** 5)
                exists = any(self._admissible(css, p) for p in _involutions(list(css.Q)))
                self.assertEqual(pairs is not None, exists)
                self.assertEqual(record["outcome"], "found" if exists else "none exists")
                if pairs is not None:
                    self.assertTrue(self._admissible(css, pairs))
                checked += 1
        self.assertEqual(checked, 80)

    def test_doubled_shape_first_and_budget_outcome(self):
        five = five_qubit()
        pairs, record = find_halving_pairs(five.double())
        self.assertEqual(pairs, five.doubling_pairs())
        self.assertEqual(record["supplier"], "doubled shape")
        steane_like = CodeState((0, 1, 2, 3, 4, 5),
                                (Row("a1", "X", (0, 1)), Row("a2", "Z", (2, 3, 4))),
                                frozenset(("a1", "a2")))
        self.assertEqual(find_halving_pairs(steane_like)[1]["outcome"], "none exists")
        odd = CodeState((0, 1, 2), (Row("a1", "X", (0, 1)),), frozenset(("a1",)))
        self.assertEqual(find_halving_pairs(odd)[1]["outcome"], "none exists")
        _, cut = find_halving_pairs(css_422(), doubled_only=True)
        self.assertEqual(cut["outcome"], "found")


class SourceTests(unittest.TestCase):

    def test_family_validation(self):
        with self.assertRaises(Malformed):
            StabilizerSource({"E-PEEL": True})
        with self.assertRaises(Malformed):
            StabilizerSource({"X-SYMPLECTIC-HALVE": True})
        with self.assertRaises(Malformed):
            StabilizerSource({"C-DIRECT-SUM": True})
        with self.assertRaises(Malformed):
            StabilizerSource({"NOT-A-FAMILY": True})

    def test_plan_refuses_the_stabilizer_sort_and_cross_sort_families(self):
        with self.assertRaises(Malformed):
            plan(five_qubit(), fresh(), 1)
        with self.assertRaises(Malformed):
            plan(css_422(), DistanceLedger.for_constructed(css_422()), 1,
                 families={"X-SYMPLECTIC-DOUBLE": True})

    def test_unary_source_skips_stabilizer_parents(self):
        beam = [{"state": five_qubit(), "ledger": fresh(), "label": "five"}]
        self.assertEqual(UnarySource().propose(8, beam=beam, rng=random.Random(0)), [])

    def test_children_transport_contains_the_exact_distance(self):
        five = five_qubit()
        factor = sc.random_stabilizer_state(random.Random(2), range(3), rows=2)
        source = StabilizerSource(
            {"C-DELETE-CHECK": True, "C-ADD-CHECK": {"max_weight": 2, "budget": 64},
             "C-DIRECT-SUM": True, "X-SYMPLECTIC-DOUBLE": True},
            factors=[{"state": factor, "ledger": fresh(), "label": "f"}])
        parents = [{"state": five, "ledger": sc.SymplecticLedger.from_challenge(
            five, FIVE_QUBIT_DOC), "label": "five"}]
        for state in random_states(6, seed=9, sizes=(4, 5)):
            parents.append({"state": state, "ledger": fresh(), "label": None})
        children = source.propose(500, beam=parents, rng=random.Random(0))
        ops = {c["provenance"]["operation"]["op"] for c in children}
        self.assertTrue({"SYM-DELETE-CHECK", "SYM-ADD-CHECK", "SYM-DIRECT-SUM",
                         "X-SYMPLECTIC-DOUBLE"} <= ops, ops)
        for child in children:
            state, ledger = child["state"], child["ledger"]
            if hasattr(state, "sector_rows"):
                self.assertTrue(contains(ledger.full, exact_distances(state)["d"]))
            else:
                self.assertTrue(contains(ledger.full, pauli_distance(state)[0]))

    def test_halving_children_record_their_data(self):
        source = StabilizerSource({"X-SYMPLECTIC-HALVE": True}, halve=sc.halve_with_ledger)
        parent = {"state": css_422(), "ledger": DistanceLedger.for_constructed(css_422()),
                  "label": "css"}
        (child,) = source.propose(4, beam=[parent], rng=random.Random(0))
        provenance = child["provenance"]
        self.assertEqual(provenance["operation"]["op"], "X-SYMPLECTIC-HALVE")
        self.assertEqual(provenance["pairs"], [[0, 2], [1, 3]])
        self.assertEqual(provenance["pairs_supplier"]["outcome"], "found")
        self.assertEqual(provenance["sort"], "stabilizer")


class LowerBoundTests(unittest.TestCase):

    def test_helpers_read_the_single_pauli_interval(self):
        state = five_qubit()
        ledger = sc.SymplecticLedger.from_challenge(state, FIVE_QUBIT_DOC,
                                                    lower_bound=3, source="test")
        self.assertTrue(has_lower(ledger))
        fields = lower_fields(ledger, 3)
        self.assertEqual(fields["d_lower"], 3)
        self.assertNotIn("d_lower_X", fields)
        withdrawn, keys = withdraw_lower(ledger, {
            json.dumps({"cell": "input lower bound", "source": "test"}, sort_keys=True): {}})
        self.assertEqual(len(keys), 1)
        self.assertEqual((withdrawn.full.lower, withdrawn.full.upper), (0, 3))

    def test_sector_targets_cannot_be_written(self):
        with self.assertRaises(Malformed):
            parse_target("n=5:8,d_X>=3")


def _search(parents, sources, **kwargs):
    kwargs.setdefault("board", [(5, 1, 3, 4)])
    board = kwargs.pop("board")
    kwargs.setdefault("stabilizer_board", board)
    return FrontierSearch(board, sources, parents=parents, lineage=True,
                          patience=10, **kwargs)


class FrontierTests(unittest.TestCase):

    def _stabilizer_campaign(self, **kwargs):
        rng = random.Random(4)
        parents = [{"state": five_qubit(), "ledger": fresh(), "label": "five"}]
        for index in range(6):
            n = rng.randint(5, 7)
            parents.append({"state": sc.random_stabilizer_state(rng, range(n), rows=n - 1),
                            "ledger": fresh(), "label": "random-%d" % index})
        source = StabilizerSource({"C-DELETE-CHECK": True,
                                   "C-ADD-CHECK": {"max_weight": 2, "budget": 32}})
        return _search(parents, [source], **kwargs)

    def test_stabilizer_seeded_campaign_end_to_end(self):
        search = self._stabilizer_campaign(board=[(4, 1, 1, 1)])
        report = search.run(rounds=4, per_round=24)
        self.assertTrue(report["promising"])
        for entry, find in zip(report["promising"], search.found):
            self.assertEqual(entry["sort"], "stabilizer")
            exact, _ = pauli_distance(find["state"])
            # d_upper is a validated witness, exact on these instances.
            self.assertEqual(entry["d"], exact)
            self.assertEqual(entry["witness"]["value"], exact)
            sc.validate_pauli_witness(find["state"], entry["witness"]["x"],
                                      entry["witness"]["z"], exact)
            self.assertTrue(contains(find["ledger"].full, exact))
            self.assertEqual(entry["pauli_interval"]["upper"], exact)
            self.assertGreaterEqual(entry["depth"], 1)
            self.assertTrue(all(step["sort"] == "stabilizer"
                                for step in entry["lineage"]["steps"]))

    def test_checkpoint_round_trip(self):
        search = self._stabilizer_campaign(board=[(4, 1, 1, 1)])
        search.run(rounds=2, per_round=12)
        with tempfile.TemporaryDirectory() as directory:
            path = os.path.join(directory, "ck.pickle")
            search.save_checkpoint(path)
            again = self._stabilizer_campaign(board=[(4, 1, 1, 1)])
            again.resume(path)
            self.assertEqual(again.seen, search.seen)
            self.assertEqual([c["point"] for c in again.found],
                             [c["point"] for c in search.found])
            again.run(rounds=1, per_round=12)

    def test_boards_are_per_sort(self):
        # A stabilizer point the CSS board would dominate is judged against
        # the stabilizer board only.
        state = five_qubit()
        search = _search([{"state": state, "ledger": fresh(), "label": "five"}],
                         [StabilizerSource()], board=[(5, 1, 5, 2)],
                         stabilizer_board=[(4, 1, 1, 1)])
        candidate = {"source": "stabilizer", "state": state, "ledger": fresh(),
                     "provenance": {}}
        search.seen.clear()
        self.assertEqual(search.evaluate(candidate), "promising")

    def test_css_report_has_no_stabilizer_fields(self):
        parent = {"state": css_422(), "ledger": DistanceLedger.for_constructed(css_422()),
                  "label": "css"}
        report = FrontierSearch([(4, 1, 1, 1)], [UnarySource()], parents=[parent]).run(
            rounds=2, per_round=8)
        for entry in report["promising"]:
            self.assertNotIn("sort", entry)
            self.assertNotIn("pauli_interval", entry)


class CrossSortTests(unittest.TestCase):

    def test_halve_mutate_double_chain_contains_exact_distances(self):
        css = css_422()
        source = StabilizerSource({"C-ADD-CHECK": {"max_weight": 2, "budget": 32},
                                   "C-DELETE-CHECK": True, "X-SYMPLECTIC-DOUBLE": True,
                                   "X-SYMPLECTIC-HALVE": True}, halve=sc.halve_with_ledger)
        rng = random.Random(0)
        five = five_qubit()
        roots = [{"state": css, "ledger": DistanceLedger.for_constructed(css), "label": "c"},
                 {"state": five.double(), "ledger": fresh().double(five, five.double()),
                  "label": "d"}]
        chains = 0
        for root in roots:
            (halved,) = source.propose(4, beam=[root], rng=rng)
            self.assertTrue(contains(halved["ledger"].full,
                                     pauli_distance(halved["state"])[0]))
            halved["label"] = "h"
            mutated = [c for c in source.propose(64, beam=[halved], rng=rng)
                       if c["provenance"]["operation"]["op"].startswith("SYM-")]
            self.assertTrue(mutated)
            for child in mutated:
                self.assertTrue(contains(child["ledger"].full,
                                         pauli_distance(child["state"])[0]))
                doubled = [c for c in source.propose(64, beam=[child], rng=rng)
                           if c["provenance"]["operation"]["op"] == "X-SYMPLECTIC-DOUBLE"]
                for back in doubled:
                    exact = exact_distances(back["state"])
                    self.assertTrue(contains(back["ledger"].full, exact["d"]))
                    for side in ("X", "Z"):
                        self.assertTrue(contains(back["ledger"].sector[side], exact[side]))
                    chains += 1
        self.assertGreater(chains, 0)

    def test_css_seeded_campaign_crosses_and_returns(self):
        css = css_422()
        source = StabilizerSource({"C-ADD-CHECK": {"max_weight": 2, "budget": 16},
                                   "C-DELETE-CHECK": True, "X-SYMPLECTIC-DOUBLE": True,
                                   "X-SYMPLECTIC-HALVE": True}, halve=sc.halve_with_ledger)
        five = five_qubit()
        parents = [{"state": css, "ledger": DistanceLedger.for_constructed(css),
                    "label": "css"},
                   {"state": five.double(), "ledger": fresh().double(five, five.double()),
                    "label": "doubled"}]
        search = _search(parents, [source, UnarySource(max_n=20)], board=[(4, 1, 1, 1)],
                         beam=16)
        seen = []
        evaluate = search.evaluate

        def keep(candidate, deadline=None):
            status = evaluate(candidate, deadline=deadline)
            seen.append(candidate)
            return status

        search.evaluate = keep
        search.run(rounds=10, per_round=24)
        moves = set()
        for candidate in seen:
            steps = (candidate.get("lineage") or {}).get("steps", [])
            moves.add(tuple(s["move"] for s in steps))
            if candidate.get("point") is None or candidate["state"].n() > 10:
                continue
            if hasattr(candidate["state"], "sector_rows"):
                exact = exact_distances(candidate["state"])["d"]
            else:
                exact = pauli_distance(candidate["state"])[0]
            self.assertTrue(contains(candidate["ledger"].full, exact))
        def crosses(moves):
            # CSS moves, then halve, stabilizer moves, and double back.
            if "X-SYMPLECTIC-HALVE" not in moves or moves[-1] != "X-SYMPLECTIC-DOUBLE":
                return False
            between = moves[moves.index("X-SYMPLECTIC-HALVE") + 1:-1]
            return bool(between) and all(m.startswith("SYM-") for m in between)

        self.assertTrue(any(crosses(m) for m in moves), sorted(moves))


class EntrypointTests(unittest.TestCase):

    def test_experiment_runs_and_checks_exact_distances(self):
        with tempfile.TemporaryDirectory() as directory:
            path = os.path.join(directory, "report.json")
            done = subprocess.run(
                [sys.executable, os.path.join(EXP, "stabilizer_frontier_run.py"),
                 "--rounds", "3", "--random-seeds", "3", "--css-crossing",
                 "--report", path], capture_output=True, text=True, timeout=600)
            self.assertEqual(done.returncode, 0, done.stderr)
            with open(path) as fh:
                report = json.load(fh)
        self.assertEqual(report["exact_check"]["interval_violations"], 0)
        self.assertGreater(report["exact_check"]["evaluated_with_d"], 0)


if __name__ == "__main__":
    unittest.main()
