"""The subset-relative prototype (`machine/experiments/subset_relative.py`).

An experiment, not pursued (2026-12-09). These tests check the prototype against
exhaustive enumeration on small states; agreement is evidence about the
rules of the subset-relative distance proposal, never a proof.
"""

import itertools
import random
import unittest
from fractions import Fraction

from machine.gf2 import in_span, rank
from machine.intervals import DistanceLedger, Interval
from machine.state import CodeState, Malformed, NoDerivation, Row
from machine.experiments.subset_relative import (check_recovery_sets, designate, recoverable_from,
                                     subset_radius_squared, subset_relative_ledger,
                                     validate_subset_witness)


def _state(x_rows, z_rows, n):
    rows = [Row("a%d" % (i + 1), "X", tuple(s)) for i, s in enumerate(x_rows)]
    rows += [Row("b%d" % (i + 1), "Z", tuple(s)) for i, s in enumerate(z_rows)]
    state = CodeState(tuple(range(n)), tuple(rows), frozenset(r.id for r in rows))
    state.validate()
    return state


def ea_extension(h_x, h_z, n):
    """The extended CSS state of two classical check matrices (test helper).

    Rank factorization ``H_X H_Z^T = F_X F_Z^T`` over F_2 (the sign of the
    source's Eq. (6) is immaterial over F_2): ``F_X`` is a column basis of
    ``M = H_X H_Z^T`` and ``F_Z`` the coordinates of every column of ``M`` in
    it. Rows ``[H_X | F_X]`` and ``[H_Z | F_Z]`` on ``n + c`` qubits, the last
    ``c`` forming the register. Not a constructor: ``X-EAQLRC`` is not admitted.
    """
    m = [[sum(a & b for a, b in zip(x, z)) % 2 for z in h_z] for x in h_x]
    columns = [sum(m[i][j] << i for i in range(len(h_x))) for j in range(len(h_z))]
    basis = []
    for column in columns:
        if column and not in_span(column, [columns[j] for j in basis]):
            basis.append(columns.index(column))
    c = len(basis)
    coords = []
    for column in columns:
        for coeffs in itertools.product((0, 1), repeat=c):
            value = 0
            for t, j in zip(coeffs, basis):
                if t:
                    value ^= columns[j]
            if value == column:
                coords.append(coeffs)
                break
    x_rows = [[q for q in range(n) if x[q]] + [n + t for t, j in enumerate(basis) if m[i][j]]
              for i, x in enumerate(h_x)]
    z_rows = [[q for q in range(n) if z[q]] + [n + t for t in range(c) if coords[j][t]]
              for j, z in enumerate(h_z)]
    return _state(x_rows, z_rows, n + c), frozenset(range(n, n + c))


def brute_distance(state, side, allowed):
    """Least weight of a ``side``-logical supported in ``allowed``; None if none."""
    opposite = "Z" if side == "X" else "X"
    checks = [r.mask for r in state.sector_rows(opposite)]
    span = [r.mask for r in state.sector_rows(side)]
    allowed = sorted(allowed)
    for weight in range(1, len(allowed) + 1):
        for support in itertools.combinations(allowed, weight):
            v = sum(1 << q for q in support)
            if all((v & c).bit_count() % 2 == 0 for c in checks) and not in_span(v, span):
                return weight
    return None


# An entanglement-assisted [[5,1,3;2]] code: as a CSS state on 7 qubits it has
# d = 2, every weight-2 logical meets the register {5, 6}, and d|_T = 3.
H_X = [[1, 0, 0, 1, 1], [0, 1, 1, 1, 1], [1, 1, 0, 0, 1]]
H_Z = [[0, 0, 1, 1, 1], [0, 1, 0, 0, 1], [1, 1, 1, 0, 0]]


class DesignationTests(unittest.TestCase):

    def test_the_register_is_a_proper_subset_of_q(self):
        state, register = ea_extension(H_X, H_Z, 5)
        self.assertEqual(designate(state, register)[1], frozenset(range(5)))
        with self.assertRaises(Malformed):
            designate(state, {9})
        with self.assertRaises(Malformed):
            designate(state, state.Q)

    def test_the_extension_is_an_ordinary_css_state(self):
        state, register = ea_extension(H_X, H_Z, 5)
        self.assertEqual((state.n(), state.k(), sorted(register)), (7, 1, [5, 6]))


class DistanceTests(unittest.TestCase):

    def test_the_worked_example(self):
        state, register = ea_extension(H_X, H_Z, 5)
        transmitted = set(range(5))
        self.assertEqual([brute_distance(state, s, state.Q) for s in "XZ"], [2, 2])
        self.assertEqual([brute_distance(state, s, transmitted) for s in "XZ"], [3, 3])
        ledger = DistanceLedger(Interval(2, None), {"X": Interval(2, None),
                                                    "Z": Interval(2, None)})
        ledger.record_witness(state, "X", (1, 6))       # meets the register
        ledger.record_witness(state, "Z", (1, 5))       # meets the register
        result = subset_relative_ledger(state, ledger, register,
                                        witnesses={"X": [(1, 2, 4)], "Z": [(0, 1, 3)]})
        self.assertEqual(result.summary()["d_X|_T"], [2, 3])
        self.assertEqual(result.summary()["d_Z|_T"], [2, 3])
        self.assertEqual(result.summary()["d|_T"], [2, 3])
        # The ordinary witnesses bound d, not d|_T.
        self.assertEqual(result.witnesses, {"X": [[1, 2, 4]], "Z": [[0, 1, 3]]})

    def test_a_witness_meeting_the_register_is_refused(self):
        state, register = ea_extension(H_X, H_Z, 5)
        with self.assertRaises(NoDerivation):
            validate_subset_witness(state, register, "X", (1, 6))
        with self.assertRaises(NoDerivation):           # not a logical
            validate_subset_witness(state, register, "X", (0, 1))

    def test_without_a_witness_inside_t_there_is_no_upper_endpoint(self):
        state, register = ea_extension(H_X, H_Z, 5)
        ledger = DistanceLedger.for_constructed(state)
        ledger.record_witness(state, "X", (1, 6))
        result = subset_relative_ledger(state, ledger, register)
        self.assertEqual(result.summary()["d_X|_T"], [0, None])

    def test_a_contradicted_lower_endpoint_is_refused(self):
        state, register = ea_extension(H_X, H_Z, 5)
        wrong = DistanceLedger(Interval(4, None), {"X": Interval(4, None),
                                                   "Z": Interval(4, None)})
        with self.assertRaises(NoDerivation):
            subset_relative_ledger(state, wrong, register, witnesses={"X": [(1, 2, 4)]})

    def test_random_extensions_agree_with_enumeration(self):
        # Lemma 1 (d_s|_T >= d_s) and the carry rule, checked exhaustively on
        # random small instances; with the register empty, d_s|_T = d_s.
        rng = random.Random(793)
        checked = 0
        while checked < 60:
            n = rng.randint(4, 7)
            h_x = [[rng.randint(0, 1) for _ in range(n)] for _ in range(rng.randint(1, 3))]
            h_z = [[rng.randint(0, 1) for _ in range(n)] for _ in range(rng.randint(1, 3))]
            if any(rank([sum(b << q for q, b in enumerate(r)) for r in h]) < len(h)
                   for h in (h_x, h_z)):
                continue
            state, register = ea_extension(h_x, h_z, n)
            if state.k() < 1:
                continue
            checked += 1
            for side in "XZ":
                full = brute_distance(state, side, state.Q)
                inside = brute_distance(state, side, range(n))
                self.assertTrue(inside is None or inside >= full)
                ledger = DistanceLedger(Interval(0, None), {
                    "X": Interval(full if side == "X" else 0, None),
                    "Z": Interval(full if side == "Z" else 0, None)})
                result = subset_relative_ledger(state, ledger, register)
                lower = result.sector[side].lower
                self.assertTrue(inside is None or lower <= inside)
                empty = subset_relative_ledger(state, ledger, ())
                self.assertEqual(empty.sector[side].lower, ledger.sector[side].lower)


class RadiusTests(unittest.TestCase):

    def test_the_radius_ignores_the_register(self):
        state, register = ea_extension(H_X, H_Z, 5)
        line = {q: (q, 0) for q in range(5)}
        # Restricted to T, a1 and a3 span qubits 0 to 4: diameter 4. Placed,
        # the register qubit 6 of a1 would make it 100.
        self.assertEqual(subset_radius_squared(state, register, line), Fraction(16))
        far = {**line, 5: (100, 0), 6: (-100, 0)}
        self.assertEqual(subset_radius_squared(state, register, far), Fraction(16))
        with self.assertRaises(Malformed):
            subset_radius_squared(state, register, {q: (q, 0) for q in range(4)})


class RecoveryLocalityTests(unittest.TestCase):

    def _smallest_sets(self, state, register):
        transmitted = sorted(designate(state, register)[1])
        sets = {}
        for qubit in transmitted:
            others = [q for q in transmitted if q != qubit]
            for size in range(len(others) + 1):
                hit = next((set(r) for r in itertools.combinations(others, size)
                            if recoverable_from(state, register, qubit, r)), None)
                if hit is not None:
                    sets[qubit] = hit
                    break
        return sets

    def test_a_certificate_gives_an_upper_endpoint(self):
        state, register = ea_extension(H_X, H_Z, 5)
        sets = self._smallest_sets(state, register)
        self.assertEqual(set(sets), set(range(5)))
        bound = check_recovery_sets(state, register, sets)
        self.assertEqual(bound, max(len(r) for r in sets.values()))

    def test_a_harmless_error_needs_no_detection(self):
        # X on qubit 0 is a stabilizer, so an X-error there is harmless; a
        # Z-error is detected by the X-row {0}. Qubit 0 is recovered from the
        # empty set though no Z-row acts on it (Theorem 1 of the source alone
        # would refuse it).
        state = _state([[0], [1, 2]], [[1, 2]], 3)
        self.assertTrue(recoverable_from(state, (), 0, ()))

    def test_a_wrong_certificate_is_refused(self):
        state, register = ea_extension(H_X, H_Z, 5)
        sets = {q: set() for q in range(5)}
        with self.assertRaises(NoDerivation):
            check_recovery_sets(state, register, sets)
        with self.assertRaises(Malformed):
            check_recovery_sets(state, register, {0: {1}})

    def test_the_check_agrees_with_enumerated_stabilizers(self):
        state, register = ea_extension(H_X, H_Z, 5)
        transmitted = set(range(5))
        for qubit in transmitted:
            for size in range(5):
                for recovery in itertools.combinations(sorted(transmitted - {qubit}), size):
                    allowed = set(recovery) | {qubit} | set(register)
                    found = []
                    for error, detector in (("X", "Z"), ("Z", "X")):
                        span = {0}
                        for row in state.sector_rows(detector):
                            span |= {v ^ row.mask for v in span}
                        own = {0}
                        for row in state.sector_rows(error):
                            own |= {v ^ row.mask for v in own}
                        found.append(any(v >> qubit & 1 and
                                         all(q in allowed for q in range(7) if v >> q & 1)
                                         for v in span) or (1 << qubit) in own)
                    self.assertEqual(recoverable_from(state, register, qubit, recovery),
                                     all(found), (qubit, recovery))


if __name__ == "__main__":
    unittest.main()


class UsefulnessSurveyTests(unittest.TestCase):
    """`machine/experiments/subset_relative_examples.py` at small n (proposal §12)."""

    def test_the_survey_at_n_up_to_4(self):
        from machine.experiments.subset_relative_examples import frontier, survey
        rows = {(r["n"], r["k"], r["c"]): r for r in survey(4) if "k" in r}
        three = rows[(3, 1, 2)]                       # [[3,1,3;2]]
        self.assertEqual((three["d_T"], three["ordinary_d_of_extended_state"],
                          three["best_css_d"], three["locality_reading_B"]), (3, 2, 1, 1))
        self.assertIsNone(three["locality_not_reading_B"])
        self.assertEqual(three["singleton_like_slack"], 0)
        for row in rows.values():
            slack = row["singleton_like_slack"]
            self.assertTrue(slack is None or slack >= 0, row)
        four = {(e["k"], e["d_T"], e["c"]): e["locality"]
                for e in frontier(4)[-1]["least_certified_locality"]}
        self.assertEqual((four[(1, 2, 0)], four[(1, 2, 1)]), (3, 2))
