"""The E-PUNCTURE hole-price conditional cell
(spec/JUDGMENT_LAYER.md section 2a, spec/OPERATIONAL_SEMANTICS.md section 4.29,
*Hole-price cell*).

A puncture at q is the deletion of every row through q followed by the removal
of the then-free qubit. Per sector, the child distance is
min(w_avoid(q), w_hole(q)): the lightest parent logical avoiding q, and the
lightest q-free operator the deleted rows expose. Under a supplied, sourced
`puncture_price` the ledger takes those values. The consumer checks the input
shape only; these tests compute both minima by exhaustive enumeration on small
states and compare the bookkeeping with the exact oracle. That is evidence
about the transcription, never a check of a supplied price.
"""

import itertools
import os
import random
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from machine.oracle import exact_distances  # noqa: E402
from machine.priced_calculus import (  # noqa: E402
    CodeState,
    DistanceLedger,
    Interval,
    NoDerivation,
    Row,
    commutes,
    in_span,
    support_mask,
)


def logicals(state, side):
    """Every ``side`` logical of a small state, as supports."""
    opposite = "Z" if side == "X" else "X"
    same = [row.mask for row in state.sector_rows(side)]
    other = [row.mask for row in state.sector_rows(opposite)]
    found = set()
    for weight in range(1, len(state.Q) + 1):
        for support in itertools.combinations(state.Q, weight):
            mask = support_mask(support)
            if commutes(mask, other) and not in_span(mask, same):
                found.add(support)
    return found


def intermediate(state, qubit):
    """The parent with every row through ``qubit`` deleted."""
    out = state
    for row in state.rows:
        if qubit in row.support:
            out = out.delete_check(row.id)
    return out


def prices(state, qubit):
    """(w_avoid, w_hole) per sector, by enumeration; None for an empty set."""
    mid = intermediate(state, qubit)
    result = {}
    for side in ("X", "Z"):
        parent = {s for s in logicals(state, side) if qubit not in s}
        exposed = {s for s in logicals(mid, side) if qubit not in s} - parent
        result[side] = (min(map(len, parent), default=None),
                        min(map(len, exposed), default=None))
    return result


def encode(value):
    return "inf" if value is None else value


def exact_ledger(state):
    ex = exact_distances(state)
    return DistanceLedger(Interval(ex["d"], ex["d"]),
                          {"X": Interval(ex["X"], ex["X"]),
                           "Z": Interval(ex["Z"], ex["Z"])}, witnesses={})


def random_state(rng, n):
    """A random well-formed CSS state on qubits 0..n-1."""
    qubits = tuple(range(n))
    vectors = [support_mask(s) for w in range(1, n + 1)
               for s in itertools.combinations(qubits, w)]
    z_rows = []
    for _ in range(rng.randrange(0, n)):
        v = rng.choice(vectors)
        if not in_span(v, z_rows):
            z_rows.append(v)
    kernel = [v for v in vectors if commutes(v, z_rows)]
    x_rows = []
    for _ in range(rng.randrange(0, n)):
        if not kernel:
            break
        v = rng.choice(kernel)
        if not in_span(v, x_rows):
            x_rows.append(v)
    rows = []
    for sector, masks in (("Z", z_rows), ("X", x_rows)):
        for mask in masks:
            support = tuple(q for q in qubits if mask >> q & 1)
            rows.append(Row("a%d" % (len(rows) + 1), sector, support))
    return CodeState(qubits, tuple(rows), frozenset(row.id for row in rows))


PUNCTURE = "E-PUNCTURE"


class HolePriceTests(unittest.TestCase):
    def decrease_example(self):
        # Z rows {0,1}, {1,2}; no X row. d_X = 3. Puncturing 2 drops {1,2}
        # and exposes the X operator {0,1}: w_avoid_X = inf, w_hole_X = 2.
        return CodeState((0, 1, 2), (Row("b1", "Z", (0, 1)), Row("b2", "Z", (1, 2))),
                         frozenset(("b1", "b2")))

    def propagate(self, state, qubit, price=None):
        child = state.puncture(qubit)
        hypothesis = None if price is None else {"puncture_price": price}
        return exact_ledger(state).propagate(
            {"op": PUNCTURE, "qubit": qubit}, child, hypothesis=hypothesis,
            parent_state=state), child

    def test_unpriced_lower_reset_and_upper_carry(self):
        # d_X = 3 >= 2, so the X upper endpoint carries (T2, Lemma 11 of
        # OPERATIONAL_SEMANTICS.md §4.63); the exact child value is 2. d_Z =
        # 1, so the Z upper endpoint keeps the reset, and the full upper
        # endpoint is the X one.
        out, child = self.propagate(self.decrease_example(), 2)
        self.assertEqual(out.sector["X"], Interval(0, 3))
        self.assertEqual(out.sector["Z"], Interval(0, None))
        self.assertEqual(out.full, Interval(0, 3))
        self.assertEqual(exact_distances(child)["X"], 2)

    def test_the_decrease_example_priced(self):
        state = self.decrease_example()
        self.assertEqual(prices(state, 2)["X"], (None, 2))
        out, child = self.propagate(state, 2, {
            "w_avoid_X": "inf", "w_hole_X": 2, "evidence": "enumeration"})
        self.assertEqual(out.sector["X"], Interval(2, 2))
        self.assertEqual(exact_distances(child)["X"], 2)
        cell = [c for c in out.conditions if c["cell"] == "E-PUNCTURE hole price"]
        self.assertEqual(len(cell), 1)
        self.assertEqual(cell[0]["status"], "conditional")

    def test_exact_cell_agrees_with_the_oracle(self):
        rng = random.Random(693)
        checked = 0
        for _ in range(400):
            state = random_state(rng, rng.randrange(2, 6))
            qubit = rng.choice(state.Q)
            child = state.puncture(qubit)
            ex = exact_distances(child)
            found = prices(state, qubit)
            price = {"evidence": "enumeration"}
            for side in ("X", "Z"):
                w_avoid, w_hole = found[side]
                expected = min((v for v in (w_avoid, w_hole) if v is not None),
                               default=None)
                self.assertEqual(ex[side], expected)
                price["w_avoid_" + side] = encode(w_avoid)
                price["w_hole_" + side] = encode(w_hole)
            out, _ = self.propagate(state, qubit, price)
            for side in ("X", "Z"):
                self.assertEqual(out.sector[side], Interval(ex[side], ex[side]))
            self.assertEqual(out.full, Interval(ex["d"], ex["d"]))
            checked += 1
        self.assertEqual(checked, 400)

    def test_partial_prices_bracket_the_oracle(self):
        rng = random.Random(6930)
        seen = {"hole": 0, "avoid": 0}
        for _ in range(400):
            state = random_state(rng, rng.randrange(2, 6))
            qubit = rng.choice(state.Q)
            child = state.puncture(qubit)
            if child.k() == 0:
                continue
            ex = exact_distances(child)
            found = prices(state, qubit)
            side = rng.choice(("X", "Z"))
            w_avoid, w_hole = found[side]
            parent_lower = exact_distances(state)[side]
            out, _ = self.propagate(state, qubit, {
                "w_hole_" + side: encode(w_hole), "evidence": "enumeration"})
            interval = out.sector[side]
            lower = min((v for v in (parent_lower, w_hole) if v is not None),
                        default=None)
            # One minimum supplied: with a parent sector distance of at least
            # 2 the upper endpoint is also capped at the parent's (T2,
            # Lemma 11 of OPERATIONAL_SEMANTICS.md §4.63).
            cap = (parent_lower if parent_lower is not None
                   and parent_lower >= 2 else None)

            def capped(value):
                options = [v for v in (value, cap) if v is not None]
                return min(options) if options else None
            self.assertEqual(interval, Interval(lower, capped(w_hole)))
            self.assertTrue(contains(interval, ex[side]))
            seen["hole"] += 1
            out, _ = self.propagate(state, qubit, {
                "w_avoid_" + side: encode(w_avoid), "evidence": "enumeration"})
            interval = out.sector[side]
            self.assertEqual(interval, Interval(0, capped(w_avoid)))
            self.assertTrue(contains(interval, ex[side]))
            seen["avoid"] += 1
        self.assertGreater(seen["hole"], 100)
        self.assertGreater(seen["avoid"], 100)

    def test_shape_refusals(self):
        state = self.decrease_example()
        bad = [
            "not an object",
            {"w_hole_X": 2},
            {"w_hole_X": 2, "evidence": "  "},
            {"evidence": "src"},
            {"w_hole_X": 0, "evidence": "src"},
            {"w_hole_X": -1, "evidence": "src"},
            {"w_hole_X": True, "evidence": "src"},
            {"w_hole_X": 2.0, "evidence": "src"},
            {"w_hole_X": "infinity", "evidence": "src"},
        ]
        for price in bad:
            with self.subTest(price=price):
                with self.assertRaises(NoDerivation):
                    self.propagate(state, 2, price)

    def test_w_avoid_below_the_carried_lower_bound_is_refused(self):
        # The parent's d_X is 3, and w_avoid_X >= d_X.
        with self.assertRaises(NoDerivation):
            self.propagate(self.decrease_example(), 2, {
                "w_avoid_X": 2, "w_hole_X": 2, "evidence": "src"})

    def test_a_finite_w_avoid_without_a_parent_logical_is_refused(self):
        state = CodeState((0, 1), (Row("b1", "Z", (0,)), Row("b2", "Z", (1,))),
                          frozenset(("b1", "b2")))
        self.assertIsNone(exact_distances(state)["X"])
        with self.assertRaises(NoDerivation):
            self.propagate(state, 1, {"w_avoid_X": 1, "evidence": "src"})

    def test_a_finite_price_with_k_zero_child_is_refused(self):
        # Z row {0}, X none, on Q = {0, 1}: puncturing 1 leaves k = 0.
        state = CodeState((0, 1), (Row("b1", "Z", (0,)),), frozenset(("b1",)))
        self.assertEqual(state.puncture(1).k(), 0)
        with self.assertRaises(NoDerivation):
            self.propagate(state, 1, {"w_hole_Z": 1, "evidence": "src"})
        out, _ = self.propagate(state, 1, {
            "w_avoid_Z": "inf", "w_hole_Z": "inf", "evidence": "src"})
        self.assertEqual(out.full, Interval(None, None))

    def test_an_infinite_distance_with_k_positive_child_is_refused(self):
        # The child of the decrease example has k = 1 and d_X = 2.
        state = self.decrease_example()
        self.assertEqual(state.puncture(2).k(), 1)
        with self.assertRaises(NoDerivation):
            self.propagate(state, 2, {
                "w_avoid_X": "inf", "w_hole_X": "inf", "evidence": "src"})
        # The hole price alone, over a parent with no X logical: the Bell
        # pair has k = 0, and puncturing 1 leaves a free qubit.
        state = CodeState((0, 1), (Row("a1", "X", (0, 1)), Row("b1", "Z", (0, 1))),
                          frozenset(("a1", "b1")))
        self.assertEqual((state.k(), state.puncture(1).k()), (0, 1))
        with self.assertRaises(NoDerivation):
            self.propagate(state, 1, {"w_hole_X": "inf", "evidence": "src"})

    def test_a_witness_below_the_priced_value_is_refused(self):
        # A wrong price (3 where the truth is 2) with the true child logical
        # supplied as an observation: the transport is inconsistent.
        state = self.decrease_example()
        child = state.puncture(2)
        with self.assertRaises(NoDerivation):
            exact_ledger(state).propagate(
                {"op": PUNCTURE, "qubit": 2}, child,
                hypothesis={"puncture_price": {
                    "w_avoid_X": "inf", "w_hole_X": 3, "evidence": "wrong"}},
                observations={"X": (0, 1)}, parent_state=state)

    def test_the_price_is_ignored_on_another_operation(self):
        state = self.decrease_example()
        out = exact_ledger(state).propagate(
            {"op": "C-SKIP"}, state,
            hypothesis={"puncture_price": {"w_hole_X": 2, "evidence": "src"}},
            parent_state=state)
        self.assertFalse([c for c in out.conditions
                          if c["cell"] == "E-PUNCTURE hole price"])


def contains(interval, value):
    """Whether ``value`` (None for +infinity) lies in ``interval``."""
    if value is None:
        return interval.upper is None
    if interval.lower is None:
        return False
    return interval.lower <= value and (interval.upper is None or value <= interval.upper)


if __name__ == "__main__":
    unittest.main()
