"""Tests for the 2026-11-27 admissions: P-RELABEL, A-QUOTIENT,
and E-DECOUPLE.

Agreement between these examples and the rules of
spec/OPERATIONAL_SEMANTICS.md sections 4.56-4.58 is evidence that the rules are
transcribed as stated, not a proof (AGENTS.md).
"""

import os
import random
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "experiments"))

from machine import decoupling  # noqa: E402
from machine.constructors import (ADMITTED_CONSTRUCTORS, construct,  # noqa: E402
                                  hypergraph_product)
from machine.gf2 import rank  # noqa: E402
from machine.intervals import DistanceLedger, Interval  # noqa: E402
from machine.sequence import apply_operation  # noqa: E402
from machine.state import CodeState, Malformed, NoDerivation, Row  # noqa: E402
import translation_invariant_decoupling as ti  # noqa: E402


def state_of(code):
    """The presented state of a prototype torus code on labels 0..n-1."""
    xs, zs = code.display()
    n = code.n()

    def sup(m):
        return [i for i in range(n) if m >> i & 1]

    return CodeState.from_challenge({
        "n": n,
        "checks": {"X": [sup(m) for m in xs], "Z": [sup(m) for m in zs]},
        "k": n - rank(xs) - rank(zs),
    })


def masks(state, sector):
    return [row.mask for row in state.sector_rows(sector)]


def exact_distances(state):
    """Exhaustive sector distances over the state's own labels."""
    labels = list(state.Q)
    pos = {q: i for i, q in enumerate(labels)}

    def local(mask_rows):
        out = []
        for row in mask_rows:
            m = 0
            for q in row.support:
                m |= 1 << pos[q]
            out.append(m)
        return out

    xs = local(state.sector_rows("X"))
    zs = local(state.sector_rows("Z"))
    return ti.distances(len(labels), (xs, zs))


STEANE_LIKE = CodeState(
    (0, 1, 2, 3),
    (Row("a1", "X", (0, 1, 2, 3)), Row("b1", "Z", (0, 1)), Row("b2", "Z", (2, 3))),
    frozenset({"a1", "b1", "b2"}),
)


class RelabelTests(unittest.TestCase):
    def test_relabel_transports_supports_and_keeps_identifiers(self):
        child = apply_operation(STEANE_LIKE, {"op": "P-RELABEL",
                                              "mapping": {0: 7, 1: 3, 2: 5, 3: 1}})
        self.assertEqual(child.Q, (1, 3, 5, 7))
        self.assertEqual(child.used, STEANE_LIKE.used)
        rows = {row.id: (row.sector, row.support) for row in child.rows}
        self.assertEqual(rows, {"a1": ("X", (1, 3, 5, 7)), "b1": ("Z", (3, 7)),
                                "b2": ("Z", (1, 5))})
        self.assertEqual((child.n(), child.k(), child.w()),
                         (STEANE_LIKE.n(), STEANE_LIKE.k(), STEANE_LIKE.w()))

    def test_pairs_and_mapping_agree(self):
        a = STEANE_LIKE.relabel({0: 9, 1: 8, 2: 7, 3: 6})
        b = STEANE_LIKE.relabel([(0, 9), (1, 8), (2, 7), (3, 6)])
        self.assertEqual(a, b)

    def test_inverse_relabel_restores_the_state(self):
        sigma = {0: 7, 1: 3, 2: 5, 3: 1}
        inverse = {v: k for k, v in sigma.items()}
        self.assertEqual(STEANE_LIKE.relabel(sigma).relabel(inverse), STEANE_LIKE)

    def test_repeats_are_malformed_and_a_wrong_domain_has_no_derivation(self):
        with self.assertRaises(Malformed):
            STEANE_LIKE.relabel([(0, 1), (0, 2), (2, 3), (3, 4)])
        with self.assertRaises(Malformed):
            STEANE_LIKE.relabel({0: 5, 1: 5, 2: 6, 3: 7})
        with self.assertRaises(Malformed):
            STEANE_LIKE.relabel({0: -1, 1: 2, 2: 3, 3: 4})
        with self.assertRaises(NoDerivation):
            STEANE_LIKE.relabel({0: 4, 1: 5, 2: 6})
        with self.assertRaises(NoDerivation):
            STEANE_LIKE.relabel({0: 4, 1: 5, 2: 6, 3: 7, 9: 8})
        with self.assertRaises(Malformed):
            apply_operation(STEANE_LIKE, {"op": "P-RELABEL", "sigma": {}})

    def test_conjugation_with_the_kernel_commands(self):
        # §4.25/§4.56: relabel ; sigma(m)  ==  m ; relabel  on the kernel.
        rng = random.Random(668)
        for _ in range(40):
            perm = list(range(10, 14))
            rng.shuffle(perm)
            sigma = dict(zip(STEANE_LIKE.Q, perm))
            # identifier-stable deletion
            for row in STEANE_LIKE.rows:
                left = STEANE_LIKE.delete_check(row.id).relabel(sigma)
                right = STEANE_LIKE.relabel(sigma).delete_check(row.id)
                self.assertEqual(left, right)
            # support-transported addition
            support = (0, 1, 2, 3)
            left = STEANE_LIKE.add_check("X", (0, 1)).relabel(sigma)
            right = STEANE_LIKE.relabel(sigma).add_check(
                "X", tuple(sorted(sigma[q] for q in (0, 1))))
            self.assertEqual(left, right)
            self.assertTrue(support)

    def test_graft_conjugation_needs_the_restricted_relabeling(self):
        # §4.56, a review finding: on the toric code with q = 0 and
        # sigma(p) = p + 100, relabel_sigma ; graft_{sigma(0)} evaluates, but
        # graft_0 ; relabel_sigma is refused, since the graft drops qubit 0.
        # With sigma restricted to the child's namespace the two sides agree.
        cyclic = [[1 if c in (r, (r + 1) % 3) else 0 for c in range(3)]
                  for r in range(3)]
        state, _dropped = hypergraph_product(cyclic, cyclic)
        chain = [row.id for row in state.sector_rows("X") if 0 in row.support]
        sigma = {q: q + 100 for q in state.Q}
        right = state.relabel(sigma).graft(100, "X", chain)
        self.assertEqual(right.n(), 17)
        grafted = state.graft(0, "X", chain)
        with self.assertRaises(NoDerivation):
            grafted.relabel(sigma)
        restricted = {q: sigma[q] for q in grafted.Q}
        self.assertEqual(grafted.relabel(restricted), right)

    def test_conjugation_with_a_permutation_of_the_namespace(self):
        # §4.56: relabel_tau ; relabel_sigma == relabel_sigma ;
        # relabel_(sigma tau sigma^-1) for a permutation tau of Q.
        rng = random.Random(4555)
        for _ in range(20):
            images = list(STEANE_LIKE.Q)
            rng.shuffle(images)
            tau = dict(zip(STEANE_LIKE.Q, images))
            targets = list(range(20, 24))
            rng.shuffle(targets)
            sigma = dict(zip(STEANE_LIKE.Q, targets))
            inverse = {v: k for k, v in sigma.items()}
            conjugate = {p: sigma[tau[inverse[p]]] for p in sigma.values()}
            left = STEANE_LIKE.relabel(tau).relabel(sigma)
            right = STEANE_LIKE.relabel(sigma).relabel(conjugate)
            self.assertEqual(left, right)

    def test_ledger_refuses_a_witness_outside_the_domain(self):
        ledger = DistanceLedger(Interval(2, 2), {"X": Interval(2, 2), "Z": Interval(2, 4)})
        ledger.witnesses["Z"].append({"support": [0, 9]})
        sigma = {0: 7, 1: 3, 2: 5, 3: 1}
        op = {"op": "P-RELABEL", "mapping": sigma}
        child = apply_operation(STEANE_LIKE, op)
        with self.assertRaises(NoDerivation):
            ledger.propagate(op, child, parent_state=STEANE_LIKE)

    def test_ledger_carries_exactly_and_moves_witnesses(self):
        ledger = DistanceLedger(Interval(2, 2), {"X": Interval(2, 2), "Z": Interval(2, 4)})
        ledger.record_witness(STEANE_LIKE, "Z", (0, 2))
        sigma = {0: 7, 1: 3, 2: 5, 3: 1}
        op = {"op": "P-RELABEL", "mapping": sigma}
        child = apply_operation(STEANE_LIKE, op)
        out = ledger.propagate(op, child, parent_state=STEANE_LIKE)
        self.assertEqual(out.sector["X"], Interval(2, 2))
        self.assertEqual(out.sector["Z"], Interval(2, 2))
        self.assertEqual(out.witnesses["Z"][0]["support"], [5, 7])


class QuotientTests(unittest.TestCase):
    def setUp(self):
        self.big = ti.toric_code((4, 2), 1)
        self.state = state_of(self.big)

    def shift(self, dx):
        perm = {}
        for g in self.big.cells():
            for a in range(self.big.q):
                perm[self.big.qubit(g, a)] = self.big.qubit(((g[0] + dx) % 4, g[1]), a)
        return perm

    def test_admitted(self):
        self.assertIn("A-QUOTIENT", ADMITTED_CONSTRUCTORS)

    def test_half_translation_quotient_is_the_smaller_torus(self):
        result = construct({"constructor": "A-QUOTIENT", "state": self.state,
                            "action": [self.shift(0), self.shift(2)]})
        small = state_of(ti.toric_code((2, 2), 1))
        quotient = result["state"]
        self.assertEqual(result["n"], self.state.n() // 2)
        self.assertEqual(result["k"], small.k())
        self.assertEqual(rank(masks(quotient, "X")), rank(masks(small, "X")))
        self.assertEqual(exact_distances(quotient), (2, 2))
        self.assertLessEqual(quotient.w(), self.state.w())

    def test_full_translation_group(self):
        result = construct({"constructor": "A-QUOTIENT", "state": self.state,
                            "action": [self.shift(i) for i in range(4)]})
        self.assertEqual(result["n"], self.state.n() // 4)

    def test_n_is_the_orbit_count_and_w_does_not_increase(self):
        rng = random.Random(667)
        for _ in range(10):
            group = [self.shift(0), self.shift(2)]
            if rng.random() < 0.5:
                group = [self.shift(i) for i in range(4)]
            result = construct({"constructor": "A-QUOTIENT", "state": self.state,
                                "action": group})
            self.assertEqual(result["n"] * len(group), self.state.n())
            self.assertLessEqual(result["state"].w(), self.state.w())

    def test_refusals(self):
        identity = {q: q for q in self.state.Q}
        with self.assertRaises(Malformed):  # a repeated element names no group
            construct({"constructor": "A-QUOTIENT", "state": self.state,
                       "action": [identity, dict(identity)]})
        with self.assertRaises(Malformed):  # not closed under composition
            construct({"constructor": "A-QUOTIENT", "state": self.state,
                       "action": [identity, self.shift(1)]})
        with self.assertRaises(NoDerivation):  # sector-swapping Clifford
            construct({"constructor": "A-QUOTIENT", "state": self.state,
                       "action": {"e": identity, "g": self.shift(2)},
                       "cliffords": {"e": "I", "g": "H"}})
        # A free action that does not preserve the row spaces.
        parent = CodeState((0, 1, 2, 3), (Row("a1", "X", (0, 1)),), frozenset({"a1"}))
        swap = {0: 2, 1: 3, 2: 0, 3: 1}
        twist = {0: 1, 1: 0, 2: 3, 3: 2}
        with self.assertRaises(NoDerivation):
            construct({"constructor": "A-QUOTIENT", "state": parent,
                       "action": [{q: q for q in range(4)}, twist, swap,
                                  {0: 3, 1: 2, 2: 1, 3: 0}]})
        self.assertTrue(swap)

    def test_ledger_starts_unknown(self):
        result = construct({"constructor": "A-QUOTIENT", "state": self.state,
                            "action": [self.shift(0), self.shift(2)],
                            "lower_bounds": {}})
        ledger = result["ledger"]
        self.assertEqual(ledger.full, Interval(0, None))


class QuotientFromSymmetryTests(unittest.TestCase):
    """`plan` derives `A-QUOTIENT` actions from a declared symmetry."""

    L = 4

    def setUp(self):
        from machine.seeder import _toric_grid
        self.state = _toric_grid(self.L)
        self.assertEqual((self.state.n(), self.state.k()), (32, 2))

    def translation(self, dx, dy):
        # Two L x L sublattices, qubit base + L*x + y.
        L = self.L
        return {base + L * x + y: base + L * ((x + dx) % L) + (y + dy) % L
                for base in (0, L * L) for x in range(L) for y in range(L)}

    def test_specs_are_the_free_cyclic_subgroups(self):
        from machine.planner import (constructor_candidates,
                                     quotient_candidate_specs)
        symmetry = [self.translation(1, 0), self.translation(0, 1)]
        specs = quotient_candidate_specs(self.state, symmetry=symmetry)
        # Z_4 x Z_4: 3 elements of order 2 (3 subgroups) and 12 of order 4
        # (6 subgroups, each generated by two of them), all fixed-point
        # free, so 9 distinct free cyclic subgroups.
        self.assertEqual(len(specs), 9)
        entries = constructor_candidates(self.state, None, specs, None,
                                         "distance", None)
        self.assertTrue(all(e["derived"] for e in entries))
        self.assertEqual(sorted(e["candidate"]["n"] for e in entries),
                         [8] * 6 + [16] * 3)
        # A fixed qubit makes an element's subgroup unusable.
        swap01 = {q: q for q in self.state.Q}
        swap01[0], swap01[1] = 1, 0
        self.assertEqual(quotient_candidate_specs(self.state,
                                                  symmetry=[swap01]), [])

    def test_plan_proposes_quotients_from_the_declared_symmetry(self):
        from machine.planner import new_applicability_record, plan
        symmetry = [self.translation(1, 0), self.translation(0, 1)]
        ledger = DistanceLedger.for_constructed(self.state)
        record = new_applicability_record()
        # Domination is off: since T1 (admitted 2026-12-11) every graft child
        # carries the lower endpoint 2, ahead of each quotient's 0.
        results = plan(self.state, ledger, 3, quotient_moves=True,
                       symmetry=symmetry, diagnostics=record,
                       reduce_by_domination=False)
        quotients = [r for r in results
                     if r["operation"]["op"] == "A-QUOTIENT"]
        self.assertTrue(quotients)
        q = record["A-QUOTIENT"]
        self.assertEqual((q["source"], q["specs"], q["enumerated"]),
                         ("symmetry", 9, 9))
        self.assertEqual(q["apply_fail"], 0)

        # Without a symmetry only the label rotations are tried, and none is
        # an action on this code: the record says so.
        record = new_applicability_record()
        results = plan(self.state, ledger, 3, quotient_moves=True,
                       diagnostics=record)
        self.assertEqual([r for r in results
                          if r["operation"]["op"] == "A-QUOTIENT"], [])
        q = record["A-QUOTIENT"]
        self.assertEqual(q["source"], "label-rotation")
        self.assertEqual(q["apply_fail"], q["specs"])
        self.assertGreater(q["specs"], 0)
        self.assertTrue(q["refusals"])

    def test_campaign_advances_on_a_quotient_child(self):
        # A constructor candidate is not an evaluator transition of the
        # parent, so `apply_operation` refuses it; the campaign advances on
        # the child `construct` already built instead of stopping with
        # `operation-failed`.
        from machine.planner import run_campaign
        symmetry = [self.translation(1, 0), self.translation(0, 1)]
        history = run_campaign(
            self.state, DistanceLedger.for_constructed(self.state), 2,
            steps=1, families=["A-QUOTIENT"], symmetry=symmetry,
            support_search=False, return_states=True)
        self.assertEqual(len(history), 1)
        step = history[0]
        self.assertNotIn("error", step)
        self.assertEqual(step["operation"]["op"], "A-QUOTIENT")
        self.assertEqual(step["advanced_by"], "constructor")
        self.assertIn(step["state"].n(), (8, 16))
        step["state"].validate()

    def test_campaign_drops_the_parent_symmetry_after_a_quotient_step(self):
        # The quotient child lives in a fresh namespace 0..n'-1, so the
        # parent's translations are not symmetries of it and must not reach
        # step 2's plan.
        from unittest import mock

        from machine import planner as planner_mod
        symmetry = [self.translation(1, 0), self.translation(0, 1)]
        seen = []
        real = planner_mod.quotient_candidate_specs

        def spy(state, **kwargs):
            seen.append(kwargs.get("symmetry"))
            return real(state, **kwargs)

        with mock.patch.object(planner_mod, "quotient_candidate_specs", spy):
            history = planner_mod.run_campaign(
                self.state, DistanceLedger.for_constructed(self.state), 2,
                steps=2, families=["A-QUOTIENT"], symmetry=symmetry,
                support_search=False)
        self.assertEqual(history[0]["advanced_by"], "constructor")
        self.assertEqual(len(seen), 2)
        self.assertIs(seen[0], symmetry)
        self.assertIsNone(seen[1])
        self.assertNotEqual(
            history[1]["applicability"]["A-QUOTIENT"]["source"], "symmetry")


class DecoupleTests(unittest.TestCase):
    def instance(self, rng, periods=(2, 2)):
        base = ti.toric_code(periods, 1)
        target = ti.with_ancillas(base, plus=1)
        tau = ti.random_circuit(rng, target, gates=3)
        goal = ti.apply_circuit(target, tau)
        op = {"op": "E-DECOUPLE", "periods": list(periods), "sites": 2,
              "ancillas": ["X"], "circuit": [list(g) for g in tau],
              "target_x": goal.hx, "target_z": goal.hz}
        return base, goal, tau, op

    def test_accepts_and_agrees_with_the_prototype(self):
        rng = random.Random(669)
        for _ in range(12):
            periods = rng.choice([(2, 2), (3, 2), (2, 3)])
            base, goal, tau, op = self.instance(rng, periods)
            parent = state_of(base)
            child = apply_operation(parent, op)
            cells = len(base.cells())
            self.assertEqual(child.n(), parent.n() + cells)
            self.assertEqual(child.k(), parent.k())
            record = ti.check_decoupling(base, tau, goal, plus=1)
            self.assertTrue(record["accepted"])
            _child, info = decoupling.decouple(parent, *decoupling.parse(op))
            norms = decoupling.rho(info["U"], info["U_inverse"])
            self.assertEqual(norms, {"X": record["factors"]["x"],
                                     "Z": record["factors"]["z"],
                                     "X_inverse": record["factors"]["x_inverse"],
                                     "Z_inverse": record["factors"]["z_inverse"]})

    def test_window_contains_the_exact_distances(self):
        rng = random.Random(4510)
        for _ in range(8):
            base, goal, tau, op = self.instance(rng)
            parent = state_of(base)
            child = apply_operation(parent, op)
            dx, dz = exact_distances(parent)
            ledger = DistanceLedger(Interval(min(dx, dz), min(dx, dz)),
                                    {"X": Interval(dx, dx), "Z": Interval(dz, dz)})
            out = ledger.propagate(op, child, parent_state=parent)
            cx, cz = exact_distances(child)
            self.assertTrue(out.sector["X"].lower <= cx <= out.sector["X"].upper)
            self.assertTrue(out.sector["Z"].lower <= cz <= out.sector["Z"].upper)

    def test_a_tighter_parent_full_interval_is_kept(self):
        # A review finding: the child's full interval also takes the window
        # applied to the parent's full interval, not only the sector minima.
        rng = random.Random(4511)
        base, goal, tau, op = self.instance(rng)
        parent = state_of(base)
        child = apply_operation(parent, op)
        dx, dz = exact_distances(parent)
        d = min(dx, dz)
        loose = DistanceLedger(Interval(d, d), {"X": Interval(1, None),
                                                "Z": Interval(1, None)})
        out = loose.propagate(op, child, parent_state=parent)
        _child, info = decoupling.decouple(parent, *decoupling.parse(op))
        norms = decoupling.rho(info["U"], info["U_inverse"])
        back = max(norms["X_inverse"], norms["Z_inverse"])
        forward = max(norms["X"], norms["Z"])
        self.assertEqual(out.full, Interval(-(-d // back), forward * d))
        cx, cz = exact_distances(child)
        self.assertTrue(out.full.lower <= min(cx, cz) <= out.full.upper)

    def test_u_matches_the_gate_by_gate_image(self):
        rng = random.Random(7)
        base, goal, tau, op = self.instance(rng)
        parent = state_of(base)
        child, info = decoupling.decouple(parent, *decoupling.parse(op))
        U, Uinv = info["U"], info["U_inverse"]
        n = len(U)
        product = [[sum(U[i][k] * Uinv[k][j] for k in range(n)) % 2 for j in range(n)]
                   for i in range(n)]
        self.assertEqual(product, [[int(i == j) for j in range(n)] for i in range(n)])

    def test_refusals(self):
        rng = random.Random(11)
        base, goal, tau, op = self.instance(rng)
        parent = state_of(base)
        wrong = dict(op)
        wrong["target_x"] = ti.with_ancillas(base, plus=1).hx
        wrong["target_z"] = ti.with_ancillas(base, plus=1).hz
        wrong["circuit"] = op["circuit"] + [["swap", 0, 2]]
        with self.assertRaises(NoDerivation):
            apply_operation(parent, wrong)
        shape = dict(op)
        shape["periods"] = [3, 2]  # |Q| = 8 is not q |G| = 12
        with self.assertRaises(NoDerivation):
            apply_operation(parent, shape)
        bad_gate = dict(op)
        bad_gate["circuit"] = [["sum", 0, 0, [[0, 0]]]]
        with self.assertRaises(Malformed):
            apply_operation(parent, bad_gate)
        with self.assertRaises(Malformed):
            apply_operation(parent, {k: v for k, v in op.items() if k != "target_z"})
        with self.assertRaises(Malformed):
            apply_operation(parent, dict(op, extra=1))

    def test_identity_circuit_with_no_ancillas(self):
        base = ti.toric_code((2, 2), 1)
        parent = state_of(base)
        op = {"op": "E-DECOUPLE", "periods": [2, 2], "sites": 2, "ancillas": [],
              "circuit": [], "target_x": base.hx, "target_z": base.hz}
        child = apply_operation(parent, op)
        self.assertEqual(child, parent)


if __name__ == "__main__":
    unittest.main()
