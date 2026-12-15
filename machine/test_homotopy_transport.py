"""Homotopy transport (spec/JUDGMENT_LAYER.md §2p).

A certificate names a reference state A, a sourced lower bound
``ell_A`` per sector, and either Lemma 2 homotopy data
(f1, f0, g1, g2, h0, h1) or a Lemma 1 map per sector.  The consumer
recomputes the premise and the weights and raises B's sector lower
endpoint to ``ceil(ell_A / w)``; only ``ell_A`` is trusted.  The X
sector factor in the Lemma 2 form is ``rw(g1)``, never ``cw(f1)`` --
the reviewer counterexample of the homotopy distance-transport design
note is the regression test.  Exact distances here come from the oracle
and are evidence about the transcription, never a consumer path.
"""

import copy
import itertools
import os
import random
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from machine.oracle import exact_distances  # noqa: E402
from machine.state import IDENTIFIERS  # noqa: E402
from machine.priced_calculus import (  # noqa: E402
    CodeState,
    DistanceLedger,
    Interval,
    Malformed,
    NoDerivation,
    Row,
    commutes,
    in_span,
    support_mask,
)

SRC = "oracle exact distance (test oracle)"


def random_state(rng, n):
    """A random well-formed CSS state on qubits 0..n-1 (as in
    test_puncture_hole_price.py)."""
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


def mat_identity(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mat_zero(rows, cols):
    return [[0] * cols for _ in range(rows)]


def mat_flip(mat, i, j):
    out = [list(row) for row in mat]
    out[i][j] ^= 1
    return out


def bounds_from_exact(state):
    ex = exact_distances(state)
    return {side: {"value": ex[side], "source": SRC} for side in ("X", "Z")}


def identity_maps(state_a, state_b):
    """Lemma 2 data for the identity correspondence A = B as displays
    (same qubit positions and same displayed-row order)."""
    x = len(state_a.sector_rows("X"))
    z = len(state_a.sector_rows("Z"))
    n = len(state_a.Q)
    return {"f1": mat_identity(n), "f0": mat_identity(x),
            "g1": mat_identity(n), "g2": mat_identity(z),
            "h0": mat_zero(n, x), "h1": mat_zero(z, n)}


def reviewer_states():
    """Design note §3: A on 5 qubits with Z rows {i,i+1} (even-weight
    span), B one bare qubit; f1 = e1, g1 the all-ones row."""
    a = CodeState((0, 1, 2, 3, 4),
                  tuple(Row("b%d" % (i + 1), "Z", (i, i + 1)) for i in range(4)),
                  frozenset("b%d" % (i + 1) for i in range(4)))
    b = CodeState((0,), (), frozenset())
    return a, b


def reviewer_certificate(form="lemma2"):
    cert = {"lower_bounds": {"X": {"value": 5, "source": SRC},
                             "Z": {"value": 1, "source": SRC}}}
    if form == "lemma2":
        cert["maps"] = {"f1": [[1], [0], [0], [0], [0]], "f0": [],
                        "g1": [[1, 1, 1, 1, 1]], "g2": [],
                        "h0": [[]], "h1": []}
    else:
        cert["L_Z"] = [[1], [0], [0], [0], [0]]
        cert["L_X"] = [[1], [1], [1], [1], [1]]
    return cert


def fresh_id(used):
    for ident in IDENTIFIERS:
        if ident not in used:
            return ident
    raise AssertionError("identifier enumeration exhausted")


def contractible_extension(state, extras):
    """``state`` direct-summed with contractible summands on fresh qubits
    above every label of ``state``.  ``extras`` is a tuple drawn from
    ("e", "ep"): "e" adds a Z row {q} (a degree-(2,1) pair), "ep" an
    X row {q} (a degree-(1,0) pair).  Returns (extended, positions)
    where positions maps "e"/"ep" to their qubit label."""
    used = set(state.used)
    rows = list(state.rows)
    positions = {}
    nxt = (max(state.Q) + 1) if state.Q else 0
    # e first, then ep, in label order.
    for kind, sector in (("e", "Z"), ("ep", "X")):
        if kind not in extras:
            continue
        ident = fresh_id(used)
        used.add(ident)
        rows.append(Row(ident, sector, (nxt,)))
        positions[kind] = nxt
        nxt += 1
    extended = CodeState(tuple(sorted(set(state.Q) | set(positions.values()))),
                         tuple(rows), frozenset(used))
    return extended, positions


def extension_maps(state, extended, positions, direction):
    """Lemma 2 maps between a state and its contractible extension.

    direction "growing": reference ``state``, target ``extended``
    (f = projection, g = inclusion, h the contractible homotopy).
    direction "shrinking": reference ``extended``, target ``state``
    (f = inclusion, g = projection, h = 0).
    """
    n_a = len(state.Q)
    n_big = len(extended.Q)
    x_a = len(state.sector_rows("X"))
    x_big = len(extended.sector_rows("X"))
    z_a = len(state.sector_rows("Z"))
    z_big = len(extended.sector_rows("Z"))
    proj = mat_zero(n_a, n_big)
    for i in range(n_a):
        proj[i][i] = 1
    incl = mat_zero(n_big, n_a)
    for i in range(n_a):
        incl[i][i] = 1
    proj_x = mat_zero(x_a, x_big)
    for i in range(x_a):
        proj_x[i][i] = 1
    incl_x = mat_zero(x_big, x_a)
    for i in range(x_a):
        incl_x[i][i] = 1
    proj_z = mat_zero(z_a, z_big)
    for i in range(z_a):
        proj_z[i][i] = 1
    incl_z = mat_zero(z_big, z_a)
    for i in range(z_a):
        incl_z[i][i] = 1
    if direction == "growing":
        h0 = mat_zero(n_big, x_big)
        if "ep" in positions:
            # ep is the last qubit position and the last X row of big.
            h0[positions["ep"]][x_big - 1] = 1
        h1 = mat_zero(z_big, n_big)
        if "e" in positions:
            h1[z_big - 1][positions["e"]] = 1
        return {"f1": proj, "f0": proj_x, "g1": incl, "g2": incl_z,
                "h0": h0, "h1": h1}
    return {"f1": incl, "f0": incl_x, "g1": proj, "g2": proj_z,
            "h0": mat_zero(n_a, x_a), "h1": mat_zero(z_a, n_a)}


class ReviewerCounterexampleTests(unittest.TestCase):
    def test_lemma2_raises_by_rw_g1_not_cw_f1(self):
        a, b = reviewer_states()
        self.assertEqual(exact_distances(a)["X"], 5)
        self.assertEqual(exact_distances(b)["X"], 1)
        out = DistanceLedger.unknown().homotopy_transport(
            b, dict(reviewer_certificate("lemma2"), reference_state=a))
        # cw(f1) = 1 would falsely claim d_X(B) >= 5; rw(g1) = 5 gives 1.
        self.assertEqual(out.sector["X"].lower, 1)
        self.assertEqual(out.sector["Z"].lower, 1)
        self.assertEqual(out.full.lower, 1)
        cond = out.conditions[-1]
        self.assertEqual(cond["cw_f1"], 1)
        self.assertEqual(cond["rw_g1"], 5)
        self.assertNotEqual(out.sector["X"].lower, 5)

    def test_lemma1_form_agrees(self):
        a, b = reviewer_states()
        out = DistanceLedger.unknown().homotopy_transport(
            b, dict(reviewer_certificate("lemma1"), reference_state=a))
        self.assertEqual(out.sector["X"].lower, 1)
        self.assertEqual(out.sector["Z"].lower, 1)
        cond = out.conditions[-1]
        self.assertEqual(cond["weights"], {"X": 5, "Z": 1})

    def test_decide_inherits_conditional(self):
        a, b = reviewer_states()
        out = DistanceLedger.unknown().homotopy_transport(
            b, dict(reviewer_certificate("lemma2"), reference_state=a))
        self.assertEqual(out.decide(1), "certify")
        self.assertEqual(out.conditions[-1]["status"], "conditional")
        self.assertEqual(out.conditions[-1]["cell"], "homotopy transport")


class OracleAgreementTests(unittest.TestCase):
    def check_transport(self, ref, target, maps, label):
        if ref.k() == 0:
            return False
        cert = {"reference_state": ref, "lower_bounds": bounds_from_exact(ref),
                "maps": maps}
        out = DistanceLedger.unknown().homotopy_transport(target, cert)
        ex_ref = exact_distances(ref)
        ex_tgt = exact_distances(target)
        for side in ("X", "Z"):
            self.assertEqual(out.sector[side].lower, ex_ref[side], label)
            self.assertLessEqual(out.sector[side].lower, ex_tgt[side], label)
        self.assertEqual(out.full.lower, min(ex_ref["X"], ex_ref["Z"]), label)
        return True

    def test_identity_growing_shrinking_permutation(self):
        rng = random.Random(20261213)
        ran = {"identity": 0, "growing": 0, "shrinking": 0, "permutation": 0}
        for _trial in range(40):
            a = random_state(rng, rng.randint(2, 6))
            if a.k() == 0:
                continue
            ran["identity"] += int(self.check_transport(
                a, a, identity_maps(a, a), "identity"))
            extras = tuple(k for k in ("e", "ep") if rng.random() < 0.7)
            if extras:
                big, positions = contractible_extension(a, extras)
                ran["growing"] += int(self.check_transport(
                    a, big, extension_maps(a, big, positions, "growing"),
                    "growing %s" % (extras,)))
                ran["shrinking"] += int(self.check_transport(
                    big, a, extension_maps(a, big, positions, "shrinking"),
                    "shrinking %s" % (extras,)))
            # Rebasing by a qubit permutation: weights stay 1.
            labels = list(a.Q)
            image = labels[:]
            rng.shuffle(image)
            if image != labels:
                sigma = dict(zip(labels, image))
                b = a.relabel(sigma)
                n = len(labels)
                x = len(a.sector_rows("X"))
                z = len(a.sector_rows("Z"))
                f1 = mat_zero(n, n)
                g1 = mat_zero(n, n)
                for q in labels:
                    f1[q][sigma[q]] = 1
                    g1[sigma[q]][q] = 1
                maps = {"f1": f1, "f0": mat_identity(x), "g1": g1,
                        "g2": mat_identity(z), "h0": mat_zero(n, x),
                        "h1": mat_zero(z, n)}
                ran["permutation"] += int(self.check_transport(a, b, maps,
                                                                "permutation"))
        for kind, count in ran.items():
            self.assertGreater(count, 0, kind)


def brute_lemma1_premise(ref, target, sector, mat):
    """Independent enumeration of the Lemma 1 premise for one sector:
    every nontrivial sector logical of B maps to a nontrivial sector
    logical of A.  ``mat`` is row-major over positions in sorted(Q)."""
    pos_b = {q: i for i, q in enumerate(target.Q)}
    pos_a = {q: i for i, q in enumerate(ref.Q)}

    def logicals(state, side):
        opposite = "Z" if side == "X" else "X"
        same = [r.mask for r in state.sector_rows(side)]
        other = [r.mask for r in state.sector_rows(opposite)]
        found = []
        for bits in range(1, 1 << len(state.Q)):
            mask = 0
            for i, q in enumerate(state.Q):
                if bits >> i & 1:
                    mask |= 1 << q
            if commutes(mask, other) and not in_span(mask, same):
                found.append(bits)
        return found

    same_a = [r.mask for r in ref.sector_rows(sector)]
    opp_a = [r.mask for r in ref.sector_rows("Z" if sector == "X" else "X")]
    for bits in logicals(target, sector):
        image_mask = 0
        for i, row in enumerate(mat):
            if sum(row[j] for j in range(len(target.Q))
                   if bits >> j & 1) % 2:
                image_mask |= 1 << ref.Q[i]
        if not commutes(image_mask, opp_a) or in_span(image_mask, same_a):
            return False
    return True


class Lemma1OracleAgreementTests(unittest.TestCase):
    def test_random_maps_against_brute_premise(self):
        rng = random.Random(20261213)
        premise_holds = 0
        for _trial in range(160):
            ref = random_state(rng, rng.randint(2, 6))
            target = random_state(rng, rng.randint(2, 6))
            if target.k() == 0:
                continue
            density = rng.choice((0.2, 0.4))
            mat = [[1 if rng.random() < density else 0
                    for _ in target.Q] for _ in ref.Q]
            weight = max((sum(row[j] for row in mat)
                          for j in range(len(target.Q))), default=0)
            for sector in ("X", "Z"):
                holds = brute_lemma1_premise(ref, target, sector, mat)
                cert = {"reference_state": ref,
                        "lower_bounds": {sector: {"value": 1, "source": SRC}},
                        "L_%s" % sector: mat}
                ledger = DistanceLedger.unknown()
                if not holds or weight == 0:
                    with self.assertRaises(NoDerivation):
                        ledger.homotopy_transport(target, cert)
                else:
                    premise_holds += 1
                    out = ledger.homotopy_transport(target, cert)
                    ex_tgt = exact_distances(target)[sector]
                    # ell = 1 transported by w; must not exceed the truth.
                    self.assertLessEqual(out.sector[sector].lower, ex_tgt)
        self.assertGreaterEqual(premise_holds, 2)


class PremiseRefusalTests(unittest.TestCase):
    def small_state(self):
        # X = Z = {0,1}: k = 1, both sector distances 1.
        return CodeState((0, 1, 2),
                         (Row("a1", "X", (0, 1)), Row("b1", "Z", (0, 1))),
                         frozenset(("a1", "b1")))

    def test_flip_each_lemma2_map(self):
        state = self.small_state()
        base_maps = identity_maps(state, state)
        flips = {"f1": (0, 1), "f0": (0, 0), "g1": (0, 1),
                 "g2": (0, 0), "h0": (0, 0), "h1": (0, 0)}
        for name, (i, j) in flips.items():
            with self.subTest(map=name):
                maps = copy.deepcopy(base_maps)
                maps[name] = mat_flip(maps[name], i, j)
                cert = {"reference_state": state,
                        "lower_bounds": bounds_from_exact(state), "maps": maps}
                ledger = DistanceLedger.unknown()
                before = ledger.as_json()
                with self.assertRaises(NoDerivation):
                    ledger.homotopy_transport(state, cert)
                self.assertEqual(ledger.as_json(), before)

    def test_flip_lemma1_map(self):
        a, b = reviewer_states()
        cert = reviewer_certificate("lemma1")
        cert["reference_state"] = a
        cert["L_Z"] = mat_flip(cert["L_Z"], 1, 0)
        with self.assertRaises(NoDerivation):
            DistanceLedger.unknown().homotopy_transport(b, cert)


class IntersectionTests(unittest.TestCase):
    def test_higher_existing_lower_kept(self):
        a, b = reviewer_states()
        ledger = DistanceLedger(Interval(0, None),
                                {"X": Interval(3, None), "Z": Interval(0, None)})
        out = ledger.homotopy_transport(
            b, dict(reviewer_certificate("lemma2"), reference_state=a))
        self.assertEqual(out.sector["X"].lower, 3)
        self.assertEqual(ledger.sector["X"].lower, 3)

    def test_bound_above_upper_refused(self):
        state = CodeState((0, 1, 2),
                          (Row("a1", "X", (0, 1)), Row("b1", "Z", (0, 1))),
                          frozenset(("a1", "b1")))
        ledger = DistanceLedger(Interval(0, 2),
                                {"X": Interval(0, 2), "Z": Interval(0, None)})
        cert = {"reference_state": state,
                "lower_bounds": {"X": {"value": 5, "source": SRC}},
                "maps": identity_maps(state, state)}
        with self.assertRaises(NoDerivation):
            ledger.homotopy_transport(state, cert)

    def test_single_sector_does_not_lift_full(self):
        a, b = reviewer_states()
        cert = reviewer_certificate("lemma2")
        cert["reference_state"] = a
        cert["lower_bounds"] = {"X": {"value": 5, "source": SRC}}
        out = DistanceLedger.unknown().homotopy_transport(b, cert)
        self.assertEqual(out.sector["X"].lower, 1)
        self.assertEqual(out.sector["Z"].lower, 0)
        self.assertEqual(out.full.lower, 0)

    def test_uppers_and_witnesses_unchanged(self):
        a, b = reviewer_states()
        ledger = DistanceLedger(
            Interval(0, 7), {"X": Interval(0, 7), "Z": Interval(4, 9)},
            witnesses={"X": [{"support": [0], "value": 1, "source": "w"}], "Z": []})
        out = ledger.homotopy_transport(
            b, dict(reviewer_certificate("lemma2"), reference_state=a))
        self.assertEqual(out.sector["X"].upper, 7)
        self.assertEqual(out.sector["Z"].upper, 9)
        self.assertEqual(out.full.upper, 7)
        self.assertEqual(out.witnesses, ledger.witnesses)
        # Z was already carried at 4, above the transported 1.
        self.assertEqual(out.sector["Z"].lower, 4)


class EdgeCaseTests(unittest.TestCase):
    def k_zero_state(self):
        return CodeState((0, 1),
                         (Row("a1", "X", (0, 1)), Row("b1", "Z", (0, 1))),
                         frozenset(("a1", "b1")))

    def test_kb_zero_finite_and_inf_refused(self):
        state = self.k_zero_state()
        self.assertEqual(state.k(), 0)
        for value in (2, "inf"):
            with self.subTest(value=value):
                cert = {"reference_state": state,
                        "lower_bounds": {"X": {"value": value, "source": SRC},
                                         "Z": {"value": value, "source": SRC}},
                        "maps": identity_maps(state, state)}
                ledger = DistanceLedger.unknown()
                before = ledger.as_json()
                with self.assertRaises(NoDerivation):
                    ledger.homotopy_transport(state, cert)
                self.assertEqual(ledger.as_json(), before)

    def test_inf_bound_on_k_positive_refused(self):
        a, b = reviewer_states()
        cert = reviewer_certificate("lemma2")
        cert["reference_state"] = a
        cert["lower_bounds"] = {"X": {"value": "inf", "source": SRC}}
        with self.assertRaises(NoDerivation):
            DistanceLedger.unknown().homotopy_transport(b, cert)

    def test_zero_weight_refused(self):
        a, b = reviewer_states()
        cert = {"reference_state": a,
                "lower_bounds": {"Z": {"value": 1, "source": SRC}},
                "L_Z": mat_zero(5, 1)}
        with self.assertRaises(NoDerivation):
            DistanceLedger.unknown().homotopy_transport(b, cert)


class MalformedTests(unittest.TestCase):
    def setUp(self):
        self.a, self.b = reviewer_states()
        self.ledger = DistanceLedger.unknown()
        self.good = dict(reviewer_certificate("lemma2"), reference_state=self.a)

    def assertMalformed(self, cert, state=None):
        with self.assertRaises(Malformed):
            self.ledger.homotopy_transport(
                self.b if state is None else state, cert)

    def test_shapes_and_entries(self):
        cases = []
        cert = copy.deepcopy(self.good)
        cert["maps"]["f1"] = [[1], [0]]  # wrong row count
        cases.append(cert)
        cert = copy.deepcopy(self.good)
        cert["maps"]["f1"][0][0] = 2  # non-binary
        cases.append(cert)
        cert = copy.deepcopy(self.good)
        cert["maps"]["g1"][0][0] = True  # bool is not a 0/1 entry
        cases.append(cert)
        cert = copy.deepcopy(self.good)
        cert["maps"]["g1"][0][0] = 1.0  # float is not a 0/1 entry
        cases.append(cert)
        cert = copy.deepcopy(self.good)
        del cert["maps"]["h1"]  # missing map
        cases.append(cert)
        cert = copy.deepcopy(self.good)
        cert["maps"] = [1, 2, 3]  # maps not an object
        cases.append(cert)
        cert = copy.deepcopy(self.good)
        cert["L_Z"] = [[1]]  # both forms, no form named
        cases.append(cert)
        cert = copy.deepcopy(self.good)
        cert["form"] = "bogus"
        cases.append(cert)
        for i, cert in enumerate(cases):
            with self.subTest(case=i):
                self.assertMalformed(cert)

    def test_bounds_and_reference(self):
        cases = []
        cert = copy.deepcopy(self.good)
        cert["lower_bounds"] = {}
        cases.append(cert)
        cert = copy.deepcopy(self.good)
        cert["lower_bounds"]["X"] = {"value": 5}  # missing source
        cases.append(cert)
        cert = copy.deepcopy(self.good)
        cert["lower_bounds"]["X"]["source"] = "  "  # empty source
        cases.append(cert)
        cert = copy.deepcopy(self.good)
        cert["lower_bounds"]["X"]["value"] = -1  # negative ell
        cases.append(cert)
        cert = copy.deepcopy(self.good)
        cert["lower_bounds"]["X"]["value"] = 1.5
        cases.append(cert)
        cert = copy.deepcopy(self.good)
        cert["lower_bounds"]["X"]["value"] = True
        cases.append(cert)
        cert = copy.deepcopy(self.good)
        cert["lower_bounds"]["Y"] = {"value": 1, "source": SRC}
        cases.append(cert)
        cert = copy.deepcopy(self.good)
        cert["evidence"] = ""
        cases.append(cert)
        cert = copy.deepcopy(self.good)
        del cert["reference_state"]
        cases.append(cert)
        cert = copy.deepcopy(self.good)
        cert["reference_state"] = 123
        cases.append(cert)
        for i, cert in enumerate(cases):
            with self.subTest(case=i):
                self.assertMalformed(cert)
        self.assertMalformed(self.good, state={"not": "a state"})
        self.assertMalformed("not a certificate")

    def test_lemma1_missing_map_for_supplied_sector(self):
        cert = {"reference_state": self.a,
                "lower_bounds": {"X": {"value": 5, "source": SRC}},
                "L_Z": [[1], [0], [0], [0], [0]]}
        self.assertMalformed(cert)


class ProvenanceTests(unittest.TestCase):
    def test_condition_record(self):
        a, b = reviewer_states()
        out = DistanceLedger.unknown().homotopy_transport(
            b, dict(reviewer_certificate("lemma2"), reference_state=a,
                    evidence="test certificate"))
        cond = out.conditions[-1]
        self.assertEqual(cond["cell"], "homotopy transport")
        self.assertEqual(cond["status"], "conditional")
        self.assertEqual(cond["evidence"], "test certificate")
        self.assertEqual(cond["reference_bounds"]["X"],
                         {"value": 5, "source": SRC})
        self.assertEqual(cond["reference_bounds"]["Z"]["value"], 1)
        self.assertEqual(cond["weights"], {"X": 5, "Z": 1})
        # The condition survives as_json under conditional_inputs.
        self.assertIn(cond, out.as_json()["conditional_inputs"])


if __name__ == "__main__":
    unittest.main()
