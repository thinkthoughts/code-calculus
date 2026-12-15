"""The board-seeded neighbourhood source and the reachability prune.

Offline: parents are small in-memory entries (the [[72, 12, 6]] bivariate
bicycle code and a two-block code over a metacyclic group), so no board
checkout is needed. The prune tests pin soundness: a candidate is dropped
only on a witness lighter than the threshold.
"""

import itertools
import random
import unittest

from machine.frontier_search import FrontierSearch
from machine.intervals import validate_witness
from machine.neighbourhood_source import (
    NeighbourhoodSource,
    _abelian_info,
    _canonical_abelian,
    _table_info,
    detect_nonabelian_presentation,
    dihedral_table,
    build_presentation,
    depth_schedule,
    detect_abelian_presentation,
    load_parents,
    metacyclic_table,
    neighbours,
    parse_supports,
    reach_prune,
    reach_threshold,
    rebuild_parent,
    screening_trials,
)
from machine.state import Malformed
from machine.witness_search import information_set_witness

BB72_A = [(3, 0), (0, 1), (0, 2)]
BB72_B = [(0, 3), (1, 0), (2, 0)]


def _full_rows(info, a, b):
    """Every X and Z row of the two-block code (none dropped), as supports."""
    elements, index = info["elements"], info["index"]
    mul, inv = info["mul"], info["inv"]
    ell = len(elements)
    xs, zs = [], []
    for h in elements:
        xs.append(sorted([index[mul(inv(g), h)] for g in a]
                         + [ell + index[mul(h, inv(g))] for g in b]))
        zs.append(sorted([index[mul(h, g)] for g in b]
                         + [ell + index[mul(g, h)] for g in a]))
    return xs, zs


def _entry(info, a, b, *, d, construction, family, k=None):
    state = build_presentation({"info": info, "a": a, "b": b})
    xs, zs = _full_rows(info, a, b)
    return {"code_type": "CSS", "n": state.n(), "k": state.k() if k is None else k,
            "distance": {"d": d}, "family": family,
            "provenance": {"construction": construction},
            "checks": {"X": xs, "Z": zs}}


def bb72_entry(**kwargs):
    kwargs.setdefault("construction",
                      "Bivariate bicycle on Z_6 x Z_6 with A = x^3 + y + y^2 and "
                      "B = y^3 + x + x^2, H_X = [A | B], H_Z = [B^T | A^T].")
    kwargs.setdefault("family", "bivariate-bicycle")
    return _entry(_abelian_info((6, 6)), BB72_A, BB72_B, d=6, **kwargs)


META_A, META_B = [0, 1, 3], [0, 4]


def meta_entry():
    info = _table_info(metacyclic_table(7, 3, 2))
    return _entry(info, META_A, META_B, d=3, family="2bga-nonabelian",
                  construction="Two-block group algebra code over the metacyclic "
                               "group Z_7 x|_2 Z_3 (element (i,j) at index i*3+j), "
                               "a=[0, 1, 3], b=[0, 4].")


class RebuildTests(unittest.TestCase):

    def test_supports_are_parsed_from_text(self):
        found = parse_supports("A = x^3 + y + y^2 and B = y^3 + x + x^2")
        self.assertIn((BB72_A, BB72_B, "monomial"), found)
        found = parse_supports("supports a=[1, 2, 5], b=[0, 7]")
        self.assertIn(([1, 2, 5], [0, 7], "index"), found)

    def test_bivariate_bicycle_rebuilds_from_text(self):
        parent, reason = rebuild_parent(bb72_entry(), "72-12-6")
        self.assertIsNone(reason)
        self.assertEqual(parent["point"], (72, 12, 6, 6))
        self.assertEqual((parent["state"].n(), parent["state"].k()), (72, 12))
        self.assertEqual(parent["family"], "bivariate-bicycle")
        self.assertEqual(parent["rebuilt_from"], "construction text")
        self.assertTrue(parent["checks_match"])

    def test_dihedral_rebuilds_from_checks_without_supports(self):
        pres = {"family": "dihedral", "group": "D_6 (blocked)",
                "info": _table_info(dihedral_table(6, "blocked")),
                "a": (0, 1, 3), "b": (0, 2, 4)}
        state = build_presentation(pres)
        relabel = {q: i for i, q in enumerate(state.Q)}
        entry = {"name": "diag", "code_type": "CSS", "n": state.n(), "k": state.k(),
                 "distance": {"d": 2}, "family": "2bga-nonabelian",
                 "checks": state.to_challenge_checks(relabel),
                 "provenance": {"construction": "two-block code over a nonabelian group",
                                "authors": [], "origin": "test", "date": "2026-01-01"}}
        self.assertTrue(list(detect_nonabelian_presentation(entry, use_gap=False)))
        parent, reason = rebuild_parent(entry, "diag", use_gap=False)
        self.assertIsNone(reason)
        self.assertEqual(parent["rebuilt_from"], "check matrix")
        self.assertTrue(parent["checks_match"])

    def test_metacyclic_rebuilds_from_text(self):
        entry = meta_entry()
        parent, reason = rebuild_parent(entry, "meta", use_gap=False)
        self.assertIsNone(reason)
        self.assertEqual(parent["family"], "metacyclic")
        self.assertEqual((parent["state"].n(), parent["state"].k()),
                         (entry["n"], entry["k"]))
        self.assertTrue(parent["checks_match"])

    def test_rebuild_from_checks_when_text_names_nothing(self):
        entry = bb72_entry(construction="Generalized bicycle", family="generalized-bicycle")
        parent, reason = rebuild_parent(entry, "72-12-6")
        self.assertIsNone(reason)
        self.assertEqual(parent["rebuilt_from"], "check matrix")
        self.assertTrue(parent["checks_match"])
        self.assertEqual(parent["state"].k(), 12)
        self.assertTrue(list(detect_abelian_presentation(entry)))

    def test_mismatched_k_is_skipped_with_a_reason(self):
        parent, reason = rebuild_parent(bb72_entry(k=10), "72-10-6")
        self.assertIsNone(parent)
        self.assertIn("does not match", reason)

    def test_load_parents_reports_per_family(self):
        board = {"72-12-6": bb72_entry(), "meta": meta_entry(),
                 "odd": {"code_type": "CSS", "n": 7, "k": 1, "distance": {"d": 3},
                         "family": "generalized-bicycle", "checks": {"X": [], "Z": []}}}
        parents, report = load_parents(board, use_gap=False)
        self.assertEqual(len(parents), 2)
        self.assertEqual(report["bivariate-bicycle"]["rebuilt"], 1)
        self.assertEqual(report["2bga-nonabelian"]["exact"], 1)
        self.assertEqual(report["generalized-bicycle"]["skipped"],
                         {"odd n: not a two-block code": 1})

    def test_load_parents_filters_by_presentation_family(self):
        board = {"72-12-6": bb72_entry(), "meta": meta_entry()}
        parents, report = load_parents(board, use_gap=False,
                                       presentation_families={"bivariate-bicycle"})
        self.assertEqual([p["family"] for p in parents], ["bivariate-bicycle"])
        # The filtered parent was still rebuilt (and counted) before filtering.
        self.assertEqual(report["2bga-nonabelian"]["rebuilt"], 1)
        self.assertEqual(report["2bga-nonabelian"]["skipped"],
                         {"presentation family filtered": 1})
        parents, _ = load_parents(board, use_gap=False,
                                  presentation_families={"metacyclic"})
        self.assertEqual([p["family"] for p in parents], ["metacyclic"])
        parents, _ = load_parents(board, use_gap=False)
        self.assertEqual(len(parents), 2)


class NeighbourTests(unittest.TestCase):

    def setUp(self):
        self.parent, _ = rebuild_parent(bb72_entry(), "72-12-6")
        self.meta, _ = rebuild_parent(meta_entry(), "meta", use_gap=False)

    def test_abelian_replacements_are_unique_up_to_translation(self):
        pres = self.parent["presentation"]
        info = pres["info"]
        found = list(neighbours(pres))
        keys = [_canonical_abelian(info, p["a"], p["b"]) for p, _ in found]
        self.assertEqual(len(keys), len(set(keys)))
        self.assertNotIn(_canonical_abelian(info, pres["a"], pres["b"]), keys)
        # Brute force: every one-term replacement, up to joint translation.
        expected = set()
        for side in "ab":
            support = list(pres[side])
            for pos, new in itertools.product(range(len(support)), info["elements"]):
                if new in support:
                    continue
                changed = support[:pos] + [new] + support[pos + 1:]
                a, b = (changed, pres["b"]) if side == "a" else (pres["a"], changed)
                expected.add(_canonical_abelian(info, a, b))
        expected.discard(_canonical_abelian(info, pres["a"], pres["b"]))
        self.assertEqual(set(keys), expected)
        self.assertLessEqual(len(keys), 3 * 33 * 2)
        for child, move in found:
            self.assertEqual(move["move"], "one-term replacement")
            self.assertEqual(len(child["a"]) + len(child["b"]), 6)

    def test_nonabelian_counts_are_exact(self):
        pres = self.meta["presentation"]
        size = len(pres["info"]["elements"])
        found = list(neighbours(pres, moves=("replace", "drop")))
        replace = [m for _, m in found if m["move"] == "one-term replacement"]
        drop = [m for _, m in found if m["move"] == "one-term deletion"]
        self.assertEqual(len(replace), 3 * (size - 3) + 2 * (size - 2))
        self.assertEqual(len(drop), 3 + 2)
        keys = [(tuple(sorted(p["a"])), tuple(sorted(p["b"]))) for p, _ in found]
        self.assertEqual(len(keys), len(set(keys)))

    def test_sides_are_interleaved_from_the_start(self):
        # A chunk-limited consumer must see both supports immediately:
        # side "a" alone has |a| * (|G| - |a|) replacements, far more than
        # one chunk, so listing "a" first hides every "b" move from it.
        pres = self.parent["presentation"]
        found = list(itertools.islice(neighbours(pres), 4))
        sides = [move["side"] for _, move in found]
        self.assertEqual(sides[0], "a")
        self.assertIn("b", sides)
        # And the full set is still unique up to translation.
        all_found = list(neighbours(pres))
        keys = [_canonical_abelian(pres["info"], p["a"], p["b"])
                for p, _ in all_found]
        self.assertEqual(len(keys), len(set(keys)))

    def test_two_term_samples_change_two_terms(self):
        pres = self.parent["presentation"]
        found = list(neighbours(pres, moves=(), two_term_samples=20,
                                rng=random.Random(1)))
        self.assertTrue(found)
        for _, move in found:
            self.assertEqual(len(move["changes"]), 2)


class ReachTests(unittest.TestCase):

    def setUp(self):
        self.state = build_presentation({"info": _abelian_info((6, 6)),
                                         "a": BB72_A, "b": BB72_B})

    def test_threshold(self):
        board = [(72, 12, 6, 6)]
        self.assertEqual(reach_threshold(72, 12, 6, board), 7)
        self.assertEqual(reach_threshold(80, 12, 7, board), 7)
        self.assertEqual(reach_threshold(72, 13, 6, board), 1)
        self.assertEqual(reach_threshold(72, 12, 5, board), 1)
        self.assertEqual(reach_threshold(70, 12, 6, board), 1)

    def test_backend_prune_is_one_call_per_sector_at_total_depth(self):
        calls = []

        def backend(state, side, *, trials, seed, stop_at):
            calls.append((side, trials))
            return information_set_witness(state, side, trials=trials, seed=seed,
                                           stop_at=stop_at)

        out = reach_prune(self.state, 7, seed=0, schedule=[12, 48, 192],
                          backend=backend)
        self.assertEqual(calls, [("X", 252), ("Z", 252)])
        self.assertTrue(out["drop"])  # BB72 d=6 < d*=7, witness found
        self.assertEqual(out["d_upper"], 6)

        calls.clear()
        out = reach_prune(self.state, 6, seed=0, schedule=[12, 48, 192],
                          backend=backend)
        self.assertFalse(out["drop"])  # nothing lighter than d=6 exists

    def test_prune_both_backend_is_one_call_at_fraction_of_schedule(self):
        from machine.neighbourhood_source import PRUNE_BACKEND_TRIAL_FRACTION

        calls = []

        class Backend:
            name = "fake-both"

            def prune_both(self, state, d_star, *, trials, seed):
                calls.append((d_star, trials))
                support, _run = information_set_witness(
                    state, "X", trials=trials, seed=seed, stop_at=d_star - 1)
                return ({"X": support} if support else {}), trials

        out = reach_prune(self.state, 7, seed=0, schedule=[12, 48, 192],
                          backend=Backend())
        self.assertEqual(
            calls, [(7, max(1, int(252 * PRUNE_BACKEND_TRIAL_FRACTION)))])
        self.assertTrue(out["drop"])  # BB72 d=6 < 7
        out = reach_prune(self.state, 6, seed=0, schedule=[12, 48, 192],
                          backend=Backend())
        self.assertFalse(out["drop"])

    def test_prune_both_is_not_used_for_a_single_sector_call(self):
        calls = {"both": 0, "per_sector": []}

        class Backend:
            def __call__(self, state, side, *, trials, seed, stop_at):
                calls["per_sector"].append((side, trials))
                return information_set_witness(state, side, trials=trials,
                                               seed=seed, stop_at=stop_at)

            def prune_both(self, state, d_star, *, trials, seed):
                calls["both"] += 1
                return {}, trials

        out = reach_prune(self.state, 6, sectors=("X",), seed=0,
                          schedule=[48], backend=Backend())
        self.assertEqual(calls["both"], 0)
        self.assertEqual(calls["per_sector"], [("X", 48)])
        self.assertEqual(set(out["witnesses"]) <= {"X"}, True)

    def test_prune_never_drops_at_or_below_the_true_distance(self):
        # d = 6: no witness lighter than 6 exists, so nothing is dropped.
        for seed in range(4):
            for d_star in (2, 5, 6):
                out = reach_prune(self.state, d_star, seed=seed, schedule=[12, 48])
                self.assertFalse(out["drop"])
                self.assertGreaterEqual(out["d_upper"], d_star)

    def test_prune_drops_when_a_witness_is_below_the_threshold(self):
        out = reach_prune(self.state, 7, seed=0, schedule=[12, 48, 192])
        self.assertTrue(out["drop"])
        self.assertLess(out["d_upper"], 7)
        for side, support in out["witnesses"].items():
            validate_witness(self.state, side, support, len(support))

    def test_survivor_returns_its_witnesses(self):
        out = reach_prune(self.state, 6, seed=0, schedule=[48])
        self.assertTrue(out["witnesses"])
        self.assertEqual(out["d_upper"], min(len(s) for s in out["witnesses"].values()))

    def test_depth_grows_with_n_and_threshold(self):
        self.assertEqual(screening_trials(50, 5), 200)
        self.assertLess(screening_trials(100, 10), screening_trials(300, 10))
        self.assertLess(screening_trials(300, 10), screening_trials(600, 10))
        self.assertLess(screening_trials(300, 10), screening_trials(300, 30))
        self.assertEqual(screening_trials(10000, 100, cap=500), 500)
        stages = depth_schedule(300, 20, probe=12)
        self.assertEqual(stages[0], 12)
        self.assertEqual(sum(stages), screening_trials(300, 20))
        self.assertTrue(all(b >= a for a, b in zip(stages, stages[1:-1])))


class SourceTests(unittest.TestCase):

    def setUp(self):
        self.parent, _ = rebuild_parent(bb72_entry(), "72-12-6")
        self.board = [(72, 12, 6, 6), (72, 8, 8, 6)]

    def test_candidates_carry_the_parent_link(self):
        source = NeighbourhoodSource([self.parent], self.board, chunk=64,
                                     prune_kwargs={"schedule": [12, 24]})
        out = source.propose(6, beam=[], rng=random.Random(0))
        stats = source.stats["bivariate-bicycle"]
        self.assertEqual(stats["kept"], len(out))
        self.assertEqual(stats["screened"], stats["kept"] + stats["pruned"])
        for cand in out:
            prov = cand["provenance"]
            self.assertEqual(prov["parent"], "codes/72-12-6.json")
            self.assertEqual(prov["operation"], "L-GROUP-ALGEBRA")
            self.assertGreaterEqual(cand["state"].k(), 1)
            upper = cand["ledger"].full.upper
            # A kept candidate's upper bound is at least its threshold.
            self.assertTrue(upper is None or upper >= prov["reach"]["d_star"])
            self.assertEqual(cand["ledger"].full.lower, 0)

    def test_same_d_mode_targets_higher_k_or_lower_w(self):
        # A k = 8 neighbour of the [[72, 12, 6]] code as the parent: the
        # [[72, 12, 6]] code is then one of its same-d, higher-k neighbours.
        pres = next(p for p, _ in neighbours(self.parent["presentation"])
                    if build_presentation(p).k() == 8)
        parent = dict(self.parent, presentation=pres, state=build_presentation(pres),
                      point=(72, 8, 6, 6), slug="72-8-6")
        board = [(72, 8, 6, 6)]
        source = NeighbourhoodSource([parent], board, mode="same-d",
                                     prune=False, chunk=1000)
        out = source.propose(1000, beam=[], rng=random.Random(0))
        self.assertTrue(source.exhausted())
        self.assertTrue(out)
        self.assertIn((72, 12), [(c["state"].n(), c["state"].k()) for c in out])
        for cand in out:
            k, w = cand["state"].k(), cand["state"].w()
            self.assertTrue((k > 8 and w <= 6) or (k == 8 and w < 6), (k, w))
            self.assertLessEqual(reach_threshold(72, k, w, board), 6)
        ranks = [c["state"].k() for c in out]
        self.assertEqual(ranks, sorted(ranks, reverse=True))
        stats = source.stats["bivariate-bicycle"]
        self.assertEqual(stats["enumerated"],
                         stats["k_zero"] + stats["disconnected"] + stats["off_target"] + stats["kept"]
                         + stats["refused"])

    def test_unknown_mode_is_refused(self):
        with self.assertRaises(Malformed):
            NeighbourhoodSource([self.parent], self.board, mode="nope")

    def test_same_d_weight_prefilter_skips_heavier_presentations(self):
        # The parent point claims w=4 while every neighbour weighs
        # |a| + |b| = 6: both same-d classes require w <= the parent's w,
        # so the pre-build filter rejects all of them off-target without
        # building or screening any state.
        parent = dict(self.parent, point=(72, 12, 6, 4))
        source = NeighbourhoodSource([parent], self.board, mode="same-d", chunk=64)
        out = source.propose(1, beam=[], rng=random.Random(0))
        self.assertEqual(out, [])
        stats = source.stats["bivariate-bicycle"]
        self.assertGreater(stats["enumerated"], 0)
        self.assertEqual(stats["off_target"], stats["enumerated"])
        self.assertEqual(stats["screened"], 0)

    def test_parent_order_yield_sorts_by_family_then_k(self):
        def fake(slug, family, point):
            return {"slug": slug, "family": family, "point": point}

        parents = [fake("cyc", "cyclic", (72, 30, 6, 6)),
                   fake("bb-lo", "bivariate-bicycle", (72, 4, 6, 6)),
                   fake("bb-hi", "bivariate-bicycle", (72, 20, 6, 6)),
                   fake("sg", "smallgroup", (72, 10, 6, 6))]
        source = NeighbourhoodSource(parents, self.board, parent_order="yield")
        self.assertEqual([p["slug"] for p in source.parents],
                         ["bb-hi", "bb-lo", "sg", "cyc"])
        self.assertEqual(source.report()["parent_order"], "yield")
        plain = NeighbourhoodSource(parents, self.board)
        self.assertEqual([p["slug"] for p in plain.parents],
                         ["cyc", "bb-lo", "bb-hi", "sg"])
        with self.assertRaises(Malformed):
            NeighbourhoodSource(parents, self.board, parent_order="nope")

    def test_skip_pairs_are_skipped_before_building(self):
        import json as _json

        first_pres, first_move = next(neighbours(self.parent["presentation"]))
        pair = ("codes/72-12-6.json", _json.dumps(first_move, default=str))
        calls = []

        def backend(state, side, *, trials, seed, stop_at):
            calls.append(side)
            return information_set_witness(state, side, trials=trials, seed=seed,
                                           stop_at=stop_at)

        source = NeighbourhoodSource([self.parent], self.board, chunk=64,
                                     witness_backend=backend, skip_pairs={pair},
                                     prune_kwargs={"schedule": [12]})
        out = source.propose(6, beam=[], rng=random.Random(0))
        stats = source.stats["bivariate-bicycle"]
        self.assertGreaterEqual(stats["skipped_known"], 1)
        for key in ("build_seconds", "k_seconds", "connected_seconds",
                    "prune_seconds"):
            self.assertGreaterEqual(stats.get("timings", {}).get(key, 0.0), 0.0)
        # Timings live apart from the integer counters.
        self.assertNotIn("build_seconds", stats)
        handed = [_json.dumps(c["provenance"]["move"], default=str) for c in out]
        self.assertNotIn(pair[1], handed)

    def test_witness_backend_reaches_the_prune(self):
        calls = []

        def backend(state, side, *, trials, seed, stop_at):
            calls.append((side, trials, stop_at))
            return information_set_witness(state, side, trials=trials, seed=seed,
                                           stop_at=stop_at)

        backend.name = "fake-accel"
        source = NeighbourhoodSource([self.parent], self.board, chunk=64,
                                     witness_backend=backend,
                                     prune_kwargs={"schedule": [12, 24]})
        source.propose(6, beam=[], rng=random.Random(0))
        self.assertGreater(source.stats["bivariate-bicycle"]["screened"], 0)
        self.assertTrue(calls)
        self.assertTrue(all(stop_at is not None for _s, _t, stop_at in calls))
        self.assertEqual(source.report()["witness_backend"], "fake-accel")

    def test_checkpoint_refuses_a_different_witness_backend(self):
        def fake(slug, family, point):
            return {"slug": slug, "family": family, "point": point}

        def backend(state, side, *, trials, seed, stop_at):
            return None, 0

        backend.name = "backend-a"
        parents = [fake("a", "cyclic", (72, 4, 6, 6))]
        state = NeighbourhoodSource(
            parents, self.board, witness_backend=backend).checkpoint_state()
        with self.assertRaises(Malformed):
            NeighbourhoodSource(parents, self.board).restore_state(state)
        NeighbourhoodSource(parents, self.board,
                            witness_backend=backend).restore_state(state)

    def test_rebind_maps_positions_by_parent_slug(self):
        parents = [rebuild_parent(bb72_entry(), "72-12-6")[0],
                   rebuild_parent(meta_entry(), "42-2-3")[0]]
        src = NeighbourhoodSource(parents, self.board, chunk=24)
        src._consumed = {0: 5, 1: 7}
        src._done = {1}
        src._turn = 3
        state = src.checkpoint_state()

        moved = NeighbourhoodSource(list(reversed(parents)), self.board, chunk=24)
        moved.rebind_state(state)
        # bb72 was index 0, meta index 1; reversed source swaps them.
        self.assertEqual(moved._consumed, {1: 5, 0: 7})
        self.assertEqual(moved._done, {0})
        self.assertEqual(moved._turn, 3)

        # A parent absent from the new set drops its position.
        only_bb = NeighbourhoodSource(parents[:1], self.board, chunk=24)
        only_bb.rebind_state(state)
        self.assertEqual(only_bb._consumed, {0: 5})
        self.assertEqual(only_bb._done, set())

        # Same slug, revised presentation: identity differs, position drops.
        pres = parents[0]["presentation"]
        alt = next(e for e in pres["info"]["elements"] if e not in pres["a"])
        revised = dict(parents[0],
                       presentation=dict(pres, a=(alt,) + pres["a"][1:]))
        revised_src = NeighbourhoodSource([revised], self.board, chunk=24)
        revised_src.rebind_state(state)
        self.assertEqual(revised_src._consumed, {})

    def test_checkpoint_refuses_a_differently_ordered_source(self):
        def fake(slug, family, point):
            return {"slug": slug, "family": family, "point": point}

        parents = [fake("a", "cyclic", (72, 4, 6, 6)),
                   fake("b", "bivariate-bicycle", (72, 9, 6, 6))]
        state = NeighbourhoodSource(
            parents, self.board, parent_order="yield").checkpoint_state()
        with self.assertRaises(Malformed):
            NeighbourhoodSource(parents, self.board).restore_state(state)
        NeighbourhoodSource(parents, self.board,
                            parent_order="yield").restore_state(state)

    def test_set_targets_warns_when_the_weight_cap_excludes_the_parents(self):
        """A box the parents' n band admits while their weight sits above its
        cap makes every non-k=0 neighbour off target by construction (the
        calculus-smellcheck-2026-12-09 lane B probe spent its budget this
        way); the misaim is warned at set_targets, not discovered as a clean
        negative after the budget is spent."""
        from machine.search_targets import TargetSet, parse_target

        source = NeighbourhoodSource([self.parent], self.board)
        with self.assertWarnsRegex(UserWarning, "weight class"):
            source.set_targets(TargetSet([parse_target("n=72,k>=4,w<=5")]))
        # a box the parents satisfy does not warn
        import warnings as _warnings
        source_ok = NeighbourhoodSource([self.parent], self.board)
        with _warnings.catch_warnings():
            _warnings.simplefilter("error")
            source_ok.set_targets(TargetSet([parse_target("n=72,k>=4,w<=6")]))
        # a box aimed at an n band no parent is in is a legitimate aim
        source_far = NeighbourhoodSource([self.parent], self.board)
        with _warnings.catch_warnings():
            _warnings.simplefilter("error")
            source_far.set_targets(
                TargetSet([parse_target("n=200:300,k>=4,w<=6")]))

    def test_runs_inside_the_frontier_search(self):
        source = NeighbourhoodSource([self.parent], self.board, chunk=32,
                                     prune_kwargs={"schedule": [12]})
        search = FrontierSearch(self.board, [source], confirm=False,
                                search={"budget": 1, "max_weight": 1,
                                        "information_set_trials": 8})
        report = search.run(rounds=1, per_round=3)
        self.assertEqual(report["sources"]["neighbourhood"]["rounds"], 1)


if __name__ == "__main__":
    unittest.main()
