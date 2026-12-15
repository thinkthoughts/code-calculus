"""Pilot driver for the pre-v0.3.3 campaigns K0 and K1.

The campaign plan is a development note. This is an
experiment, not a consumer path. A clean run is a failure to falsify, never a
confirmation (AGENTS.md *Hard rules*).

* ``k0``: readiness. Runs the stress battery against a challenge checkout
  pinned at ``Q_LDPC_SHA``, then the focused post-v0.3.2 test modules, then
  the parent-pool coverage report of the committed fixture.
* ``k1``: the new-constructor sweep. For each seed, seeds specs for the
  post-v0.3.2 constructors, enriches them with the analytical bounds,
  constructs them, and checks each code against a verifier:

  - **I1** a ledger lower endpoint never exceeds the verifier's distance
    (exact for ``n <= ORACLE_N_CEILING``; for larger codes the weight of a
    validated heuristic witness, which is an upper bound on ``d``);
  - **I3** board admissibility (``board_connected``) is recorded per code;
  - **I4** every coset-annealed witness validates;
  - **I5** ``k`` reported by ``construct`` equals ``state.k()``;
  - **I6** a second run of the same seed gives the same digest.

  Non-dominated codes are checked against the board directory. Nothing is
  staged or submitted.
* ``k3``: the board parent-pool campaign. Parents come from a pool manifest
  written by the board's exporter (``--pool``); each runs under the
  ``board``, ``board_frontier`` and locality-restricted ``board_frontier``
  objectives with its board layout, the exact verifier as ``verifier``, and
  I1 checked on every pool lower bound and every child. Children that no
  board entry matches or beats are exported with ``provenance=`` and their
  witnesses validated (I4). Nothing is staged or submitted here.
* ``k6``: the allocation benchmark. Per seed, parents come
  from the K1 constructors and the K5 local families (local SAT seeds, and
  LC-to-CSS conversions of CSS codes behind random local Cliffords); each
  admissible parent gives one ``plan`` batch at target ``d`` (keep-d). The
  ``re-measure`` candidates are verified under two allocations of the same
  verifier budget: a fixed equal split over the families
  (``FixedAllocationBaseline`` order inside each), and ``UCBDecisionModel``
  with the family as its arm. Both are scored by admissible codes that no
  board entry matches or beats, per verifier call; ``--scale`` sizes the
  pilot.

Run with an interpreter that has numpy when ``--challenge-root`` is given,
for example the challenge checkout's own virtualenv::

    ../qldpc-challenge/.venv/bin/python machine/experiments/v033_campaign_pilot.py \\
        k1 --challenge-root /tmp/qldpc-pin --seeds 5 --limit 3
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from machine.compositional_pool import (  # noqa: E402
    load_board,
    max_check_weight,
)
from machine.connectivity import board_connected  # noqa: E402
from machine.constructor_bounds import enrich_constructor_spec  # noqa: E402
from machine.constructors import construct  # noqa: E402
from machine.intervals import validate_witness  # noqa: E402
from machine.oracle import ORACLE_N_CEILING, exact_distances  # noqa: E402
from machine.seeder import seed_constructor_specs  # noqa: E402
from machine.state import Malformed, NoDerivation  # noqa: E402
from machine.witness_search import coset_witness  # noqa: E402

NEW_CONSTRUCTORS = ("L-BRUHAT", "L-MONOMIAL", "L-BOOTSTRAP", "L-SHEAF",
                    "L-CLIFFORD-IMAGE", "A-QUOTIENT", "L-GROUP-ALGEBRA",
                    "PP-SCALE")
BASE_SEED = 20261205
K0_TESTS = (
    "machine.test_post_v032_discovery",
    "machine.test_pinned_replay",
    "machine.test_campaign_screen_tightening",
    "machine.test_board_connectivity",
    "machine.test_witness_search",
    "machine.test_constructor_bounds",
    "machine.test_seeder",
    "machine.test_gate7_constructors",
    "machine.test_relabel_quotient_decouple",
    "machine.test_clifford_image",
    "machine.test_group_cover_k",
)


# --------------------------------------------------------------------- K0


def run_k0(args):
    env = dict(os.environ, PYTHONPYCACHEPREFIX=os.path.join(
        tempfile.gettempdir(), "code-calculus-pycache"))
    report = {"campaign": "K0", "steps": []}

    def step(name, argv):
        start = time.time()
        proc = subprocess.run(argv, cwd=ROOT, env=env, capture_output=True,
                              text=True)
        tail = (proc.stdout + proc.stderr).strip().splitlines()[-15:]
        report["steps"].append({"step": name, "returncode": proc.returncode,
                                "seconds": round(time.time() - start, 1),
                                "tail": tail})
        print("[K0] %-14s rc=%d (%.0fs)" % (name, proc.returncode,
                                           time.time() - start), flush=True)

    stress = [sys.executable, "machine/experiments/stress_campaign.py",
              "--output", os.path.join(args.out, "stress_campaign_report.json")]
    if args.challenge_root:
        stress += ["--challenge-root", args.challenge_root]
    else:
        stress += ["--quick"]
    step("stress", stress)
    step("tests", [sys.executable, "-m", "unittest", *K0_TESTS])
    step("parent-pool", [sys.executable, "-m", "machine.parent_pool",
                         "machine/fixtures/qldpc_parent_pool.json"])
    report["passed"] = all(s["returncode"] == 0 for s in report["steps"])
    return report


# --------------------------------------------------------------------- K1


def board_strict_improvement(point, board):
    """Whether ``(n, k, d, w)`` is a discovery against ``board``: no entry is
    at least as good on every axis.

    `board_objective_improvement` counts a tie with an existing entry as an
    improvement (it asks only that no entry strictly dominates), which is
    right for keeping candidates during search but wrong for reporting one:
    the pilot flagged `[[7,1,3]]`, `[[16,2,4]]` and `[[36,2,6]]`, each equal
    to a board entry. ``d`` is an upper bound here, so a reported point is a
    lead to certify, not a result.
    """
    n, k, d, w = point
    if None in (n, k, d, w):
        return False
    return not any(bn <= n and bk >= k and bd >= d and bw <= w
                   for bn, bk, bd, bw in board
                   if None not in (bn, bk, bd, bw))


def _heuristic_module(challenge_root):
    if not challenge_root:
        return None
    path = os.path.join(challenge_root, "verify")
    if path not in sys.path:
        sys.path.insert(0, path)
    try:
        import heuristic_distance  # noqa: E402  (qldpc-challenge verify/)
    except ImportError:
        return None
    return heuristic_distance


def verify_distance(state, heuristic, trials):
    """``{"d", "exact", "source", "per_side"}``; never trusted as a bound."""
    n = state.n()
    if state.k() == 0:
        return {"d": None, "exact": True, "source": "k=0", "per_side": {}}
    if n <= ORACLE_N_CEILING:
        res = exact_distances(state)
        return {"d": res["d"], "exact": True, "source": "oracle",
                "per_side": {"X": res["X"], "Z": res["Z"]}}
    if heuristic is None:
        return {"d": None, "exact": False, "source": "unavailable",
                "per_side": {}}
    qs = list(state.Q)
    doc = {"n": n, "k": state.k(),
           "checks": state.to_challenge_checks(
               relabel={q: i for i, q in enumerate(qs)}),
           # estimate() compares against a claim; n is a vacuous one.
           "distance": {"d": n}}
    est = heuristic.estimate(doc, trials=trials, seed=0, fast_trials=0,
                             fold_trials=0)
    per_side = {}
    for side in ("X", "Z"):
        support = (((est or {}).get("sides") or {}).get(side)
                   or {}).get("witness")
        if not support:
            continue
        labels = [qs[i] for i in support]
        try:
            validate_witness(state, side, labels, len(labels))
        except (NoDerivation, Malformed):
            per_side[side] = "invalid-witness"
            continue
        per_side[side] = len(labels)
    finite = [w for w in per_side.values() if isinstance(w, int)]
    return {"d": min(finite) if finite else None, "exact": False,
            "source": "heuristic_distance.estimate", "per_side": per_side}


def _interval(iv):
    return [iv.lower, iv.upper]


def examine(spec, heuristic, trials, board):
    record = {"constructor": spec["constructor"], "violations": []}
    try:
        enriched = enrich_constructor_spec(spec, lift_witnesses=True)
        res = construct(enriched)
    except (NoDerivation, Malformed) as exc:
        record["refused"] = "%s: %s" % (type(exc).__name__, exc)
        return record
    except Exception as exc:  # a crash is a finding, not a refusal
        record["crash"] = "%s: %s" % (type(exc).__name__, exc)
        record["violations"].append("crash")
        return record
    state, ledger = res["state"], res["ledger"]
    record.update(n=state.n(), k=state.k(), w=max_check_weight(state),
                  ledger_full=_interval(ledger.full),
                  ledger_sector={s: _interval(ledger.sector[s])
                                 for s in ("X", "Z")},
                  board_connected=board_connected(state))
    if res.get("k") != state.k():
        record["violations"].append("I5:k-mismatch %s vs %s"
                                    % (res.get("k"), state.k()))
    coset = {}
    for side in ("X", "Z"):
        support = coset_witness(state, side)
        if support is None:
            continue
        try:
            validate_witness(state, side, list(support), len(support))
            coset[side] = len(support)
        except (NoDerivation, Malformed) as exc:
            record["violations"].append("I4:coset-%s %s" % (side, exc))
    record["coset_weights"] = coset
    verdict = verify_distance(state, heuristic, trials)
    record["verifier"] = verdict
    d = verdict["d"]
    if d is not None:
        if ledger.full.lower is not None and ledger.full.lower > d:
            record["violations"].append("I1:full lower %s > verifier %s"
                                        % (ledger.full.lower, d))
        for side, w in verdict["per_side"].items():
            lo = ledger.sector[side].lower
            if isinstance(w, int) and lo is not None and lo > w:
                record["violations"].append("I1:%s lower %s > verifier %s"
                                            % (side, lo, w))
        for side, w in coset.items():
            if verdict["exact"] and isinstance(verdict["per_side"].get(side), int) \
                    and w < verdict["per_side"][side]:
                record["violations"].append("I4:coset %s weight %s below exact %s"
                                            % (side, w, verdict["per_side"][side]))
    if board is not None and record["board_connected"] and state.k() > 0 \
            and d is not None and d >= 2:
        record["board_non_dominated"] = board_strict_improvement(
            (state.n(), state.k(), d, record["w"]), board)
    return record


def _digest(records):
    payload = json.dumps(records, sort_keys=True, default=str)
    return hashlib.sha256(payload.encode()).hexdigest()


def run_k1(args):
    heuristic = _heuristic_module(args.challenge_root)
    board = None
    if args.challenge_root:
        board = load_board(os.path.join(args.challenge_root, "codes"))
    constructors = args.constructors or list(NEW_CONSTRUCTORS)
    report = {"campaign": "K1", "constructors": constructors,
              "limit": args.limit, "trials": args.trials,
              "board_entries": len(board) if board is not None else None,
              "heuristic": heuristic is not None, "seeds": []}
    for i in range(args.seeds):
        seed = BASE_SEED + i
        start = time.time()
        specs = seed_constructor_specs(constructors=constructors, seed=seed,
                                       limit_per_constructor=args.limit)
        records = [examine(s, heuristic, args.trials, board) for s in specs]
        entry = {"seed": seed, "records": records, "digest": _digest(records),
                 "seconds": round(time.time() - start, 1)}
        if args.check_determinism:
            again = [examine(s, heuristic, args.trials, board) for s in
                     seed_constructor_specs(constructors=constructors,
                                            seed=seed,
                                            limit_per_constructor=args.limit)]
            entry["deterministic"] = _digest(again) == entry["digest"]
        report["seeds"].append(entry)
        print("[K1] seed %d: %d specs, %d violations (%.0fs)"
              % (seed, len(records),
                 sum(len(r["violations"]) for r in records),
                 entry["seconds"]), flush=True)
    report["summary"] = summarize_k1(report)
    return report


def summarize_k1(report):
    per = {}
    distinct = {}
    violations = []
    for entry in report["seeds"]:
        if entry.get("deterministic") is False:
            violations.append({"seed": entry["seed"], "violation": "I6"})
        for r in entry["records"]:
            c = per.setdefault(r["constructor"], {
                "specs": 0, "refused": 0, "crashed": 0, "admissible": 0,
                "k0": 0, "verified": 0, "non_dominated": 0,
                "lower_positive": 0})
            c["specs"] += 1
            if "refused" in r:
                c["refused"] += 1
                continue
            if "crash" in r:
                c["crashed"] += 1
            for v in r["violations"]:
                violations.append({"seed": entry["seed"],
                                   "constructor": r["constructor"],
                                   "violation": v})
            if "n" not in r:
                continue
            if r["k"] == 0:
                c["k0"] += 1
            if r["board_connected"]:
                c["admissible"] += 1
            if (r["ledger_full"][0] or 0) > 0:
                c["lower_positive"] += 1
            d = r["verifier"]["d"]
            if d is not None:
                c["verified"] += 1
                if r["board_connected"]:
                    distinct.setdefault(r["constructor"], set()).add(
                        (r["n"], r["k"], d, r["w"]))
            if r.get("board_non_dominated"):
                c["non_dominated"] += 1
    for name, params in distinct.items():
        per[name]["distinct_nkdw"] = sorted(params)
    return {"per_constructor": per, "violations": violations,
            "passed": not violations}


# ------------------------------------------------------- exact verification


_SAT_LIMIT_N = 96


_EXACT_CACHE = {}


def exact_distance_record(state, challenge_root, *, trials=1000, tlim=20):
    """Cached by the state's qubits and labeled rows (see
    `_exact_distance_record`)."""
    key = (tuple(state.Q), tuple(sorted((r.sector, tuple(r.support))
                                        for r in state.rows)))
    if key not in _EXACT_CACHE:
        _EXACT_CACHE[key] = _exact_distance_record(
            state, challenge_root, trials=trials, tlim=tlim)
    return _EXACT_CACHE[key]


def _exact_distance_record(state, challenge_root, *, trials, tlim):
    """``{"d", "X", "Z", "source"}`` with exact values, or ``None``.

    The oracle for ``n <= ORACLE_N_CEILING``; above it, the board's
    heuristic finds a validated logical of weight ``d`` and the board's SAT
    certifier proves no lighter one exists on either side (so ``d`` bounds
    both sectors from below, and ``X``/``Z`` are reported as that bound).
    A SAT refutation lowers ``d`` and asks again; a timeout gives ``None``.
    """
    if state.k() == 0:
        return None
    if state.n() <= ORACLE_N_CEILING:
        res = exact_distances(state)
        return {"d": res["d"], "X": res["X"], "Z": res["Z"],
                "source": "oracle"}
    if not challenge_root or state.n() > _SAT_LIMIT_N:
        return None
    _heuristic_module(challenge_root)
    import heuristic_distance  # noqa: E402  (qldpc-challenge verify/)
    import sat_certify  # noqa: E402
    from machine.experiments.challenge_verifier_adapter import (  # noqa: E402
        make_challenge_verifier)
    first = make_challenge_verifier(
        heuristic_module=heuristic_distance,
        heuristic_kwargs={"trials": trials, "seed": 0, "fast_trials": 0,
                          "fold_trials": 0})(state)
    d = first["distance"]
    for _ in range(4):
        if d is None:
            return None
        out = make_challenge_verifier(
            target=d, heuristic_module=object(), sat_module=sat_certify,
            sat_kwargs={"tlim": tlim})(state)
        if out["passes"] is True:
            return {"d": d, "X": d, "Z": d, "source": "heuristic+sat"}
        if out["passes"] is False and out["distance"] is not None \
                and out["distance"] < d:
            d = out["distance"]
            continue
        return None
    return None


def _endpoint_violations(ledger, exact, label):
    """I1: carried lower endpoints never exceed the exact distance."""
    out = []
    if exact is None:
        return out
    if ledger.full.lower is not None and exact["d"] is not None \
            and ledger.full.lower > exact["d"]:
        out.append("I1:%s full lower %s > exact %s"
                   % (label, ledger.full.lower, exact["d"]))
    if exact["source"] == "oracle":
        for side in ("X", "Z"):
            lo, val = ledger.sector[side].lower, exact[side]
            if lo is not None and val is not None and lo > val:
                out.append("I1:%s %s lower %s > exact %s"
                           % (label, side, lo, val))
    if ledger.full.upper is not None and exact["d"] is not None \
            and ledger.full.upper < exact["d"]:
        out.append("I1:%s full upper %s < exact %s"
                   % (label, ledger.full.upper, exact["d"]))
    return out


def _sourced_parent(state, exact):
    """A parent ledger: the exact distance as a sourced input lower bound,
    upper endpoints from bounded support search."""
    from machine.intervals import DistanceLedger  # noqa: E402
    from machine.planner import tighten_ledger_with_search  # noqa: E402
    source = "v0.3.3 campaign exact verifier (%s)" % exact["source"]
    lower = {"d": {"value": exact["d"], "source": source}}
    for side in ("X", "Z"):
        if exact.get(side) is not None:
            lower[side] = {"value": exact[side], "source": source}
    ledger = DistanceLedger.for_constructed(state, lower_bounds=lower)
    ledger, _ = tighten_ledger_with_search(state, ledger)
    return ledger


def _campaign_parents(args):
    """Admissible ``k > 0`` seeded parents with an exact distance."""
    specs = []
    for i in range(args.seeds):
        specs += seed_constructor_specs(constructors=args.constructors or
                                        list(NEW_CONSTRUCTORS),
                                        seed=BASE_SEED + i,
                                        limit_per_constructor=args.limit)
    parents, seen = [], set()
    for spec in specs:
        try:
            res = construct(spec)
        except (NoDerivation, Malformed):
            continue
        state = res["state"]
        if state.k() == 0 or not board_connected(state) \
                or state.n() > args.max_n:
            continue
        exact = exact_distance_record(state, args.challenge_root)
        if exact is None or exact["d"] is None or exact["d"] < 2:
            continue
        key = (spec["constructor"], state.n(), state.k(), exact["d"],
               max_check_weight(state))
        if key in seen:
            continue
        seen.add(key)
        parents.append({"constructor": spec["constructor"], "state": state,
                        "exact": exact})
    return parents


# --------------------------------------------------------------------- K2


def run_k2(args):
    import warnings  # noqa: E402
    from machine.planner import run_campaign  # noqa: E402

    def hook(child):
        rec = exact_distance_record(child, args.challenge_root)
        return None if rec is None else rec["d"]

    parents = _campaign_parents(args)
    report = {"campaign": "K2", "parents": len(parents), "runs": []}
    print("[K2] %d parents" % len(parents), flush=True)
    for idx, parent in enumerate(parents):
        state, exact = parent["state"], parent["exact"]
        ledger = _sourced_parent(state, exact)
        for arm, target in (("keep-d", exact["d"]),
                            ("raise-d", exact["d"] + 1)):
            start = time.time()
            run = {"parent": idx, "constructor": parent["constructor"],
                   "n": state.n(), "k": state.k(), "d": exact["d"],
                   "arm": arm, "target": target, "steps": [],
                   "violations": _endpoint_violations(ledger, exact,
                                                      "parent")}
            try:
                with warnings.catch_warnings(record=True) as caught:
                    warnings.simplefilter("always")
                    history = run_campaign(
                        state, ledger, target, steps=args.steps,
                        staged=True, quotient_moves=True,
                        decouple_moves=True, deletion_prices=True,
                        verifier=hook, return_states=True,
                        support_search={"budget": 64, "max_weight": 6})
                run["warnings"] = sorted({type(w.message).__name__
                                          for w in caught})
            except Exception as exc:  # a crash is a finding
                run["crash"] = "%s: %s" % (type(exc).__name__, exc)
                run["violations"].append("crash")
                history = []
            for rec in history:
                step = {"step": rec.get("step"),
                        "op": (rec.get("operation") or {}).get("op"),
                        "verdict": rec.get("verdict"),
                        "stop_reason": rec.get("stop_reason"),
                        "full": rec.get("full"),
                        "tightened": "tightened_from_screen" in rec,
                        "staged_refuted": (rec.get("staged") or {}).get(
                            "refuted"),
                        "refusals": {fam: body.get("refusals")
                                     for fam, body in
                                     (rec.get("applicability") or {}).items()
                                     if isinstance(body, dict)
                                     and body.get("refusals")}}
                if "state" in rec:
                    child, cl = rec["state"], rec["ledger"]
                    cex = exact_distance_record(child, args.challenge_root)
                    step.update(n=child.n(), k=child.k(),
                                exact=None if cex is None else cex["d"],
                                board_connected=board_connected(child))
                    run["violations"] += _endpoint_violations(
                        cl, cex, "step%s" % rec.get("step"))
                    if step["tightened"] and cl.full.lower is not None \
                            and cl.full.lower < target:
                        run["violations"].append(
                            "I2:step%s tightened below target"
                            % rec.get("step"))
                run["steps"].append(step)
            run["seconds"] = round(time.time() - start, 1)
            report["runs"].append(run)
            print("[K2] parent %d %s %s [[%d,%d,%d]] -> %s, %d violations "
                  "(%.0fs)" % (idx, parent["constructor"], arm, state.n(),
                               state.k(), exact["d"],
                               [s["op"] for s in run["steps"]],
                               len(run["violations"]), run["seconds"]),
                  flush=True)
    report["summary"] = summarize_k2(report)
    return report


def summarize_k2(report):
    fired, staged_children, refusals = {}, 0, {}
    violations, crashes, tightened = [], 0, 0
    discoveries = []
    for run in report["runs"]:
        crashes += "crash" in run
        for v in run["violations"]:
            violations.append({"parent": run["parent"], "arm": run["arm"],
                               "violation": v})
        for step in run["steps"]:
            if step["op"]:
                fired[step["op"]] = fired.get(step["op"], 0) + 1
            if "n" in step:
                staged_children += 1
            tightened += step["tightened"]
            for fam, by_premise in step["refusals"].items():
                for premise, count in (by_premise or {}).items():
                    key = "%s: %s" % (fam, premise)
                    refusals[key] = refusals.get(key, 0) + count
            if step.get("exact") is not None and step.get("board_connected") \
                    and step["exact"] >= run["target"] and step["k"] > 0:
                discoveries.append([run["constructor"], run["arm"],
                                    step["n"], step["k"], step["exact"]])
    return {"runs": len(report["runs"]), "crashes": crashes,
            "moves_applied": fired, "children": staged_children,
            "tightened_from_screen": tightened,
            "top_refusals": sorted(refusals.items(),
                                   key=lambda kv: -kv[1])[:12],
            "children_meeting_target": discoveries,
            "violations": violations, "passed": not violations}


# --------------------------------------------------------------------- K4


def run_k4(args):
    from machine.compositional_pool import (  # noqa: E402
        predict_concat_params, predict_product_params)
    from machine.planner import compositional_search  # noqa: E402
    from machine.seeder import _four_two_two, _steane_seven  # noqa: E402

    parents = _campaign_parents(args)
    pool = [{"state": p["state"], "label": p["constructor"],
             "ledger": _sourced_parent(p["state"], p["exact"])}
            for p in parents[:args.pool]]
    for label, make in (("[[4,2,2]]", _four_two_two),
                        ("Steane", _steane_seven)):
        st = make()
        ex = exact_distance_record(st, None)
        pool.append({"state": st, "label": label,
                     "ledger": _sourced_parent(st, ex)})
    # E-GLUE pairs only parents with disjoint qubits and `used` sets, and
    # compositional_search skips other pairs without a record; relabel the
    # pool into disjoint namespaces so the branch is reached.
    from machine.compositional_pool import relabel_disjoint  # noqa: E402
    from machine.state import CodeState  # noqa: E402
    taken_q, taken_used = set(), set()
    for entry in pool:
        if taken_q:
            claimed = CodeState(tuple(sorted(taken_q)), (),
                                frozenset(taken_used))
            entry["state"], entry["ledger"], _ = relabel_disjoint(
                claimed, entry["state"], entry["ledger"])
        taken_q |= set(entry["state"].Q)
        taken_used |= set(entry["state"].used)
    print("[K4] pool of %d" % len(pool), flush=True)
    start = time.time()
    res = compositional_search(
        pool, None, operations=("A-PRODUCT", "A-CONCAT", "A-PULLBACK",
                                "A-PUSHOUT", "E-GLUE"),
        max_candidates=args.max_candidates)
    report = {"campaign": "K4", "pool": [p["label"] for p in pool],
              "stats": res.get("stats"), "children": [],
              "filtered_reasons": {}, "violations": []}
    for f in res.get("filtered", []):
        reason = str(f.get("reason")).split(":")[0]
        key = "%s: %s" % ((f.get("operation") or {}).get("op"), reason)
        report["filtered_reasons"][key] = \
            report["filtered_reasons"].get(key, 0) + 1
    for cand in res.get("candidates", []):
        child, cl = cand["state"], cand["ledger"]
        op = cand["operation"].get("op")
        left, right = (pool[i] for i in cand["parents"])
        entry = {"op": op, "parents": [left["label"], right["label"]],
                 "n": child.n(), "k": child.k(),
                 "w": max_check_weight(child),
                 "ledger": [cl.full.lower, cl.full.upper],
                 "board_connected": board_connected(child)}
        predicted = None
        if op == "A-PRODUCT":
            predicted = predict_product_params(left["state"], left["ledger"],
                                               right["state"], right["ledger"])
        elif op == "A-CONCAT":
            predicted = predict_concat_params(left["state"], left["ledger"],
                                              right["state"], right["ledger"])
        if predicted is not None:
            entry["predicted"] = list(predicted)
            if (predicted[0], predicted[1]) != (child.n(), child.k()):
                report["violations"].append(
                    "predict:%s %s n,k %s vs %s" % (
                        op, entry["parents"], predicted[:2],
                        (child.n(), child.k())))
        cex = exact_distance_record(child, args.challenge_root)
        entry["exact"] = None if cex is None else cex["d"]
        report["violations"] += _endpoint_violations(
            cl, cex, "%s%s" % (op, entry["parents"]))
        if predicted is not None and predicted[2] is not None \
                and entry["exact"] is not None and entry["exact"] > predicted[2]:
            report["violations"].append(
                "predict:%s %s d_upper %s < exact %s" % (
                    op, entry["parents"], predicted[2], entry["exact"]))
        report["children"].append(entry)
    report["seconds"] = round(time.time() - start, 1)
    kids = report["children"]
    report["summary"] = {
        "children": len(kids),
        "by_op": {op: sum(1 for c in kids if c["op"] == op)
                  for op in sorted({c["op"] for c in kids})},
        "tanner_but_not_board_connected": sum(
            1 for c in kids if not c["board_connected"]),
        "exact_known": sum(1 for c in kids if c["exact"] is not None),
        "filtered_reasons": report["filtered_reasons"],
        "violations": report["violations"],
        "passed": not report["violations"]}
    return report


# --------------------------------------------------------------------- K7


def _oracle_certifier(state, sector, time_limit=None):
    """Exhaustive oracle with a checked certificate (n <= ORACLE_N_CEILING)."""
    import itertools  # noqa: E402
    from machine.certificates import (  # noqa: E402
        build_sector_lower_bound_certificate)
    d = exact_distances(state)[sector]
    if d is None:
        return {}
    witness = None
    for support in itertools.combinations(state.Q, d):
        try:
            validate_witness(state, sector, list(support), d)
        except (NoDerivation, Malformed):
            continue
        witness = list(support)
        break
    return {"witness": witness,
            "certificate": build_sector_lower_bound_certificate(state, sector, d),
            "source": "v0.3.3 campaign K7 oracle"}


def _k7_items(args):
    """Seeded parents plus one campaign child each, all oracle-sized."""
    import warnings  # noqa: E402
    from machine.planner import run_campaign  # noqa: E402
    items = []
    for parent in _campaign_parents(args):
        state, exact = parent["state"], parent["exact"]
        ledger = _sourced_parent(state, exact)
        items.append({"label": "%s [[%d,%d,%d]]" % (
            parent["constructor"], state.n(), state.k(), exact["d"]),
            "state": state, "ledger": ledger})
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            history = run_campaign(state, ledger, exact["d"], steps=1,
                                   return_states=True,
                                   support_search={"budget": 32,
                                                   "max_weight": 5})
        for rec in history:
            if "state" in rec:
                items.append({"label": "%s child %s" % (
                    items[-1]["label"], rec["operation"].get("op")),
                    "state": rec["state"], "ledger": rec["ledger"]})
    fixture = os.path.join(ROOT, "machine", "fixtures", "qldpc_10_2_3_b.json")
    with open(fixture) as handle:
        doc = json.load(handle)
    from machine.intervals import DistanceLedger  # noqa: E402
    from machine.state import CodeState  # noqa: E402
    st = CodeState.from_challenge(doc)
    items.append({"label": "fixture 10-2-3-b", "state": st,
                  "ledger": DistanceLedger.from_challenge(st, doc),
                  "parent_doc": doc})
    return items


def _k7_relabel(item, rng):
    from machine.planner import _canonical_state_key  # noqa: E402
    from machine.priced_calculus import apply_operation  # noqa: E402
    from machine.staging import fingerprint  # noqa: E402
    state = item["state"]
    qs = list(state.Q)
    image = qs[:]
    rng.shuffle(image)
    mapping = dict(zip(qs, image))
    moved = apply_operation(state, {"op": "P-RELABEL", "mapping": mapping})
    out = []
    if _canonical_state_key(moved) != _canonical_state_key(state):
        out.append("relabel: canonical key changed")
    if fingerprint(moved) != fingerprint(state):
        out.append("relabel: staging fingerprint changed")
    if (moved.n(), moved.k(), max_check_weight(moved)) != \
            (state.n(), state.k(), max_check_weight(state)):
        out.append("relabel: (n, k, w) changed")
    if board_connected(moved) != board_connected(state):
        out.append("relabel: board_connected changed")
    return out


def _k7_round_trip(item):
    from machine.intervals import DistanceLedger  # noqa: E402
    from machine.priced_calculus import export_challenge_entry  # noqa: E402
    from machine.staging import fingerprint  # noqa: E402
    from machine.state import CodeState  # noqa: E402
    state, ledger = item["state"], item["ledger"]
    parent = item.get("parent_doc") or {
        "n": state.n(), "provenance": {"authors": ["campaign"],
                                       "origin": "campaign"}}
    try:
        doc = export_challenge_entry(parent, state, ledger, item["label"],
                                     "v0.3.3 campaign K7 round trip",
                                     "2026-12-05")
    except (NoDerivation, Malformed) as exc:
        return ["export refused: %s" % exc], None
    out = []
    back = CodeState.from_challenge(doc)
    if fingerprint(back) != fingerprint(state):
        out.append("round trip: fingerprint changed")
    if (back.n(), back.k()) != (state.n(), state.k()):
        out.append("round trip: (n, k) changed")
    try:
        DistanceLedger.from_challenge(back, doc)
    except (NoDerivation, Malformed) as exc:
        out.append("round trip: exported witnesses do not validate: %s" % exc)
    exact = exact_distances(state)["d"] if state.n() <= ORACLE_N_CEILING \
        else None
    d_doc = (doc.get("distance") or {}).get("d")
    if exact is not None and isinstance(d_doc, int) and d_doc < exact:
        out.append("round trip: exported d %s below exact %s" % (d_doc, exact))
    return out, doc


def _k7_certify(item):
    from machine.staging import certify_candidate  # noqa: E402
    state, ledger = item["state"], item["ledger"]
    if state.n() > ORACLE_N_CEILING or ledger.full.upper is None:
        return [], None
    _new, record = certify_candidate(state, ledger, _oracle_certifier,
                                     time_limit=60)
    exact = exact_distances(state)["d"]
    outcome = record.get("outcome")
    out = []
    if outcome == "inconsistent":
        out.append("certify: inconsistent")
    if ledger.full.upper == exact and outcome not in ("certified", "exact"):
        out.append("certify: upper = exact %s but outcome %s"
                   % (exact, outcome))
    if ledger.full.upper > exact and outcome != "refuted":
        out.append("certify: upper %s > exact %s but outcome %s"
                   % (ledger.full.upper, exact, outcome))
    return out, outcome


def _k7_staging(docs, items):
    from machine.priced_calculus import (  # noqa: E402
        DistanceLedger as _L, CodeState as _S)
    from machine.staging import stage_candidates  # noqa: E402
    out = []
    root = tempfile.mkdtemp(prefix="k7-stage-")
    cands = []
    for doc in docs:
        st = _S.from_challenge(doc)
        cands.append({"state": st, "ledger": _L.from_challenge(st, doc),
                      "document": doc})
    first = stage_candidates(cands, root)
    before = {f: open(os.path.join(root, f), "rb").read()
              for f in os.listdir(root)}
    second = stage_candidates(cands, root)
    after = {f: open(os.path.join(root, f), "rb").read()
             for f in os.listdir(root)}
    if any(before[f] != after.get(f) for f in before):
        out.append("staging: a second run changed an existing file")
    return out, {"files_after_first": len(before),
                 "files_after_second": len(after),
                 "first": {k: v for k, v in first.items()
                           if isinstance(v, (int, str))},
                 "second": {k: v for k, v in second.items()
                            if isinstance(v, (int, str))}}


def _k7_verifiers(items):
    import warnings  # noqa: E402
    from machine.planner import (  # noqa: E402
        DeepVerifyDisabledWarning, VerifierUnansweredWarning, run_campaign)
    out, notes = [], {}

    def raises(_state):
        raise RuntimeError("hostile verifier")

    def silent(_state):
        return None

    def liar(child):
        return exact_distances(child)["d"] + 1

    picked = [it for it in items if it["state"].n() <= 16
              and it["ledger"].full.upper is not None][:4]
    for it in picked:
        state, ledger = it["state"], it["ledger"]
        target = ledger.full.lower or 1
        for name, hook in (("raises", raises), ("silent", silent),
                           ("liar+1", liar), ("deep_verify=True", True)):
            kw = ({"deep_verify": True} if hook is True
                  else {"verifier": hook})
            with warnings.catch_warnings(record=True) as caught:
                warnings.simplefilter("always")
                try:
                    hist = run_campaign(state, ledger, target, steps=2,
                                        return_states=True,
                                        support_search={"budget": 32,
                                                        "max_weight": 5},
                                        **kw)
                except Exception as exc:
                    out.append("%s %s: crashed %s" % (it["label"], name, exc))
                    continue
            kinds = [type(w.message) for w in caught]
            if name in ("raises", "silent") and any(
                    r.get("verifier_answered") is not None
                    and (r.get("verifier_unanswered") or r.get("verifier_errors"))
                    for r in hist):
                if kinds.count(VerifierUnansweredWarning) != 1:
                    out.append("%s %s: VerifierUnansweredWarning x%d"
                               % (it["label"], name,
                                  kinds.count(VerifierUnansweredWarning)))
            if name == "deep_verify=True" and \
                    kinds.count(DeepVerifyDisabledWarning) != 1:
                out.append("%s deep_verify=True: DeepVerifyDisabledWarning x%d"
                           % (it["label"],
                              kinds.count(DeepVerifyDisabledWarning)))
            if name == "liar+1":
                for r in hist:
                    if "ledger" not in r:
                        continue
                    child = r["state"]
                    ex = exact_distances(child)["d"]
                    cl = r["ledger"]
                    if r.get("verified_distance") is not None:
                        out.append("%s liar: a child the liar answered for "
                                   "was staged" % it["label"])
                    if ex is not None and cl.full.lower is not None \
                            and cl.full.lower > ex:
                        out.append("%s liar: lower %s > exact %s"
                                   % (it["label"], cl.full.lower, ex))
            notes.setdefault(name, []).append(
                [it["label"], [r.get("stop_reason") for r in hist],
                 sorted({k.__name__ for k in kinds})])
    return out, notes


def run_k7(args):
    import random  # noqa: E402
    rng = random.Random(BASE_SEED)
    items = _k7_items(args)
    print("[K7] %d items" % len(items), flush=True)
    report = {"campaign": "K7", "items": len(items), "checks": {},
              "violations": []}
    docs, outcomes = [], {}
    for item in items:
        for _ in range(3):
            report["violations"] += ["%s: %s" % (item["label"], v)
                                     for v in _k7_relabel(item, rng)]
        found, doc = _k7_round_trip(item)
        report["violations"] += ["%s: %s" % (item["label"], v) for v in found]
        if doc is not None:
            docs.append(doc)
        found, outcome = _k7_certify(item)
        report["violations"] += ["%s: %s" % (item["label"], v) for v in found]
        outcomes[str(outcome)] = outcomes.get(str(outcome), 0) + 1
    report["checks"]["certify_outcomes"] = outcomes
    report["checks"]["exported"] = len(docs)
    found, staging = _k7_staging(docs, items)
    report["violations"] += found
    report["checks"]["staging"] = staging
    found, notes = _k7_verifiers(items)
    report["violations"] += found
    report["checks"]["verifiers"] = notes
    report["summary"] = {"items": len(items), "exported": len(docs),
                         "certify_outcomes": outcomes,
                         "staging": staging,
                         "violations": report["violations"],
                         "passed": not report["violations"]}
    return report


# --------------------------------------------------------------------- K3


def _k3_parents(args):
    """Board parent-pool records, grouped by arm.

    ``certified``: the ``exact`` and ``lower_bounded`` tiers, ordered by gap
    (``select_parents(..., order="gap")``), at most ``--per-family`` per
    family and ``n <= --max-n``. ``upper_only``: ``upper_bound`` records,
    whose lower endpoint stays at 0, with ``d >= 2``.
    """
    from machine.parent_pool import select_parents  # noqa: E402
    certified = select_parents(args.pool, tiers=("exact", "lower_bounded"),
                               max_gap=args.max_gap, n_max=args.max_n,
                               min_lower_bound=2, order="gap")
    by_family, picked = {}, []
    for rec in sorted(certified, key=lambda r: (r["n"], r["slug"])):
        by_family.setdefault(rec.get("family", "other"), []).append(rec)
    for fam in sorted(by_family):
        recs = by_family[fam]
        # Evenly spaced over n within the family, smallest and largest kept.
        m = min(args.per_family, len(recs))
        idx = sorted({round(i * (len(recs) - 1) / max(m - 1, 1))
                      for i in range(m)})
        picked += [("certified", recs[i]) for i in idx]
    upper = [r for r in select_parents(args.pool, tiers=("upper_bound",),
                                       n_max=args.max_n)
             if isinstance(r.get("d"), int) and r["d"] >= 2]
    picked += [("upper_only", r) for r in upper[:args.upper_only]]
    return picked


def _k3_layout(record, board_dir):
    """The parent's board layout: the pool record's ``locality`` block has
    no coordinates, so read them from the board entry itself."""
    for block in (record.get("locality"),):
        if isinstance(block, dict) and "coordinates" in block:
            return block
    try:
        with open(os.path.join(board_dir, record["slug"] + ".json")) as fh:
            block = json.load(fh).get("locality")
    except (OSError, ValueError):
        return None
    return block if isinstance(block, dict) and "coordinates" in block \
        else None


def _k3_arms(record, board_dir):
    """The arms, each with the parent's carried layout when it has one."""
    from machine.layout import LOCALITY_CLASS_ORDER  # noqa: E402
    layout = _k3_layout(record, board_dir)
    base = {} if layout is None else {"layout": layout}
    arms = [("board", dict(base, objective="board")),
            ("board_frontier", dict(base, objective="board_frontier"))]
    loc = record.get("locality_class")
    if layout is not None and loc in LOCALITY_CLASS_ORDER \
            and loc != "unrestricted":
        arms.append(("board_frontier+locality",
                     dict(base, objective="board_frontier",
                          require_locality=loc)))
    return arms


def _k3_export(record, child, ledger, idx):
    """I4: export a discovery and validate every witness the entry states."""
    from machine.layout import export_challenge_entry  # noqa: E402
    out = {"exported": False, "violations": []}
    try:
        doc = export_challenge_entry(
            record, child, ledger, "k3-candidate-%d" % idx,
            "v0.3.3 K3 campaign child of %s" % record["slug"], "2026-12-05",
            provenance={"authors": ["code-calculus K3 campaign"]})
    except (Malformed, NoDerivation) as exc:
        out["export_refused"] = "%s: %s" % (type(exc).__name__, exc)
        return out
    out["exported"] = True
    order = list(child.Q)
    for side in ("X", "Z"):
        item = (doc.get("distance") or {}).get(side) or {}
        support = item.get("witness") or item.get("support")
        if support is None:
            continue
        try:
            validate_witness(child, side, [order[i] for i in support],
                             item.get("value", len(support)))
        except (Malformed, NoDerivation, IndexError) as exc:
            out["violations"].append("I4:%s witness %s" % (side, exc))
    return out


def run_k3(args):
    import warnings  # noqa: E402
    from machine.parent_pool import ledger_from_record  # noqa: E402
    from machine.planner import run_campaign  # noqa: E402

    board_dir = os.path.join(args.challenge_root, "codes")
    # The planner reads the board directory itself (``plan(board=...)``);
    # the normalised (n, k, d, w) tuples are only for the strict-improvement
    # check here, and are not a board snapshot (``plan`` refuses them).
    board = load_board(board_dir)

    def hook(child):
        rec = exact_distance_record(child, args.challenge_root)
        return None if rec is None else rec["d"]

    picked = _k3_parents(args)
    report = {"campaign": "K3", "pool": args.pool, "board_entries": len(board),
              "parents": len(picked), "runs": [], "parent_checks": []}
    print("[K3] %d parents, %d board entries" % (len(picked), len(board)),
          flush=True)
    discoveries = 0
    for idx, (tier_arm, record) in enumerate(picked):
        try:
            state, ledger = ledger_from_record(record)
        except (Malformed, NoDerivation) as exc:
            report["parent_checks"].append({"slug": record["slug"],
                                            "refused": str(exc)})
            continue
        exact = exact_distance_record(state, args.challenge_root)
        check = {"slug": record["slug"], "tier_arm": tier_arm,
                 "n": state.n(), "k": state.k(), "d": record.get("d"),
                 "exact": None if exact is None else exact["d"],
                 "lower": ledger.full.lower, "upper": ledger.full.upper,
                 "violations": _endpoint_violations(ledger, exact, "parent")}
        if exact is not None and record.get("d") is not None \
                and exact["d"] != record["d"]:
            check["violations"].append("board d %s != verifier d %s"
                                       % (record["d"], exact["d"]))
        report["parent_checks"].append(check)
        target = record["d"]
        for arm, extra in _k3_arms(record, board_dir):
            start = time.time()
            run = {"parent": idx, "slug": record["slug"],
                   "family": record.get("family"), "tier_arm": tier_arm,
                   "arm": arm, "n": state.n(), "k": state.k(),
                   "d": record["d"], "target": target, "steps": [],
                   "violations": [], "candidates": []}
            try:
                with warnings.catch_warnings(record=True) as caught:
                    warnings.simplefilter("always")
                    history = run_campaign(
                        state, ledger, target, steps=args.steps,
                        staged=True, board=board_dir, verifier=hook,
                        return_states=True, deletion_prices=True,
                        support_search={"budget": 64, "max_weight": 6},
                        **extra)
                run["warnings"] = sorted({type(w.message).__name__
                                          for w in caught})
            except Exception as exc:  # a crash is a finding
                run["crash"] = "%s: %s" % (type(exc).__name__, exc)
                run["violations"].append("crash")
                history = []
            for rec in history:
                step = {"step": rec.get("step"),
                        "op": (rec.get("operation") or {}).get("op"),
                        "stop_reason": rec.get("stop_reason"),
                        "full": rec.get("full"),
                        "tightened": "tightened_from_screen" in rec,
                        "refusals": {fam: body.get("refusals")
                                     for fam, body in
                                     (rec.get("applicability") or {}).items()
                                     if isinstance(body, dict)
                                     and body.get("refusals")}}
                if "state" in rec:
                    child, cl = rec["state"], rec["ledger"]
                    cex = exact_distance_record(child, args.challenge_root)
                    w = max_check_weight(child)
                    step.update(n=child.n(), k=child.k(), w=w,
                                exact=None if cex is None else cex["d"],
                                board_connected=board_connected(child))
                    run["violations"] += _endpoint_violations(
                        cl, cex, "step%s" % rec.get("step"))
                    if step["tightened"] and cl.full.lower is not None \
                            and cl.full.lower < target:
                        run["violations"].append(
                            "I2:step%s tightened below target"
                            % rec.get("step"))
                    point = (child.n(), child.k(), step["exact"], w)
                    if child.k() > 0 and step["board_connected"] \
                            and board_strict_improvement(point, board):
                        discoveries += 1
                        exp = _k3_export(record, child, cl, discoveries)
                        run["violations"] += exp.pop("violations")
                        run["candidates"].append({"point": list(point),
                                                  "step": rec.get("step"),
                                                  **exp})
                run["steps"].append(step)
            run["seconds"] = round(time.time() - start, 1)
            report["runs"].append(run)
            print("[K3] %d %s %s %s [[%d,%d,%d]] -> %s, %d cand, %d viol "
                  "(%.0fs)" % (idx, tier_arm, record["slug"], arm, state.n(),
                               state.k(), record["d"],
                               [s["op"] for s in run["steps"]],
                               len(run["candidates"]),
                               len(run["violations"]), run["seconds"]),
                  flush=True)
    report["summary"] = summarize_k3(report)
    return report


def summarize_k3(report):
    fired, refusals, violations = {}, {}, []
    children = tightened = crashes = 0
    for chk in report["parent_checks"]:
        for v in chk.get("violations", []):
            violations.append({"slug": chk["slug"], "arm": "parent",
                               "violation": v})
    for run in report["runs"]:
        crashes += "crash" in run
        for v in run["violations"]:
            violations.append({"slug": run["slug"], "arm": run["arm"],
                               "violation": v})
        for step in run["steps"]:
            if step["op"]:
                fired[step["op"]] = fired.get(step["op"], 0) + 1
            children += "n" in step
            tightened += step["tightened"]
            for fam, by_premise in step["refusals"].items():
                for premise, count in (by_premise or {}).items():
                    key = "%s: %s" % (fam, premise)
                    refusals[key] = refusals.get(key, 0) + count
    by_arm = {}
    for run in report["runs"]:
        a = by_arm.setdefault(run["arm"], {"runs": 0, "children": 0,
                                           "candidates": 0})
        a["runs"] += 1
        a["children"] += sum("n" in s for s in run["steps"])
        a["candidates"] += len(run["candidates"])
    return {"parents": report["parents"],
            "parents_refused": sum("refused" in c
                                   for c in report["parent_checks"]),
            "runs": len(report["runs"]), "crashes": crashes,
            "moves_applied": fired, "children": children,
            "tightened_from_screen": tightened, "by_arm": by_arm,
            "top_refusals": sorted(refusals.items(),
                                   key=lambda kv: -kv[1])[:12],
            "candidates": [dict(c, slug=r["slug"], arm=r["arm"])
                           for r in report["runs"] for c in r["candidates"]],
            "violations": violations, "passed": not violations}


# --------------------------------------------------------------------- K6


K6_LOCAL_FAMILIES = ("local-sat", "lc-to-css")
K6_ALLOCATIONS = ("fixed", "ucb")
K6_METRICS = ("strict_per_call", "admissible_per_call",
              "meets_target_per_call")
# Single-qubit Cliffords modulo Paulis act on (X, Y, Z) as the six
# permutations; each preserves commutation.
_K6_PAULI_PERMS = ("XYZ", "XZY", "YXZ", "YZX", "ZXY", "ZYX")
# Local SAT grids (dims, radius, layers). Only the DPLL fallback is
# available (K5), and grids beyond 4 x 4 do not finish with it.
_K6_SAT_CONFIGS = (((3, 3), 1, 1), ((3, 3), 2, 1), ((4, 4), 1, 1),
                   ((4, 4), 2, 1), ((3, 3), 1, 2), ((4, 3), 2, 1))


def _state_key(state):
    return (tuple(state.Q), tuple(sorted((r.sector, tuple(r.support))
                                         for r in state.rows)))


def _k6_lc_inputs(rng, count):
    """Known CSS codes hidden behind random single-qubit Cliffords.

    No board stabilizer entry is LC-equivalent to CSS (K5), so the LC-to-CSS
    family is fed CSS codes twisted qubit by qubit.
    """
    from machine.seeder import (  # noqa: E402
        _four_two_two, _steane_seven, _toric_grid)
    bases = [_four_two_two(), _steane_seven(), _toric_grid(2),
             _toric_grid(3)]
    out = []
    for _ in range(count):
        base = bases[rng.randrange(len(bases))]
        qs = list(base.Q)
        perms = [_K6_PAULI_PERMS[rng.randrange(6)] for _ in qs]
        stabs = []
        for row in base.rows:
            chars = ["I"] * len(qs)
            for q in row.support:
                i = qs.index(q)
                chars[i] = perms[i]["XYZ".index(row.sector)]
            stabs.append("".join(chars))
        out.append(stabs)
    return out


def _k6_family_states(seed, args):
    """``[(family, state)]`` for one seed, before admissibility filtering:
    the K1 constructors, local SAT seeds, and LC-to-CSS conversions."""
    import random  # noqa: E402
    from fractions import Fraction  # noqa: E402
    from machine.lc_to_css import lc_to_css_seed  # noqa: E402
    from machine.local_sat_seeder import (  # noqa: E402
        synthesize_local_sat_seeds)

    out = []
    for spec in seed_constructor_specs(constructors=list(NEW_CONSTRUCTORS),
                                       seed=seed,
                                       limit_per_constructor=args.limit):
        try:
            out.append((spec["constructor"], construct(spec)["state"]))
        except (NoDerivation, Malformed):
            continue
    rng = random.Random(seed)
    configs = list(_K6_SAT_CONFIGS)
    rng.shuffle(configs)
    for dims, radius, layers in configs[:args.sat_configs]:
        try:
            seeds = synthesize_local_sat_seeds(
                dims, radius=Fraction(radius), layers=layers, min_weight=2,
                max_weight=4, min_k=1, count=args.limit, solver="auto")
        except (NoDerivation, Malformed):
            continue
        out += [("local-sat", s.state) for s in seeds]
    for stabs in _k6_lc_inputs(rng, args.limit):
        res = lc_to_css_seed(stabs)
        if res is not None:
            out.append(("lc-to-css", res["state"]))
    return out


def _k6_batches(seed, args):
    """One ``plan`` batch per admissible parent, in the fixed planner order.

    A parent is admissible when ``k > 0``, it is ``board_connected``, and
    the exact verifier gives its distance. The target is that distance
    (keep-d), and the exact value enters the parent ledger as a sourced
    input.
    """
    from machine.decision_router import (  # noqa: E402
        DecisionRouter, FixedAllocationBaseline)
    from machine.discovery_loop import prepare_batch  # noqa: E402

    router = DecisionRouter({"fixed": FixedAllocationBaseline()},
                            default="fixed")
    batches, seen, skipped = [], set(), {}
    for family, state in _k6_family_states(seed, args):
        key = _state_key(state)
        reason, exact = None, None
        if key in seen:
            reason = "duplicate"
        elif state.k() == 0:
            reason = "k=0"
        elif state.n() > args.max_n:
            reason = "n>max_n"
        elif not board_connected(state):
            reason = "not board_connected"
        else:
            exact = exact_distance_record(state, args.challenge_root)
            if exact is None or exact["d"] is None:
                reason = "no exact distance"
        if reason is not None:
            fam = skipped.setdefault(family, {})
            fam[reason] = fam.get(reason, 0) + 1
            continue
        seen.add(key)
        batch = prepare_batch(state, _sourced_parent(state, exact), router,
                              target=exact["d"], backend="fixed",
                              run_label="k6-%d-%s" % (seed, family))
        batches.append({"family": family, "export": batch["export"],
                        "parent": [state.n(), state.k(), exact["d"],
                                   max_check_weight(state)],
                        "target": exact["d"], "queue": batch["queue"],
                        "decided_by_bounds": len(batch["decided"])})
    return batches, skipped


def k6_family_queues(batches):
    """Per family, its parents' ``re-measure`` candidates interleaved
    round-robin, each parent's in the planner's (fixed) order
    (``discovery_loop.interleave_queues``)."""
    from machine.discovery_loop import interleave_queues  # noqa: E402
    return interleave_queues(batches, key="family")


def k6_allocate(queues, budget, allocation, evaluate, family_order=None):
    """Spend up to ``budget`` verifier calls over the family ``queues``.

    Both allocations run on ``discovery_loop.spend_shared_budget``:

    * ``fixed`` (its ``round-robin``): an equal share per family, one call
      per family in turn, in ``FixedAllocationBaseline`` order inside each
      family. The share of a family that runs out passes to the others in
      the same fixed order.
    * ``ucb`` (its ``policy``): before each call, ``UCBDecisionModel``
      scores the next candidate of every family with the family as its arm;
      the highest score is verified, and its reward goes back through
      ``observe_outcome``.

    The two differ only in which family gets each call. ``evaluate(batch,
    cand, result)`` verifies one candidate and returns a dict with a
    numeric ``reward``. Returns the evaluations in call order.
    """
    from machine.decision_router import DecisionRouter  # noqa: E402
    from machine.discovery_loop import spend_shared_budget  # noqa: E402
    from machine.experiments.decision_router_benchmark import (  # noqa: E402
        UCBDecisionModel)
    if allocation not in K6_ALLOCATIONS:
        raise ValueError("unknown allocation %r" % (allocation,))
    order = list(family_order or sorted(queues))
    family_of = {}
    for f in order:
        for batch, _cand, _res in queues.get(f, []):
            family_of[batch["export"]["parent"]["digest"]] = f
    model = UCBDecisionModel(
        arm_fn=lambda cand, parent: (family_of[parent["digest"]],))
    router = DecisionRouter({"ucb": model}, default="ucb")
    calls = spend_shared_budget(
        queues, router, budget=budget, run=evaluate,
        allocation="policy" if allocation == "ucb" else "round-robin",
        group_order=order, feedback=allocation == "ucb",
        observe_kwargs={"reward_fn": lambda _c, entry: entry["reward"]})
    return [dict(c["outcome"], family=c["group"], call=c["call"])
            for c in calls]


def _k6_spread(values):
    """Mean, sample standard deviation, and range of ``values``."""
    if not values:
        return {"mean": None, "std": None, "min": None, "max": None, "n": 0}
    mean = sum(values) / len(values)
    var = (sum((v - mean) ** 2 for v in values) / (len(values) - 1)
           if len(values) > 1 else 0.0)
    return {"mean": mean, "std": var ** 0.5, "min": min(values),
            "max": max(values), "n": len(values)}


def k6_seed_metrics(calls):
    """Counts and per-call rates for one allocation on one seed.

    A code counts once per run (distinct ``(n, k, d, w)``). ``strict`` is
    the K6 metric: admissible (``k > 0``, ``board_connected``, exact
    ``d >= 2``) and no board entry at least as good on every axis
    (`board_strict_improvement`).
    """
    strict, admissible, meets, by_family = set(), set(), 0, {}
    for c in calls:
        if c.get("admissible"):
            admissible.add(tuple(c["point"]))
            if c.get("strict"):
                strict.add(tuple(c["point"]))
        meets += bool(c.get("meets_target"))
        by_family[c["family"]] = by_family.get(c["family"], 0) + 1
    n_calls = len(calls)

    def rate(x):
        return x / n_calls if n_calls else 0.0
    return {"calls": n_calls, "strict": sorted(strict),
            "admissible_points": len(admissible), "meets_target": meets,
            "strict_per_call": rate(len(strict)),
            "admissible_per_call": rate(len(admissible)),
            "meets_target_per_call": rate(meets),
            "calls_by_family": by_family}


def summarize_k6(report):
    """Mean and seed-to-seed spread per allocation, and the recommendation.

    UCB is recommended only when its mean gain on the K6 metric
    (``strict_per_call``) exceeds the seed-to-seed spread, taken as the
    larger sample standard deviation of the two allocations; otherwise the
    fixed split stays.
    """
    seeds = report["seeds"]
    per = {a: {m: _k6_spread([s["allocations"][a][m] for s in seeds])
               for m in K6_METRICS + ("calls",)}
           for a in K6_ALLOCATIONS}
    by_metric = {}
    for m in K6_METRICS:
        diffs = [s["allocations"]["ucb"][m] - s["allocations"]["fixed"][m]
                 for s in seeds]
        by_metric[m] = {
            "gain": ((per["ucb"][m]["mean"] or 0.0)
                     - (per["fixed"][m]["mean"] or 0.0)),
            "spread": max(per["fixed"][m]["std"] or 0.0,
                          per["ucb"][m]["std"] or 0.0),
            "paired_difference": _k6_spread(diffs)}
    gain = by_metric["strict_per_call"]["gain"]
    spread = by_metric["strict_per_call"]["spread"]
    violations = [dict(v, seed=s["seed"]) for s in seeds
                  for v in s.get("violations", [])]
    return {"per_allocation": per, "by_metric": by_metric,
            "gain": gain, "spread": spread,
            "recommendation": "ucb" if gain > spread else "fixed",
            "violations": violations, "passed": not violations}


def _k6_evaluator(args, board, violations):
    """Verify one candidate exactly, check I1, and score it.

    The UCB reward is the K6 metric's indicator (``--reward strict``), or,
    as a denser signal, whether the child is admissible at all
    (``--reward admissible``). Neither changes what is counted.
    """
    from machine.discovery_loop import _verify_candidate  # noqa: E402

    def evaluate(batch, cand, res):
        target, child = batch["target"], res["state"]

        def verifier(state):
            rec = exact_distance_record(state, args.challenge_root)
            d = None if rec is None else rec["d"]
            return {"passes": None if d is None else d >= target,
                    "distance": d, "witnesses": None,
                    "source": "k6 exact verifier (%s)"
                    % ("none" if rec is None else rec["source"])}

        step = _verify_candidate(cand["id"], cand["verdict"], child,
                                 res["ledger"], target, verifier)
        d = step.verifier["distance"]
        point = [child.n(), child.k(), d, max_check_weight(child)]
        op = cand["operation"].get("op")
        if "refuted" in (step.distance_check["before"],
                         step.distance_check["after"]):
            violations.append({
                "family": batch["family"], "parent": batch["parent"],
                "op": op, "violation": "I1: exact d %s outside %s"
                % (d, step.distance_check["interval_after"])})
        admissible = (child.k() > 0 and d is not None and d >= 2
                      and board_connected(child))
        strict = admissible and board_strict_improvement(point, board)
        return {"point": point, "op": op, "admissible": admissible,
                "strict": strict,
                "meets_target": d is not None and d >= target,
                "reward": 1.0 if (strict if args.reward == "strict"
                                  else admissible) else 0.0}
    return evaluate


def run_k6(args):
    args.limit = max(1, round(args.limit * args.scale))
    args.sat_configs = max(1, round(args.sat_configs * args.scale))
    budget = max(1, round(args.budget * args.scale))
    board = (load_board(os.path.join(args.challenge_root, "codes"))
             if args.challenge_root else [])
    families = list(NEW_CONSTRUCTORS) + list(K6_LOCAL_FAMILIES)
    report = {"campaign": "K6", "scale": args.scale, "limit": args.limit,
              "sat_configs": args.sat_configs, "budget": budget,
              "max_n": args.max_n, "reward": args.reward,
              "board_entries": len(board),
              "families": families, "seeds": []}
    print("[K6] scale %s: limit %d, %d SAT grids, budget %d per allocation"
          % (args.scale, args.limit, args.sat_configs, budget), flush=True)
    for i in range(args.seeds):
        seed = BASE_SEED + i
        start = time.time()
        batches, skipped = _k6_batches(seed, args)
        queues = k6_family_queues(batches)
        violations = []
        evaluate = _k6_evaluator(args, board, violations)
        entry = {"seed": seed, "skipped": skipped, "parents_by_family": {},
                 "pool_by_family": {f: len(q)
                                    for f, q in sorted(queues.items())},
                 "decided_by_bounds": sum(b["decided_by_bounds"]
                                          for b in batches),
                 "allocations": {}}
        for b in batches:
            entry["parents_by_family"][b["family"]] = \
                entry["parents_by_family"].get(b["family"], 0) + 1
        order = [f for f in families if f in queues]
        for allocation in K6_ALLOCATIONS:
            entry["allocations"][allocation] = k6_seed_metrics(
                k6_allocate(queues, budget, allocation, evaluate,
                            family_order=order))
        # A child verified under both allocations is reported twice.
        unique = {json.dumps(v, sort_keys=True, default=str): v
                  for v in violations}
        entry["violations"] = list(unique.values())
        entry["seconds"] = round(time.time() - start, 1)
        report["seeds"].append(entry)
        alloc = entry["allocations"]
        print("[K6] seed %d: %d parents, pool %d; strict fixed %d/%d, "
              "ucb %d/%d; %d violations (%.0fs)"
              % (seed, len(batches), sum(entry["pool_by_family"].values()),
                 len(alloc["fixed"]["strict"]), alloc["fixed"]["calls"],
                 len(alloc["ucb"]["strict"]), alloc["ucb"]["calls"],
                 len(entry["violations"]), entry["seconds"]), flush=True)
    report["summary"] = summarize_k6(report)
    return report


# --------------------------------------------------------------------- CLI


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="campaign", required=True)
    for name in ("k0", "k1", "k2", "k3", "k4", "k6", "k7"):
        p = sub.add_parser(name)
        p.add_argument("--challenge-root")
        p.add_argument("--out", default=os.path.join(tempfile.gettempdir(),
                                                     "v033_campaigns"))
    k1 = sub.choices["k1"]
    k1.add_argument("--seeds", type=int, default=5)
    k1.add_argument("--limit", type=int, default=3)
    k1.add_argument("--trials", type=int, default=2000)
    k1.add_argument("--constructors", nargs="*")
    k1.add_argument("--check-determinism", action="store_true")
    for name in ("k2", "k4", "k7"):
        p = sub.choices[name]
        p.add_argument("--seeds", type=int, default=3)
        p.add_argument("--limit", type=int, default=6)
        p.add_argument("--max-n", type=int, default=48)
        p.add_argument("--constructors", nargs="*")
    sub.choices["k2"].add_argument("--steps", type=int, default=3)
    k3 = sub.choices["k3"]
    k3.add_argument("--pool", required=True,
                    help="parent-pool manifest from the board's exporter")
    k3.add_argument("--max-n", type=int, default=30)
    k3.add_argument("--max-gap", type=int, default=None)
    k3.add_argument("--per-family", type=int, default=3)
    k3.add_argument("--upper-only", type=int, default=4)
    k3.add_argument("--steps", type=int, default=3)
    sub.choices["k4"].add_argument("--pool", type=int, default=12)
    sub.choices["k4"].add_argument("--max-candidates", type=int, default=400)
    k6 = sub.choices["k6"]
    k6.add_argument("--seeds", type=int, default=5)
    k6.add_argument("--scale", type=float, default=1.0,
                    help="multiplies --limit, --sat-configs and --budget "
                         "(0.1 for the pilot)")
    k6.add_argument("--limit", type=int, default=10,
                    help="specs per constructor, SAT seeds per grid, and "
                         "LC-to-CSS inputs, per seed")
    k6.add_argument("--sat-configs", type=int, default=6)
    k6.add_argument("--budget", type=int, default=400,
                    help="verifier calls per allocation per seed")
    k6.add_argument("--max-n", type=int, default=48)
    k6.add_argument("--reward", choices=("strict", "admissible"),
                    default="strict",
                    help="UCB reward: the K6 metric, or any admissible "
                         "child (a denser signal)")
    args = parser.parse_args(argv)
    os.makedirs(args.out, exist_ok=True)
    report = {"k0": run_k0, "k1": run_k1, "k2": run_k2, "k3": run_k3,
              "k4": run_k4, "k6": run_k6, "k7": run_k7}[args.campaign](args)
    path = os.path.join(args.out, "%s_report.json" % args.campaign)
    with open(path, "w") as handle:
        json.dump(report, handle, indent=2, sort_keys=True, default=list)
    summary = report.get("summary", {"passed": report.get("passed")})
    print(json.dumps(summary, indent=2, sort_keys=True, default=list))
    print("report:", path)
    return 0 if summary.get("passed") else 1


if __name__ == "__main__":
    sys.exit(main())
