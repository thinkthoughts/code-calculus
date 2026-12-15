"""Small stdStab-1 campaigns (baseline, pre-frontier wiring).

Campaign A: native stabilizer seeds (five-qubit, halved [[4,2,2]], random
states from the conformance harness generator) expanded by SYM-ADD-CHECK
(Pauli pairs of weight <=2) and SYM-DELETE-CHECK, exact Pauli distance by
the harness exhaustive oracle, SymplecticLedger transport checked against
the oracle at every step. Two rounds: round 2 expands a beam of the best
round-1 children.

Campaign B: CSS parent -> shalve(pi) -> stabilizer mutations ->
sdouble -> CSS child. pi is known (fixture / doubling_pairs) or found by
brute-force permutation search at n=4. CSS child exact distances by
machine.oracle.exact_distances; both ledger transports checked.

Also records frontier/planner probes on a SymplecticState
(state_fingerprint, bounded_support_search, move-family registry): the
recorded outcome is whatever the current code does, so the report shows
which stabilizer-sort search gaps remain open at the pinned commit.

Evidence only: exact distances come from exhaustive oracles on tiny n;
no ledger lower endpoint is raised by search, and no board claim is made
(board dominance is checked separately against a board snapshot).

Report path: ``STDSTAB_SMALL_CAMPAIGNS_REPORT`` env override, default
``stdstab_campaigns_report.json`` in the system temporary directory.
"""
import itertools
import json
import os
import random
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
MACHINE = os.path.dirname(HERE)
ROOT = os.path.dirname(MACHINE)
for p in (MACHINE, ROOT, HERE):
    if p not in sys.path:
        sys.path.insert(0, p)

from machine.priced_calculus import CodeState, DistanceLedger, Interval, Row  # noqa: E402
from machine.symplectic_calculus import (  # noqa: E402
    SymplecticLedger, SymplecticRow, SymplecticState,
)
from machine.oracle import exact_distances  # noqa: E402
import symplectic_conformance_harness as harness  # noqa: E402

pauli_distance = harness.pauli_distance


def git_commit():
    try:
        return subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT,
            stderr=subprocess.DEVNULL).decode().strip()
    except Exception:
        return "unknown"


def five_qubit():
    return SymplecticState(
        (0, 1, 2, 3, 4),
        (SymplecticRow("a1", (0, 3), (1, 2)),
         SymplecticRow("a2", (1, 4), (2, 3)),
         SymplecticRow("a3", (0, 2), (3, 4)),
         SymplecticRow("a4", (1, 3), (0, 4))))


def css_422():
    return CodeState((0, 1, 2, 3),
                     (Row("a1", "X", (0, 1, 2, 3)), Row("b1", "Z", (0, 1, 2, 3))),
                     frozenset(("a1", "b1")))


def exact_ledger_sym(state):
    d, wit = pauli_distance(state)
    led = SymplecticLedger(Interval(0 if d is None else d, d))
    if wit is not None:
        led.record_witness(state, wit[0], wit[1], source="oracle witness")
    return led, d


def exact_ledger_css(state):
    ex = exact_distances(state)
    full = Interval(0 if ex["d"] is None else ex["d"], ex["d"])
    sector = {s: Interval(0 if ex[s] is None else ex[s], ex[s]) for s in ("X", "Z")}
    return DistanceLedger(full, sector, {"X": [], "Z": []}, []), ex


def contains(interval, exact):
    if exact is None:
        return interval.upper is None
    lo = interval.lower if interval.lower is not None else 0
    return lo <= exact and (interval.upper is None or exact <= interval.upper)


def pauli_pairs(Q, max_weight):
    """All (x, z) Pauli pairs of Pauli weight 1..max_weight."""
    labels = list(Q)
    for w in range(1, max_weight + 1):
        for support in itertools.combinations(labels, w):
            for kinds in itertools.product("XYZ", repeat=w):
                x = tuple(sorted(q for q, k in zip(support, kinds) if k in "XY"))
                z = tuple(sorted(q for q, k in zip(support, kinds) if k in "ZY"))
                yield x, z


def mutations(state, max_weight=2):
    """(op_dict, child) for every admissible sadd (weight<=2) / sdelete."""
    out = []
    for x, z in pauli_pairs(state.Q, max_weight):
        try:
            child = state.add_check(x, z)
        except Exception:
            continue
        out.append(({"op": "SYM-ADD-CHECK", "x": list(x), "z": list(z)}, child))
    for r in state.rows:
        try:
            child = state.delete_check(r.id)
        except Exception:
            continue
        out.append(({"op": "SYM-DELETE-CHECK", "row_id": r.id}, child))
    return out


def point_sym(state, d):
    return {"n": state.n(), "k": state.k(), "d": d, "w": state.w()}


def merit(p):
    if not p["d"] or not p["n"]:
        return 0.0
    return p["k"] * p["d"] * p["d"] / p["n"]


def dominates(a, b):
    """a dominates b as a code point (n,k,d,w): no worse, something better."""
    return (a["n"] <= b["n"] and a["k"] >= b["k"] and (a["d"] or 0) >= (b["d"] or 0)
            and a["w"] <= b["w"]
            and (a["n"] < b["n"] or a["k"] > b["k"] or (a["d"] or 0) > (b["d"] or 0)
                 or a["w"] < b["w"]))


def frontier(points):
    keep = []
    seen = set()
    for p in points:
        if any(dominates(q, p) for q in points if q is not p):
            continue
        key = (p["n"], p["k"], p["d"], p["w"])
        if key not in seen:
            seen.add(key)
            keep.append({k: p[k] for k in ("n", "k", "d", "w")})
    return sorted(keep, key=lambda p: (-merit(p), p["n"], p["w"]))


def state_key(state):
    return (state.Q, tuple(sorted((r.x, r.z) for r in state.rows)))


# ---------------------------------------------------------------- campaign A
def campaign_a():
    rng = random.Random(20261214)
    seeds = [("five-qubit", five_qubit())]
    y0y2 = SymplecticState.halve(css_422(), [(0, 1), (2, 3)])
    seeds.append(("halved-[[4,2,2]]", y0y2))
    for n in (5, 6):
        made = 0
        tries = 0
        while made < 6 and tries < 60:
            tries += 1
            st = harness.random_stabilizer_state(rng, list(range(n)))
            if st.k() >= 1:
                seeds.append((f"random-n{n}-{made}", st))
                made += 1

    stats = {"seeds": [], "round1_children": 0, "round2_children": 0,
             "ledger_violations": 0}
    all_points = []
    beam = []  # (merit_key, label, state, ledger, point)

    def expand(label, state, ledger, round_no):
        children = []
        for op, child in mutations(state):
            d_child, _ = pauli_distance(child)
            try:
                out = ledger.propagate(op, child, parent_state=state)
            except Exception as exc:  # recorded, not hidden
                stats["ledger_violations"] += 1
                print("  ledger transport refused", label, op, exc)
                continue
            if not contains(out.full, d_child):
                stats["ledger_violations"] += 1
                print("  LEDGER VIOLATION", label, op, out.full.as_json(), d_child)
            p = point_sym(child, d_child)
            all_points.append(p)
            children.append((merit(p), label + "/" + op["op"], child, out, p))
        stats[f"round{round_no}_children"] += len(children)
        return children

    for label, st in seeds:
        led, d = exact_ledger_sym(st)
        p = point_sym(st, d)
        stats["seeds"].append({"label": label, **p})
        all_points.append(p)
        beam.extend(expand(label, st, led, 1))

    # round 2: beam of best distinct children by merit
    beam.sort(key=lambda t: (-t[0], t[4]["n"], t[4]["w"]))
    seen = set()
    round2 = []
    for m, label, child, led, p in beam:
        key = state_key(child)
        if key in seen:
            continue
        seen.add(key)
        round2.append((label, child, led))
        if len(round2) >= 8:
            break
    for label, child, led in round2:
        expand("beam:" + label, child, led, 2)

    seen_pts = set()
    stats["best"] = []
    for p in sorted(all_points, key=lambda p: -merit(p)):
        key = (p["n"], p["k"], p["d"], p["w"])
        if key in seen_pts:
            continue
        seen_pts.add(key)
        q = dict(p)
        q["merit"] = merit(q)
        stats["best"].append(q)
        if len(stats["best"]) >= 5:
            break
    stats["frontier"] = frontier(all_points)
    for p in stats["frontier"]:
        p["merit"] = merit(p)
    return stats


# ---------------------------------------------------------------- campaign B
def brute_pi(css):
    """Every pi (as paired order split) for which halve succeeds, small n."""
    found = []
    for perm in itertools.permutations(css.Q):
        n2 = len(perm) // 2
        pairs = [(perm[i], perm[n2 + i]) for i in range(n2)]
        try:
            SymplecticState.halve(css, pairs)
        except Exception:
            continue
        found.append([list(pr) for pr in pairs])
    return found


def campaign_b():
    parents = []

    c422 = css_422()
    pis = brute_pi(c422)
    parents.append(("css-[[4,2,2]]", c422, pis[0] if pis else None,
                    {"brute_pi_count_n4": len(pis)}))

    five = five_qubit()
    doubled_five = five.double()
    parents.append(("css-doubled-five-qubit", doubled_five,
                    [list(p) for p in five.doubling_pairs()], {}))

    # direct sum of two [[4,2,2]] blocks on disjoint labels, known pi
    blk2 = CodeState((4, 5, 6, 7),
                     (Row("c1", "X", (4, 5, 6, 7)), Row("d1", "Z", (4, 5, 6, 7))),
                     frozenset(("c1", "d1")))
    two = CodeState.direct_sum(c422, blk2)
    two = CodeState(two.Q, two.rows, two.used)
    parents.append(("css-2x[[4,2,2]]", two, [(0, 1), (2, 3), (4, 5), (6, 7)], {}))

    report = {"parents": [], "children_css": [], "ledger_violations": 0,
              "roundtrips": 0}
    for label, css, pairs, extra in parents:
        cx_led, cx = exact_ledger_css(css)
        parent_point = {"n": css.n(), "k": css.k(), "w": css.w(),
                        "d": cx["d"], "d_X": cx["X"], "d_Z": cx["Z"]}
        entry = {"label": label, "parent": parent_point, "pairs": pairs,
                 "children": 0, **extra}
        report["parents"].append(entry)
        if pairs is None:
            continue
        sym = SymplecticState.halve(css, [tuple(p) for p in pairs])
        sled = SymplecticLedger.halve(cx_led, css, sym, [tuple(p) for p in pairs])
        d_sym, _ = pauli_distance(sym)
        if not contains(sled.full, d_sym):
            report["ledger_violations"] += 1
        # identity roundtrip sanity: double the halved code back
        back = sym.double()
        bx = exact_distances(back)
        entry["roundtrip"] = {"n": back.n(), "k": back.k(), "d": bx["d"]}
        if back.n() == css.n() and back.k() == css.k():
            report["roundtrips"] += 1
        # mutate on the stabilizer sort, then double back to CSS
        for op, child in mutations(sym):
            d_child, _ = pauli_distance(child)
            out = sled.propagate(op, child, parent_state=sym)
            if not contains(out.full, d_child):
                report["ledger_violations"] += 1
            css_child = child.double()
            ex = exact_distances(css_child)
            cled = out.double(child, css_child)
            if not (contains(cled.full, ex["d"]) and contains(cled.sector["X"], ex["X"])
                    and contains(cled.sector["Z"], ex["Z"])):
                report["ledger_violations"] += 1
            entry["children"] += 1
            report["children_css"].append({
                "parent": label, "op": op["op"],
                "stab_point": point_sym(child, d_child),
                "css_point": {"n": css_child.n(), "k": css_child.k(),
                              "w": css_child.w(), "d": ex["d"],
                              "d_X": ex["X"], "d_Z": ex["Z"]},
            })
    pts = []
    seen_pts = set()
    for c in sorted(report["children_css"], key=lambda c: -merit(c["css_point"])):
        p = dict(c["css_point"])
        key = (p["n"], p["k"], p["d"], p["w"])
        if key in seen_pts:
            continue
        seen_pts.add(key)
        p["merit"] = merit(p)
        pts.append(p)
    report["best_css_children"] = pts[:8]
    return report


# ---------------------------------------------------------------- probes
def probes():
    from machine.frontier_search import state_fingerprint
    from machine.planner import bounded_support_search
    st = five_qubit()
    out = {}
    for name, fn in (("state_fingerprint", lambda: state_fingerprint(st)),
                     ("bounded_support_search", lambda: bounded_support_search(st)),
                     ("move_family_X-SYMPLECTIC-DOUBLE",
                      lambda: __import__("machine.move_families", fromlist=["BY_ID"]).BY_ID["X-SYMPLECTIC-DOUBLE"])):
        try:
            fn()
            out[name] = "ok"
        except Exception as exc:
            out[name] = f"{type(exc).__name__}: {exc}"
    return out


def main():
    report = {"git_commit": git_commit(), "probes": probes()}
    print("=== probes (stabilizer-sort search gaps) ===")
    for k, v in report["probes"].items():
        print(f"  {k}: {v}")
    print("=== campaign A: native stabilizer seeds, sadd/sdelete ===")
    report["campaign_a"] = campaign_a()
    a = report["campaign_a"]
    print(f"  seeds={len(a['seeds'])} round1_children={a['round1_children']} "
          f"round2_children={a['round2_children']} ledger_violations={a['ledger_violations']}")
    print("  seeds:", [(s['label'], s['n'], s['k'], s['d'], s['w']) for s in a["seeds"]])
    print("  best:", [(p['n'], p['k'], p['d'], p['w'], round(p['merit'], 3)) for p in a["best"]])
    print("  frontier:", [(p['n'], p['k'], p['d'], p['w']) for p in a["frontier"]])
    print("=== campaign B: CSS -> shalve -> mutate -> sdouble ===")
    report["campaign_b"] = campaign_b()
    b = report["campaign_b"]
    for e in b["parents"]:
        print(f"  {e['label']}: parent={e['parent']} roundtrip={e.get('roundtrip')} "
              f"children={e['children']} extra={ {k: v for k, v in e.items() if k.startswith('brute')} }")
    print(f"  total css children={b['children_css'].__len__()} roundtrips_ok={b['roundtrips']} "
          f"ledger_violations={b['ledger_violations']}")
    print("  best css children (n,k,d,w,dX,dZ,merit):",
          [(p['n'], p['k'], p['d'], p['w'], p['d_X'], p['d_Z'], round(p['merit'], 3))
           for p in b["best_css_children"]])
    path = (os.environ.get("STDSTAB_SMALL_CAMPAIGNS_REPORT")
            or os.path.join(tempfile.gettempdir(), "stdstab_campaigns_report.json"))
    with open(path, "w") as f:
        json.dump(report, f, indent=1, default=str)
    print("report written to", path)


if __name__ == "__main__":
    main()
