"""Calibrate the screening/confirmation trial schedules against a deep reference.

For sampled one-term neighbours of frontier two-block parents, measure
the lightest witness weight found at (a) the prune schedule depth
(`neighbourhood_source.screening_trials`) and (b) the scaled-confirmation
depth, against (c) a deep reference search at `--reference-trials`. A
sector is *overstated* at a depth when that depth's lightest witness is
heavier than the reference's (or none was found where the reference
found one). Rates are reported by blocklength band so schedule constants
can be set from measured overstatement instead of anecdote.

    python3 machine/experiments/screening_calibration.py \
        --board /path/to/qldpc-challenge/codes --gate /path/to/qldpc-challenge \
        --parents 36 --per-parent 5 --reference-trials 100000

`--compare-backends` (requires `--gate`) compares the accelerated backend
with the pure sampler at multiples of the prune and confirmation depths, and
measures the drop `reach_prune` makes through the backend's both-sectors
call. Each search is judged against the lightest witness any search of that
sector found, a reference run twice as deep as all of them included, so a
rate is a lower estimate of the true one. Rows are appended to `--output` (a
rerun skips those already there) and `--summarize` merges `--shard` files.

With `--gate`, the gf2_fast DEM backend (`challenge_witness_backend`)
drives every measurement, reference included. Without it the built-in
sampler runs at the same trial counts (much slower; keep counts small).
Search control only: nothing here is a distance claim beyond the
witnesses the searches exhibit.
"""

import argparse
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))

from machine.board import board_entries  # noqa: E402
from machine.connectivity import board_connected  # noqa: E402
from machine.neighbourhood_source import (  # noqa: E402
    PRUNE_BACKEND_TRIAL_FRACTION,
    build_presentation,
    depth_schedule,
    load_parents,
    neighbours,
    reach_prune,
    reach_threshold,
    screening_trials,
)
from machine.witness_search import information_set_witness  # noqa: E402

N_BANDS = [(100, 200), (200, 300), (300, 450), (450, 601)]


def _band(n):
    for lo, hi in N_BANDS:
        if lo <= n < hi:
            return "%d-%d" % (lo, hi - 1)
    return "other"


def sample_parents(board_dir, count):
    """Frontier two-block parents (non-cyclic presentations, 100<=n<=600),
    stride-sampled by slug to ``count``."""
    parents, _report = load_parents(board_dir, use_gap=True, frontier_only=True)
    pool = [p for p in parents
            if p["family"] != "cyclic" and 100 <= p["point"][0] <= 600]
    pool.sort(key=lambda p: p.get("slug") or "")
    if len(pool) <= count:
        return pool
    stride = len(pool) / count
    return [pool[int(i * stride)] for i in range(count)]


def candidate_states(parent, per_parent):
    """The first ``per_parent`` built neighbours of ``parent`` with k>=1."""
    out = []
    for pres, _move in neighbours(parent["presentation"]):
        try:
            state = build_presentation(pres)
        except Exception:
            continue
        if state.k() < 1 or not board_connected(state):
            continue
        out.append(state)
        if len(out) >= per_parent:
            break
    return out


def measure_sector(state, side, *, backend, schedule_trials, confirm_trials,
                   reference_trials, seed):
    """Weights at schedule depth, confirm depth, and the deep reference."""
    found = {}
    for label, trials, sd in (
            ("schedule", schedule_trials, seed),
            ("confirm", confirm_trials, seed + 7919),
            ("reference", reference_trials, seed + 999983)):
        support, _run = information_set_witness(
            state, side, trials=trials, seed=sd, backend=backend)
        found[label] = len(support) if support else None
    reference = found["reference"]
    overstated = {}
    for label in ("schedule", "confirm"):
        weight = found[label]
        overstated[label] = bool(
            reference is not None and (weight is None or weight > reference))
    return {"weights": found, "overstated": overstated,
            "gap": (None if reference is None or found["schedule"] is None
                    else found["schedule"] - reference)}


PRUNE_MULTIPLIERS = (0.25, 0.5, 1.0, 2.0, 4.0)
CONFIRM_MULTIPLIERS = (0.5, 1.0)


def _timed(search):
    """``search()``'s value and the CPU seconds it used, threads included."""
    start = time.process_time()
    value = search()
    return value, round(time.process_time() - start, 3)


def measure_backends(state, d_star, *, dem, seed=0, pure=True,
                     prune_multipliers=PRUNE_MULTIPLIERS,
                     confirm_multipliers=CONFIRM_MULTIPLIERS,
                     reference_factor=2):
    """One neighbour's searches, as a JSON-ready record.

    ``sectors`` holds each side's searches: ``prune@m`` and ``confirm@m`` (the
    backend at ``m`` times each depth), ``reference``, and ``pure`` (the
    built-in sampler at the prune depth). ``drops`` holds what `reach_prune`
    did with the both-sectors call at ``m`` times the prune depth, and
    ``best`` the lightest validated weight per side over all of these.
    """
    n = state.n()
    prune_depth = sum(depth_schedule(n, d_star))
    confirm_depth = screening_trials(n, d_star, base=2000, cap=80000)
    arms = [("prune@%g" % m, dem, max(1, int(prune_depth * m)), seed + 7919)
            for m in prune_multipliers]
    arms += [("confirm@%g" % m, dem, max(1, int(confirm_depth * m)), seed + 15838)
             for m in confirm_multipliers]
    deepest = max(trials for _, _, trials, _ in arms)
    arms.append(("reference", dem, reference_factor * deepest, seed + 999983))
    if pure:
        arms.append(("pure", None, prune_depth, seed + 7919))
    sectors, best = {}, {}
    for side in ("X", "Z"):
        sectors[side] = {}
        for label, backend, trials, arm_seed in arms:
            (support, _run), cpu = _timed(lambda: information_set_witness(
                state, side, trials=trials, seed=arm_seed, backend=backend))
            weight = len(support) if support else None
            sectors[side][label] = {"trials": trials, "weight": weight, "cpu": cpu}
            if weight is not None:
                best[side] = min(weight, best.get(side, weight))
    drops = {}
    for m in prune_multipliers:
        # `reach_prune` applies its own fraction to the schedule it is given;
        # divide it out, so that the call runs ``m`` times the prune depth.
        schedule = [math.ceil(prune_depth * m / PRUNE_BACKEND_TRIAL_FRACTION)]
        result, cpu = _timed(lambda: reach_prune(
            state, d_star, seed=seed + 23757, schedule=schedule, backend=dem))
        drops["%g" % m] = {"trials": result["trials"], "drop": result["drop"],
                           "cpu": cpu}
        for side, support in result["witnesses"].items():
            best[side] = min(len(support), best.get(side, len(support)))
    return {"n": n, "k": state.k(), "w": state.w(), "d_star": d_star,
            "band": _band(n), "best": best, "sectors": sectors, "drops": drops}


def summarize_backends(rows):
    """``{search: (count, out of, CPU seconds)}`` for overstatement and drops.

    A search is overstated when a lighter witness of its sector is known; the
    drops count the neighbours with a known witness below ``d*`` that a search
    drops. The pure sampler drops when either sector's witness is below it.
    """
    weights, drops, droppable = {}, {}, 0

    def add(table, label, hit, cpu):
        count, total, spent = table.get(label, (0, 0, 0.0))
        table[label] = (count + bool(hit), total + 1, round(spent + cpu, 3))

    for row in rows:
        droppable += min(row["best"].values(), default=math.inf) < row["d_star"]
        for side, cells in row["sectors"].items():
            for label, cell in cells.items():
                add(weights, label, cell["weight"] != row["best"].get(side),
                    cell["cpu"])
        for m, cell in row["drops"].items():
            add(drops, "both@" + m, cell["drop"], cell["cpu"])
        pure = [c["pure"] for c in row["sectors"].values() if "pure" in c]
        if pure:
            add(drops, "pure", any((c["weight"] or math.inf) < row["d_star"]
                                   for c in pure), sum(c["cpu"] for c in pure))
    return {"overstated": weights,
            "drops": {label: (hits, droppable, cpu)
                      for label, (hits, _, cpu) in drops.items()}}


def read_backend_rows(paths):
    """``(config, rows)`` of shard files written with one configuration."""
    config, rows = None, {}
    for path in paths:
        with open(path, encoding="utf-8") as fh:
            lines = fh.read().splitlines()
        if not lines:
            raise ValueError("%s is empty" % path)
        header = json.loads(lines[0])["config"]
        if config is not None and header != config:
            raise ValueError("%s was measured with another configuration" % path)
        config = header
        for line in lines[1:]:
            row = json.loads(line)
            key = (row["parent"], row["neighbour"])
            if key in rows:
                raise ValueError("%s repeats neighbour %d of %s"
                                 % (path, row["neighbour"], row["parent"]))
            rows[key] = row
    return config, list(rows.values())


def run_backend_calibration(board_dir, dem, output, *, parents=60, per_parent=3,
                            pure_per_parent=1, seed=0, shard=(0, 1)):
    """Measure one shard of the sampled parents, appending rows to ``output``."""
    config = {"board": os.path.abspath(board_dir), "parents": parents,
              "per_parent": per_parent, "pure_per_parent": pure_per_parent,
              "seed": seed, "backend": getattr(dem, "name", "backend")}
    done = set()
    if os.path.exists(output) and os.path.getsize(output):
        found, rows = read_backend_rows([output])
        if found != config:
            raise ValueError("%s holds another configuration" % output)
        done = {(r["parent"], r["neighbour"]) for r in rows}
    else:
        with open(output, "w", encoding="utf-8") as fh:
            fh.write(json.dumps({"config": config}) + "\n")
    board = board_entries(board_dir)
    for pi, parent in enumerate(sample_parents(board_dir, parents)):
        if pi % shard[1] != shard[0]:
            continue
        for ci, state in enumerate(candidate_states(parent, per_parent)):
            if (parent["slug"], ci) in done:
                continue
            row = measure_backends(
                state, reach_threshold(state.n(), state.k(), state.w(), board),
                dem=dem, seed=seed + (pi * 1000 + ci) * 17,
                pure=ci < pure_per_parent)
            with open(output, "a", encoding="utf-8") as fh:
                fh.write(json.dumps({"parent": parent["slug"], "neighbour": ci,
                                     **row}) + "\n")


def _print_backend_summary(rows):
    """Print each band's rates, then again on the neighbours pure ran on."""
    for band in sorted({r["band"] for r in rows}):
        every = [r for r in rows if r["band"] == band]
        paired = [r for r in every if "pure" in r["sectors"]["X"]]
        for name, subset in (("all", every), ("pure subset", paired)):
            print("%s, %s: %d neighbours of %d parents" % (
                band, name, len(subset), len({r["parent"] for r in subset})))
            for measure, table in summarize_backends(subset).items():
                for label, (count, total, cpu) in table.items():
                    if name == "all" and label == "pure":
                        continue
                    print("  %-10s %-12s %3d/%-3d cpu %.1fs"
                          % (measure, label, count, total, cpu))


def _shard(text):
    try:
        index, count = (int(part) for part in text.split("/"))
    except ValueError:
        raise argparse.ArgumentTypeError("a shard is i/N")
    if not 0 <= index < count:
        raise argparse.ArgumentTypeError("a shard i/N needs 0 <= i < N")
    return index, count


def run_calibration(board_dir, *, backend=None, parents=36, per_parent=5,
                    reference_trials=100000, seed=0):
    board = board_entries(board_dir)
    rows = []
    started = time.perf_counter()
    for pi, parent in enumerate(sample_parents(board_dir, parents)):
        for ci, state in enumerate(candidate_states(parent, per_parent)):
            n, k, w = state.n(), state.k(), state.w()
            d_star = reach_threshold(n, k, w, board)
            base_seed = seed + (pi * 1000 + ci) * 17
            for si, side in enumerate(("X", "Z")):
                measured = measure_sector(
                    state, side, backend=backend,
                    schedule_trials=screening_trials(n, d_star),
                    confirm_trials=screening_trials(n, d_star, base=2000, cap=20000),
                    reference_trials=reference_trials, seed=base_seed + si)
                rows.append({"n": n, "k": k, "w": w, "d_star": d_star,
                             "band": _band(n), "side": side, **measured})
    bands = {}
    for band in sorted({r["band"] for r in rows}):
        subset = [r for r in rows if r["band"] == band]
        entry = {"sectors": len(subset)}
        for label in ("schedule", "confirm"):
            judged = [r for r in subset if r["weights"]["reference"] is not None]
            entry[label] = {
                "judged": len(judged),
                "overstated": sum(r["overstated"][label] for r in judged),
                "rate": (sum(r["overstated"][label] for r in judged) / len(judged)
                         if judged else None),
            }
        bands[band] = entry
    return {"board": board_dir, "parents": parents, "per_parent": per_parent,
            "reference_trials": reference_trials, "seconds": round(time.perf_counter() - started, 1),
            "sectors": len(rows), "bands": bands, "rows": rows}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--board", help="path to a codes/ directory")
    parser.add_argument("--gate", default=None,
                        help="qldpc-challenge checkout: use its gf2_fast DEM backend "
                             "for every measurement")
    parser.add_argument("--parents", type=int, default=36)
    parser.add_argument("--per-parent", type=int, default=5)
    parser.add_argument("--reference-trials", type=int, default=100000)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--output", default="-")
    parser.add_argument("--compare-backends", action="store_true",
                        help="compare the backend's depths with the pure "
                             "sampler's (requires --gate and an --output file)")
    parser.add_argument("--pure-per-parent", type=int, default=1,
                        help="neighbours per parent the pure sampler also runs on")
    parser.add_argument("--threads", type=int, default=8,
                        help="backend threads for --compare-backends")
    parser.add_argument("--shard", type=_shard, default=(0, 1),
                        help="i/N slice of the parents for --compare-backends")
    parser.add_argument("--summarize", nargs="+", metavar="FILE",
                        help="merge --compare-backends shards and print rates")
    args = parser.parse_args(argv)

    if args.summarize:
        _config, rows = read_backend_rows(args.summarize)
        _print_backend_summary(rows)
        return 0
    if args.board is None:
        parser.error("--board is required")
    if args.compare_backends:
        if args.gate is None or args.output == "-":
            parser.error("--compare-backends requires --gate and an --output file")
        from machine.challenge_gate import challenge_witness_backend
        run_backend_calibration(
            args.board, challenge_witness_backend(args.gate, threads=args.threads),
            args.output, parents=args.parents, per_parent=args.per_parent,
            pure_per_parent=args.pure_per_parent, seed=args.seed, shard=args.shard)
        _print_backend_summary(read_backend_rows([args.output])[1])
        return 0
    backend = None
    if args.gate:
        from machine.challenge_gate import challenge_witness_backend
        backend = challenge_witness_backend(args.gate)
    result = run_calibration(
        args.board, backend=backend, parents=args.parents,
        per_parent=args.per_parent, reference_trials=args.reference_trials,
        seed=args.seed)
    text = json.dumps(result, indent=1, default=str)
    if args.output == "-":
        print(text)
    else:
        with open(args.output, "w", encoding="utf-8") as fh:
            fh.write(text + "\n")
    for band, entry in sorted(result["bands"].items()):
        print("%s: sectors=%d schedule_overstated=%s confirm_overstated=%s"
              % (band, entry["sectors"],
                 entry["schedule"]["rate"], entry["confirm"]["rate"]), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
