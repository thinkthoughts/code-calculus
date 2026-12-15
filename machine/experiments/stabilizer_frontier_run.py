"""Run a stabilizer-sort (line ``stdStab-1``) frontier campaign.

    python3 machine/experiments/stabilizer_frontier_run.py --rounds 8 \\
        [--board PATH/TO/codes] [--gate PATH/TO/qldpc-challenge] \\
        [--random-seeds 12 --random-n 5:7] [--css-crossing] [--report out.json]

Seeds: the five-qubit code, ``--random-seeds`` random stabilizer-sort states
(`symplectic_calculus.random_stabilizer_state`, seeded by ``--seed``) on
``--random-n`` qubits, and ``--stabilizer-parents`` (stabilizer board slugs,
ingested by `SymplecticState.from_challenge` with a ledger whose upper
endpoint is the entry's validated Pauli witness and whose lower endpoint is
0). With ``--css-crossing`` the CSS seeds [[4,2,2]] and the doubled
five-qubit code (and ``--css-parents``, CSS board slugs) are added, so the
campaign crosses to the stabilizer sort by `X-SYMPLECTIC-HALVE` along
halving data from `machine.halving_data` and returns by
`X-SYMPLECTIC-DOUBLE`; the unary CSS source then works on the CSS children.

Stages: witness search (Pauli search on the stabilizer sort,
`machine.pauli_search`), confirmation (``--confirm``), and with ``--gate``
the challenge's own verifier (a stabilizer find is written as a
``code_type: "stabilizer"`` entry, a CSS find as a CSS entry). With
``--board`` the stabilizer finds are judged against the stabilizer
leaderboard and CSS finds against the CSS one; without it the board is the
five-qubit entry alone (so the run exercises the ladder, not the board).

``--exact-max-n`` (default 10) annotates each find of at most that many
qubits with its exact distance from the exhaustive oracles
(`symplectic_conformance_harness.pauli_distance`, `machine.oracle`) and
checks it lies in the find's transported interval. Agreement with the
oracle is a test of the search, never a lower-bound claim. The report is
search output: a promising candidate is a prediction for the challenge's
own checks, not a result.
"""

import argparse
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
MACHINE = os.path.dirname(HERE)
ROOT = os.path.dirname(MACHINE)
for path in (ROOT, HERE):
    if path not in sys.path:
        sys.path.insert(0, path)

from machine import symplectic_calculus as sc  # noqa: E402
from machine.board import board_entries, stabilizer_board_entries  # noqa: E402
from machine.challenge_gate import challenge_gate_verifier  # noqa: E402
from machine.discovery_sources import UnarySource  # noqa: E402
from machine.frontier_search import FrontierSearch  # noqa: E402
from machine.intervals import DistanceLedger, Interval  # noqa: E402
from machine.oracle import exact_distances  # noqa: E402
from machine.stabilizer_source import StabilizerSource  # noqa: E402
from machine.state import CodeState, Row  # noqa: E402
from machine.verification_ladder import scaled_confirm  # noqa: E402
import symplectic_conformance_harness as harness  # noqa: E402

FIVE_QUBIT_POINT = (5, 1, 3, 4)


def five_qubit():
    return sc.SymplecticState(
        (0, 1, 2, 3, 4),
        (sc.SymplecticRow("a1", (0, 3), (1, 2)), sc.SymplecticRow("a2", (1, 4), (2, 3)),
         sc.SymplecticRow("a3", (0, 2), (3, 4)), sc.SymplecticRow("a4", (1, 3), (0, 4))))


def css_422():
    return CodeState((0, 1, 2, 3),
                     (Row("a1", "X", (0, 1, 2, 3)), Row("a2", "Z", (0, 1, 2, 3))),
                     frozenset(("a1", "a2")))


def stabilizer_seeds(args):
    seeds = [{"state": five_qubit(), "ledger": sc.SymplecticLedger(Interval(0, None)),
              "label": "five-qubit"}]
    rng = random.Random(args.seed)
    lo, _, hi = args.random_n.partition(":")
    lo, hi = int(lo), int(hi or lo)
    for index in range(args.random_seeds):
        n = rng.randint(lo, hi)
        state = sc.random_stabilizer_state(rng, range(n), rows=n - rng.randint(1, 2))
        seeds.append({"state": state, "ledger": sc.SymplecticLedger(Interval(0, None)),
                      "label": "random-%d" % index})
    for slug in filter(None, args.stabilizer_parents.split(",")):
        with open(os.path.join(args.board, slug + ".json")) as fh:
            document = json.load(fh)
        state = sc.SymplecticState.from_challenge(document)
        seeds.append({"state": state,
                      "ledger": sc.SymplecticLedger.from_challenge(state, document),
                      "label": slug})
    return seeds


def css_seeds(args):
    five = five_qubit()
    seeds = [{"state": css_422(), "ledger": DistanceLedger.for_constructed(css_422()),
              "label": "css-4-2-2"},
             {"state": five.double(),
              "ledger": sc.SymplecticLedger(Interval(0, None)).double(five, five.double()),
              "label": "doubled-five-qubit"}]
    for slug in filter(None, args.css_parents.split(",")):
        with open(os.path.join(args.board, slug + ".json")) as fh:
            document = json.load(fh)
        state = CodeState.from_challenge(document)
        seeds.append({"state": state, "ledger": DistanceLedger.from_challenge(state, document),
                      "label": slug})
    return seeds


def exact_check(find, state, ledger):
    """The exact distance of a small find and whether its transported
    interval contains it (a test of the search, not a bound)."""
    if hasattr(state, "sector_rows"):
        exact = exact_distances(state)["d"]
    else:
        exact, _ = harness.pauli_distance(state)
    lower = ledger.full.lower or 0
    contained = (exact is None and ledger.full.upper is None) or (
        exact is not None and lower <= exact
        and (ledger.full.upper is None or exact <= ledger.full.upper))
    return {"exact_d": exact, "interval_contains_exact": contained,
            "d_upper_is_exact": exact is not None and find["d"] == exact}


def run(args):
    seeds = stabilizer_seeds(args)
    families = {"C-DELETE-CHECK": True,
                "C-ADD-CHECK": {"max_weight": args.add_max_weight, "budget": args.add_budget},
                "X-SYMPLECTIC-DOUBLE": True}
    sources = []
    if args.css_crossing:
        seeds += css_seeds(args)
        families["X-SYMPLECTIC-HALVE"] = {"budget": args.halving_budget}
        sources.append(UnarySource(max_n=args.unary_max_n))
    sources.insert(0, StabilizerSource(families, halve=sc.halve_with_ledger,
                                       max_n=args.stabilizer_max_n))
    if args.board:
        board = board_entries(args.board)
        stabilizer_board = stabilizer_board_entries(args.board)
    else:
        board, stabilizer_board = [FIVE_QUBIT_POINT], [FIVE_QUBIT_POINT]
    search = FrontierSearch(
        board, sources, parents=seeds, beam=args.beam, seed=args.seed,
        stabilizer_board=stabilizer_board, lineage=True, patience=args.patience,
        confirm=scaled_confirm() if args.confirm == "scaled" else None,
        verifier=challenge_gate_verifier(args.gate) if args.gate else None)
    # Keep every evaluated candidate's state and ledger for the exact check.
    evaluated = {}
    evaluate = search.evaluate

    def keep(candidate, deadline=None):
        status = evaluate(candidate, deadline=deadline)
        evaluated[id(candidate)] = candidate
        return status

    search.evaluate = keep
    report = search.run(rounds=args.rounds, per_round=args.per_round)
    for entry, candidate in zip(report["promising"], search.found):
        if candidate["state"].n() <= args.exact_max_n:
            entry["exact"] = exact_check(entry, candidate["state"], candidate["ledger"])
    checked = [c for c in evaluated.values()
               if c.get("point") is not None and c["state"].n() <= args.exact_max_n]
    report["exact_check"] = {
        "evaluated_with_d": len(checked),
        "interval_violations": sum(
            1 for c in checked if not exact_check(
                {"d": c["point"][2]}, c["state"], c["ledger"])["interval_contains_exact"]),
        "note": ("exhaustive-oracle distances on candidates of at most %d qubits; "
                 "agreement is a test of the search, never a lower bound"
                 % args.exact_max_n),
    }
    report["seeds"] = [{"label": s["label"], "n": s["state"].n(), "k": s["state"].k(),
                        "w": s["state"].w(),
                        "sort": "CSS" if hasattr(s["state"], "sector_rows") else "stabilizer"}
                       for s in seeds]
    report["git_commit"] = harness._git_commit()
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--board", default=None, help="directory of board entries")
    parser.add_argument("--gate", default=None, help="qldpc-challenge checkout")
    parser.add_argument("--rounds", type=int, default=8)
    parser.add_argument("--per-round", type=int, default=16)
    parser.add_argument("--beam", type=int, default=8)
    parser.add_argument("--patience", type=int, default=4)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--random-seeds", type=int, default=8)
    parser.add_argument("--random-n", default="5:7")
    parser.add_argument("--stabilizer-parents", default="",
                        help="comma-separated stabilizer board slugs (needs --board)")
    parser.add_argument("--css-parents", default="",
                        help="comma-separated CSS board slugs (needs --board)")
    parser.add_argument("--css-crossing", action="store_true")
    parser.add_argument("--add-max-weight", type=int, default=2)
    parser.add_argument("--add-budget", type=int, default=32)
    parser.add_argument("--halving-budget", type=int, default=2048)
    parser.add_argument("--stabilizer-max-n", type=int, default=64)
    parser.add_argument("--unary-max-n", type=int, default=64)
    parser.add_argument("--confirm", choices=("flat", "scaled"), default="flat")
    parser.add_argument("--exact-max-n", type=int, default=10)
    parser.add_argument("--report", default=None)
    args = parser.parse_args(argv)
    if (args.stabilizer_parents or args.css_parents) and not args.board:
        parser.error("--stabilizer-parents and --css-parents need --board")
    report = run(args)
    text = json.dumps(report, indent=1, default=str)
    if args.report:
        with open(args.report, "w") as fh:
            fh.write(text + "\n")
    summary = {"promising": [(p["n"], p["k"], p["d"], p["w"], p.get("sort", "CSS"))
                             for p in report["promising"]],
               "exact_check": report["exact_check"]}
    print(json.dumps(summary, indent=1))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
