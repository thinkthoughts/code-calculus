"""Run the frontier search against a qldpc-challenge board.

The board is a directory of qldpc-challenge entry files (``codes/`` in a
checkout of that repository):

    python3 machine/experiments/frontier_search_run.py --board PATH/TO/codes --rounds 20

Sources (``--sources``): constructor samplers at ``--sizes``
(`machine.constructor_samplers`); ``factor``, `A-PRODUCT` and `A-CONCAT` on
the CSS board entries with at most ``--factor-max-n`` qubits; ``unary``,
unary moves on ``--parents`` (board slugs) and on whatever the search
keeps.  ``--gate`` names a qldpc-challenge checkout whose verifier checks
every promising candidate. ``--accelerated-prune`` injects the checkout's
gf2_fast accelerator as the witness backend for the neighbourhood prune
and the search/confirm stages (opt-in; the built-in sampler is the
default). ``--confirm scaled`` makes the
confirmation search grow with ``n`` and the board threshold, and
``--deep-trials N`` adds a deep check after the gate (the checkout's
``verify/heuristic_certify.py``), run on each find as it appears or, with
``--deep-mode deferred``, on the finds left at the end. The report
lists per-source yield and the promising candidates, whose ``d`` is a witness
upper bound unless a verifier answered: a promising candidate is a
prediction, to be staged through `machine/staging.py` and checked by the
challenge's own verifier before any submission.
"""

import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))

from machine.board import board_entries  # noqa: E402
from machine.candidate_store import CandidateStore  # noqa: E402
from machine.challenge_gate import (  # noqa: E402
    board_limits_from_checkout,
    challenge_deep_verifier,
    challenge_gate_verifier,
    challenge_witness_backend,
)
from machine.composite_sources import (  # noqa: E402
    CliffordImageSource,
    GlueSource,
    PullbackSource,
    PushoutSource,
    QuotientSource,
)
from machine.constructor_samplers import SAMPLERS, ConstructorSource  # noqa: E402
from machine.designed_samplers import (  # noqa: E402
    DESIGNED,
    TwoBlockLiftSource,
    designed_source,
)
from machine.discovery_sources import FactorSource, UnarySource  # noqa: E402
from machine.frontier_search import FrontierSearch  # noqa: E402
from machine.intervals import DistanceLedger  # noqa: E402
from machine.neighbourhood_source import NEIGHBOURHOOD, neighbourhood_source  # noqa: E402
from machine.search_lower_bounds import PoolSeeds  # noqa: E402
from machine.search_targets import TargetSet  # noqa: E402
from machine.state import CodeState, Malformed  # noqa: E402
from machine.verification_ladder import DEEP_MODES  # noqa: E402
from machine.yield_allocation import ALLOCATIONS, make_allocation  # noqa: E402


def _load_css(directory, slug, pool=None):
    """A seed entry: from the parent pool when it has the slug (its ledger
    then holds the record's certified lower bound), else from the board
    entry file, whose ledger has no lower endpoint."""
    entry = pool.load(slug) if pool is not None else None
    if entry is not None:
        return entry
    with open(os.path.join(directory, slug + ".json")) as fh:
        doc = json.load(fh)
    state = CodeState.from_challenge(doc)
    return {"state": state, "ledger": DistanceLedger.from_challenge(state, doc),
            "label": slug}


def _small_factors(directory, max_n, limit, pool=None):
    out = []
    for name in sorted(os.listdir(directory)):
        if not name.endswith(".json"):
            continue
        slug = name[:-5]
        try:
            if int(slug.split("-")[0]) > max_n:
                continue
            out.append(_load_css(directory, slug, pool))
        except (ValueError, Malformed, OSError, KeyError):
            continue
        if len(out) >= limit:
            break
    return out


COMPOSITE = ("A-QUOTIENT", "L-CLIFFORD-IMAGE", "A-PULLBACK", "A-PUSHOUT", "E-GLUE")

# The default sources: those that kept candidates, or that are standard qLDPC
# families, on the board as of 2026-12-04. The others (A-PULLBACK,
# L-MAPPING-CONE, PP-SCALE, L-MONOMIAL, L-NESTED-CSS, L-BOOTSTRAP, L-SHEAF,
# L-BRUHAT, L-CLIFFORD-IMAGE) produced no admissible code worth keeping; they
# run by name, or with --sources all.
RECOMMENDED = ("factor", "unary", "A-QUOTIENT", "L-GROUP-ALGEBRA",
               "L-PAIR-PARTITION", "A-PUSHOUT", "L-HGP", "L-LIFTED", "L-BALANCED",
               "L-TANNER", "L-TILE", "E-GLUE")


def _stabilizer_entries(directory):
    out = []
    for name in sorted(os.listdir(directory)):
        if not name.endswith(".json"):
            continue
        try:
            with open(os.path.join(directory, name)) as fh:
                doc = json.load(fh)
        except (OSError, ValueError):
            continue
        if doc.get("code_type") == "stabilizer":
            out.append(doc)
    return out


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--board", required=True, help="directory of board entries")
    parser.add_argument("--rounds", type=int, default=20)
    parser.add_argument("--per-round", type=int, default=12)
    parser.add_argument("--sizes", default="40:200:2",
                        help="two-block lengths as start:stop:step")
    parser.add_argument("--factor-max-n", type=int, default=12)
    parser.add_argument("--factor-limit", type=int, default=30)
    parser.add_argument("--product-max-n", type=int, default=300)
    parser.add_argument("--parents", default="", help="comma-separated board slugs")
    parser.add_argument("--unary-max-n", type=int, default=150)
    parser.add_argument("--beam", type=int, default=8)
    parser.add_argument("--patience", type=int, default=4)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--gate", default=None,
                        help="a qldpc-challenge checkout: run its verify/qldpc_verify.py "
                             "on every promising candidate")
    parser.add_argument("--sources", default=",".join(RECOMMENDED),
                        help="comma-separated sources: factor, unary, %s, all, "
                             "constructor IDs with a sampler (%s), designed samplers (%s), "
                             "%s, or board neighbourhoods (%s)"
                             % (", ".join(COMPOSITE), ", ".join(SAMPLERS),
                                ", ".join(DESIGNED), TwoBlockLiftSource.name,
                                ", ".join(NEIGHBOURHOOD)))
    parser.add_argument("--neighbourhood-presentations", default=None,
                        help="comma-separated presentation families to keep for the "
                             "board neighbourhood sources (cyclic, bivariate-bicycle, "
                             "abelian, smallgroup, metacyclic, affine; default: all). "
                             "Cyclic-presentation parents yield ~nothing in measured "
                             "runs, so a filtered run spends its rounds elsewhere")
    parser.add_argument("--neighbourhood-parent-order", choices=("yield",), default=None,
                        help="visit board neighbourhood parents by expected yield "
                             "(presentation family priority, then descending parent k) "
                             "instead of load order; default: load order")
    parser.add_argument("--allocation", choices=ALLOCATIONS, default="source-ucb",
                        help="source-ucb: UCB1 per source on screen yield (default); "
                             "yield: bandit over (source, move, parent family) arms "
                             "rewarded by gate passes that advance the board "
                             "(with --deep-trials: by the deepest stage)")
    parser.add_argument("--confirm", choices=("flat", "scaled"), default="flat",
                        help="flat: the fixed confirmation search (default); scaled: "
                             "trials grow with n and the board threshold, capped at "
                             "20,000 (saturated near n=250, d*=24); at large n add "
                             "--deep-trials, the cap is where the deep check takes over")
    parser.add_argument("--deep-trials", type=int, default=0,
                        help="with --gate: deep-check every find with this many trials "
                             "of the checkout's verify/heuristic_certify.py (0: off); "
                             "with --allocation yield the reward then defaults to the "
                             "deepest stage")
    parser.add_argument("--deep-engine", choices=("ris", "accelerated"), default="ris",
                        help="ris: the checkout's heuristic_certify.py with --deep-trials "
                             "pure-Python trials (default); accelerated: its heuristic_distance "
                             "estimate with --deep-trials as the gf2_fast accelerator's budget "
                             "(the search `submit` runs; needs `make fast` in the checkout)")
    parser.add_argument("--accelerated-prune", action="store_true",
                        help="with --gate: run the neighbourhood prune and the search/"
                             "confirm witness searches on the checkout's gf2_fast "
                             "accelerator (in-process, injected backend; needs "
                             "`make fast` loadable by this interpreter). Off by "
                             "default: the built-in sampler and its stream")
    parser.add_argument("--deep-mode", choices=DEEP_MODES, default="inline",
                        help="inline: deep-check each find as it appears (default); "
                             "deferred: deep-check the finds left after the last round")
    parser.add_argument("--seconds", type=float, default=None,
                        help="stop after this much time (read between rounds)")
    parser.add_argument("--round-seconds", type=float, default=None,
                        help="cap one round's proposal, for sources that take a "
                             "deadline (the board neighbourhoods)")
    parser.add_argument("--checkpoint", default=None,
                        help="a file rewritten every round; when it exists the run "
                             "continues from it automatically (see --fresh), and "
                             "--rounds is the total across resumes. The file is a "
                             "pickle: only load a checkpoint this machine wrote")
    parser.add_argument("--fresh", action="store_true",
                        help="with --checkpoint: start over instead of continuing")
    parser.add_argument("--rebind", action="store_true",
                        help="with --checkpoint: resume even though the board moved "
                             "since the checkpoint (positions remapped by parent "
                             "identity, finds dominated by the new board dropped)")
    parser.add_argument("--store", default=None,
                        help="a JSON-lines file every evaluated candidate is appended to")
    parser.add_argument("--skip-stored", action="store_true",
                        help="with --store: count what an earlier run stored as duplicate")
    parser.add_argument("--parent-pool", default=None,
                        help="a parent-pool manifest: seed parents and factors found "
                             "in it carry its certified lower bound as a supplied input "
                             "(tier exact or lower_bounded); the rest load from --board")
    parser.add_argument("--constructor-cells", action="store_true",
                        help="constructor samplers read the cells the repository can "
                             "compute (L-HGP), so their candidates carry a conditional "
                             "lower endpoint")
    parser.add_argument("--glue-lower-bounds", action="store_true",
                        help="E-GLUE children carry the minimum of their factors' lower "
                             "endpoints, derived as C-DIRECT-SUM then C-ADD-CHECK per "
                             "seam check (no seam certificate; nonzero only for factors "
                             "seeded from --parent-pool)")
    parser.add_argument("--target", action="append", default=[],
                        help="a board cell to aim at, e.g. 'n=240:320,k>=4,w<=8,d>=26' "
                             "(repeatable): candidates outside every target are not "
                             "searched, and sources that can aim do")
    parser.add_argument("--lineage", action="store_true",
                        help="record each candidate's chain of moves from its root")
    parser.add_argument("--max-depth", type=int, default=None,
                        help="with --lineage: do not search candidates more moves deep")
    parser.add_argument("--adopt-finds", action="store_true",
                        help="the board neighbourhoods take their own promising finds as "
                             "parents (two-move and deeper neighbours)")
    parser.add_argument("--grow-factors", type=int, default=0, metavar="MAX_N",
                        help="the factor library takes in promising finds of at most "
                             "MAX_N qubits (0: off)")
    parser.add_argument("--output", default="-")
    args = parser.parse_args(argv)
    if args.max_depth is not None and not args.lineage:
        parser.error("--max-depth needs --lineage")

    board = board_entries(args.board)
    start, stop, step = (int(x) for x in args.sizes.split(":"))
    sizes = range(start, stop, step)
    names = [part.strip() for part in args.sources.split(",") if part.strip()]
    if names == ["all"]:
        names = ["factor", "unary", *COMPOSITE, *SAMPLERS, *DESIGNED, TwoBlockLiftSource.name]
    pool = PoolSeeds(args.parent_pool) if args.parent_pool else None
    witness_backend = None
    if args.accelerated_prune:
        if not args.gate:
            parser.error("--accelerated-prune needs --gate (the checkout whose gf2_fast runs)")
        try:
            witness_backend = challenge_witness_backend(args.gate)
        except (FileNotFoundError, Malformed) as exc:
            parser.error("--accelerated-prune: %s" % (exc,))
    cells = {"read_cells": True} if args.constructor_cells else {}
    factors = _small_factors(args.board, args.factor_max_n, args.factor_limit, pool)
    sources = []
    for name in names:
        if name == "factor":
            sources.append(FactorSource(factors, board, max_n=args.product_max_n,
                                        grow=bool(args.grow_factors),
                                        grow_max_n=args.grow_factors or 24))
        elif name == "unary":
            sources.append(UnarySource(max_n=args.unary_max_n))
        elif name == "A-QUOTIENT":
            sources.append(QuotientSource())
        elif name == "L-CLIFFORD-IMAGE":
            sources.append(CliffordImageSource(_stabilizer_entries(args.board)))
        elif name == "A-PULLBACK":
            sources.append(PullbackSource(factors, max_n=args.product_max_n))
        elif name == "A-PUSHOUT":
            sources.append(PushoutSource(factors, max_n=args.product_max_n))
        elif name == "E-GLUE":
            sources.append(GlueSource(factors, max_n=args.product_max_n,
                                       carry_lower=args.glue_lower_bounds))
        elif name in DESIGNED:
            sources.append(designed_source(name, sizes, board, **cells))
        elif name == TwoBlockLiftSource.name:
            sources.append(TwoBlockLiftSource())
        elif name in NEIGHBOURHOOD:
            sources.append(neighbourhood_source(
                name, args.board, board, adopt_finds=args.adopt_finds,
                presentation_families=(
                    {s.strip() for s in args.neighbourhood_presentations.split(",") if s.strip()}
                    if args.neighbourhood_presentations else None),
                parent_order=args.neighbourhood_parent_order,
                witness_backend=witness_backend))
        else:
            sources.append(ConstructorSource(name, sizes, board, **cells))
    verifier = challenge_gate_verifier(args.gate) if args.gate else None
    limits = board_limits_from_checkout(args.gate) if args.gate else None
    if args.deep_trials and not args.gate:
        parser.error("--deep-trials needs --gate (the checkout to run)")
    ladder = {"confirm": "scaled"} if args.confirm == "scaled" else {}
    reward = {}
    if args.deep_trials:
        ladder.update(deep_mode=args.deep_mode, deep_verifier=challenge_deep_verifier(
            args.gate, trials=args.deep_trials, seed=args.seed, engine=args.deep_engine))
        reward["reward"] = "deepest"
    parents = [_load_css(args.board, slug, pool)
               for slug in args.parents.split(",") if slug]
    if args.skip_stored and not args.store:
        parser.error("--skip-stored needs --store")
    store = CandidateStore(args.store, run="seed-%d" % args.seed) if args.store else None
    search = FrontierSearch(board, sources, parents=parents, beam=args.beam,
                            patience=args.patience, seed=args.seed, verifier=verifier,
                            witness_backend=witness_backend,
                            board_limits=limits,
                            allocation=make_allocation(args.allocation, **reward),
                            store=store, skip_stored=args.skip_stored,
                            targets=TargetSet(args.target) if args.target else None,
                            lineage=args.lineage, max_depth=args.max_depth,
                            **ladder)
    started = time.perf_counter()
    log, resumed = [], None
    if args.checkpoint and os.path.exists(args.checkpoint) and not args.fresh:
        resumed = search.resume(args.checkpoint, rebind=args.rebind)
        log = resumed["log"]
        if resumed.get("rebound"):
            print("rebound checkpoint %s across a moved board: %s"
                  % (args.checkpoint, resumed["rebound"]), file=sys.stderr)
        if len(log) >= args.rounds:
            print("checkpoint %s already holds %d rounds; --rounds %d is the total "
                  "across resumes, so this run ran 0 rounds"
                  % (args.checkpoint, len(log), args.rounds), file=sys.stderr)
    report = search.run(rounds=max(0, args.rounds - len(log)), per_round=args.per_round,
                        seconds=args.seconds, round_seconds=args.round_seconds,
                        checkpoint=args.checkpoint, log=log)
    if resumed is not None:
        report["resumed"] = {"rounds": len(resumed["log"]),
                             "restarted_sources": resumed["restarted_sources"]}
    if args.deep_trials and args.deep_mode == "deferred":
        revisions = search.deep_check_pending()
        report = dict(search.report(report["rounds"]), deep_revisions=revisions,
                      **({"resumed": report["resumed"]} if "resumed" in report else {}))
        if args.checkpoint:
            search.save_checkpoint(args.checkpoint, report["rounds"])
    if pool is not None:
        report["seeding"] = pool.report()
        # Candidates searched without the lower endpoint a contradicted
        # input supplied (`contradicted_inputs` in the report names them).
        report["seeding"]["contradicted_inputs"] = len(search.contradicted_inputs)
        report["seeding"]["children_withdrawn"] = sum(
            entry["children_withdrawn"] for entry in search.contradicted_inputs.values())
    report["elapsed_seconds"] = round(time.perf_counter() - started, 2)
    report["board_entries"] = len(board)
    text = json.dumps(report, indent=1, default=str)
    if args.output == "-":
        print(text)
    else:
        with open(args.output, "w") as fh:
            fh.write(text + "\n")
    for name, stats in report["sources"].items():
        print("%-16s rounds=%d evaluated=%d promising=%d rejected=%d refuted=%d stopped=%s"
              % (name, stats["rounds"], stats["evaluated"], stats["promising"],
                 stats["rejected"], stats["refuted"], stats["stopped"]), file=sys.stderr)
        if stats["evaluated"] == 0:
            print("%-16s %s" % ("", _why_empty(stats)), file=sys.stderr)
        if stats.get("deep_checked"):
            print("%-16s deep_checked=%d lowered=%d refuted_on_deep_check=%d"
                  % ("", stats["deep_checked"], stats["lowered_on_deep_check"],
                     stats["refuted_on_deep_check"]), file=sys.stderr)
    return 0


def _why_empty(stats):
    """One line saying why a source evaluated no candidate."""
    parts = ["stop_reason=%s" % stats.get("stop_reason")]
    diagnostics = stats.get("diagnostics") or {}
    parts += ["%s=%s" % (key, value) for key, value in diagnostics.items() if value]
    if diagnostics.get("beam_empty") and not diagnostics.get("parents_considered"):
        parts.append("(no parents: seed with --parents or run with a source that "
                     "keeps states)")
    if diagnostics.get("checked") and diagnostics.get("checked") == diagnostics.get(
            "no_lc_image"):
        parts.append("(no checked entry is CSS after single-qubit Cliffords; the board "
                     "files such codes as CSS)")
    if stats.get("proposed") and not stats.get("evaluated"):
        screened = ("inadmissible", "disconnected", "duplicate", "refused")
        parts += ["%s=%d" % (key, stats[key]) for key in screened if stats.get(key)]
    return " ".join(parts)


if __name__ == "__main__":
    sys.exit(main())
