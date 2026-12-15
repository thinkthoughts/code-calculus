"""Classify the 'not an abelian orbit' parent-rebuild skip bucket.

`load_parents` skips entries whose construction text names no supports
and whose checks are not an abelian orbit system. This experiment
splits that bucket by (a) whether the checks have two-block form at all
in the entry's qubit ordering (HZ halves are the transposes of the HX
halves, as row spaces), and (b) whether a nonabelian group presentation
(dihedral/dicyclic/metacyclic/affine candidate tables) fits from the
checks: closure of the first X row under the candidate's left
translations, supports read off an anchor row, verified by rebuilding
and comparing row spaces.

    python3 machine/experiments/parent_rebuild_classification.py \
        --board /path/to/qldpc-challenge/codes --output result.json

Measurement only: classification counts are search-scope facts, and a
fit is accepted only when the rebuilt presentation reproduces the
entry's row spaces.
"""

import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))

from machine.board import board_items, entry_axes  # noqa: E402
from machine.neighbourhood_source import (  # noqa: E402
    TWO_BLOCK_FAMILIES,
    _rank,
    _same_rowspace,
    build_presentation,
    detect_nonabelian_presentation,
    frontier_entries,
    rebuild_parent,
)
from machine.state import Malformed, NoDerivation, support_mask  # noqa: E402

BUCKET_REASON = "no supports in construction text, checks not an abelian orbit"


def _halves(rows, ell):
    low = (1 << ell) - 1
    return ([m & low for m in rows], [m >> ell for m in rows])


def _colspace(halves):
    if not halves:
        return []
    ell = max(v.bit_length() for v in halves)
    return [sum(((row >> j) & 1) << r for r, row in enumerate(halves))
            for j in range(ell)]


def _same_space(a, b):
    return _rank(a) == _rank(b) == _rank(list(a) + list(b))


def two_block_form(entry):
    """Whether HX=[A|B], HZ=[B^T|A^T] as row spaces, in this ordering."""
    n = entry.get("n")
    checks = entry.get("checks") or {}
    xs, zs = checks.get("X") or [], checks.get("Z") or []
    if not isinstance(n, int) or n % 2 or not xs or not zs:
        return False
    ell = n // 2
    am, bm = _halves([support_mask(s) for s in xs], ell)
    cm, dm = _halves([support_mask(s) for s in zs], ell)
    if any(not v for v in am + bm + cm + dm):
        return False
    return _same_space(cm, _colspace(bm)) and _same_space(dm, _colspace(am))


def fit_presentation(entry):
    """A verified presentation fitting ``entry``, or ``None`` (delegates
    to `neighbourhood_source.detect_nonabelian_presentation`)."""
    axes = entry_axes(entry)
    if axes is None:
        return None
    n, k, _d, w = axes
    for pres in detect_nonabelian_presentation(entry, use_gap=True):
        try:
            state = build_presentation(pres)
        except (Malformed, NoDerivation):
            continue
        if (state.n(), state.k(), state.w()) == (n, k, w) \
                and _same_rowspace(state, entry):
            return {"family": pres["family"], "group": pres["group"]}
    return None


def classify_board(board_dir, *, use_gap=True):
    items = frontier_entries(board_items(board_dir))
    form_count = fit_count = 0
    fits = {}
    bucket = []
    started = time.perf_counter()
    for slug, entry in items:
        family = entry.get("family") or "unknown"
        if family not in TWO_BLOCK_FAMILIES:
            continue
        if not isinstance(entry, dict) or entry.get("code_type") == "stabilizer":
            continue
        try:
            parent, reason = rebuild_parent(entry, slug, use_gap=use_gap)
        except (Malformed, NoDerivation, ValueError, KeyError, TypeError):
            continue
        if parent is not None or reason != BUCKET_REASON:
            continue
        bucket.append(slug)
        if two_block_form(entry):
            form_count += 1
            fitted = fit_presentation(entry)
            if fitted is not None:
                fit_count += 1
                fits[fitted["family"]] = fits.get(fitted["family"], 0) + 1
    return {"bucket": len(bucket), "two_block_form": form_count,
            "fitted": fit_count, "fit_families": fits,
            "seconds": round(time.perf_counter() - started, 1),
            "bucket_slugs": bucket}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--board", required=True, help="path to a codes/ directory")
    parser.add_argument("--output", default="-")
    parser.add_argument("--no-gap", action="store_true",
                        help="rebuild parents without GAP tables (smaller bucket)")
    args = parser.parse_args(argv)
    result = classify_board(args.board, use_gap=not args.no_gap)
    text = json.dumps(result, indent=1, default=str)
    if args.output == "-":
        print(text)
    else:
        with open(args.output, "w", encoding="utf-8") as fh:
            fh.write(text + "\n")
    print("bucket=%d two_block_form=%d fitted=%d families=%s"
          % (result["bucket"], result["two_block_form"], result["fitted"],
             result["fit_families"]), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
