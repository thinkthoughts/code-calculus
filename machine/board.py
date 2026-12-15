"""Reading a qldpc-challenge board snapshot.

One parser for the planner (`machine/planner.py`) and the compositional pool
(`machine/compositional_pool.py`). Stabilizer entries are left out: they are
ranked on their own board and cannot dominate a CSS candidate.

Search control only: a board point orders and filters candidates and never
enters a ledger or a verdict.
"""

import json
import os
import re

from machine.state import Malformed

_SLUG = re.compile(r"^(\d+)-(\d+)-(\d+)(?:-.+)?$")


def board_items(board):
    """``(file stem or None, entry)`` pairs of a board snapshot.

    A snapshot is a list of entry dicts, a dict with ``entries`` or
    ``codes``, a dict from slug to entry, or a directory of entry JSON files,
    where an entry's slug is its file stem.
    """
    if board is None:
        return []
    if isinstance(board, (str, os.PathLike)):
        if not os.path.isdir(board):
            raise Malformed("board %r is not a directory of entries" % (board,))
        items = []
        for name in sorted(os.listdir(board)):
            if not name.endswith(".json"):
                continue
            try:
                with open(os.path.join(board, name)) as fh:
                    items.append((name[:-len(".json")], json.load(fh)))
            except (OSError, ValueError):
                continue
        return items
    if isinstance(board, dict):
        for key in ("entries", "codes"):
            if key in board:
                board = board[key]
                break
    if isinstance(board, dict):
        return list(board.items())
    return [(None, entry) for entry in board]


def entry_axes(entry):
    """The (n, k, d, w) of a CSS entry, or ``None``."""
    if not isinstance(entry, dict):
        return None
    # Stabilizer entries are ranked on their own board and cannot
    # dominate a CSS candidate (README.md, Challenge entries).
    if entry.get("code_type") == "stabilizer":
        return None
    n = entry.get("n")
    k = entry.get("k")
    d = None
    if isinstance(entry.get("distance"), dict):
        d = entry["distance"].get("d")
    if d is None:
        d = entry.get("d")
    w = entry.get("w")
    if w is None and isinstance(entry.get("checks"), dict):
        xs = entry["checks"].get("X", []) or []
        zs = entry["checks"].get("Z", []) or []
        weights = [len(s) for s in (xs + zs)]
        w = max(weights) if weights else None
    if n is None or k is None or d is None:
        return None
    if w is None:
        w = 10 ** 9
    return (int(n), int(k), int(d), int(w))


def board_entries(board):
    """Normalise a board snapshot into a list of (n, k, d, w) tuples."""
    return [axes for axes in (entry_axes(entry)
                              for _, entry in board_items(board))
            if axes is not None]


def stabilizer_entry_axes(entry):
    """The (n, k, d, w) of a stabilizer entry (``checks.S``), or ``None``.

    ``w`` is the Pauli weight of the heaviest generator, ``|X | Z|`` (a Y
    counted once), as the board measures a stabilizer entry."""
    if not isinstance(entry, dict) or entry.get("code_type") != "stabilizer":
        return None
    n, k = entry.get("n"), entry.get("k")
    d = entry["distance"].get("d") if isinstance(entry.get("distance"), dict) else None
    if n is None or k is None or d is None:
        return None
    generators = (entry.get("checks") or {}).get("S") or []
    weights = [len(set(g.get("X", [])) | set(g.get("Z", []))) for g in generators
               if isinstance(g, dict)]
    return (int(n), int(k), int(d), max(weights) if weights else 10 ** 9)


def stabilizer_board_entries(board):
    """The stabilizer leaderboard of a snapshot: ``(n, k, d, w)`` of each
    stabilizer entry. CSS entries are left out, as
    `board_entries` leaves out stabilizer ones."""
    return [axes for axes in (stabilizer_entry_axes(entry)
                              for _, entry in board_items(board))
            if axes is not None]


def point_dominated(point, board_entries):
    """Whether a board entry strictly dominates ``(n, k, d, w)``.

    Fewer or equal qubits, at least the logicals and distance, at most the
    check weight, and strictly better on one axis.  A point with an unknown
    axis is dominated by nothing.
    """
    n, k, d, w = point
    if n is None or k is None or d is None or w is None:
        return False
    return any(bn <= n and bk >= k and bd >= d and bw <= w
               and (bn < n or bk > k or bd > d or bw < w)
               for bn, bk, bd, bw in board_entries)


def points_advanced(point, board_entries):
    """How many board entries ``(n, k, d, w)`` strictly dominates."""
    n, k, d, w = point
    if n is None or k is None or d is None or w is None:
        return 0
    return sum(1 for bn, bk, bd, bw in board_entries
               if (n <= bn and k >= bk and d >= bd and w <= bw
                   and (n < bn or k > bk or d > bd or w < bw)))
