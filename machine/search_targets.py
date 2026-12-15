"""Goal-directed frontier search: target cells of the board, and how far a
candidate is from reaching one.

A **target** is a box of parameters the search is asked to reach: a range
of ``n``, at least ``k`` logicals, check weight at most ``w``, and
optionally a distance floor ``d``. A point ``(n, k, d, w)`` **reaches** a
target when it lies in the box and ``d`` is at least the target's
**threshold** there, the larger of the board threshold
(`reach_threshold`, the smallest ``d`` no board entry matches) and the
target's own floor. A point's **headroom** is ``d`` minus that threshold:
nonnegative when it reaches the target.

``FrontierSearch(targets=TargetSet(...))`` uses them in three places:

1. **Screen.** A candidate whose ``(n, k, w)`` lies in no target is
   ``off target`` before any witness search is spent on it, and one whose
   ``d`` upper bound is below every matching target's threshold is
   ``below target`` instead of promising.
2. **Aim.** A source with a ``set_targets`` method receives the targets:
   `FactorSource` drops pairs whose predicted ``(n, k, w)`` is off target and
   ranks the rest by predicted headroom; `NeighbourhoodSource` skips parents
   whose ``n`` is in no target (its moves keep ``n``) and prunes neighbours
   against the target threshold.
3. **Order.** The kept states are ordered by headroom after the promising
   flag, so the moves that read the beam start from the states closest to a
   target.

Search control only. ``d`` in a headroom is the candidate's upper bound, so
a positive headroom says the candidate *may* reach the target; the
verification ladder decides whether its ``d`` survives. Nothing here
changes an interval or a status outside the two target statuses.
"""

import re

from machine.state import Malformed

OFF_TARGET_SAMPLE = 8
"""How many distinct off-target ``(n, k, w)`` points `note_off_target`
records before it counts the rest together."""


def note_off_target(points, n, k, w, *, limit=OFF_TARGET_SAMPLE):
    """Count an off-target ``(n, k, w)`` point in the dict ``points``.

    ``points`` maps ``"n=<n> k=<k> w=<w>"`` to how many off-target children
    landed there, for at most ``limit`` distinct points, the first ones met;
    later distinct points are counted under ``"other"``. Kept beside the
    count of off-target children, it shows where the refused children landed
    (for example a weight cap below every child's weight) without
    re-deriving their shapes. Search control only.
    """
    key = "n=%d k=%d w=%d" % (n, k, w)
    if key in points or len(points) - ("other" in points) < limit:
        points[key] = points.get(key, 0) + 1
    else:
        points["other"] = points.get("other", 0) + 1
    return points


def reach_threshold(n, k, w, board):
    """The smallest ``d*`` at which ``(n, k, d*, w)`` would strictly improve
    the board: one more than the largest ``d`` among the entries with at
    most ``n`` qubits, at least ``k`` logicals and check weight at most
    ``w`` (1 when there is none)."""
    best = 0
    for bn, bk, bd, bw in board:
        if bn <= n and bk >= k and bw <= w and bd > best:
            best = bd
    return best + 1


class Target:
    """One target box. ``n`` is ``(lo, hi)``, inclusive; ``w_max`` and
    ``d_min`` may be ``None`` (no bound)."""

    def __init__(self, *, n=(1, None), k_min=1, w_max=None, d_min=None, name=None):
        lo, hi = n
        if lo is None or lo < 1 or (hi is not None and hi < lo):
            raise Malformed("a target's n range must be 1 <= lo <= hi, not %r" % (n,))
        if k_min < 1:
            raise Malformed("a target needs k >= 1")
        self.n = (int(lo), None if hi is None else int(hi))
        self.k_min = int(k_min)
        self.w_max = None if w_max is None else int(w_max)
        self.d_min = None if d_min is None else int(d_min)
        self.name = name or self.spec()

    def spec(self):
        lo, hi = self.n
        parts = ["n=%d:%s" % (lo, "" if hi is None else hi), "k>=%d" % self.k_min]
        if self.w_max is not None:
            parts.append("w<=%d" % self.w_max)
        if self.d_min is not None:
            parts.append("d>=%d" % self.d_min)
        return ",".join(parts)

    def contains(self, n, k, w):
        lo, hi = self.n
        return (lo <= n and (hi is None or n <= hi) and k >= self.k_min
                and (self.w_max is None or w <= self.w_max))

    def threshold(self, n, k, w, board):
        return max(reach_threshold(n, k, w, board), self.d_min or 0)

    def as_dict(self):
        return {"name": self.name, "spec": self.spec()}


_TERM = re.compile(r"^(n|k|w|d|name)\s*(=|>=|<=)\s*(.+)$")


def parse_target(text):
    """A `Target` from ``"n=240:320,k>=4,w<=8,d>=26"`` (any order; ``n`` may
    be one value or ``lo:hi`` with either end empty; ``name=`` is optional)."""
    fields = {}
    for part in (p.strip() for p in text.split(",")):
        if not part:
            continue
        match = _TERM.match(part)
        if match is None:
            raise Malformed("bad target term %r in %r" % (part, text))
        key, op, value = match.groups()
        expected = {"n": "=", "name": "=", "k": ">=", "w": "<=", "d": ">="}[key]
        if op != expected:
            raise Malformed("target term %r: write %s%s" % (part, key, expected))
        fields[key] = value.strip()
    try:
        if "n" in fields:
            lo, sep, hi = fields["n"].partition(":")
            n = ((int(lo) if lo else 1), (int(hi) if hi else None) if sep else int(lo))
        else:
            n = (1, None)
        return Target(n=n, k_min=int(fields.get("k", 1)),
                      w_max=int(fields["w"]) if "w" in fields else None,
                      d_min=int(fields["d"]) if "d" in fields else None,
                      name=fields.get("name"))
    except ValueError:
        raise Malformed("bad number in target %r" % (text,))


class TargetSet:
    """Targets the search aims at; a point counts against every one it lies in."""

    def __init__(self, targets):
        self.targets = [parse_target(t) if isinstance(t, str) else t for t in targets]
        if not self.targets:
            raise Malformed("a target set needs at least one target")
        names = [t.name for t in self.targets]
        if len(set(names)) != len(names):
            raise Malformed("target names must be distinct")

    def __iter__(self):
        return iter(self.targets)

    def matching(self, n, k, w):
        return [t for t in self.targets if t.contains(n, k, w)]

    def contains(self, n, k, w):
        return bool(self.matching(n, k, w))

    def n_ranges(self):
        return [t.n for t in self.targets]

    def holds_n(self, n):
        """Whether some target admits ``n`` qubits (whatever ``k`` and ``w``)."""
        return any(lo <= n and (hi is None or n <= hi) for lo, hi in self.n_ranges())

    def threshold(self, n, k, w, board):
        """The least ``d`` that reaches some matching target, or ``None``."""
        found = [t.threshold(n, k, w, board) for t in self.matching(n, k, w)]
        return min(found) if found else None

    def headroom(self, point, board):
        """``d`` minus the threshold, or ``None`` off target or with ``d`` unknown."""
        n, k, d, w = point
        if d is None:
            return None
        threshold = self.threshold(n, k, w, board)
        return None if threshold is None else d - threshold

    def signature(self):
        return [t.spec() for t in self.targets]


def headroom_order(headroom):
    """A sort key: larger headroom first, unknown last."""
    return float("inf") if headroom is None else -headroom
