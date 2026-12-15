"""Finite checks for the exchange normal form of constrained reachability.

`spec/OPERATIONAL_SEMANTICS.md` §4.90 proves by hand that a
kernel path with `d >= t` throughout can be replaced by one that adds rows up
to `k = 0`, then performs single exchanges (delete one row, add one row) each
through a valley with `k = 1` and `d >= t`, then deletes rows (Theorem 10).
This script compares the two reachability relations on small namespaces, and
replays Example 7, a pair joined by a four-phase path and by no two-phase
path. Agreement is evidence, not confirmation.

* `normal_form_check`: for start displays `S`, the set of displays reached
  by display-level kernel paths with `d >= t` throughout equals the set given
  by the normal form. Both sets are computed completely for each `S`.
* `two_phase_cover`: every reachable pair whose path the normal form allows
  is also joined by a two-phase path (§4.77, Proposition 3, or §4.81,
  Proposition 5). On `n = 4`, `t = 2` this holds for every pair; Example 7
  shows that it fails on five qubits.
* `four_phase_example`: Example 7, replayed move by move with the exact
  distance of `machine.oracle`, and the two two-phase tests evaluated on it.

Capacity is not modelled: the display graph ignores `used`.

    python3 machine/experiments/exchange_normal_form_checks.py
"""

import os
import random
import sys
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import constrained_reachability_checks as checks  # noqa: E402

span = checks.span
dot = checks.dot
weight = checks.weight


@lru_cache(maxsize=None)
def space_distance(n, a, b):
    """Exact distance of the row-space pair `(a, b)` on `n` qubits, `None`
    for `+inf`; the minimum weight of a vector orthogonal to one space and
    outside the other."""
    best = None
    for v in range(1, 1 << n):
        x_logical = all(dot(v, z) == 0 for z in b) and v not in a
        z_logical = all(dot(v, x) == 0 for x in a) and v not in b
        if (x_logical or z_logical) and (best is None or weight(v) < best):
            best = weight(v)
    return best


def spaces(display):
    return (span([m for s, m in display if s == "X"]),
            span([m for s, m in display if s == "Z"]))


def admissible(display, n, t):
    return checks.at_least(space_distance(n, *spaces(display)), t)


def logical_dimension(display, n):
    return n - len(display)


def closure(adjacency, starts):
    seen = set(starts)
    stack = list(starts)
    while stack:
        x = stack.pop()
        for y in adjacency(x):
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


def completions(start, n):
    """Every display with `k = 0` that has `start` as a prefix."""
    out = set()
    for d in closure(lambda x: [e for e in checks.kernel_moves(x, n) if len(e) > len(x)],
                     [start]):
        if logical_dimension(d, n) == 0:
            out.add(d)
    return out


def exchanges(top, n, t):
    """The displays with `k = 0` one exchange away from `top`: delete a row
    whose valley has `d >= t`, then add a row."""
    for i in range(len(top)):
        valley = top[:i] + top[i + 1:]
        if admissible(valley, n, t):
            for e in checks.kernel_moves(valley, n):
                if len(e) > len(valley):
                    yield e


def subsequences(display):
    for mask in range(1 << len(display)):
        yield tuple(display[i] for i in range(len(display)) if mask >> i & 1)


def normal_form_reach(start, n, t):
    """The displays the normal form reaches from `start` (Theorem 10)."""
    tops = closure(lambda d: exchanges(d, n, t), completions(start, n))
    out = set()
    for d in tops:
        for s in subsequences(d):
            if admissible(s, n, t):
                out.add(s)
    return out


def path_reach(start, n, t):
    """The displays reached from `start` by kernel paths with `d >= t`."""
    return closure(lambda d: [e for e in checks.kernel_moves(d, n) if admissible(e, n, t)],
                   [start])


def normal_form_check(n, t, samples=None, seed=0):
    """`(starts checked, mismatches)`. `samples=None` checks every admissible
    display."""
    displays = [d for d in checks.all_displays(n) if admissible(d, n, t)]
    displays.sort()
    if samples is not None and samples < len(displays):
        displays = random.Random(seed).sample(displays, samples)
    bad = [s for s in displays if path_reach(s, n, t) != normal_form_reach(s, n, t)]
    return len(displays), bad


def _valid_set(rows):
    xs = [m for s, m in rows if s == "X"]
    zs = [m for s, m in rows if s == "Z"]
    independent = len(span(xs)) == 1 << len(xs) and len(span(zs)) == 1 << len(zs)
    return independent and all(dot(x, z) == 0 for x in xs for z in zs)


def _longest_prefix(start, goal):
    it = iter(start)
    p = 0
    for r in goal:
        if not any(x == r for x in it):
            break
        p += 1
    return p


def peak_test(start, goal):
    """§4.77, Proposition 3: some add-then-delete command joins the pair."""
    p = _longest_prefix(start, goal)
    return _valid_set(list(start) + list(goal[p:]))


def valley_test(start, goal, n, t):
    """§4.81, Proposition 5: some delete-then-add command joins the pair
    with `d >= t` at its valley."""
    return admissible(goal[:_longest_prefix(start, goal)], n, t)


def two_phase_cover(n, t):
    """`(reachable pairs, pairs joined by no two-phase path)`, over every
    admissible start display; computed completely."""
    total = 0
    uncovered = []
    for s in checks.all_displays(n):
        if not admissible(s, n, t):
            continue
        for g in path_reach(s, n, t):
            total += 1
            if not (peak_test(s, g) or valley_test(s, g, n, t)):
                uncovered.append((s, g))
    return total, uncovered


# §4.90, Example 7 (qubit 0 first): S has X{0,2,3,4}, Z{0,1,2,3,4}, X{0,1};
# T replaces X{0,1} by X{1,2,3,4}. The path adds X{1,2}, deletes X{0,1}, adds
# X{1,2,3,4}, and deletes X{1,2}.
FOUR_S = (("X", "10111"), ("Z", "11111"), ("X", "11000"))
FOUR_T = (("X", "10111"), ("Z", "11111"), ("X", "01111"))
FOUR_Y = ("X", "01100")


def four_phase_example():
    n = 5
    s = tuple((x, checks.mask(b)) for x, b in FOUR_S)
    goal = tuple((x, checks.mask(b)) for x, b in FOUR_T)
    y = (FOUR_Y[0], checks.mask(FOUR_Y[1]))
    p1 = s + (y,)
    v = p1[:2] + p1[3:]
    p2 = v + (goal[2],)
    end = p2[:2] + p2[3:]
    path = [s, p1, v, p2, end]
    return {
        "distances": [checks.distance(d, n) for d in path],
        "k": [logical_dimension(d, n) for d in path],
        "replayed": checks.replay(path, n, 2),
        "ends_at_goal": end == goal,
        "valley_of_two_phase": checks.distance(goal[:_longest_prefix(s, goal)], n),
        "peak_test": peak_test(s, goal),
        "valley_test": valley_test(s, goal, n, 2),
    }


def main():
    for n, t in ((3, 1), (3, 2)):
        count, bad = normal_form_check(n, t)
        print("normal form, n=%d t=%d: %d start displays (all), %d mismatches"
              % (n, t, count, len(bad)))
    count, bad = normal_form_check(4, 2, samples=120)
    print("normal form, n=4 t=2: %d start displays (sampled), %d mismatches" % (count, len(bad)))
    total, uncovered = two_phase_cover(4, 2)
    print("two-phase cover, n=4 t=2: %d reachable pairs, %d joined by no two-phase path"
          % (total, len(uncovered)))
    print("Example 7, n=5:", four_phase_example())


if __name__ == "__main__":
    main()
