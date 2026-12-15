"""Finite checks for constrained reachability.

`spec/OPERATIONAL_SEMANTICS.md` §4.77 studies kernel paths whose
every state satisfies a predicate. This script checks its statements on small
namespaces. The distances are exact, from `machine.oracle.exact_distances`;
no interval is mixed in.

* `band_check`: over the kernel fragment at display level, the states of a
  fixed namespace with `k0 <= k <= K` are joined both ways, every one to
  every other, when `K >= k0 + 1`, and no kernel move stays inside the band
  when `K = k0` (§4.77, Theorems 3 and 4). Kernel moves are directed (an
  addition appends at the end of the display), so the check is strong
  connectivity: every state reachable from one root and the root reachable
  from every state. The graph is finite and is enumerated completely.
* `distance_components`: an over-approximation of the kernel moves on row
  spaces. A node is a pair `(A, B)` of subspaces of `F_2^n` with `A`
  orthogonal to `B`; an edge joins two nodes that differ in one sector by one
  dimension. Every kernel move projects onto an edge, so two nodes in
  different components of the subgraph with `d >= t` are not joined by any
  kernel path with `d >= t` throughout. The script checks Theorem 6 of §4.77
  on it: inside a component the stabilizers of weight below `t` do not
  change.
* `witness_path`: a breadth-first search for a display-level kernel path with
  `d >= t` throughout. A path it returns is replayed move by move with the
  exact distance; it is a constructive witness. A search that returns nothing
  is not a non-reachability result. `SWAP_WITNESS` is §4.77, Example 3: an
  add-then-delete detour with `d >= 2` throughout whose delete-then-add
  order passes through `d = 1`.
* `distance_closure`: the set of displays reached from one display by kernel
  paths with `d >= t` throughout, computed completely (Example 4).

    python3 machine/experiments/constrained_reachability_checks.py
"""

import os
import sys
from collections import defaultdict, deque

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from machine.oracle import exact_distances  # noqa: E402
from machine.state import CodeState, Row  # noqa: E402


def weight(v):
    return bin(v).count("1")


def dot(a, b):
    return weight(a & b) & 1


def span(vectors):
    out = {0}
    for v in vectors:
        out |= {x ^ v for x in out}
    return frozenset(out)


def support(mask, n):
    return tuple(i for i in range(n) if mask >> i & 1)


def state_of(display, n):
    """A `CodeState` with the given display, a tuple of (sector, mask)."""
    rows = tuple(Row("r%d" % i, sector, support(mask, n))
                 for i, (sector, mask) in enumerate(display))
    return CodeState(tuple(range(n)), rows, frozenset(row.id for row in rows))


def distance(display, n):
    """Exact distance, `None` for `+inf` (no logical)."""
    return exact_distances(state_of(display, n))["d"]


def at_least(d, t):
    return d is None or d >= t


# --- display level -------------------------------------------------------

def addable(display, sector, v):
    same = [m for s, m in display if s == sector]
    opposite = [m for s, m in display if s != sector]
    return v not in span(same) and all(dot(v, o) == 0 for o in opposite)


def kernel_moves(display, n):
    """Every `C-DELETE-CHECK` and `C-ADD-CHECK` successor of a display."""
    for i in range(len(display)):
        yield display[:i] + display[i + 1:]
    for sector in "XZ":
        for v in range(1, 1 << n):
            if addable(display, sector, v):
                yield display + ((sector, v),)


def all_displays(n):
    seen = {()}
    stack = [()]
    while stack:
        d = stack.pop()
        for e in kernel_moves(d, n):
            if len(e) > len(d) and e not in seen:
                seen.add(e)
                stack.append(e)
    return seen


def components(nodes, neighbours):
    comp = {}
    count = 0
    for x in nodes:
        if x in comp:
            continue
        comp[x] = count
        stack = [x]
        while stack:
            y = stack.pop()
            for z in neighbours(y):
                if z in nodes and z not in comp:
                    comp[z] = count
                    stack.append(z)
        count += 1
    return comp, count


def band_check(n, low, high, displays=None):
    """For the displays with `low <= k <= high` under kernel moves, return
    `(states, moves inside the band, strongly connected)`."""
    displays = displays if displays is not None else all_displays(n)
    nodes = {d for d in displays if low <= n - len(d) <= high}
    forward = defaultdict(set)
    backward = defaultdict(set)
    moves = 0
    for d in nodes:
        for e in kernel_moves(d, n):
            if e in nodes:
                forward[d].add(e)
                backward[e].add(d)
                moves += 1
    if not nodes:
        return 0, 0, True
    root = next(iter(nodes))
    out_comp, _ = _closure(root, forward)
    in_comp, _ = _closure(root, backward)
    return len(nodes), moves, len(out_comp) == len(nodes) == len(in_comp)


def _closure(root, adjacency):
    seen = {root}
    stack = [root]
    while stack:
        y = stack.pop()
        for z in adjacency[y]:
            if z not in seen:
                seen.add(z)
                stack.append(z)
    return seen, len(seen)


def witness_path(start, goal, n, t):
    """Breadth-first search for a kernel path with `d >= t` throughout.

    Returns the list of displays, or `None`. `None` is not a non-reachability
    result; a returned path is replayed by `replay`."""
    if not at_least(distance(start, n), t):
        return None
    parent = {start: None}
    queue = deque([start])
    while queue:
        d = queue.popleft()
        if d == goal:
            path = []
            while d is not None:
                path.append(d)
                d = parent[d]
            return path[::-1]
        for e in kernel_moves(d, n):
            if e not in parent and at_least(distance(e, n), t):
                parent[e] = d
                queue.append(e)
    return None


def distance_closure(start, n, t):
    """Every display reached from `start` by kernel paths with `d >= t`
    throughout. The graph is finite, so this is the whole closure."""
    if not at_least(distance(start, n), t):
        return set()
    seen = {start}
    stack = [start]
    while stack:
        d = stack.pop()
        for e in kernel_moves(d, n):
            if e not in seen and at_least(distance(e, n), t):
                seen.add(e)
                stack.append(e)
    return seen


# §4.77, Example 4: a [[4,1,2]] display whose `d >= 2` closure holds no other
# state with k >= 1, although the row-space over-approximation joins it to
# every other state on four qubits with k >= 1 and d >= 2.
CLOSURE_START = (("X", "1111"), ("Z", "0110"), ("Z", "1001"))


def closure_example():
    n = 4
    start = tuple((s, mask(b)) for s, b in CLOSURE_START)
    closure = distance_closure(start, n, 2)
    return len(closure), sorted(n - len(d) for d in closure)


def replay(path, n, t):
    """Check that consecutive displays differ by one kernel move and that every
    display has exact distance at least `t`."""
    for a, b in zip(path, path[1:]):
        if b not in set(kernel_moves(a, n)):
            return False
    return all(at_least(distance(d, n), t) for d in path)


# --- row-space over-approximation ----------------------------------------

def subspaces(n):
    seen = {frozenset({0})}
    frontier = [frozenset({0})]
    out = []
    while frontier:
        nxt = []
        for s in frontier:
            out.append(s)
            for v in range(1, 1 << n):
                if v not in s:
                    u = frozenset(s | {x ^ v for x in s})
                    if u not in seen:
                        seen.add(u)
                        nxt.append(u)
        frontier = nxt
    return out


def perp(space, n):
    return frozenset(v for v in range(1 << n) if all(dot(v, s) == 0 for s in space))


def basis(space):
    out = []
    for v in sorted(space):
        if v and v not in span(out):
            out.append(v)
    return out


def dim(space):
    return len(space).bit_length() - 1


def node_display(node):
    a, b = node
    return tuple(("X", v) for v in basis(a)) + tuple(("Z", v) for v in basis(b))


def distance_components(n, t):
    """Components of the row-space nodes with `d >= t`.

    Returns `(nodes, comp, count)`, `nodes` mapping each node with `d >= t` to
    its exact distance."""
    subs = subspaces(n)
    perps = {s: perp(s, n) for s in subs}
    all_nodes = [(a, b) for a in subs for b in subs if a <= perps[b]]
    nodes = {}
    for node in all_nodes:
        d = distance(node_display(node), n)
        if at_least(d, t):
            nodes[node] = d
    hyperplanes = defaultdict(list)
    for s in subs:
        for u in subs:
            if u < s and len(s) == 2 * len(u):
                hyperplanes[s].append(u)
    adjacent = defaultdict(set)
    for a, b in all_nodes:
        for a2 in hyperplanes[a]:
            adjacent[(a, b)].add((a2, b))
            adjacent[(a2, b)].add((a, b))
        for b2 in hyperplanes[b]:
            adjacent[(a, b)].add((a, b2))
            adjacent[(a, b2)].add((a, b))
    comp, count = components(nodes, lambda x: adjacent[x])
    return nodes, comp, count


def low_weight(space, t):
    return frozenset(v for v in space if 0 < weight(v) < t)


def low_weight_constant(nodes, comp, t):
    """Theorem 6 of §4.77, on the over-approximation: inside a component the
    X- and Z-stabilizers of weight below `t` are the same."""
    seen = {}
    for (a, b), c in comp.items():
        key = (low_weight(a, t), low_weight(b, t))
        if seen.setdefault(c, key) != key:
            return False
    return True


def mask(bits):
    """`'10111'` with qubit 0 first."""
    return sum(1 << i for i, ch in enumerate(bits) if ch == "1")


def node_of(xs, zs):
    return (span([mask(x) for x in xs]), span([mask(z) for z in zs]))


# §4.77, Example 3: from X{11111}, Z{11000, 10111} (k = 2, d = 2), adding
# Z{01100} then deleting Z{11000} keeps d = 2; deleting first gives d = 1.
SWAP_START = (("X", "11111"), ("Z", "11000"), ("Z", "10111"))
SWAP_ADD = ("Z", "01100")
SWAP_DELETE_INDEX = 1


def swap_witness():
    """Distances along the two orders of the §4.77, Example 3 detour."""
    n = 5
    start = tuple((s, mask(b)) for s, b in SWAP_START)
    added = (SWAP_ADD[0], mask(SWAP_ADD[1]))
    top = start + (added,)
    goal = top[:SWAP_DELETE_INDEX] + top[SWAP_DELETE_INDEX + 1:]
    middle = start[:SWAP_DELETE_INDEX] + start[SWAP_DELETE_INDEX + 1:]
    add_first = [start, top, goal]
    delete_first = [start, middle, middle + (added,)]
    return {
        "add_then_delete": [distance(d, n) for d in add_first],
        "add_then_delete_replayed": replay(add_first, n, 2),
        "delete_then_add": [distance(d, n) for d in delete_first],
        "same_result": set(goal) == set(middle + (added,)),
        "goal_k": n - len(goal),
    }


# The pair of §4.77, Example 2: [[4,2,2]] on {0,2,3,4} with Z_1 fixed, and a
# [[5,2,2]] code whose X-check covers qubit 1.
EXAMPLE_A = (["10111"], ["01000", "10111"])
EXAMPLE_B = (["11111"], ["00110", "11101"])


def main():
    print("display-level k bands (kernel fragment, fixed namespace)")
    for n in (1, 2, 3):
        displays = all_displays(n)
        print("  n=%d displays=%d" % (n, len(displays)))
        for low in range(n + 1):
            for high in range(low, n + 1):
                size, moves, strong = band_check(n, low, high, displays)
                print("    k in [%d,%d]: %d states, %d moves inside, strongly connected: %s"
                      % (low, high, size, moves, strong))
    print("row-space over-approximation, exact distance")
    for n in (1, 2, 3, 4, 5):
        for t in (2, 3):
            nodes, comp, count = distance_components(n, t)
            with_k = len({comp[x] for x in nodes if n - dim(x[0]) - dim(x[1]) >= 1})
            print("  n=%d t=%d: %d nodes with d>=t, %d components, %d with a k>=1 node, "
                  "low-weight stabilizers constant per component: %s"
                  % (n, t, len(nodes), count, with_k, low_weight_constant(nodes, comp, t)))
    nodes, comp, _ = distance_components(5, 2)
    a, b = node_of(*EXAMPLE_A), node_of(*EXAMPLE_B)
    print("  example pair: d=%s and d=%s, same component: %s"
          % (nodes[a], nodes[b], comp[a] == comp[b]))
    print("add-then-delete witness, n=5:", swap_witness())
    print("d>=2 closure of the n=4 display (size, k values):", closure_example())


if __name__ == "__main__":
    main()
