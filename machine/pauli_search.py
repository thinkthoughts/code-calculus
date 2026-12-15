"""Pauli witness search on the stabilizer sort (line ``stdStab-1``).

The CSS witness search (`planner.bounded_support_search`,
`witness_search.information_set_witness`) works one sector at a time over
qubit supports. On the stabilizer sort a logical is a Pauli pair
``p = (x | z)`` that commutes with every displayed row (even symplectic inner
product) and lies outside the stabilizer span; its weight is ``|x | z|``,
a Y counted once. This module searches for such pairs in two stages, as the
CSS search does:

1. `bounded_pauli_search` enumerates Pauli pairs by weight (a support of the
   written ``Q``, then the per-qubit X/Y/Z choice), spending at most
   ``budget`` evaluations and never passing ``max_weight``. The first pair
   found is a lightest one in the searched region, and the record says how
   far the enumeration was exhaustive (``exhaustive_weight``) and where the
   budget cut it (``partial``).
2. `pauli_information_set_witness` samples the symplectic centralizer:
   each trial draws a random qubit order, reduces a basis of the
   centralizer to systematic form along it (pivoting on a qubit's X bit,
   then its Z bit) and keeps the rows and their pairwise sums, as
   Lee-Brickell with ``p = 2`` does for one CSS sector.

Both stages screen a candidate by commutation and span before keeping it;
the ledger transport (`tighten_pauli_ledger_with_search`, through the
stabilizer ledger's own ``record_witness``) revalidates it before an upper
endpoint moves. Search control only: a witness bounds the Pauli distance
from above, nothing here raises a lower endpoint, and "no witness up to
weight ``w``" is a recorded outcome (``heuristic_outcome``), never a bound.

The module reads states by shape (``Q``, ``rows`` with ``x``/``z``
supports, ``width``, ``vectors``) and ledgers through their methods, so it
does not import the stabilizer-sort transcription
(`machine/symplectic_calculus.py`), a boundary that the development
repository's import-boundary check enforces.
"""

import itertools
import math
import random

from machine.entrypoints import HEURISTIC_OUTCOME_SOURCE, heuristic_outcome
from machine.intervals import Interval
from machine.state import Malformed, NoDerivation
from machine.witness_search import _kernel, _pivot_basis, _reduce

SECTOR = "P"
DEFAULT_PAULI_MAX_WEIGHT = 3
DEFAULT_PAULI_BUDGET = 4096

# Keys of a CSS search configuration that have no reading on the stabilizer
# sort and are ignored there (each is recorded on the search record when
# given): the CSS-sector backend contract is one sector of a CSS state.
IGNORED_KEYS = ("information_set_backend",)
ACCEPTED_KEYS = ("max_weight", "budget", "information_set_trials",
                 "information_set_seed") + IGNORED_KEYS


def is_stabilizer_sort(state):
    """Whether ``state`` is a stabilizer-sort state, detected by shape.

    A CSS state exposes ``sector_rows``; a stabilizer-sort state does not
    (the same test as `move_families._is_stabilizer_sort_state`)."""
    return not hasattr(state, "sector_rows")


def is_stabilizer_ledger(ledger):
    """Whether ``ledger`` is a stabilizer-sort ledger (one Pauli interval,
    no sector intervals), detected by shape."""
    return not hasattr(ledger, "sector")


def fresh_ledger(ledger):
    """A ledger of the same sort as ``ledger`` with no lower endpoint and no
    witnesses: ``[0, +inf)``."""
    return type(ledger)(Interval(0, None))


# ---------------------------------------------------------------------------
# Vectors
# ---------------------------------------------------------------------------


def _pair_vector(x, z, width):
    value = 0
    for q in x:
        value |= 1 << q
    for q in z:
        value |= 1 << (width + q)
    return value


def _swap(vector, width):
    """``(x | z) -> (z | x)``: the standard dot product of ``p`` with the
    swap of ``r`` is their symplectic inner product."""
    low = (1 << width) - 1
    return ((vector & low) << width) | (vector >> width)


def _pauli_weight(vector, width):
    low = (1 << width) - 1
    return ((vector & low) | (vector >> width)).bit_count()


def _split(vector, width, labels):
    x = tuple(q for q in labels if vector >> q & 1)
    z = tuple(q for q in labels if vector >> (width + q) & 1)
    return x, z


class _Screen:
    """The commutation and span tests of a Pauli logical of one state."""

    def __init__(self, state):
        self.labels = sorted(state.Q)
        self.width = state.width()
        self.rows = list(state.vectors())
        self.swapped = [_swap(r, self.width) for r in self.rows]
        self.stab_basis = _pivot_basis(self.rows)

    def commutes(self, vector):
        return all(not (vector & s).bit_count() & 1 for s in self.swapped)

    def logical(self, vector):
        return bool(vector) and self.commutes(vector) and bool(
            _reduce(vector, self.stab_basis))

    def centralizer(self):
        """A basis of the symplectic centralizer of the displayed rows."""
        positions = self.labels + [self.width + q for q in self.labels]
        return _kernel(self.swapped, positions)


def pauli_logical_basis(state):
    """Representatives of the logical classes of ``state``: centralizer
    vectors independent modulo the stabilizer span, as ``(x, z)`` pairs.
    There are ``2k`` of them; none when ``k = 0``."""
    screen = _Screen(state)
    basis = _pivot_basis(screen.rows)
    reps = []
    for v in screen.centralizer():
        if _reduce(v, basis):
            reps.append(_split(v, screen.width, screen.labels))
            basis = _pivot_basis(list(basis.values()) + [v])
    return reps


# ---------------------------------------------------------------------------
# Search
# ---------------------------------------------------------------------------


def pauli_information_set_witness(state, *, trials=32, seed=0, stop_at=None):
    """A light Pauli logical of ``state`` by information-set sampling.

    Returns ``((x, z), trials_run)``, or ``(None, trials_run)`` when the
    state has no logical class or no candidate passed the screen.
    Deterministic for a fixed ``seed``. The search stops early once the
    best weight is at most ``stop_at``."""
    if isinstance(trials, bool) or not isinstance(trials, int) or trials < 0:
        raise Malformed("trials must be a nonnegative integer")
    screen = _Screen(state)
    width, labels = screen.width, screen.labels
    kernel = screen.centralizer()
    if not kernel or all(not _reduce(v, screen.stab_basis) for v in kernel):
        return None, 0
    rng = random.Random(seed)
    best = None
    best_weight = None
    run = 0
    for run in range(1, trials + 1):
        order = labels[:]
        rng.shuffle(order)
        rows = kernel[:]
        pivoted = 0
        for q in order:
            for bit in (1 << q, 1 << (width + q)):
                hit = next((i for i in range(pivoted, len(rows)) if rows[i] & bit), None)
                if hit is None:
                    continue
                rows[pivoted], rows[hit] = rows[hit], rows[pivoted]
                pivot_row = rows[pivoted]
                for i in range(len(rows)):
                    if i != pivoted and rows[i] & bit:
                        rows[i] ^= pivot_row
                pivoted += 1
                if pivoted == len(rows):
                    break
            if pivoted == len(rows):
                break
        candidates = list(rows)
        for i in range(len(rows)):
            for j in range(i + 1, len(rows)):
                candidates.append(rows[i] ^ rows[j])
        for v in candidates:
            w = _pauli_weight(v, width)
            if best_weight is not None and w >= best_weight:
                continue
            if not screen.logical(v):
                continue
            best, best_weight = _split(v, width, labels), w
        if stop_at is not None and best_weight is not None and best_weight <= stop_at:
            break
    return best, run


def _count_universe(n, weight):
    return math.comb(n, weight) * 3 ** weight


def bounded_pauli_search(state, *, max_weight=None, budget=DEFAULT_PAULI_BUDGET,
                         information_set_trials=0, information_set_seed=0,
                         information_set_backend=None):
    """Bounded search for a light Pauli logical of a stabilizer-sort state.

    Pauli pairs are enumerated by weight, then by support in lexicographic
    order of the sorted labels, then by the per-qubit X/Y/Z choice,
    spending at most ``budget`` evaluations and never passing
    ``max_weight`` (default `DEFAULT_PAULI_MAX_WEIGHT`, capped at ``n``).
    ``information_set_trials`` (default 0: off) adds the sampling stage of
    `pauli_information_set_witness` when the enumeration found nothing.
    ``information_set_backend`` is a CSS-sector accelerator and is not used
    here; when one is given the record says so.

    The record mirrors `planner.bounded_support_search`'s, with the one
    sector ``"P"``: ``witnesses["P"]`` is ``{"x", "z", "value",
    "confidence", ["procedure"]}`` or ``None``, ``by_sector["P"]`` has
    ``exhaustive_weight``, ``partial`` and ``status``, and
    ``heuristic_outcome`` records the search in the admitted probabilistic
    claim shape. It licenses an upper endpoint when a witness is found,
    after the ledger revalidates it, and nothing otherwise."""
    labels = sorted(state.Q)
    n = len(labels)
    if n == 0:
        raise Malformed("Pauli search needs a state with at least one qubit")
    if isinstance(budget, bool) or not isinstance(budget, int) or budget < 1:
        raise Malformed("budget must be a positive integer")
    if max_weight is None:
        max_weight = min(n, DEFAULT_PAULI_MAX_WEIGHT)
    if isinstance(max_weight, bool) or not isinstance(max_weight, int) or max_weight < 1:
        raise Malformed("max_weight must be a positive integer")
    if (isinstance(information_set_trials, bool)
            or not isinstance(information_set_trials, int)
            or information_set_trials < 0):
        raise Malformed("information_set_trials must be a nonnegative integer")
    max_weight = min(max_weight, n)
    screen = _Screen(state)
    width = screen.width
    found = None
    evaluated = 0
    exhausted = False
    exhaustive = 0
    partial = None
    weight = 0
    while found is None and weight < max_weight:
        weight += 1
        seen = 0
        for support in itertools.combinations(labels, weight):
            for kinds in itertools.product("XYZ", repeat=weight):
                if evaluated >= budget:
                    exhausted = True
                    break
                evaluated += 1
                seen += 1
                x = tuple(q for q, kind in zip(support, kinds) if kind in "XY")
                z = tuple(q for q, kind in zip(support, kinds) if kind in "ZY")
                if screen.logical(_pair_vector(x, z, width)):
                    found = {"x": list(x), "z": list(z), "value": weight,
                             "confidence": "screened"}
                    break
            if found is not None or exhausted:
                break
        if found is not None:
            exhaustive = weight - 1
            break
        if exhausted:
            partial = {"weight": weight, "evaluated": seen,
                       "total": _count_universe(n, weight)}
            break
        exhaustive = weight

    information_set = None
    if information_set_trials and found is None:
        information_set = {"trials": information_set_trials,
                           "seed": information_set_seed, "run": {}}
        pair, run = pauli_information_set_witness(
            state, trials=information_set_trials, seed=information_set_seed)
        information_set["run"][SECTOR] = run
        if pair is not None:
            x, z = pair
            found = {"x": list(x), "z": list(z),
                     "value": len(set(x) | set(z)), "confidence": "screened",
                     "procedure": "information set"}
    if information_set_backend is not None:
        information_set = dict(information_set or {})
        information_set["backend_not_used"] = (
            "the injected witness backend is a CSS-sector accelerator; the "
            "stabilizer sort uses the built-in Pauli sampler")

    if found is not None and found.get("procedure") == "information set":
        status = ("witness of weight %d found by information-set sampling; "
                  "Pauli weights up to %d exhausted" % (found["value"], exhaustive))
    elif found is not None:
        status = ("witness of weight %d found; Pauli weights below %d exhausted"
                  % (found["value"], found["value"]))
    elif partial is not None:
        status = ("no witness; Pauli weights up to %d exhausted; weight %d "
                  "searched partially (%d of %d Pauli pairs) before the budget "
                  "was spent" % (exhaustive, partial["weight"], partial["evaluated"],
                                 partial["total"]))
    else:
        status = "no witness; Pauli weights up to %d exhausted" % exhaustive
    universe = ("Pauli pairs on the %d qubits of the state, by weight up to %d"
                % (n, max_weight))
    return {
        "procedure": "bounded Pauli support search",
        "order": ("Pauli weight ascending, supports lexicographic in the sorted "
                  "qubit labels, then X/Y/Z per qubit"),
        "n": n,
        "sectors": [SECTOR],
        "max_weight": max_weight,
        "budget": budget,
        "evaluated": evaluated,
        "exhausted": exhausted,
        "witnesses": {SECTOR: found},
        "by_sector": {SECTOR: {"witness": found, "exhaustive_weight": exhaustive,
                               "partial": partial, "status": status}},
        "information_set": information_set,
        "heuristic_outcome": heuristic_outcome(
            "bounded Pauli support search" + (
                " with information-set sampling" if information_set_trials else ""),
            universe, evaluated, budget=budget, exhausted=exhausted,
            found=found is not None, weight=exhaustive or None),
        "heuristic_outcome_source": HEURISTIC_OUTCOME_SOURCE,
        "licenses": ("an upper endpoint on the Pauli distance when a witness is "
                     "found, through the stabilizer ledger's witness validation; "
                     "nothing without one, and never a lower endpoint"),
    }


def tighten_pauli_ledger_with_search(state, ledger, **config):
    """Run `bounded_pauli_search` on ``state`` and feed its witness into a
    copy of the stabilizer-sort ``ledger``.

    The witness goes through the ledger's own ``record_witness`` (which
    validates it) and a ``SYM-SKIP`` transport, so the upper endpoint moves
    exactly as for a supplied witness and the lower endpoint is untouched.
    A witness lighter than a carried lower endpoint is a contradicted
    endpoint and raises ``NoDerivation`` from the transport, as on the CSS
    sort. Returns ``(ledger, record)``. ``config`` takes the keys of the
    CSS search configuration that read on this sort (`ACCEPTED_KEYS`);
    any other key is malformed."""
    unknown = sorted(set(config) - set(ACCEPTED_KEYS))
    if unknown:
        raise Malformed("Pauli search takes no %s (keys: %s)"
                        % (", ".join(unknown), ", ".join(ACCEPTED_KEYS)))
    record = bounded_pauli_search(state, **config)
    out = ledger.copy()
    found = record["witnesses"][SECTOR]
    if found is not None:
        out.record_witness(state, found["x"], found["z"],
                           source="Pauli %s" % found.get("procedure", "support search"))
    return out.propagate({"op": "SYM-SKIP"}, state), record


def pauli_pair(support):
    """``(x, z)`` from a Pauli witness given as ``{"X": [...], "Z": [...]}``
    (the challenge form), ``{"x": [...], "z": [...]}`` (the ledger form) or
    a pair ``(x, z)``; `Malformed` otherwise."""
    if isinstance(support, dict):
        x = support.get("X", support.get("x", ()))
        z = support.get("Z", support.get("z", ()))
    elif isinstance(support, (list, tuple)) and len(support) == 2:
        x, z = support
    else:
        raise Malformed("a Pauli witness is an (x, z) pair or an object with X and Z")
    try:
        return tuple(sorted(int(q) for q in x)), tuple(sorted(int(q) for q in z))
    except (TypeError, ValueError):
        raise Malformed("Pauli witness supports must be lists of qubit labels")


def observe_pauli_witness(state, ledger, support, source):
    """A copy of the stabilizer-sort ``ledger`` with the Pauli witness
    ``support`` (any form `pauli_pair` reads) recorded and the upper
    endpoint tightened through a ``SYM-SKIP`` transport. The ledger
    validates the witness (`NoDerivation` when it is not a logical of
    ``state``) and refuses one lighter than a carried lower endpoint
    (`NoDerivation` from the transport)."""
    x, z = pauli_pair(support)
    out = ledger.copy()
    out.record_witness(state, x, z, source=source)
    return out.propagate({"op": "SYM-SKIP"}, state)


def lightest_witness(state, ledger):
    """The lightest witness ``ledger`` carries that is valid in ``state``,
    or ``None``."""
    valid = ledger._valid_witnesses(state)
    if not valid:
        return None
    return min(valid, key=lambda w: (w["value"], w["x"], w["z"]))


# ---------------------------------------------------------------------------
# Search-control connectivity
# ---------------------------------------------------------------------------


def _find(parent, a):
    while parent[a] != a:
        parent[a] = parent[parent[a]]
        a = parent[a]
    return a


def pauli_tanner_components(state):
    """Components of the Tanner graph whose check nodes are the displayed
    rows, joined to every qubit of ``x | z`` (isolated qubits included)."""
    qubits = list(state.Q)
    index = {q: i for i, q in enumerate(qubits)}
    parent = list(range(len(qubits) + len(state.rows)))
    for ci, row in enumerate(state.rows):
        node = len(qubits) + ci
        for q in set(row.x) | set(row.z):
            a, b = _find(parent, node), _find(parent, index[q])
            if a != b:
                parent[a] = b
    return len({_find(parent, i) for i in range(len(parent))})


def pauli_group_blocks(state):
    """Blocks of the stabilizer group: the reduced row echelon form of the
    symplectic matrix is canonical for the group, and the qubits of each
    reduced row's ``x | z`` are joined (the challenge verifier's rule for a
    stabilizer entry)."""
    if not state.Q:
        return 0
    width = state.width()
    labels = list(state.Q)
    index = {q: i for i, q in enumerate(labels)}
    parent = list(range(len(labels)))
    for v in _pivot_basis(list(state.vectors())).values():
        x, z = _split(v, width, sorted(labels))
        support = sorted(set(x) | set(z), key=index.get)
        for q in support[1:]:
            a, b = _find(parent, index[q]), _find(parent, index[support[0]])
            if a != b:
                parent[a] = b
    return len({_find(parent, i) for i in range(len(labels))})


def pauli_board_connected(state):
    """The search-control connectivity screen of a stabilizer-sort state:
    one Tanner component over the rows' Pauli supports and one block of the
    stabilizer group. This is the board's connected-code requirement read
    on Pauli supports; it is **not** the calculus property ``kappa``, which
    is not defined on the stabilizer sort (`spec/JUDGMENT_LAYER.md` §2o,
    *Not carried*)."""
    return pauli_tanner_components(state) == 1 and (
        not state.Q or pauli_group_blocks(state) == 1)
