"""Lineage in the frontier search: the chain of moves from a root to a
candidate.

A **root** is something the search did not build: a board entry
(``codes/<slug>.json``), a seed parent, or a factor of the library. A
**step** is one move a source made: its source, its move (operation,
constructor or neighbourhood move), the parents it read, and the ``n``,
``k``, ``w`` of what it built. A candidate's lineage is its root and the
steps from it, oldest first; its **depth** is the number of steps.

`Lineage` keeps the lineage of every state the search offered to its beam,
keyed by the beam label (the first 12 hex digits of the state's
fingerprint), so a candidate built from a kept state, by any source that
names the state as its parent, extends that state's lineage.

A lineage is a chain, not a tree. A candidate with several parents (a
product, a glue) has several histories; the record keeps only the deepest
known parent's chain (the first such parent on a tie). The step names
every parent by its label, but the other parents' own lineages are not
kept in it (`Lineage.known` holds them under their labels while the
search runs). ``depth`` is that chain's length, not the depth of the full history.

Sources name their parents in their provenance (`parent_labels`): ``parent``
(unary moves, quotients, the neighbourhood), ``cover_of`` (two-block
lifts), ``factors`` (binary constructors). Search control only: a lineage
records how a candidate was reached, not anything about its distance.
"""

from machine.yield_allocation import candidate_move

PARENT_KEYS = ("parent", "cover_of")


def parent_labels(provenance):
    """The parent labels ``provenance`` names, in order, without repeats."""
    if not isinstance(provenance, dict):
        return []
    out = []
    for key in PARENT_KEYS:
        value = provenance.get(key)
        if isinstance(value, str) and value:
            out.append(value)
    factors = provenance.get("factors")
    if isinstance(factors, (list, tuple)):
        out.extend(str(f) for f in factors if f is not None)
    return list(dict.fromkeys(out))


def _move(candidate):
    provenance = candidate.get("provenance") or {}
    move = provenance.get("move")
    if isinstance(move, dict) and move.get("move"):
        return "%s/%s" % (candidate_move(candidate), move["move"])
    return candidate_move(candidate)


class Lineage:
    """The lineages of the states a search kept (see the module docstring)."""

    def __init__(self):
        self.known = {}

    def add_root(self, label, root=None):
        """Record ``label`` as a root (a seed parent or factor)."""
        self.known.setdefault(label, {"root": root or label, "steps": []})

    def of(self, candidate):
        """The lineage of a proposed ``candidate``: the deepest known
        parent's, extended by this step; a parent the search never kept
        becomes the root."""
        provenance = candidate.get("provenance") or {}
        parents = parent_labels(provenance)
        known = [self.known[label] for label in parents if label in self.known]
        if known:
            base = max(known, key=lambda item: len(item["steps"]))
            root, steps = base["root"], list(base["steps"])
        else:
            root = parents[0] if len(parents) == 1 else (parents or None)
            steps = []
        state = candidate["state"]
        step = {"source": str(candidate["source"]), "move": _move(candidate),
                "parents": parents, "n": state.n(), "k": state.k(),
                "w": state.w()}
        # A move that may change the sort names the sort of
        # what it built, and a halving its typed halving data; other steps
        # are unchanged.
        if provenance.get("sort") is not None:
            step["sort"] = provenance["sort"]
        if provenance.get("pairs") is not None:
            step["pairs"] = provenance["pairs"]
        steps.append(step)
        return {"root": root, "steps": steps}

    def keep(self, label, lineage):
        """Record the lineage of a state offered to the beam as ``label``."""
        if label and lineage is not None:
            self.known[label] = lineage


def depth(lineage):
    return 0 if lineage is None else len(lineage["steps"])
