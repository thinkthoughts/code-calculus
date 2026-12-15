"""Halving-data (pi) supply for `X-SYMPLECTIC-HALVE` on a CSS parent.

`X-SYMPLECTIC-HALVE` takes typed input: ordered pairs
``[(a_1, b_1), ..., (a_n, b_n)]`` whose paired order is a permutation of
``Q`` (a fixed-point-free involution ``pi``) and which exchange the two
sector row spaces, ``pi(S_X) = S_Z``. Whether such a ``pi`` exists for a
CSS code is a `not yet defined` judgment slot (`spec/TAXONOMY.md` §4.3,
the `X-SYMPLECTIC-HALVE` record), so the machine supplies ``pi`` by search
and the transition decides admissibility: this module is search control,
and every pair list it returns is checked again by the transition's own
premise when the halving is taken.

`find_halving_pairs` tries, in order:

1. the **doubled shape** ``(i, m + i)`` on ``Q = 0 .. 2m - 1`` (the data
   that undoes `X-SYMPLECTIC-DOUBLE`; `SymplecticState.doubling_pairs`);
2. a **backtracking finder** over fixed-point-free involutions of ``Q``
   (the pattern of `machine/lc_to_css.py`): the smallest unpaired qubit is
   paired with each compatible partner in turn, compatibility being the
   row-space invariant "``q`` is in the support of ``S_X`` exactly when
   ``pi(q)`` is in the support of ``S_Z``" (and symmetrically); each
   complete involution is checked against ``pi(S_X) <= S_Z`` and
   ``pi(S_Z) <= S_X`` over GF(2).

The outcome is ``found``, ``none exists`` (every involution was examined,
or a necessary condition fails: odd ``n``, unequal sector ranks, or
unequal support sizes), or ``none found within budget`` (the budget of
complete involutions ran out). The last is a recorded outcome, never a
refutation.
"""

from machine.gf2 import in_span, rank
from machine.state import Malformed

DEFAULT_HALVING_BUDGET = 2048

OUTCOMES = ("found", "none exists", "none found within budget")


def _support_of(masks):
    value = 0
    for mask in masks:
        value |= mask
    return value


def _exchanges(pairs, x_masks, z_masks):
    """Whether the involution of ``pairs`` maps each X row into the Z row
    space and each Z row into the X row space."""
    partner = {}
    for a, b in pairs:
        partner[a] = b
        partner[b] = a

    def image(mask):
        value = 0
        while mask:
            low = mask & -mask
            value |= 1 << partner[low.bit_length() - 1]
            mask ^= low
        return value

    return (all(in_span(image(m), z_masks) for m in x_masks)
            and all(in_span(image(m), x_masks) for m in z_masks))


def find_halving_pairs(css, *, budget=DEFAULT_HALVING_BUDGET, doubled_only=False):
    """``(pairs, record)`` for a CSS state ``css``.

    ``pairs`` is a tuple of ordered pairs ``(a, b)`` with ``a < b``, sorted
    by ``a``, or ``None``. ``record`` names the ``supplier``
    (``"doubled shape"`` or ``"finder"``), the ``outcome`` (one of
    `OUTCOMES`), how many complete involutions were ``examined`` and the
    ``budget``. With ``doubled_only`` only the doubled shape is tried (the
    v0.4.0 restriction the issue offers as the alternative to the finder);
    its failure is then ``none found within budget``, since other
    involutions were not examined."""
    if isinstance(budget, bool) or not isinstance(budget, int) or budget < 1:
        raise Malformed("halving budget must be a positive integer")
    Q = tuple(css.Q)
    n = len(Q)
    x_masks = [row.mask for row in css.sector_rows("X")]
    z_masks = [row.mask for row in css.sector_rows("Z")]
    record = {"procedure": "halving-data search", "budget": budget, "examined": 0,
              "supplier": "doubled shape" if doubled_only else "finder"}

    if n % 2 == 0 and Q == tuple(range(n)):
        half = n // 2
        doubled = tuple((i, half + i) for i in range(half))
        record["examined"] += 1
        if _exchanges(doubled, x_masks, z_masks):
            record.update(supplier="doubled shape", outcome="found")
            return doubled, record
    if doubled_only:
        record["outcome"] = "none found within budget"
        record["note"] = "only the doubled shape was tried"
        return None, record

    support_x = _support_of(x_masks)
    support_z = _support_of(z_masks)
    if (n % 2 or rank(x_masks) != rank(z_masks)
            or bin(support_x).count("1") != bin(support_z).count("1")):
        record["outcome"] = "none exists"
        record["reason"] = "a necessary condition fails (odd n, unequal sector " \
                           "ranks, or unequal sector supports)"
        return None, record

    def compatible(a, b):
        return (bool(support_x >> a & 1) == bool(support_z >> b & 1)
                and bool(support_x >> b & 1) == bool(support_z >> a & 1))

    pairs = []
    unpaired = list(Q)
    result = {"pairs": None, "cut": False}

    def search():
        if result["pairs"] is not None or result["cut"]:
            return
        if not unpaired:
            if record["examined"] >= budget:
                result["cut"] = True
                return
            record["examined"] += 1
            if _exchanges(pairs, x_masks, z_masks):
                result["pairs"] = tuple(pairs)
            return
        a = unpaired.pop(0)
        for index in range(len(unpaired)):
            b = unpaired[index]
            if not compatible(a, b):
                continue
            del unpaired[index]
            pairs.append((a, b))
            search()
            pairs.pop()
            unpaired.insert(index, b)
            if result["pairs"] is not None or result["cut"]:
                break
        unpaired.insert(0, a)

    search()
    if result["pairs"] is not None:
        record["outcome"] = "found"
        return tuple(sorted((min(a, b), max(a, b)) for a, b in result["pairs"])), record
    record["outcome"] = "none found within budget" if result["cut"] else "none exists"
    return None, record
