from __future__ import annotations

from functools import lru_cache


@lru_cache(maxsize=8192)
def _basis_tuple_cached(vectors_tuple):
    basis = {}
    for vector in vectors_tuple:
        value = int(vector)
        while value:
            pivot = value.bit_length() - 1
            if pivot in basis:
                value ^= basis[pivot]
            else:
                basis[pivot] = value
                break
    return tuple(basis.items())


def basis_tuple(vectors):
    return _basis_tuple_cached(tuple(int(v) for v in vectors))


def basis(vectors):
    return dict(basis_tuple(vectors))


def rank(vectors):
    return len(basis(vectors))


def in_span(value, vectors):
    basis_map = basis(vectors)
    value = int(value)
    for pivot in sorted(basis_map, reverse=True):
        if (value >> pivot) & 1:
            value ^= basis_map[pivot]
    return value == 0


def nullspace_basis(row_masks, ncols):
    """Deterministic RREF basis of the GF(2) kernel of ``row_masks``.

    ``row_masks`` are bitmasks over columns ``0..ncols-1``; the returned
    list of bitmasks over the same columns spans
    ``{x : <r, x> = 0 for every row r}``, one vector per free column in
    increasing column order. Promoted from the private RREF kernel helper
    in `machine/constructors.py` because the homotopy-transport premise
    (`spec/JUDGMENT_LAYER.md` §2p) decides cycle spaces with it.
    """
    if isinstance(ncols, bool) or not isinstance(ncols, int) or ncols < 0:
        raise ValueError("ncols must be a nonnegative integer")
    rref = []
    for m in row_masks:
        v = int(m)
        if v >> ncols:
            raise ValueError("row mask exceeds ncols columns")
        for pcol, pmask in rref:
            if (v >> pcol) & 1:
                v ^= pmask
        if v:
            pcol = (v & -v).bit_length() - 1
            rref = [(c, rm ^ v if (rm >> pcol) & 1 else rm) for c, rm in rref]
            rref.append((pcol, v))
    pivot_cols = {c for c, _ in rref}
    basis_out = []
    for f in range(ncols):
        if f in pivot_cols:
            continue
        vec = 1 << f
        for pcol, pmask in rref:
            if (pmask >> f) & 1:
                vec |= 1 << pcol
        basis_out.append(vec)
    return basis_out


_basis_tuple = _basis_tuple_cached
_basis = basis
_rank = rank
_in_span = in_span


__all__ = [
    "basis_tuple",
    "basis",
    "rank",
    "in_span",
    "nullspace_basis",
    "_basis_tuple",
    "_basis",
    "_rank",
    "_in_span",
]
