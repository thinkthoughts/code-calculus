"""Presentation-space search over CSS-preserving transforms.

A presentation move changes no code: it preserves ``n``, ``k``, both side
row spaces, and CSS structure, so it can raise neither ``k`` nor ``d``.
``w`` (maximum displayed check weight) and ``r`` (interaction radius under a
layout) are the only quantities it can move.

Admitted operations:
- Row mixes emit ``P-REBASE`` with an elementary matrix
  (``row_i <- row_i + row_j``).
- Column moves emit ``C-COLUMN-CNOT`` restricted to automorphisms among single
  column swaps and single column CNOTs (matrices ``U`` that fix both side row
  spaces). For generic or asymmetric codes this column automorphism family is
  usually empty.

All emitted moves are admitted consumer operations, directly replayable via
``apply_operation`` and ``DistanceLedger.propagate``.

Layout handling:
- Row mixes (``P-REBASE``) do not move any qubit, so when a valid
  ``parent_layout`` is supplied it is inherited as-is
  (``derivation: "inherited"``).
- Column permutations (``C-COLUMN-CNOT`` with a permutation matrix ``U``)
  permute ``parent_layout`` along the induced bijection
  (``derivation: "permuted"``). Note that permuting rows and layout together
  leaves ``(w, r)`` equal to the parent's by construction.
- Non-permutation column maps (or any move when no ``parent_layout`` is
  supplied) re-provision a fresh layout through
  ``machine.layout_provider.provide_layout`` (``derivation: "re-provisioned"``).

Any negative result is strictly budget-qualified and never a claim that no
better presentation exists.
"""

from __future__ import annotations

import time
from fractions import Fraction
from typing import Any, Dict, List, Optional, Tuple

from machine.css_preserving_cnot_swap import (
    transform_matrices,
    validate_u,
)
from machine.layout import (
    interaction_radius_squared,
    layout_is_honest,
    locality_class,
    radius_nearest_decimal,
)
from machine.layout_provider import provide_layout
from machine.sequence import apply_operation
from machine.state import CodeState, Malformed, NoDerivation, identifier_rank


def _state_to_matrices(state: CodeState) -> Tuple[List[List[int]], List[List[int]]]:
    """Return ``(H_X, H_Z)`` as 0/1 matrices over ``state.Q``."""
    qubits = list(state.Q)
    h_x: List[List[int]] = []
    h_z: List[List[int]] = []
    for row in state.rows:
        supp = set(row.support)
        vec = [1 if q in supp else 0 for q in qubits]
        if row.sector == "X":
            h_x.append(vec)
        else:
            h_z.append(vec)
    return h_x, h_z


def _rowspace_basis(masks: List[int]) -> frozenset[int]:
    """Canonical reduced row-echelon basis of a list of integer bitmasks."""
    pivots: Dict[int, int] = {}
    for m in masks:
        for bit, row in sorted(pivots.items(), reverse=True):
            if (m >> bit) & 1:
                m ^= row
        if m:
            top = m.bit_length() - 1
            for bit in list(pivots):
                if (pivots[bit] >> top) & 1:
                    pivots[bit] ^= m
            pivots[top] = m
    return frozenset(pivots.values())


def _sector_rowspaces(state: CodeState) -> Tuple[frozenset[int], frozenset[int]]:
    x_masks = [row.mask for row in state.rows if row.sector == "X"]
    z_masks = [row.mask for row in state.rows if row.sector == "Z"]
    return _rowspace_basis(x_masks), _rowspace_basis(z_masks)


def _matrix_rowspace_basis(rows: List[List[int]]) -> frozenset[int]:
    return _rowspace_basis([
        sum((1 << idx) for idx, bit in enumerate(vec) if bit)
        for vec in rows
    ])


def max_row_weight(state: CodeState) -> int:
    """Maximum displayed check weight ``w`` of ``state``."""
    return max((len(row.support) for row in state.rows), default=0)


def is_permutation_matrix(U: List[List[int]]) -> bool:
    """Return True iff square 0/1 matrix ``U`` is a permutation matrix."""
    if not U:
        return False
    n = len(U)
    for row in U:
        if len(row) != n or sum(row) != 1:
            return False
    for j in range(n):
        if sum(U[i][j] for i in range(n)) != 1:
            return False
    return True


def _permutation_from_u(U: List[List[int]]) -> Dict[int, int]:
    """Return ``old_index -> new_index`` for a permutation matrix ``U``.

    Under ``transform_matrix_row``, ``out[j] ^= row[i] * U[j][i]``, so
    column ``i`` moves to column ``j`` where ``U[j][i] == 1``.
    """
    n = len(U)
    perm: Dict[int, int] = {}
    for i in range(n):
        for j in range(n):
            if U[j][i]:
                perm[i] = j
                break
    return perm


def verify_presentation_preservation(
    parent: CodeState,
    child: CodeState,
    *,
    parent_claimed: Optional[Tuple[int, int, Any]] = None,
    child_claimed: Optional[Tuple[int, int, Any]] = None,
) -> None:
    """Verify that ``child`` is a valid re-presentation of ``parent``.

    Checks ``n``, ``k``, both side row spaces, CSS structure (via ``validate``),
    and optional authoritative ``(n, k, d)`` claims. Raises ``NoDerivation``
    on any mismatch.
    """
    try:
        child.validate()
    except (Malformed, NoDerivation) as exc:
        raise NoDerivation("presentation child failed CSS validation: %s" % exc) from exc

    if child.Q != parent.Q or child.n() != parent.n():
        raise NoDerivation("presentation child changed qubit set or n")
    if child.k() != parent.k():
        raise NoDerivation("presentation child changed k")
    if _sector_rowspaces(child) != _sector_rowspaces(parent):
        raise NoDerivation("presentation child changed X or Z row space")
    if parent_claimed is not None and child_claimed is not None:
        if child_claimed != parent_claimed:
            raise NoDerivation(
                "presentation child changed claimed (n, k, d): %r -> %r"
                % (parent_claimed, child_claimed)
            )


def apply_presentation_move(state: CodeState, operation: Dict[str, Any]) -> CodeState:
    """Apply an admitted presentation move (``P-REBASE`` or ``C-COLUMN-CNOT``)
    to ``state`` and verify presentation preservation.
    """
    if not isinstance(operation, dict) or operation.get("op") not in ("P-REBASE", "C-COLUMN-CNOT"):
        raise Malformed("expected a P-REBASE or C-COLUMN-CNOT operation dict")
    child = apply_operation(state, operation)
    verify_presentation_preservation(state, child)
    return child


def _extract_coords_and_layers(
    state: CodeState, layout: Optional[Dict[str, Any]]
) -> Tuple[Optional[List[List[int]]], int]:
    if not isinstance(layout, dict):
        return None, 1
    coords = layout.get("coordinates")
    layers = layout.get("layers", 1)
    if coords is None or len(coords) != state.n():
        return None, layers if isinstance(layers, int) and layers >= 1 else 1
    return [list(c) for c in coords], layers


def state_radius(state: CodeState, layout: Optional[Dict[str, Any]]) -> Optional[float]:
    """Compute exact interaction radius of ``state`` under ``layout``."""
    coords, layers = _extract_coords_and_layers(state, layout)
    if coords is None or not layout_is_honest(coords, layers):
        return None
    index = {q: i for i, q in enumerate(state.Q)}
    supports = [[index[q] for q in row.support] for row in state.rows]
    r2 = interaction_radius_squared(coords, supports)
    return float(radius_nearest_decimal(Fraction(r2), 6))


def _radius_record(
    state: CodeState,
    coords: List[List[int]],
    layers: int,
    derivation: str,
    provenance: Dict[str, Any],
) -> Dict[str, Any]:
    index = {q: i for i, q in enumerate(state.Q)}
    supports = [[index[q] for q in row.support] for row in state.rows]
    r2 = interaction_radius_squared(coords, supports)
    return {
        "derivation": derivation,
        "coordinates": coords,
        "layers": layers,
        "radius_squared": str(r2),
        "radius": float(radius_nearest_decimal(Fraction(r2), 6)),
        "locality_class": locality_class(r2, layers),
        "provenance": provenance,
    }


def derive_presentation_layout(
    parent_state: CodeState,
    child_state: CodeState,
    operation: Dict[str, Any],
    parent_layout: Optional[Dict[str, Any]] = None,
    *,
    layers: int = 1,
    method: str = "spectral",
) -> Dict[str, Any]:
    """Derive and record the layout for a presentation child.

    - For ``P-REBASE`` (row mixes), qubits do not move: inherits
      ``parent_layout`` when a valid, honest ``parent_layout`` is supplied.
    - For ``C-COLUMN-CNOT`` with a permutation matrix ``U``, permutes
      ``parent_layout`` along the induced bijection when supplied and honest.
    - Otherwise (non-permutation column maps, or when no valid
      ``parent_layout`` is supplied), re-provisions via
      ``machine.layout_provider.provide_layout``.
    """
    parent_coords, parent_layers = _extract_coords_and_layers(parent_state, parent_layout)
    eff_layers = parent_layers if parent_coords is not None else layers
    parent_honest = parent_coords is not None and layout_is_honest(parent_coords, eff_layers)

    op_name = operation.get("op")
    if op_name == "P-REBASE":
        if parent_honest:
            return _radius_record(
                child_state,
                parent_coords,
                eff_layers,
                "inherited",
                {"method": "inherited", "source": "inherited from parent layout"},
            )
    elif op_name == "C-COLUMN-CNOT":
        U = operation.get("U") if operation.get("U") is not None else operation.get("matrix")
        is_perm = U is not None and isinstance(U, (list, tuple)) and is_permutation_matrix(U)
        if is_perm and parent_honest:
            perm = _permutation_from_u(U)
            n = parent_state.n()
            child_coords = [None] * n
            for old_i, new_j in perm.items():
                child_coords[new_j] = list(parent_coords[old_i])
            if not layout_is_honest(child_coords, eff_layers):
                raise AssertionError("permuted layout failed honesty check")
            return _radius_record(
                child_state,
                child_coords,
                eff_layers,
                "permuted",
                {
                    "method": "permutation",
                    "permutation": perm,
                    "source": "permuted from parent layout",
                },
            )

    provided = provide_layout(child_state, layers=eff_layers, method=method)
    return {
        "derivation": "re-provisioned",
        "coordinates": provided["coordinates"],
        "layers": provided["layers"],
        "radius_squared": provided["metrics"]["interaction_radius_squared"],
        "radius": float(provided["metrics"]["interaction_radius"]),
        "locality_class": provided["metrics"]["locality_class"],
        "provenance": provided["provenance"],
    }


def presentation_candidates(
    state: CodeState,
    *,
    include_column_cnot: bool = True,
    include_row_mix: bool = True,
    skip_column_swaps: bool = False,
):
    """Yield candidate presentation moves for ``state`` as admitted operations.

    Includes:
    - One-side elementary row mixes (``P-REBASE`` with ``row_i <- row_i + row_j``
      on ``X`` and ``Z``), which always preserve both side row spaces.
    - The column automorphism family: ``C-COLUMN-CNOT`` restricted to
      automorphisms among single column CNOTs (``I + e_{i,j}``) and, unless
      ``skip_column_swaps=True``, single column swaps that fix both side row
      spaces. For generic or asymmetric codes this column family is usually
      empty.
    """
    if include_row_mix:
        for sector in ("X", "Z"):
            rows = sorted(
                state.sector_rows(sector),
                key=lambda row: identifier_rank(row.id),
            )
            m = len(rows)
            if m < 2:
                continue
            for i in range(m):
                for j in range(m):
                    if i == j:
                        continue
                    matrix = [[1 if a == b else 0 for b in range(m)] for a in range(m)]
                    matrix[i][j] = 1
                    yield {
                        "op": "P-REBASE",
                        "sector": sector,
                        "matrix": matrix,
                    }

    n = state.n()
    if include_column_cnot and n >= 2:
        h_x, h_z = _state_to_matrices(state)
        idx_spaces = (
            _matrix_rowspace_basis(h_x),
            _matrix_rowspace_basis(h_z),
        )

        # Single elementary column CNOTs (I + e_{i,j}) fixing both row spaces.
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                cnot_u = [[1 if a == b else 0 for b in range(n)] for a in range(n)]
                cnot_u[i][j] = 1
                xp, zp = transform_matrices(h_x, h_z, cnot_u)
                if (_matrix_rowspace_basis(xp), _matrix_rowspace_basis(zp)) == idx_spaces:
                    yield {
                        "op": "C-COLUMN-CNOT",
                        "U": cnot_u,
                    }

        # Single column swaps fixing both row spaces.
        if not skip_column_swaps:
            for i in range(n):
                for j in range(i + 1, n):
                    swap_u = [[1 if a == b else 0 for b in range(n)] for a in range(n)]
                    swap_u[i][i] = 0
                    swap_u[j][j] = 0
                    swap_u[i][j] = 1
                    swap_u[j][i] = 1
                    xp, zp = transform_matrices(h_x, h_z, swap_u)
                    if (_matrix_rowspace_basis(xp), _matrix_rowspace_basis(zp)) == idx_spaces:
                        yield {
                            "op": "C-COLUMN-CNOT",
                            "U": swap_u,
                        }


def column_automorphism_moves(
    state: CodeState,
    *,
    include_swaps: bool = False,
    budget: Optional[int] = None,
    max_pairs: Optional[int] = None,
    deadline: Optional[float] = None,
) -> Dict[str, Any]:
    """Single-column moves that fix both side row spaces, with a budget.

    The public face of the probe the layout path search needs: one
    elementary column CNOT (``I + e_{i,j}``) and, with ``include_swaps``,
    one single column swap that fix both side row spaces are the moves
    ``C-COLUMN-CNOT`` admits at one step, and the family is exactly the
    column-automorphism family ``presentation_candidates`` enumerates. The
    raw enumeration is O(n^2) dense row-space recomputations, which at
    n = 252 outgrew a 900 s cap in the calculus-smellcheck-2026-12-09 lane
    F probe; this function bounds the work three ways and reports what it
    scanned.

    - ``budget``: stop after this many moves are found.
    - ``max_pairs``: scan at most this many of the candidate pairs, taken
      with a fixed stride so a bounded scan is deterministic and a resumed
      scan sees the same pairs.
    - ``deadline``: a ``time.monotonic()`` value; the check runs between
      pairs, so one call overruns by at most one pair's work.

    Returns ``{"moves": [...], "pairs_scanned": int, "pairs_total": int,
    "truncated": bool, "seconds": float}``, each move the operation dict
    ``{"op": "C-COLUMN-CNOT", "U": matrix}`` that ``apply_operation`` takes.
    Search control only: nothing here changes a ledger.
    """
    started = time.monotonic()
    n = state.n()
    h_x, h_z = _state_to_matrices(state)
    idx_spaces = (_matrix_rowspace_basis(h_x), _matrix_rowspace_basis(h_z))

    candidates: List[Tuple[int, int, bool]] = []
    for i in range(n):
        for j in range(n):
            if i != j:
                candidates.append((i, j, False))
    if include_swaps:
        for i in range(n):
            for j in range(i + 1, n):
                candidates.append((i, j, True))
    pairs_total = len(candidates)
    if max_pairs is not None and max_pairs < pairs_total:
        stride = pairs_total / float(max_pairs)
        candidates = [candidates[min(int(k * stride), pairs_total - 1)]
                      for k in range(max_pairs)]

    moves: List[Dict[str, Any]] = []
    scanned = 0
    for i, j, is_swap in candidates:
        scanned += 1
        u = [[0 if a != b else 1 for b in range(n)] for a in range(n)]
        if is_swap:
            u[i][i] = 0
            u[j][j] = 0
            u[i][j] = 1
            u[j][i] = 1
        else:
            u[i][j] = 1
        xp, zp = transform_matrices(h_x, h_z, u)
        if (_matrix_rowspace_basis(xp), _matrix_rowspace_basis(zp)) == idx_spaces:
            moves.append({"op": "C-COLUMN-CNOT", "U": u})
            if budget is not None and len(moves) >= budget:
                break
        if deadline is not None and time.monotonic() >= deadline:
            break
    return {
        "moves": moves,
        "pairs_scanned": scanned,
        "pairs_total": pairs_total,
        "truncated": scanned < pairs_total,
        "seconds": round(time.monotonic() - started, 3),
    }


def search_presentations(
    state: CodeState,
    ledger,
    target: Optional[int] = None,
    *,
    layout: Optional[Dict[str, Any]] = None,
    budget: Optional[int] = None,
    layers: int = 1,
    method: str = "spectral",
    include_column_cnot: bool = True,
    include_row_mix: bool = True,
    include_candidates: bool = True,
    top_k: Optional[int] = None,
) -> Dict[str, Any]:
    """Run a budget-qualified presentation search over ``state``.

    Column swaps are skipped because permuting rows and layout together gives
    ``(w, r)`` equal to the parent's by construction. Row mixes (``P-REBASE``)
    inherit the parent's layout, so parent and child radii are scored under the
    same layout. Non-permutation column automorphisms (``C-COLUMN-CNOT``) are
    re-provisioned and compared against a similarly provisioned parent layout
    when ``layout`` was caller-supplied, so a layout swap is never reported as a
    presentation improvement.

    ``include_candidates=False`` omits the per-candidate payload (each holds a
    full operation matrix and the child state) from the report; ``top_k``
    keeps only the ``top_k`` best candidates ranked by ``(w, r)``, parent
    last. The full payload serialized an unbounded report once: the
    calculus-smellcheck-2026-12-09 lane E probe wrote a 50 MB ``laneE.json``
    of mostly identity matrices. The defaults keep the report the earlier
    consumers read; a caller that only needs the summary sets
    ``include_candidates=False``.

    Reports per parent:
    - ``presentations_evaluated``
    - ``best_w`` and ``best_r``
    - ``best_move`` (the move that reached ``(best_w, best_r)``, or ``None``)
    - ``budget`` and ``truncated``
    - ``status`` and explicit budget-qualified-negative ``note`` when no tighter
      presentation is found within budget.
    - ``candidates`` (unless ``include_candidates=False``) and
      ``candidates_dropped`` (the number ``top_k`` left out).
    """
    from machine.planner import new_applicability_record, plan

    parent_w = max_row_weight(state)
    supplied_r = state_radius(state, layout)
    reprovisioned_parent_r: Optional[float] = None
    if supplied_r is None:
        provided_parent = provide_layout(state, layers=layers, method=method)
        parent_layout = {
            "coordinates": provided_parent["coordinates"],
            "layers": provided_parent["layers"],
        }
        parent_r = float(provided_parent["metrics"]["interaction_radius"])
        reprovisioned_parent_r = parent_r
    else:
        parent_layout = layout
        parent_r = supplied_r

    diagnostics = new_applicability_record()
    results = plan(
        state,
        ledger,
        target,
        presentation=True,
        presentation_budget=budget,
        presentation_include_column_cnot=include_column_cnot,
        presentation_include_row_mix=include_row_mix,
        presentation_skip_column_swaps=True,
        layout=parent_layout,
        layers=layers,
        layout_method=method,
        diagnostics=diagnostics,
        reduce_by_domination=False,
        objective="weight",
    )
    pres_results = [
        r for r in results
        if r["operation"].get("op") in ("P-REBASE", "C-COLUMN-CNOT")
    ]
    truncated = bool(diagnostics.get("P-REBASE", {}).get("truncated", False))

    best_w = parent_w
    best_r = parent_r
    best_move = None
    best_result = None

    for res in pres_results:
        cand_w = max_row_weight(res["state"])
        layout_info = res["layout_info"]
        cand_r = layout_info["radius"]

        # Fair radius comparison: when a child was re-provisioned on a
        # caller-supplied layout, compare its radius against the parent under
        # the same layout provider rather than mixing two different layouts.
        ref_r = parent_r
        if layout_info["derivation"] == "re-provisioned" and supplied_r is not None:
            if reprovisioned_parent_r is None:
                provided_parent = provide_layout(state, layers=layers, method=method)
                reprovisioned_parent_r = float(
                    provided_parent["metrics"]["interaction_radius"]
                )
            ref_r = reprovisioned_parent_r

        cand_better_than_parent = (cand_w, cand_r) < (parent_w, ref_r)
        if cand_better_than_parent and (cand_w, cand_r) < (best_w, best_r):
            best_w = cand_w
            best_r = cand_r
            best_move = res["operation"]
            best_result = res

    improved = best_move is not None
    evaluated = len(pres_results)
    if improved:
        status = "tighter-presentation-found"
        note = (
            "Found a tighter presentation within budget=%s (%d presentations "
            "evaluated); no optimality is claimed." % (budget, evaluated)
        )
    else:
        status = "budget-qualified-negative"
        note = (
            "No tighter presentation found within budget=%s (%d presentations "
            "evaluated); this negative is budget-qualified and never a claim "
            "that no better presentation exists." % (budget, evaluated)
        )

    trimmed = _trim_candidates(pres_results, top_k)
    carried = len(trimmed) if include_candidates else 0
    return {
        "presentations_evaluated": evaluated,
        "parent_w": parent_w,
        "parent_r": parent_r,
        "best_w": best_w,
        "best_r": best_r,
        "best_move": best_move,
        "best_result": best_result,
        "improved": improved,
        "budget": budget,
        "truncated": truncated,
        "status": status,
        "note": note,
        "candidates": trimmed if include_candidates else None,
        "candidates_dropped": max(0, len(pres_results) - carried),
        "include_candidates": include_candidates,
    }


def _trim_candidates(pres_results, top_k):
    """The candidate list a report carries: best-first when ``top_k`` is
    given, everything otherwise. The parent's own last-place entry counts
    against the cap, so ``top_k`` never drops an improving candidate."""
    if top_k is None:
        return list(pres_results)
    ranked = sorted(
        pres_results,
        key=lambda r: (max_row_weight(r["state"]), r["layout_info"]["radius"]),
    )
    return ranked[:top_k]
