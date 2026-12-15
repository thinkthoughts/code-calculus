"""Extracted module from machine/priced_calculus.py."""

import copy
import re
import itertools
import json
import math
from collections import deque
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

from machine.gf2 import *
from machine.state import *
from machine.connectivity import *
from machine.layout import *
from machine.tower_prices import *

@dataclass(frozen=True)
class Interval:
    """Closed integer interval; None denotes +infinity at either endpoint."""

    lower: Optional[int]
    upper: Optional[int]

    def __post_init__(self):
        for endpoint in (self.lower, self.upper):
            if endpoint is not None and (isinstance(endpoint, bool)
                                        or not isinstance(endpoint, int)):
                raise ValueError("distance endpoints must be integers")
        if self.lower is not None and self.lower < 0:
            raise ValueError("distance lower bounds are nonnegative")
        if self.upper is not None and self.upper < 0:
            raise ValueError("distance upper bounds are nonnegative")
        if self.lower is None and self.upper is not None:
            raise ValueError("an infinite lower endpoint requires an infinite upper endpoint")
        if self.lower is not None and self.upper is not None and self.lower > self.upper:
            raise ValueError("empty interval")

    def staged_distance_check(self, state, *args, **kwargs):
        from machine import planner as _planner
        return _planner.staged_distance_check(state, *args, **kwargs)

    def staged_check(self, state, *args, **kwargs):
        return self.staged_distance_check(state, *args, **kwargs)

    def as_json(self):
        return {
            "lower": "inf" if self.lower is None else self.lower,
            "upper": "inf" if self.upper is None else self.upper,
        }

def _min_upper(left, right):
    if left is None:
        return right
    if right is None:
        return left
    return min(left, right)


def _max_lower(left, right):
    """The larger of two lower endpoints; None (+inf) absorbs."""
    if left is None or right is None:
        return None
    return max(left, right)

def peel_unit_in_span(state, qubit, sector):
    """Whether e_q lies in the span of the displayed ``sector`` rows.

    The premise of the exact `E-PEEL` cell of
    spec/OPERATIONAL_SEMANTICS.md §4.61, decided by elimination on the
    display; no distance is computed.
    """
    if qubit not in state.Q:
        return False
    return in_span(support_mask((qubit,)),
                   [row.mask for row in state.sector_rows(sector)])


# Every distance of a graft's child is at least 2: the coverage guard puts
# every child qubit in a row of each sector, so no weight-1 vector is a
# logical (spec/OPERATIONAL_SEMANTICS.md §4.63, Lemma 6; T1, admitted
# 2026-12-11).
GRAFT_FLOOR = 2


def _graft_floor(lower):
    """Raise a graft lower endpoint to the floor 2; None (+inf) stays."""
    if lower is None:
        return None
    return max(GRAFT_FLOOR, lower)


def _transport_interval(lower, upper):
    """Build a transported interval, refusing a contradictory one.

    A carried endpoint contradicted by a witness or a price is a failed
    premise of the transport rule, not a crash and not a widened interval:
    it is `no_derivation`, one of the three outcomes of
    `spec/TERM_LANGUAGE.md` 5.
    """
    try:
        return Interval(lower, upper)
    except ValueError as exc:
        raise NoDerivation("interval transport is inconsistent: %s" % exc)

def _copy_small_mapping(entry):
    """Shallow copy of a small mapping, with explicit copies of any nested
    lists/dicts. Used for witness and condition entries so that mutation of a
    copied ledger cannot leak back into the original."""
    if not isinstance(entry, dict):
        return entry
    copied = dict(entry)
    for key, value in list(copied.items()):
        if isinstance(value, list):
            copied[key] = list(value)
        elif isinstance(value, dict):
            copied[key] = dict(value)
    return copied

def _copy_witnesses(witnesses):
    if isinstance(witnesses, dict):
        return {side: [_copy_small_mapping(w) for w in entries]
                for side, entries in witnesses.items()}
    return witnesses

def _copy_conditions(conditions):
    if isinstance(conditions, list):
        return [_copy_small_mapping(c) for c in conditions]
    return conditions

# Labels a witness may carry for the depth of the search that found it
# (`witness_confidence` in machine/entrypoints.py maps a trial count to one).
WITNESS_CONFIDENCE_LABELS = ("deep", "screened")


# The condition `DistanceLedger.glue_lower_bounds` records. ``status`` is
# the ledger's own word for an unconditional transport (``structural``, as
# the `C-ADD-CHECK` condition uses), not a spec/CLAIMS.md evidence status;
# the endpoints it yields stay conditional on the factors' own conditions.
GLUE_LOWER_CONDITION = {
    "cell": "E-GLUE lower endpoints (certificate-free, OPERATIONAL_SEMANTICS §4.31)",
    "status": "structural",
    "source": ("JUDGMENT_LAYER.md §2b E-GLUE row and OPERATIONAL_SEMANTICS.md "
               "§4.31: each glued distance is at least the minimum of the "
               "factors' (the direct sum, then added checks, which never lower "
               "a distance)"),
    "sets_endpoint": "lower",
    "admitted_evaluation": False,
    "note": ("not an admitted E-GLUE evaluation: no seam certificate was "
             "supplied or checked; the lower endpoints rest on the factors' "
             "conditions listed with this one, and upper endpoints come only "
             "from factor witnesses revalidated in the child"),
}


def close_full_lower(full_lower, lower_x, lower_z):
    """The full-distance lower endpoint, raised to the sector minimum.

    ``d = min(d_X, d_Z)`` for every CSS code, so when both sector lower
    endpoints are known, ``max(full_lower, min(lower_x, lower_z))`` is a
    valid full lower endpoint. This is the closure the `C-ADD-CHECK`
    transport applies (an unknown ``full_lower`` counts as 0, as there);
    with a sector lower endpoint unknown, ``full_lower`` is returned as is.
    """
    if lower_x is None or lower_z is None:
        return full_lower
    current = 0 if full_lower is None else full_lower
    return max(current, min(lower_x, lower_z))


def close_sector_uppers(ledger):
    """The sector-upper clause of the reduced-product closure (T3).

    spec/JUDGMENT_LAYER.md §8.8, clause admitted 2026-12-11: when
    ``L_Z > U_d``, every pair with ``min(d_X, d_Z) <= U_d`` has
    ``d_X <= U_d``, so ``U_X`` is lowered to ``min(U_X, U_d)``; and the same
    with the sectors exchanged (spec/OPERATIONAL_SEMANTICS.md §4.63, (F4)).
    Mutates and returns ``ledger``. An infinite lower endpoint (``None``)
    exceeds every finite ``U_d``.
    """
    full_upper = ledger.full.upper
    if full_upper is None:
        return ledger
    for side, other in (("X", "Z"), ("Z", "X")):
        other_lower = ledger.sector[other].lower
        if other_lower is None or other_lower > full_upper:
            current = ledger.sector[side]
            ledger.sector[side] = _transport_interval(
                current.lower, _min_upper(current.upper, full_upper))
    return ledger


def glue_seam_states(left_state, right_state, seams):
    """The states the glue factors through, in order.

    OPERATIONAL_SEMANTICS.md §4.31, *State update*: the glue is the direct
    sum followed by the seam additions in order. Returns ``[direct_sum,
    after seam 1, ..., after seam m]``; refuses as `CodeState.direct_sum`
    and `CodeState.add_check` do, and with `Malformed` on a seam that is not
    a ``(sector, support)`` pair.
    """
    if not isinstance(left_state, CodeState) or not isinstance(right_state, CodeState):
        raise Malformed("E-GLUE factor states must be CodeStates")
    if not isinstance(seams, (list, tuple)):
        raise Malformed("E-GLUE seam checks must be a list of (sector, support) pairs")
    states = [CodeState.direct_sum(left_state, right_state)]
    for seam in seams:
        if not (isinstance(seam, (list, tuple)) and len(seam) == 2):
            raise Malformed("E-GLUE seam check must be a (sector, support) pair")
        sector, support = seam
        if not isinstance(support, (list, tuple)):
            raise Malformed("E-GLUE seam check support must be a list or tuple")
        states.append(states[-1].add_check(sector, list(support)))
    return states


def check_glue_child(left_state, right_state, seams, child_state):
    """Refuse unless ``child_state`` is the glue of the two factor states
    along ``seams``: same ``Q``, labeled rows and ``used`` as the direct sum
    with the seam checks added in order (`glue_seam_states`). Raises
    `NoDerivation` on a mismatch."""
    if not isinstance(child_state, CodeState):
        raise Malformed("E-GLUE child_state must be a CodeState")
    if glue_seam_states(left_state, right_state, seams)[-1] != child_state:
        raise NoDerivation("E-GLUE child_state is not the direct sum of the "
                           "factors with these seam checks added")


def _glue_transport(left, right, child_state):
    """The `E-GLUE` interval transformer shared by `DistanceLedger.glue` and
    `DistanceLedger.glue_lower_bounds` (JUDGMENT_LAYER.md §2b, §2e).

    Lower endpoints: the minimum of the two factors' in every sector and the
    full distance, the full one then closed by `close_full_lower` (the §2b
    row states the factor minimum as sound, not as the tightest value).
    Upper endpoints: only from the factors' witnesses that revalidate in
    ``child_state`` (none without one). Conditions: the factors',
    concatenated. No certificate is read here.
    """
    # The factors' witnesses, revalidated in the glued child. A witness
    # of a factor is a candidate only: an X seam check can anticommute
    # with a factor's Z witness, and a seam row can pull a factor witness
    # into the glued span, so each is checked in the child before it is
    # kept (section 4.31, instance-wise equality).
    carried = {"X": [], "Z": []}
    if child_state is not None:
        for side in ("X", "Z"):
            seen = set()
            for witness in left.witnesses[side] + right.witnesses[side]:
                support = tuple(sorted(witness["support"]))
                try:
                    validate_witness(child_state, side, support, witness["value"])
                except NoDerivation:
                    continue
                if support in seen:
                    continue
                seen.add(support)
                carried[side].append({
                    "support": list(support), "value": witness["value"],
                    "source": "factor witness revalidated in the glued child"})
    # Every upper endpoint, the Z sector's included, starts unknown and
    # is set below only from witnesses revalidated in the child:
    # d_Z(Q) <= min(d_A, d_B) holds exactly when a minimum-weight factor
    # Z logical is still a Z logical of the child (§4.33(ii)), which is a
    # validate_witness call, not a consequence of equal move words.
    sectors = {side: Interval(_min_upper(left.sector[side].lower,
                                         right.sector[side].lower), None)
               for side in ("X", "Z")}
    for side in ("X", "Z"):
        witness_upper = min((w["value"] for w in carried[side]), default=None)
        sectors[side] = _transport_interval(
            sectors[side].lower, _min_upper(sectors[side].upper, witness_upper))
    merged_full_lower = close_full_lower(
        _min_upper(left.full.lower, right.full.lower),
        sectors["X"].lower, sectors["Z"].lower)
    return DistanceLedger(
        _transport_interval(merged_full_lower,
                            _min_upper(sectors["X"].upper, sectors["Z"].upper)),
        sectors,
        carried,
        left.conditions + right.conditions,
    )


# --- Homotopy transport (spec/JUDGMENT_LAYER.md §2p) ---------------------
#
# Matrices are row-major 0/1 lists indexed by position in ``sorted(Q)``:
# bit/column ``j`` of a state with qubit tuple ``Q`` is position ``j``,
# i.e. qubit ``Q[j]``, never the label bit ``1 << Q[j]``.  Internally a
# matrix is a list of row bitmasks (bit ``j`` = column ``j``).

def _positional_row_masks(state, sector):
    """Displayed ``sector`` row supports as bitmasks over positions in Q."""
    position_of = {q: i for i, q in enumerate(state.Q)}
    masks = []
    for row in state.sector_rows(sector):
        mask = 0
        for q in row.support:
            mask |= 1 << position_of[q]
        masks.append(mask)
    return masks


def _boundary_matrix_rows(state, sector):
    r"""Rows of the boundary matrix whose columns are the ``sector`` rows.

    For sector ``Z`` this is $\partial_2$ ($n \times |Z|$): column ``j`` is
    the $j$-th displayed Z row.  Row ``i`` (a qubit position) has bit ``j``
    when the $j$-th Z row contains that qubit.
    """
    rows = _positional_row_masks(state, sector)
    out = []
    for i in range(len(state.Q)):
        mask = 0
        for j, row_mask in enumerate(rows):
            if (row_mask >> i) & 1:
                mask |= 1 << j
        out.append(mask)
    return out


def _parse_binary_matrix(raw, nrows, ncols, label):
    """Parse a row-major 0/1 matrix of exact shape; Malformed otherwise."""
    if not isinstance(raw, (list, tuple)) or len(raw) != nrows:
        raise Malformed(
            "homotopy transport map %s must be a %dx%d row-major 0/1 matrix"
            % (label, nrows, ncols))
    rows = []
    for raw_row in raw:
        if not isinstance(raw_row, (list, tuple)) or len(raw_row) != ncols:
            raise Malformed(
                "homotopy transport map %s must be a %dx%d row-major 0/1 matrix"
                % (label, nrows, ncols))
        mask = 0
        for j, entry in enumerate(raw_row):
            if isinstance(entry, bool) or entry not in (0, 1) \
                    or not isinstance(entry, int):
                raise Malformed(
                    "homotopy transport map %s entries must be 0 or 1" % label)
            if entry:
                mask |= 1 << j
        rows.append(mask)
    return rows


def _mat_mul(left_rows, right_rows):
    """Product of row-mask matrices: ``left_rows`` over ``right_rows``."""
    out = []
    for mask in left_rows:
        result = 0
        j = 0
        m = mask
        while m:
            if m & 1:
                result ^= right_rows[j]
            m >>= 1
            j += 1
        out.append(result)
    return out


def _mat_add(left_rows, right_rows):
    return [a ^ b for a, b in zip(left_rows, right_rows)]


def _mat_vec_mul(rows, vec):
    out = 0
    for i, mask in enumerate(rows):
        if (mask & vec).bit_count() % 2:
            out |= 1 << i
    return out


def _col_weight(rows, ncols):
    """Largest column weight of a row-mask matrix (0 when there are none)."""
    weights = [0] * ncols
    for mask in rows:
        m = mask
        j = 0
        while m:
            if m & 1:
                weights[j] += 1
            m >>= 1
            j += 1
    return max(weights, default=0)


def _row_weight(rows):
    return max((mask.bit_count() for mask in rows), default=0)


def _lemma1_premise_holds(ref_state, state, sector, map_rows):
    r"""The Lemma 1 premise for one sector, decided by kernel bases.

    ``map_rows`` is $L\colon B_1\to A_1$ over qubit positions.  For the
    Z sector the cycles of a state are $\ker H_X$ (vectors orthogonal to
    the X rows) and the boundaries are the span of the Z rows; for the X
    sector the transposed reading (cycles $\ker H_Z$, boundaries the X
    span).  The premise is (a) every cycle of $B$ maps to a cycle of $A$,
    checked on a kernel basis of $B$ (linearity extends it), and (b)
    $\{z\in Z_1(B): Lz\in B_1(A)\}\subseteq B_1(B)$, checked by computing a
    basis of that preimage as the projection of the kernel of the combined
    system $H^{\mathrm{opp}}_B z=0$, $Lz+\partial^{\mathrm{same}}_A y=0$ and
    testing each projected basis vector against the span of $B$'s
    same-sector rows (a subspace test on a spanning set).
    """
    opposite = "Z" if sector == "X" else "X"
    cycles_b_rows = _positional_row_masks(state, opposite)
    cycles_a_rows = _positional_row_masks(ref_state, opposite)
    bounds_b = _positional_row_masks(state, sector)
    bounds_a = _positional_row_masks(ref_state, sector)
    n_b = len(state.Q)
    # (a) cycles map to cycles.
    for cycle in nullspace_basis(cycles_b_rows, n_b):
        image = _mat_vec_mul(map_rows, cycle)
        for row_mask in cycles_a_rows:
            if (image & row_mask).bit_count() % 2:
                return False
    # (b) nontriviality: kernel of the combined system, projected to z.
    n_bound_a = len(bounds_a)
    system_rows = list(cycles_b_rows)
    for i, l_row in enumerate(map_rows):
        row = l_row
        for j, bound in enumerate(bounds_a):
            if (bound >> i) & 1:
                row |= 1 << (n_b + j)
        system_rows.append(row)
    z_mask = (1 << n_b) - 1 if n_b else 0
    for solution in nullspace_basis(system_rows, n_b + n_bound_a):
        if not in_span(solution & z_mask, bounds_b):
            return False
    return True


class DistanceLedger:
    """Consumer-side distance intervals, separate from CodeState."""

    def __init__(self, full, sector, witnesses=None, conditions=None):
        self.full = full
        self.sector = dict(sector)
        # Copy the caller's witness and condition entries, so that the ledger
        # never aliases data owned by the caller.  A witness keeps the
        # confidence label it was given and gets none otherwise: the label
        # describes how deep the search that found the witness went, and the
        # ledger has no basis for inventing one.
        self.witnesses = _copy_witnesses({
            "X": (witnesses or {}).get("X", []),
            "Z": (witnesses or {}).get("Z", []),
        })
        self.conditions = _copy_conditions(conditions or [])

    @classmethod
    def unknown(cls):
        """Return an uninformative ``[0, +inf)`` ledger with no witnesses or conditions."""
        return cls(Interval(0, None), {"X": Interval(0, None), "Z": Interval(0, None)})

    @classmethod
    def for_constructed(cls, state, lower_bounds=None, witnesses=None, constructor_cell=None, intervals=None):
        """The ledger of a freshly constructed state (spec/JUDGMENT_LAYER.md
        sections 2g and 2g.1, spec/OPERATIONAL_SEMANTICS.md section 4.45):
        every interval starts at [0, +inf); a sector or full lower endpoint is
        raised only by a supplied bound with a source or an admitted
        conditional constructor cell, and upper endpoints come only from
        witnesses validated in the constructed state.
        """
        if not isinstance(state, CodeState):
            raise Malformed("for_constructed takes a CodeState")
        lower_bounds = lower_bounds or {}
        if not isinstance(lower_bounds, dict):
            raise Malformed("supplied lower bounds must be an object")
        conditions = []
        values = {}
        for key in ("X", "Z", "d"):
            raw = lower_bounds.get(key, 0)
            if isinstance(raw, dict):
                if not isinstance(raw.get("source"), str) or not raw["source"].strip():
                    raise Malformed("a supplied lower bound needs a source")
                conditions.append({"cell": "input lower bound", "property": key,
                                   "source": raw["source"]})
                raw = raw.get("value", 0)
            elif raw != 0 or not isinstance(raw, int) or isinstance(raw, bool):
                # An unsourced bare number would raise the endpoint without an
                # `input lower bound` condition, making it indistinguishable
                # from a proved bound (JUDGMENT_LAYER.md §2c). Zero is the
                # default and needs no record.
                raise Malformed(
                    "a supplied lower bound needs a source: use "
                    "{'value': n, 'source': '...'}"
                )
            if not isinstance(raw, int) or isinstance(raw, bool) or raw < 0:
                raise Malformed("supplied lower bounds must be nonnegative integers")
            values[key] = raw

        if constructor_cell is not None:
            if not isinstance(constructor_cell, dict):
                raise Malformed("constructor_cell must be an object")
            c_name = constructor_cell.get("constructor")
            source = constructor_cell.get("source")
            if not isinstance(source, str) or not source.strip():
                raise Malformed("a conditional constructor cell needs a non-empty source")

            def _pos_int(val, label):
                if not isinstance(val, int) or isinstance(val, bool) or val < 1:
                    raise Malformed("%s must be a positive integer" % label)
                return val

            def _pos_or_inf(val, label):
                if val is None or val == "inf":
                    return None
                return _pos_int(val, label)

            if c_name == "L-HGP":
                for req_key in ("d1", "d2", "d1_T", "d2_T"):
                    if req_key not in constructor_cell:
                        raise Malformed("L-HGP conditional cell requires explicit %s" % req_key)
                d1 = _pos_or_inf(constructor_cell["d1"], "L-HGP d1")
                d2 = _pos_or_inf(constructor_cell["d2"], "L-HGP d2")
                d1_t = _pos_or_inf(constructor_cell["d1_T"], "L-HGP d1_T")
                d2_t = _pos_or_inf(constructor_cell["d2_T"], "L-HGP d2_T")
                cell_x = _min_upper(d2, d1_t)
                cell_z = _min_upper(d1, d2_t)
                if cell_x is None or cell_z is None:
                    raise Malformed("L-HGP conditional cell requires at least one finite bound per sector")
                cell_d = min(cell_x, cell_z)
            elif c_name == "L-NESTED-CSS":
                raw_x = constructor_cell.get("d_ker_HZ", constructor_cell.get("d_X"))
                raw_z = constructor_cell.get("d_ker_HX", constructor_cell.get("d_Z"))
                cell_x = _pos_int(raw_x, "L-NESTED-CSS d_ker_HZ")
                cell_z = _pos_int(raw_z, "L-NESTED-CSS d_ker_HX")
                cell_d = min(cell_x, cell_z)
            elif c_name == "A-CONCAT":
                outer_b = constructor_cell.get("outer") or {}
                inner_b = constructor_cell.get("inner") or {}
                block_b = constructor_cell.get("outer_block") or {}
                # k_in is the inner code's logical count (OPERATIONAL_SEMANTICS.md
                # §4.45 item 3), not an optional input: reading a missing value
                # as 1 overstates the cell by up to a factor k_in when the inner
                # code has k_in > 1, so the cell requires it stated.
                if "k_in" not in constructor_cell:
                    raise Malformed("A-CONCAT conditional cell requires explicit k_in "
                                    "(the inner code's logical count)")
                k_in = _pos_int(constructor_cell["k_in"], "A-CONCAT k_in")
                d_ox = _pos_int(constructor_cell.get("d_out_X", outer_b.get("X")), "A-CONCAT d_out_X")
                d_oz = _pos_int(constructor_cell.get("d_out_Z", outer_b.get("Z")), "A-CONCAT d_out_Z")
                d_ix = _pos_int(constructor_cell.get("d_in_X", inner_b.get("X")), "A-CONCAT d_in_X")
                d_iz = _pos_int(constructor_cell.get("d_in_Z", inner_b.get("Z")), "A-CONCAT d_in_Z")
                raw_bx = constructor_cell.get("d_block_X", block_b.get("X"))
                raw_bz = constructor_cell.get("d_block_Z", block_b.get("Z"))
                d_bx = _pos_int(raw_bx, "A-CONCAT d_block_X") if raw_bx is not None else 0
                d_bz = _pos_int(raw_bz, "A-CONCAT d_block_Z") if raw_bz is not None else 0
                eff_ox = max((d_ox + k_in - 1) // k_in, d_bx)
                eff_oz = max((d_oz + k_in - 1) // k_in, d_bz)
                cell_x = eff_ox * d_ix
                cell_z = eff_oz * d_iz
                cell_d = min(cell_x, cell_z)
            elif c_name == "A-PRODUCT":
                cert = constructor_cell.get("display_certificate")
                if not cert or (isinstance(cert, str) and not cert.strip()):
                    raise NoDerivation(
                        "A-PRODUCT conditional distance cell requires an explicit display_certificate")
                if "d_X" in constructor_cell or "d_Z" in constructor_cell:
                    cell_x = _pos_int(constructor_cell.get("d_X"), "A-PRODUCT d_X")
                    cell_z = _pos_int(constructor_cell.get("d_Z"), "A-PRODUCT d_Z")
                    cell_d = min(cell_x, cell_z)
                else:
                    left_b = constructor_cell.get("left") or {}
                    right_b = constructor_cell.get("right") or {}
                    d_ax = _pos_int(constructor_cell.get("d_A_X", left_b.get("X")), "A-PRODUCT d_A_X")
                    d_az = _pos_int(constructor_cell.get("d_A_Z", left_b.get("Z")), "A-PRODUCT d_A_Z")
                    d_bx = _pos_int(constructor_cell.get("d_B_X", right_b.get("X")), "A-PRODUCT d_B_X")
                    d_bz = _pos_int(constructor_cell.get("d_B_Z", right_b.get("Z")), "A-PRODUCT d_B_Z")
                    cell_x = d_ax * d_bx
                    cell_z = d_az * d_bz
                    cell_d = min(cell_x, cell_z)
            elif c_name == "A-DOUBLE":
                wiring = constructor_cell.get("wiring")
                wiring_empty = constructor_cell.get("wiring_empty", not bool(wiring))
                if not wiring_empty:
                    twisted_cert = constructor_cell.get("twisted_certificate")
                    if not twisted_cert or (isinstance(twisted_cert, str) and not twisted_cert.strip()):
                        raise NoDerivation(
                            "A-DOUBLE conditional distance cell with non-empty wiring requires an explicit twisted_certificate")
                    cell_x = _pos_int(constructor_cell.get("d_X"), "A-DOUBLE twisted d_X")
                    cell_z = _pos_int(constructor_cell.get("d_Z"), "A-DOUBLE twisted d_Z")
                    cell_d = min(cell_x, cell_z)
                else:
                    parent_b = constructor_cell.get("parent") or {}
                    d_cx = _pos_int(constructor_cell.get("d_C_X", parent_b.get("X")), "A-DOUBLE d_C_X")
                    d_cz = _pos_int(constructor_cell.get("d_C_Z", parent_b.get("Z")), "A-DOUBLE d_C_Z")
                    conj = constructor_cell.get("conjugate", False)
                    if not isinstance(conj, bool):
                        raise Malformed("A-DOUBLE conjugate must be a boolean")
                    if conj:
                        cell_x = min(d_cx, d_cz)
                        cell_z = min(d_cx, d_cz)
                    else:
                        cell_x = d_cx
                        cell_z = d_cz
                    cell_d = min(cell_x, cell_z)
            else:
                raise Malformed("unsupported conditional constructor cell %r" % (c_name,))

            values["X"] = max(values["X"], cell_x)
            values["Z"] = max(values["Z"], cell_z)
            values["d"] = max(values["d"], cell_d)
            conditions.append({
                "cell": "%s conditional distance cell" % c_name,
                "status": "conditional",
                "source": source,
                "bounds": {"X": cell_x, "Z": cell_z, "d": cell_d},
            })

        validated_witnesses = {"X": [], "Z": []}
        uppers = {"X": None, "Z": None, "d": None}
        intervals = intervals or {}
        if not isinstance(intervals, dict):
            raise Malformed("supplied intervals must be an object")
        for key in ("X", "Z", "d"):
            if key not in intervals:
                continue
            spec = intervals[key]
            if not isinstance(spec, dict):
                raise Malformed("a supplied interval must be an object with lower, upper, source")
            if not isinstance(spec.get("source"), str) or not spec["source"].strip():
                raise Malformed("a supplied interval needs a source")
            lo = spec.get("lower", spec.get("value", 0))
            up = spec.get("upper")
            if not isinstance(lo, int) or isinstance(lo, bool) or lo < 0:
                raise Malformed("supplied lower bounds must be nonnegative integers")
            if up is not None and (not isinstance(up, int) or isinstance(up, bool) or up < 0):
                raise Malformed("supplied upper bounds must be nonnegative integers")
            values[key] = max(values.get(key, 0), lo)
            uppers[key] = _min_upper(uppers.get(key), up)
            conditions.append({"cell": "supplied distance interval", "property": key,
                               "status": "conditional", "source": spec["source"]})
        if witnesses is not None:
            if not isinstance(witnesses, dict) or not set(witnesses).issubset({"X", "Z"}):
                raise Malformed("constructed witnesses must be a dict keyed by 'X' and/or 'Z'")
            for side in ("X", "Z"):
                seen = set()
                for entry in witnesses.get(side, ()):
                    if isinstance(entry, dict):
                        raw_sup = entry.get("support")
                        w_source = entry.get("source", "constructed witness")
                        conf = entry.get("confidence")
                        if conf is not None and conf not in WITNESS_CONFIDENCE_LABELS:
                            raise Malformed("witness confidence must be one of %s"
                                            % ", ".join(WITNESS_CONFIDENCE_LABELS))
                    else:
                        raw_sup = entry
                        w_source = "constructed witness"
                        conf = None
                    if not isinstance(raw_sup, (list, tuple, set, frozenset)):
                        raise Malformed("witness support must be a list of qubit labels")
                    labels = []
                    for q in raw_sup:
                        if isinstance(q, bool) or not isinstance(q, int) or q < 0:
                            raise Malformed("witness qubit labels must be nonnegative integers")
                        labels.append(q)
                    support = tuple(sorted(labels))
                    weight = len(support)
                    validate_witness(state, side, support, weight)
                    if support not in seen:
                        record = {
                            "support": list(support),
                            "value": weight,
                            "source": w_source,
                        }
                        if conf is not None:
                            record["confidence"] = conf
                        validated_witnesses[side].append(record)
                        seen.add(support)
                    uppers[side] = _min_upper(uppers[side], weight)

        values["d"] = max(values["d"], min(values["X"], values["Z"]))
        values["X"] = max(values["X"], values["d"])
        values["Z"] = max(values["Z"], values["d"])
        full_upper = _min_upper(_min_upper(uppers["X"], uppers["Z"]), uppers["d"])
        sec_x = _transport_interval(values["X"], uppers["X"])
        sec_z = _transport_interval(values["Z"], uppers["Z"])
        full_iv = _transport_interval(values["d"], full_upper)
        return cls(full_iv, {"X": sec_x, "Z": sec_z},
                   witnesses=validated_witnesses, conditions=conditions)

    @classmethod
    def from_challenge(cls, state, document, lower_bounds=None, *,
                       document_lower_bound=False):
        """The ledger of an ingested challenge entry or parent-pool record.

        Upper endpoints come from the document's validated witnesses. Lower
        endpoints start at 0 and rise only on a sourced input: an entry of
        ``lower_bounds`` (``{"value": n, "source": "..."}``), or, only when
        the caller passes ``document_lower_bound=True``, the full-distance
        ``distance.lower_bound`` of a qldpc-challenge parent-pool record of
        tier ``exact`` or ``lower_bounded`` (`challenge_lower_bound`),
        recorded as an ``input lower bound`` whose source names the field,
        tier, and slug read. The two combine by max. A full-distance bound
        also raises both sector lower endpoints, since
        ``d = min(d_X, d_Z)``. A bound above a validated witness is
        `Malformed`. By default the document's ``tier`` and ``lower_bound``
        are not read at all.
        """
        lower_bounds = lower_bounds or {}
        if not isinstance(lower_bounds, dict):
            raise Malformed("supplied lower bounds must be an object")
        witnesses = {"X": [], "Z": []}
        conditions = []
        uppers = {"X": None, "Z": None}
        try:
            for side in ("X", "Z"):
                item = document["distance"][side]
                support = tuple(sorted(item["witness"]))
                weight = item["value"]
                validate_witness(state, side, support, weight)
                witnesses[side].append({"support": list(support), "value": weight,
                                        "source": "qldpc-challenge witness"})
                uppers[side] = weight
        except (KeyError, TypeError) as exc:
            raise Malformed("challenge distance witness is incomplete: %s" % exc)
        side_bounds = {}
        for side in ("X", "Z"):
            raw = lower_bounds.get(side, 0)
            if isinstance(raw, dict):
                if not isinstance(raw.get("source"), str) or not raw["source"].strip():
                    raise Malformed("a supplied lower bound needs a source")
                conditions.append({"cell": "input lower bound", "property": side,
                                   "source": raw["source"]})
                raw = raw.get("value", 0)
            elif raw != 0 or not isinstance(raw, int) or isinstance(raw, bool):
                raise Malformed(
                    "a supplied lower bound needs a source: use "
                    "{'value': n, 'source': '...'}"
                )
            if not isinstance(raw, int) or isinstance(raw, bool) or raw < 0:
                raise Malformed("supplied lower bounds must be nonnegative integers")
            try:
                side_bounds[side] = Interval(raw, uppers[side])
            except ValueError as exc:
                raise Malformed("supplied lower bound contradicts the witness: %s" % exc)
        d_lower = lower_bounds.get("d", 0)
        if isinstance(d_lower, dict):
            if not isinstance(d_lower.get("source"), str) or not d_lower["source"].strip():
                raise Malformed("a supplied lower bound needs a source")
            conditions.append({"cell": "input lower bound", "property": "d",
                               "source": d_lower["source"]})
            d_lower = d_lower.get("value", 0)
        elif d_lower != 0 or not isinstance(d_lower, int) or isinstance(d_lower, bool):
            raise Malformed(
                "a supplied lower bound needs a source: use "
                "{'value': n, 'source': '...'}"
            )
        if not isinstance(d_lower, int) or isinstance(d_lower, bool) or d_lower < 0:
            raise Malformed("supplied lower bounds must be nonnegative integers")
        if document_lower_bound:
            carried = challenge_lower_bound(document)
            if carried is not None and carried["value"] > d_lower:
                d_lower = carried["value"]
                conditions.append({"cell": "input lower bound", "property": "d",
                                   "source": carried["source"]})
        side_min_lower = min(
            (bound.lower for bound in side_bounds.values() if bound.lower is not None),
            default=None,
        )
        if d_lower:
            try:
                side_bounds = {
                    side: Interval(max(bound.lower if bound.lower is not None else 0, d_lower),
                                   bound.upper)
                    for side, bound in side_bounds.items()
                }
            except ValueError as exc:
                raise Malformed("supplied lower bound contradicts the witness: %s" % exc)
        full_lower = max(d_lower, side_min_lower or 0)
        full_upper = _min_upper(uppers["X"], uppers["Z"])
        if full_upper is not None and full_lower > full_upper:
            raise Malformed("supplied lower bound contradicts the witness")
        return cls(Interval(full_lower, full_upper), side_bounds, witnesses, conditions)

    def copy(self):
        return DistanceLedger(
            self.full,
            self.sector,
            _copy_witnesses(self.witnesses),
            _copy_conditions(self.conditions),
        )

    def record_witness(self, state, side, support, source="consumer witness",
                       confidence=None, trials=None, depth=None):
        if confidence is not None and confidence not in WITNESS_CONFIDENCE_LABELS:
            raise Malformed("witness confidence must be one of %s"
                            % ", ".join(WITNESS_CONFIDENCE_LABELS))
        support = tuple(sorted(support))
        weight = len(support)
        validate_witness(state, side, support, weight)
        entry = {"support": list(support), "value": weight, "source": source}
        if confidence is not None:
            entry["confidence"] = confidence
        if trials is not None:
            entry["trials"] = trials
        if depth is not None:
            entry["depth"] = depth
        self.witnesses[side].append(entry)

    def _valid_witnesses(self, state, side):
        valid = []
        seen = set()
        for witness in self.witnesses[side]:
            support = tuple(sorted(witness["support"]))
            try:
                validate_witness(state, side, support, witness["value"])
            except NoDerivation:
                continue
            if support not in seen:
                kept = {"support": list(support), "value": witness["value"],
                        "source": witness.get("source", "consumer witness")}
                if witness.get("confidence") is not None:
                    kept["confidence"] = witness["confidence"]
                valid.append(kept)
                seen.add(support)
        return valid

    def propagate(self, operation, new_state, hypothesis=None, observations=None,
                  parent_state=None, lower_bound_mode="direction2"):
        """Apply the licensed interval rule; hypotheses are never inferred.

        `parent_state` carries the state before the step, for hypothesis
        cells whose cheap structural side is computed rather than trusted
        (direct-sum extinction, and, since the sector split, the deleted sector of a
        priced `C-DELETE-CHECK`). A priced deletion without `parent_state`
        has no derivation.
        """
        hypothesis = hypothesis or {}
        observations = observations or {}
        # Sector upper endpoints a `C-ADD-CHECK` cell licenses for the child
        # (the gauging pin, T4); every other addition upper endpoint is
        # rebuilt from child-valid witnesses in the tail.
        add_pinned_upper = {}
        extinction_applied = False
        extinction_factor = None
        if not isinstance(hypothesis, dict) or not isinstance(observations, dict):
            raise Malformed("hypotheses and observations must be objects")
        supplied_lb = hypothesis.get("lower_bounds")
        if supplied_lb is not None and supplied_lb != {}:
            raise NoDerivation(
                "supplied lower_bounds are not a licensed propagate hypothesis; "
                "use a sourced constructor or conditional cell"
            )
        if not isinstance(operation, dict) or not isinstance(operation.get("op"), str):
            raise Malformed("operation must be an object with a string 'op'")
        out = self.copy()
        op = operation["op"]
        if op == "C-SKIP":
            pass
        elif op == "C-ADD-CHECK":
            # Every licensed addition rule only raises lower endpoints
            # (distance cannot decrease under an added check). Hypotheses on
            # one step compose by max of lower endpoints: each block reads
            # the running `out`, not the parent ledger, so a sector-aware
            # price and a rank-completion cell on the same step tighten
            # instead of overwriting.
            strict = hypothesis.get("strict_improvement")
            if strict is not None:
                if not isinstance(strict, dict):
                    raise NoDerivation("strict-improvement hypothesis must be an object")
                old = self.full
                base = strict.get("base_distance")
                if (old.lower is None or old.upper is None or old.lower != old.upper
                        or not isinstance(base, int) or isinstance(base, bool)
                        or base != old.lower
                        or strict.get("all_minimum_classes_killed") is not True
                        or not isinstance(strict.get("enumeration_id"), str)
                        or not strict.get("enumeration_id").strip()):
                    raise NoDerivation("strict-improvement hypothesis is incomplete or mismatched")
                improved = base + 1
                out.full = Interval(max(out.full.lower, improved), None)
                # Raise lower endpoints, never lower them: a sector can
                # coherently carry a lower bound above base+1, because
                # d = min(d_X, d_Z) constrains the sectors only through their
                # minimum.
                for side in ("X", "Z"):
                    carried = out.sector[side].lower
                    out.sector[side] = (
                        Interval(None, None) if carried is None
                        else Interval(max(carried, improved), None)
                    )
                out.conditions.append({"cell": "C-ADD-CHECK strict improvement",
                                       "status": "conditional",
                                       "enumeration_id": strict["enumeration_id"]})
            sector_gauging = hypothesis.get("sector_gauging")
            if sector_gauging is not None:
                if not isinstance(sector_gauging, dict):
                    raise NoDerivation("sector-gauging hypothesis must be an object")
                evidence = sector_gauging.get("evidence")
                if not isinstance(evidence, str) or not evidence.strip():
                    raise NoDerivation("sector-gauging requires an evidence reference")
                prices = {}
                for side, field in (("X", "w_X"), ("Z", "w_Z")):
                    value = sector_gauging.get(field)
                    if value is None:
                        continue
                    if (not isinstance(value, int) or isinstance(value, bool) or value < 0):
                        raise NoDerivation("sector-gauging prices must be nonnegative integers")
                    prices[side] = value
                if not prices:
                    raise NoDerivation("sector-gauging requires at least one sector price")
                # T4 (admitted 2026-12-11, spec/JUDGMENT_LAYER.md §2a): the
                # hypothesis asserts d_sigma(C') = w_sigma, so a supplied
                # sector is pinned to [w_sigma, w_sigma] and the full upper
                # endpoint is capped at the least supplied w_sigma (through
                # the pinned sector uppers, in the tail below). A value below
                # the carried lower endpoint contradicts d_sigma(C') >=
                # d_sigma(C) >= L_sigma and is refused, as for the peel's
                # avoidance minimum.
                for side in ("X", "Z"):
                    if side in prices:
                        carried = out.sector[side].lower
                        if carried is None:
                            out.sector[side] = Interval(None, None)
                        else:
                            if prices[side] < carried:
                                raise NoDerivation(
                                    "sector-gauging w_%s %d is below the carried "
                                    "%s lower bound %d" % (side, prices[side], side, carried))
                            out.sector[side] = Interval(prices[side], None)
                            add_pinned_upper[side] = prices[side]
                out.conditions.append({"cell": "C-ADD-CHECK sector-aware gauging",
                                       "status": "conditional",
                                       "prices": prices,
                                       "evidence": evidence})
            extinction = hypothesis.get("direct_sum_extinction")
            if extinction is not None:
                if not isinstance(extinction, dict):
                    raise NoDerivation("direct-sum extinction hypothesis must be an object")
                old = self.full
                base = extinction.get("base_distance")
                factor = extinction.get("factor_distance")
                evidence = extinction.get("evidence")
                if (old.lower is None or old.upper is None or old.lower != old.upper
                        or base != old.lower
                        or not isinstance(factor, int) or isinstance(factor, bool)
                        or factor <= base
                        or parent_state is None):
                    raise NoDerivation("direct-sum extinction hypothesis is incomplete or mismatched")
                # The cheap parts of the hypothesis are computed, not trusted
                # disjoint union, the added check must lie inside one block,
                # and gauging must extinguish that block's last logical
                # (k drops by exactly one). Only the surviving block's
                # distance d_B stays an external judgment input, covered by
                # the required evidence reference.
                if not isinstance(evidence, str) or not evidence.strip():
                    raise NoDerivation("direct-sum extinction requires an evidence reference")
                if tanner_components(parent_state) != 2 or tanner_components(new_state) != 2:
                    raise NoDerivation(
                        "direct-sum extinction: the parent is not a two-block disjoint union "
                        "or the added check merges the blocks (rank_check %r)"
                        % extinction.get("rank_check"))
                added_support = [q for q in operation.get("support", [])]
                if not added_support:
                    raise NoDerivation("direct-sum extinction: missing added-check support")
                parent_components = _tanner_component_of(parent_state)
                if any(q not in parent_components for q in added_support):
                    raise NoDerivation("direct-sum extinction: added check outside Q")
                block_root = parent_components[added_support[0]]
                if any(parent_components[q] != block_root for q in added_support):
                    raise NoDerivation("direct-sum extinction: added check spans two blocks")
                block_qs = [q for q in parent_state.Q
                            if parent_components[q] == block_root]
                other_qs = [q for q in parent_state.Q
                            if parent_components[q] != block_root]
                if _restricted_k(new_state, block_qs) != 0:
                    raise NoDerivation(
                        "direct-sum extinction: the gauged block still has logicals "
                        "(k_A' != 0)")
                if not other_qs or _restricted_k(parent_state, other_qs) < 1:
                    raise NoDerivation(
                        "direct-sum extinction: the surviving block has no logical "
                        "(d_B meaningless)")
                # A carried sector lower bound may exceed d_B = min(d_X,B, d_Z,B)
                # (issue: direct-sum extinction monotonicity): tightening a
                # coarse parent ledger to the exact truth must not break a
                # valid derivation. Only the full-distance lower endpoint,
                # which is <= d_B by construction, is checked.
                if out.full.lower is not None and out.full.lower > factor:
                    raise NoDerivation(
                        "direct-sum extinction: full lower bound exceeds d_B")
                extinction_applied = True
                extinction_factor = factor
                out.full = Interval(factor, factor)
                for side in ("X", "Z"):
                    carried = out.sector[side].lower
                    out.sector[side] = (
                        Interval(None, None) if carried is None
                        else Interval(max(carried, factor), None)
                    )
                out.conditions.append({"cell": "C-ADD-CHECK direct-sum extinction",
                                       "status": "conditional",
                                       "rank_check": "computed (tanner components + k drop)",
                                       "evidence": evidence})
            # Given both sector lower endpoints, the full-distance lower
            # endpoint may be raised to their minimum: d = min(d_X, d_Z) is
            endpoint_X = out.sector["X"].lower
            endpoint_Z = out.sector["Z"].lower
            if endpoint_X is not None and endpoint_Z is not None:
                current_lower = 0 if out.full.lower is None else out.full.lower
                new_lower = max(current_lower, min(endpoint_X, endpoint_Z))
                # A stale parent upper endpoint must not make a true
                if out.full.upper is not None and new_lower > out.full.upper:
                    out.full = Interval(new_lower, None)
                else:
                    out.full = Interval(new_lower, out.full.upper)
            add_cond = {
                "cell": "C-ADD-CHECK",
                "status": "structural",
                "carried": "lower-bounds",
            }
            if add_cond not in out.conditions:
                out.conditions.append(add_cond)
        elif op == "C-DELETE-CHECK":
            out.full = Interval(0, self.full.upper)
            out.sector = {side: Interval(0, self.sector[side].upper)
                          for side in ("X", "Z")}
            price = hypothesis.get("deletion_price")
            if price is not None:
                if not isinstance(price, dict):
                    raise NoDerivation("priced deletion hypothesis must be an object")
                if not isinstance(price.get("evidence"), str) or not price["evidence"].strip():
                    raise NoDerivation("priced deletion requires an evidence reference")
                values = (price.get("w_del"), price.get("w_exp"))
                if any(not isinstance(value, int) or isinstance(value, bool) or value <= 0
                       for value in values):
                    raise NoDerivation("priced deletion requires positive integer minima")
                w_del, w_exp = values
                if parent_state is None:
                    raise NoDerivation(
                        "priced deletion requires parent_state to identify the "
                        "deleted row's sector")
                row_id = operation.get("row_id")
                if row_id is None:
                    row_id = operation.get("id")
                row = None
                for candidate in getattr(parent_state, "rows", ()):
                    if getattr(candidate, "id", None) == row_id:
                        row = candidate
                        break
                if row is None:
                    raise NoDerivation(
                        "priced deletion: deleted row %r not found in "
                        "parent_state" % row_id)
                tau = getattr(row, "sector", None)
                if tau not in ("X", "Z"):
                    raise NoDerivation(
                        "priced deletion: deleted row has no X/Z sector")
                for key in ("sector", "deleted_sector"):
                    supplied = operation.get(key)
                    if (isinstance(supplied, str) and supplied in ("X", "Z")
                            and supplied != tau):
                        raise NoDerivation(
                            "priced deletion: operation %r sector %r disagrees "
                            "with the deleted row's sector %r"
                            % (key, supplied, tau))
                other = "Z" if tau == "X" else "X"
                for side, pval in ((tau, w_del), (other, w_exp)):
                    low = _min_upper(self.sector[side].lower, pval)
                    high = _min_upper(self.sector[side].upper, pval)
                    out.sector[side] = Interval(low, high)
                low = _min_upper(self.full.lower, min(values))
                high = _min_upper(self.full.upper, min(values))
                out.full = Interval(low, high)
                out.conditions.append({"cell": "C-DELETE-CHECK priced",
                                       "status": "conditional",
                                       "evidence": price["evidence"],
                                       "deleted_sector": tau,
                                       "exposure_sector": other})
        elif op == "E-GRAFT":
            # Sector-wise graft price (code-deformation row 28.2 under the
            # corrected rules of OPERATIONAL_SEMANTICS.md §4.13):
            #   d'_sigma = min(d_sigma, w_expose,sigma) for the non-spliced
            #   sector; the spliced sector carries its lower endpoint only and
            #   drops its upper endpoint to +inf unless a child-valid witness
            #   supplies one. The scalar form d' = min(d, w_expose,tau_bar)
            #   (d' <= d) is refuted for this transition; see §4.13.
            # The non-spliced sector is where exposure happens: its lower
            # endpoint resets to zero and its upper endpoint carries, since
            # d'_sigma <= d_sigma for that sector.
            # T1 (admitted 2026-12-11, spec/OPERATIONAL_SEMANTICS.md §4.63,
            # Proposition 8(3) and Lemma 6): the coverage guard puts every
            # child qubit in a row of each sector, so every child distance is
            # at least 2 (GRAFT_FLOOR); and d'_sigma = min(d_sigma, w_expose)
            # with w_expose >= d_sigma - 1, so the non-spliced lower endpoint
            # carries less one, as for the peel's opposite sector. The full
            # lower endpoint is the minimum of the two sector lower endpoints.
            tau = operation.get("sector")
            if tau not in ("X", "Z"):
                raise Malformed("E-GRAFT operation requires sector 'X' or 'Z'")
            other = "Z" if tau == "X" else "X"
            spliced_lower = _graft_floor(self.sector[tau].lower)
            other_parent_lower = self.sector[other].lower
            other_lower = _graft_floor(None if other_parent_lower is None
                                       else other_parent_lower - 1)
            out.sector[tau] = Interval(spliced_lower, None)
            out.sector[other] = _transport_interval(other_lower,
                                                    self.sector[other].upper)
            out.full = _transport_interval(_min_upper(spliced_lower, other_lower),
                                           self.sector[other].upper)
            price = hypothesis.get("graft_price")
            if price is not None:
                if not isinstance(price, dict):
                    raise NoDerivation("graft price hypothesis must be an object")
                value = price.get("w_expose")
                if (not isinstance(value, int) or isinstance(value, bool) or value < 0
                        or not isinstance(price.get("evidence"), str)
                        or not price["evidence"].strip()):
                    raise NoDerivation("graft price needs a nonnegative exposure minimum and evidence")
                # The exposure price is indexed to the **non-spliced**
                # sector, so it licenses that sector's exact interval as
                # well as the full distance. The spliced sector needs no
                # price and gets none.
                # Every graft lower endpoint keeps the floor 2 (Lemma 6).
                priced_other_lower = _graft_floor(
                    _min_upper(self.sector[other].lower, value))
                out.sector[other] = _transport_interval(
                    priced_other_lower,
                    _min_upper(self.sector[other].upper, value),
                )
                # The full lower endpoint is at least the minimum of the
                # spliced and the priced non-spliced lower endpoints,
                # d' >= min(L_tau, L_tau_bar, w), since d' = min(d'_X, d'_Z);
                # it is never left below that minimum, so a price does not
                # make the full lower endpoint coarser than the sector lower
                # endpoints allow (a review finding; Lean
                # graftPriced_floor_sound_exact, closeFullLower).
                out.full = _transport_interval(
                    _max_lower(
                        _graft_floor(_min_upper(self.full.lower, value)),
                        _min_upper(spliced_lower, priced_other_lower)),
                    value,
                )
                out.conditions.append({"cell": "E-GRAFT price",
                                       "status": "conditional",
                                       "evidence": price["evidence"],
                                       "exposure_sector": other})
        elif op == "P-REBASE":
            # The row spaces are unchanged in both sectors (§4.26), so every
            # span-expressible endpoint and every witness stays valid; the
            # display-relative properties are recomputed elsewhere and need
            # no ledger action.
            out.conditions.append({"cell": "P-REBASE", "status": "structural",
                                   "sector": operation.get("sector")})
        elif op == "E-LOCAL-HADAMARD":
            if parent_state is None:
                raise NoDerivation("E-LOCAL-HADAMARD transport needs the parent state")
            raw_qubits = operation.get("qubits", [])
            if not isinstance(raw_qubits, (list, tuple, set, frozenset)):
                raise Malformed("E-LOCAL-HADAMARD qubits must be a collection of nonnegative integers")
            qubits_list = list(raw_qubits)
            if any(isinstance(q, bool) or not isinstance(q, int) or q < 0 for q in qubits_list):
                raise Malformed("E-LOCAL-HADAMARD qubit labels must be nonnegative integers")
            qubits = sorted(qubits_list)
            if len(set(qubits)) != len(qubits):
                raise Malformed(
                    "E-LOCAL-HADAMARD lists a qubit label twice; a list with "
                    "repeats does not name a subset")
            tset = set(qubits)
            split = bool(tset) and tset != set(parent_state.Q)
            if split:
                # 0 < |T| < |Q| (§4.27, split-subset instance). The transport
                # is licensed only where the state transition derives: T ⊆ Q
                # and both row spaces split along T.
                if not tset <= set(parent_state.Q):
                    raise NoDerivation(
                        "E-LOCAL-HADAMARD subset T is not contained in Q")
                if parent_state.hadamard_split_guard(tset) is not None:
                    raise NoDerivation(
                        "E-LOCAL-HADAMARD transport needs the splitting guard: "
                        "both row spaces must split along T "
                        "(spec/OPERATIONAL_SEMANTICS.md §4.27)")
                # T-split decomposition: C = C_T ⊕ C_{Q\T}, and the move swaps
                # the sectors of C_T only, so d' = d exactly while
                # d_X' = min(d_Z(C_T), d_X(C_{Q\T})) and
                # d_Z' = min(d_X(C_T), d_Z(C_{Q\T})) — factor distances the
                # parent ledger does not carry. Each child sector distance is
                # at least d, so both sector lower endpoints become the
                # parent's lower bound on d; no sector upper endpoint carries.
                # A parent witness inside T changes side, one disjoint from T
                # keeps its side, and a mixed witness (not a pure-sector
                # operator after H_T) is dropped; survivors are revalidated
                # against the child by the shared tail below.
                floor = self.full.lower
                sector_floor = _min_upper(self.sector["X"].lower,
                                          self.sector["Z"].lower)
                if floor is None:
                    floor = sector_floor
                elif sector_floor is not None:
                    floor = max(floor, sector_floor)
                out.full = self.full
                out.sector = {side: Interval(floor, None) for side in ("X", "Z")}
                moved = {"X": [], "Z": []}
                for side in ("X", "Z"):
                    for witness in self.witnesses[side]:
                        support = set(witness.get("support", ()))
                        if support <= tset:
                            moved[opposite_sector_name(side)].append(
                                _copy_small_mapping(witness))
                        elif not (support & tset):
                            moved[side].append(_copy_small_mapping(witness))
                out.witnesses = moved
                out.conditions.append({"cell": "E-LOCAL-HADAMARD split subset",
                                       "status": "structural",
                                       "qubits": qubits})
            elif qubits:
                # §4.27: the full distance carries exactly (d' = d,
                # weight-preserving conjugation), and the sector distances
                # exchange exactly (d'_X = d_Z, d'_Z = d_X). Witnesses swap
                # sides and are then revalidated against the child by the
                # shared tail below.
                out.full = self.full
                out.sector = {"X": self.sector["Z"], "Z": self.sector["X"]}
                out.witnesses = {
                    "X": [_copy_small_mapping(w) for w in self.witnesses["Z"]],
                    "Z": [_copy_small_mapping(w) for w in self.witnesses["X"]],
                }
            # T = ∅ is the identity on the state (card); the ledger carries
            # unchanged.
            out.conditions.append({"cell": "E-LOCAL-HADAMARD sector swap",
                                   "status": "structural",
                                   "qubits": qubits})
        elif op == "E-PEEL":
            selected = operation.get("sector")
            other = ("Z" if selected == "X" else "X") if selected in ("X", "Z") else None
            if lower_bound_mode not in ("reset", "direction2"):
                raise Malformed("unknown lower_bound_mode %r; expected "
                                "'reset' or 'direction2'" % lower_bound_mode)
            if lower_bound_mode == "reset":
                # Opt-out: the pre-admission refusal (everything resets).
                out.full = Interval(0, None)
                out.sector = {side: Interval(0, None) for side in ("X", "Z")}
                out.conditions.append({"cell": "E-PEEL", "status": "structural",
                                       "selected_sector": operation.get("sector")})
            else:
                # Admitted ( ratified 2026-11-06; sharpened
                # 2026-11-10): §4.28 derives, for the selected
                # sector tau, d_tau' = w_avoid,tau(q) >= d_tau (the lightest
                # parent tau logical avoiding q), and for the opposite sector
                # sigma, d_sigma' = min(d_sigma, w_expose,sigma(q)), the
                # graft's exposure relation at m = 1, so that
                # d_sigma - 1 <= d_sigma' <= d_sigma. Unpriced: the selected
                # lower endpoint carries, the opposite lower endpoint carries
                # less one, the opposite upper endpoint carries, and the full
                # distance takes the minimum of the two sector endpoints
                # (d' = min(d_tau', d_sigma') >= min(d_tau, d_sigma - 1)).
                # Priced (`peel_price`): `w_expose` moves the opposite
                # sector's endpoints as the graft price does, and `w_avoid`
                # pins the selected sector exactly. Recorded as a structural
                # cell, plus a conditional cell when a price is supplied.
                if selected not in ("X", "Z"):
                    raise Malformed("E-PEEL operation requires sector 'X' or 'Z'")
                qubit = operation.get("qubit")
                if (parent_state is not None and isinstance(qubit, int)
                        and not isinstance(qubit, bool) and qubit >= 0
                        and peel_unit_in_span(parent_state, qubit, selected)):
                    # §4.61: e_q lies in the span of the displayed
                    # selected-sector rows, a rank test on the display. Then
                    # no opposite-sector logical meets q (w_expose = +inf) and
                    # some minimum-weight selected-sector logical avoids q
                    # (w_avoid = d_tau), so §4.28's two relations give
                    # d_tau' = d_tau, d_sigma' = d_sigma and d' = d: every
                    # interval carries unchanged. Nothing is supplied, so a
                    # peel price is refused rather than combined.
                    if hypothesis.get("peel_price") is not None:
                        raise NoDerivation(
                            "peel price is not accepted when e_q lies in the "
                            "selected sector's row space: every interval "
                            "carries exactly (spec/OPERATIONAL_SEMANTICS.md "
                            "§4.61); tighten the parent ledger instead")
                    out.full = self.full
                    out.sector = {side: self.sector[side] for side in ("X", "Z")}
                    out.conditions.append({"cell": "E-PEEL unit in span",
                                           "status": "structural",
                                           "carried": "exact",
                                           "selected_sector": selected})
                else:
                    sel_lower = self.sector[selected].lower
                    opp_lower = self.sector[other].lower
                    opp_lower_less_one = (None if opp_lower is None
                                          else max(opp_lower - 1, 0))
                    opp_upper = self.sector[other].upper
                    sel = Interval(sel_lower, None)
                    opp = _transport_interval(opp_lower_less_one, opp_upper)
                    price = hypothesis.get("peel_price")
                    if price is not None:
                        if not isinstance(price, dict):
                            raise NoDerivation("peel price hypothesis must be an object")
                        evidence = price.get("evidence")
                        if not isinstance(evidence, str) or not evidence.strip():
                            raise NoDerivation("peel price requires an evidence reference")
                        w_expose = price.get("w_expose")
                        w_avoid = price.get("w_avoid")
                        if w_expose is None and w_avoid is None:
                            raise NoDerivation("peel price needs w_expose, w_avoid, or both")
                        if w_expose is not None and (not isinstance(w_expose, int)
                                                     or isinstance(w_expose, bool)
                                                     or w_expose < 0):
                            raise NoDerivation("peel price w_expose must be a nonnegative integer")
                        if w_avoid is not None and (not isinstance(w_avoid, int)
                                                    or isinstance(w_avoid, bool)
                                                    or w_avoid <= 0):
                            raise NoDerivation("peel price w_avoid must be a positive integer")
                        if w_expose is not None:
                            # d_sigma' = min(d_sigma, w_expose): the price is
                            # indexed to the opposite sector, as the graft's.
                            opp = _transport_interval(
                                _min_upper(opp_lower, w_expose),
                                _min_upper(opp_upper, w_expose))
                        if w_avoid is not None:
                            # d_tau' = w_avoid exactly; a value below the
                            # carried selected lower bound contradicts §4.28
                            # and is refused, not widened.
                            if sel_lower is not None and w_avoid < sel_lower:
                                raise NoDerivation(
                                    "peel price w_avoid %d is below the carried "
                                    "selected-sector lower bound %d" % (w_avoid, sel_lower))
                            sel = Interval(w_avoid, w_avoid)
                        out.conditions.append({
                            "cell": "E-PEEL price", "status": "conditional",
                            "evidence": evidence, "selected_sector": selected,
                            "exposure_sector": other,
                            "w_expose": w_expose, "w_avoid": w_avoid})
                    out.sector = {selected: sel, other: opp}
                    # d' = min(d_tau', d_sigma'): both endpoints are minima of
                    # the sector endpoints (`_min_upper` reads None as +inf,
                    # which is the k = 0 reading of a missing lower bound).
                    out.full = _transport_interval(
                        _min_upper(sel.lower, opp.lower),
                        _min_upper(sel.upper, opp.upper))
                    out.conditions.append({"cell": "E-PEEL", "status": "structural",
                                           "carried": "selected-lower,opposite-lower-less-one,"
                                                      "opposite-upper,full-min",
                                           "selected_sector": selected})
        elif op == "E-PUNCTURE":
            # §4.29: same disposition as the peel -- no distance rule
            # carries; in particular even the qubit-named-by-no-row instance
            # can raise the minimum (the deleted qubit's own free logical
            # can be the parent's lightest). Reset + child-witness uppers.
            # T2 (admitted 2026-12-11, spec/OPERATIONAL_SEMANTICS.md §4.63,
            # Lemma 11): a sector distance of at least 2 cannot rise under a
            # puncture, so a sector whose carried lower endpoint is at least 2
            # keeps its upper endpoint; the full upper endpoint is then the
            # least such sector upper endpoint (the tail below). A sector with
            # L_sigma <= 1 keeps the reset: §4.29's instance raises d_X 1 -> 2.
            def _puncture_cap(side):
                lower = self.sector[side].lower
                if lower is not None and lower >= 2:
                    return self.sector[side].upper
                return None
            out.full = Interval(0, None)
            out.sector = {side: Interval(0, _puncture_cap(side)) for side in ("X", "Z")}
            price = hypothesis.get("puncture_price")
            if price is not None:
                # §4.29 hole-price conditional cell. The
                # reduction gives, per sector,
                #   d'_sigma = min(w_avoid,sigma(q), w_hole,sigma(q)),
                # with w_avoid over the parent's q-free logicals and w_hole
                # over the q-free operators the deleted rows expose. Both
                # are supplied, sourced inputs; "inf" means the set is
                # empty. The consumer checks shape only, never a minimum.
                if not isinstance(price, dict):
                    raise NoDerivation("puncture_price hypothesis must be an object")
                evidence = price.get("evidence")
                if not isinstance(evidence, str) or not evidence.strip():
                    raise NoDerivation("puncture_price requires a nonempty "
                                       "evidence reference")
                fields = {}
                for side in ("X", "Z"):
                    for name in ("w_avoid", "w_hole"):
                        value = price.get("%s_%s" % (name, side))
                        if value is None:
                            continue
                        if value == "inf" and isinstance(value, str):
                            fields[(name, side)] = None
                        elif (isinstance(value, bool) or not isinstance(value, int)
                              or value <= 0):
                            raise NoDerivation(
                                "puncture_price %s_%s must be a positive integer "
                                "or 'inf'" % (name, side))
                        else:
                            fields[(name, side)] = value
                if not fields:
                    raise NoDerivation("puncture_price needs a w_avoid or w_hole "
                                       "for at least one sector")
                for side in ("X", "Z"):
                    has_avoid = ("w_avoid", side) in fields
                    has_hole = ("w_hole", side) in fields
                    if not (has_avoid or has_hole):
                        continue
                    parent_lower = self.sector[side].lower
                    if has_avoid:
                        w_avoid = fields[("w_avoid", side)]
                        # w_avoid >= d_sigma(parent) >= L_sigma: a parent
                        # logical avoiding q is a parent logical. A value
                        # below the carried lower endpoint is refused.
                        if w_avoid is not None and (parent_lower is None
                                                    or w_avoid < parent_lower):
                            raise NoDerivation(
                                "puncture_price w_avoid_%s is below the carried "
                                "%s lower bound" % (side, side))
                    if has_avoid and has_hole:
                        exact = _min_upper(fields[("w_avoid", side)],
                                           fields[("w_hole", side)])
                        out.sector[side] = Interval(exact, exact)
                    elif has_hole:
                        w_hole = fields[("w_hole", side)]
                        # One minimum supplied: the T2 cap applies
                        # (Lemma 11), as for the unpriced sector.
                        out.sector[side] = _transport_interval(
                            _min_upper(parent_lower, w_hole),
                            _min_upper(w_hole, _puncture_cap(side)))
                    else:
                        out.sector[side] = _transport_interval(
                            0, _min_upper(fields[("w_avoid", side)],
                                          _puncture_cap(side)))
                    if out.sector[side].lower is None and new_state.k() > 0:
                        # With k' > 0 the child has a logical in each sector,
                        # so its distance there is finite.
                        raise NoDerivation(
                            "puncture_price claims infinite %s distance on a "
                            "k > 0 child" % side)
                if new_state.k() == 0 and any(v is not None for v in fields.values()):
                    # With k' = 0 the child has no logical in either sector,
                    # so every supplied minimum is over an empty set.
                    raise NoDerivation("puncture_price supplies a finite minimum "
                                       "but the child has k = 0")
                out.full = _transport_interval(
                    _min_upper(out.sector["X"].lower, out.sector["Z"].lower),
                    _min_upper(out.sector["X"].upper, out.sector["Z"].upper))
                out.conditions.append({
                    "cell": "E-PUNCTURE hole price", "status": "conditional",
                    "evidence": evidence,
                    **{"%s_%s" % key: ("inf" if value is None else value)
                       for key, value in sorted(fields.items())}})
            out.conditions.append({"cell": "E-PUNCTURE", "status": "structural"})
        elif op == "E-EXTEND":
            if parent_state is None:
                raise NoDerivation("E-EXTEND transport needs the parent state")
            new_qubits = tuple(operation.get("new_qubits", ()))
            additions = list(operation.get("additions", ()))
            added_sectors = {record[0] for record in additions if record}
            loss = hypothesis.get("extend_distance_loss")
            if loss is not None and not new_qubits:
                raise NoDerivation("extend_distance_loss applies only when E-EXTEND "
                                   "adds qubits (Delta nonempty); with Delta empty "
                                   "the lower endpoints already carry")
            if new_qubits:
                # §4.30: with a namespace change no distance rule is derivable;
                # every interval resets its lower endpoint and only
                # child-valid witnesses supply upper endpoints.
                out.full = Interval(0, None)
                out.sector = {side: Interval(0, None) for side in ("X", "Z")}
                if loss is not None:
                    # §4.30 distance-loss conditional cell: a supplied,
                    # sourced loss ell_tau licenses d'_tau >= d_tau - ell_tau,
                    # so the child lower endpoint is max(0, L_tau - ell_tau).
                    # The consumer checks shape only, never the loss itself.
                    if not isinstance(loss, dict):
                        raise NoDerivation("extend_distance_loss hypothesis must be an object")
                    evidence = loss.get("evidence")
                    if not isinstance(evidence, str) or not evidence.strip():
                        raise NoDerivation("extend_distance_loss requires a nonempty "
                                           "evidence reference")
                    losses = {side: loss.get("loss_" + side) for side in ("X", "Z")}
                    if all(v is None for v in losses.values()):
                        raise NoDerivation("extend_distance_loss needs loss_X, loss_Z, or both")
                    for side, value in losses.items():
                        if value is None:
                            continue
                        if isinstance(value, bool) or not isinstance(value, int) or value < 0:
                            raise NoDerivation("extend_distance_loss loss_%s must be a "
                                               "nonnegative integer" % side)
                        parent_lower = self.sector[side].lower
                        if parent_lower is None:
                            raise NoDerivation("extend_distance_loss loss_%s needs a parent "
                                               "%s distance (the parent has no %s logical)"
                                               % (side, side, side))
                        out.sector[side] = Interval(max(parent_lower - value, 0), None)
                    out.full = Interval(min(out.sector["X"].lower, out.sector["Z"].lower),
                                        None)
                    out.conditions.append({
                        "cell": "E-EXTEND distance loss", "status": "conditional",
                        "evidence": evidence,
                        "loss_X": losses["X"], "loss_Z": losses["Z"]})
            else:
                # Δ = ∅: treated exactly as a C-ADD-CHECK sequence (§4.30):
                # carry the lower endpoints and rebuild every upper endpoint
                # from child-valid witnesses. Adding a check can only raise a
                # distance, and the carried (pre-change) upper endpoint is not
                # a sound bound for the child.
                out.full = Interval(self.full.lower, None)
                out.sector = {side: Interval(self.sector[side].lower, None)
                              for side in ("X", "Z")}
            out.conditions.append({"cell": "E-EXTEND", "status": "structural",
                                   "new_qubits": list(new_qubits),
                                   "additions": len(additions)})
        elif op == "E-SPLIT":
            # §4.48: separating deletion over cut (Q_A, R).
            # Unpriced: lower endpoints reset to zero; upper endpoints carry
            # (d'_sigma <= d_sigma by t-fold deletion non-increase).
            # Priced (`split_block_intervals`): given restriction-display
            # intervals [L_A, U_A] and [L_B, U_B] for sector sigma with
            # evidence, sector sigma becomes
            # [min(L_A, L_B), min(U_A, U_B, U_sigma)], and full distance
            # takes the endpoint-by-endpoint minimum when both sectors are
            # priced.
            out.full = Interval(0, self.full.upper)
            out.sector = {side: Interval(0, self.sector[side].upper)
                          for side in ("X", "Z")}
            price = hypothesis.get("split_block_intervals")
            if price is not None:
                if not isinstance(price, dict):
                    raise NoDerivation("E-SPLIT split_block_intervals hypothesis must be an object")
                evidence = price.get("evidence")
                if not isinstance(evidence, str) or not evidence.strip():
                    raise NoDerivation("E-SPLIT priced cell requires a nonempty evidence reference")

                def _parse_ep(val, label):
                    if val is None or val == "inf":
                        return None
                    if isinstance(val, bool) or not isinstance(val, int) or val < 0:
                        raise NoDerivation(
                            "E-SPLIT %s endpoint must be a nonnegative integer or 'inf'" % label
                        )
                    return val

                def _parse_block_iv(spec, label):
                    if isinstance(spec, Interval):
                        return spec
                    if isinstance(spec, (list, tuple)) and len(spec) == 2:
                        lo = _parse_ep(spec[0], label + ".lower")
                        hi = _parse_ep(spec[1], label + ".upper")
                        return _transport_interval(lo, hi)
                    if isinstance(spec, dict) and "lower" in spec and "upper" in spec:
                        lo = _parse_ep(spec["lower"], label + ".lower")
                        hi = _parse_ep(spec["upper"], label + ".upper")
                        return _transport_interval(lo, hi)
                    raise NoDerivation(
                        "E-SPLIT %s must be an Interval, [lower, upper], or {'lower': ..., 'upper': ...}"
                        % label
                    )

                raw_block = operation.get("block")
                block_set = None
                if (isinstance(raw_block, (list, tuple, set, frozenset))
                        and all(isinstance(q, int) and not isinstance(q, bool) and q >= 0
                                for q in raw_block)):
                    candidate_block = set(raw_block)
                    if candidate_block <= set(new_state.Q):
                        block_set = candidate_block

                priced_sectors = []
                for side in ("X", "Z"):
                    if side not in price or price[side] is None:
                        continue
                    sec_spec = price[side]
                    if not isinstance(sec_spec, dict) or "A" not in sec_spec or "B" not in sec_spec:
                        raise NoDerivation(
                            "E-SPLIT split_block_intervals[%s] must supply both 'A' and 'B' intervals"
                            % side
                        )
                    iv_a = _parse_block_iv(sec_spec["A"], "%s.A" % side)
                    iv_b = _parse_block_iv(sec_spec["B"], "%s.B" % side)
                    lo = _min_upper(iv_a.lower, iv_b.lower)
                    hi = _min_upper(_min_upper(iv_a.upper, iv_b.upper), self.sector[side].upper)
                    if lo is None and new_state.k() > 0:
                        raise NoDerivation(
                            "E-SPLIT split_block_intervals[%s] claims infinite distance on a k > 0 child"
                            % side
                        )
                    if hi is not None and new_state.k() == 0:
                        raise NoDerivation(
                            "E-SPLIT split_block_intervals[%s] claims finite upper bound on a k = 0 child"
                            % side
                        )
                    bare_w1 = _bare_weight_one_logicals(new_state, side)
                    if bare_w1:
                        if lo is None or lo > 1:
                            raise NoDerivation(
                                "E-SPLIT split_block_intervals[%s] lower bound %s "
                                "contradicts validated weight-1 %s-logical [%d] in the child"
                                % (side, "inf" if lo is None else lo, side, bare_w1[0])
                            )
                        if block_set is not None:
                            for q in bare_w1:
                                if q in block_set:
                                    if iv_a.lower is None or iv_a.lower > 1:
                                        raise NoDerivation(
                                            "E-SPLIT split_block_intervals[%s].A lower bound %s "
                                            "contradicts validated weight-1 %s-logical [%d] in block A"
                                            % (side, "inf" if iv_a.lower is None else iv_a.lower, side, q)
                                        )
                                else:
                                    if iv_b.lower is None or iv_b.lower > 1:
                                        raise NoDerivation(
                                            "E-SPLIT split_block_intervals[%s].B lower bound %s "
                                            "contradicts validated weight-1 %s-logical [%d] in block B"
                                            % (side, "inf" if iv_b.lower is None else iv_b.lower, side, q)
                                        )
                    out.sector[side] = _transport_interval(lo, hi)
                    priced_sectors.append(side)
                if not priced_sectors:
                    raise NoDerivation(
                        "E-SPLIT split_block_intervals requires at least one sector ('X' or 'Z')"
                    )
                if len(priced_sectors) == 2:
                    full_lo = _min_upper(out.sector["X"].lower, out.sector["Z"].lower)
                    full_hi = _min_upper(
                        _min_upper(out.sector["X"].upper, out.sector["Z"].upper),
                        self.full.upper,
                    )
                    out.full = _transport_interval(full_lo, full_hi)
                else:
                    full_hi = _min_upper(
                        _min_upper(out.sector["X"].upper, out.sector["Z"].upper),
                        self.full.upper,
                    )
                    out.full = _transport_interval(0, full_hi)
                out.conditions.append({
                    "cell": "E-SPLIT priced",
                    "status": "conditional",
                    "evidence": evidence,
                    "sectors": sorted(priced_sectors),
                })
            out.conditions.append({"cell": "E-SPLIT", "status": "structural"})
        elif op == "P-RELABEL":
            # §4.56: relabeling is an isomorphism of presented states, so
            # every interval carries exactly and each witness is carried
            # along sigma (its support transported), then revalidated in the
            # child by the common tail below.
            from machine.state import relabel_pairs
            sigma = dict(relabel_pairs(operation.get("mapping")))
            for side in ("X", "Z"):
                moved = []
                for witness in out.witnesses[side]:
                    if any(q not in sigma for q in witness["support"]):
                        # dom(sigma) = Q is a premise, so such a witness was
                        # already invalid in the parent: refuse, never drop.
                        raise NoDerivation(
                            "P-RELABEL witness support leaves dom(sigma)")
                    entry = dict(witness)
                    entry["support"] = sorted(sigma[q] for q in witness["support"])
                    moved.append(entry)
                out.witnesses[side] = moved
            out.conditions.append({"cell": "P-RELABEL", "status": "structural"})
        elif op == "E-DECOUPLE":
            # §4.57: the ancilla extension leaves both sector distances
            # unchanged, and the circuit's column map U gives the
            # C-COLUMN-CNOT window [ceil(L / rho^-), rho U] in each sector
            # (§2k), with the four norms computed from the circuit, never
            # supplied. Witnesses are not carried; only child-valid ones are.
            if parent_state is None:
                raise NoDerivation("E-DECOUPLE transport needs the parent state")
            from machine import decoupling
            _child, info = decoupling.decouple(parent_state, *decoupling.parse(operation))
            norms = decoupling.rho(info["U"], info["U_inverse"])
            for side in ("X", "Z"):
                lower, upper = self.sector[side].lower, self.sector[side].upper
                forward, backward = norms[side], norms[side + "_inverse"]
                new_lower = None if lower is None else -(-lower // backward)
                new_upper = None if upper is None else forward * upper
                out.sector[side] = _transport_interval(new_lower, new_upper)
            lowers = [out.sector[side].lower for side in ("X", "Z")]
            uppers = [out.sector[side].upper for side in ("X", "Z")]
            finite = [value for value in lowers if value is not None]
            full_lower = min(finite) if finite else None
            full_upper = _min_upper(uppers[0], uppers[1])
            # The parent's full interval may be tighter than the minimum of
            # its sector intervals. Since d' = min(d'_X, d'_Z), the window
            # [ceil(d / max rho^-), max rho * d] holds for the full distance
            # too; intersect with it so that information is kept.
            worst_back = max(norms["X_inverse"], norms["Z_inverse"])
            worst_forward = max(norms["X"], norms["Z"])
            parent_lower, parent_upper = self.full.lower, self.full.upper
            if parent_lower is None:
                full_lower = None
            elif full_lower is not None:
                full_lower = max(full_lower, -(-parent_lower // worst_back))
            if parent_upper is not None:
                full_upper = _min_upper(full_upper, worst_forward * parent_upper)
            out.full = _transport_interval(full_lower, full_upper)
            out.witnesses = {"X": [], "Z": []}
            out.conditions.append({"cell": "E-DECOUPLE", "status": "structural",
                                   "rho": norms, "ancillas": len(info["delta"])})
        elif op == "C-COLUMN-CNOT":
            # §4.42 / §2k: rewrite the display by U in GL(Q,2); each
            # sector's endpoints transform by the computed window
            # [ceil(L_sigma / rho_sigma^-), rho_sigma * U_sigma], with the
            # four norms taken from U.  Full-distance endpoints follow the
            # sector minima.  Witnesses are not carried automatically.
            U = operation.get("U")
            if U is None:
                U = operation.get("matrix")
            if U is None:
                raise Malformed("C-COLUMN-CNOT requires 'U'")
            from machine.css_preserving_cnot_swap import (
                validate_u, rho_z, rho_z_inv, rho_x, rho_x_inv,
            )
            n = len(new_state.Q) if new_state is not None else (
                len(parent_state.Q) if parent_state is not None else 0)
            if n == 0:
                if U not in (None, [], (), [[]]):
                    raise Malformed(
                        "C-COLUMN-CNOT matrix U must be 0x0 for an empty Q")
                M = []
            else:
                try:
                    M = validate_u(U, n)
                except ValueError as exc:
                    message = str(exc).lower()
                    if "invertible" in message:
                        raise NoDerivation(
                            "C-COLUMN-CNOT matrix U is not invertible over F_2")
                    raise Malformed(
                        "C-COLUMN-CNOT matrix U must be a square binary matrix "
                        "of side %d: %s" % (n, exc))
            if n == 0:
                rhoX = rhoXinv = rhoZ = rhoZinv = 1
            else:
                rhoX = rho_x(M)
                rhoXinv = rho_x_inv(M)
                rhoZ = rho_z(M)
                rhoZinv = rho_z_inv(M)
            norms = {"X": rhoX, "X_inverse": rhoXinv,
                     "Z": rhoZ, "Z_inverse": rhoZinv}
            for side, rho_fwd, rho_bwd in (
                    ("X", rhoX, rhoXinv), ("Z", rhoZ, rhoZinv)):
                lower = self.sector[side].lower
                upper = self.sector[side].upper
                new_lower = None if lower is None else -(-lower // rho_bwd)
                new_upper = None if upper is None else rho_fwd * upper
                out.sector[side] = _transport_interval(new_lower, new_upper)
            lowers = [out.sector[side].lower for side in ("X", "Z")]
            uppers = [out.sector[side].upper for side in ("X", "Z")]
            finite_lowers = [v for v in lowers if v is not None]
            full_lower = min(finite_lowers) if finite_lowers else None
            full_upper = _min_upper(uppers[0], uppers[1])
            out.full = _transport_interval(full_lower, full_upper)
            out.witnesses = {"X": [], "Z": []}
            out.conditions.append({"cell": "C-COLUMN-CNOT", "status": "structural",
                                   "rho": norms})
        elif op == "C-DIRECT-SUM":
            right_ledger = (operation.get("right_ledger")
                            or operation.get("right")
                            or operation.get("other_ledger"))
            if right_ledger is None and isinstance(hypothesis, dict):
                right_ledger = (hypothesis.get("right_ledger")
                                or hypothesis.get("right")
                                or hypothesis.get("other_ledger"))
            if not isinstance(right_ledger, DistanceLedger):
                raise Malformed("C-DIRECT-SUM propagate requires a right_ledger DistanceLedger")
            out = DistanceLedger.direct_sum(self, right_ledger)
        elif op == "E-GLUE":
            right_ledger = (operation.get("right_ledger")
                            or operation.get("right")
                            or operation.get("other_ledger"))
            if right_ledger is None and isinstance(hypothesis, dict):
                right_ledger = (hypothesis.get("right_ledger")
                                or hypothesis.get("right")
                                or hypothesis.get("other_ledger"))
            if not isinstance(right_ledger, DistanceLedger):
                raise Malformed("E-GLUE propagate requires a right_ledger DistanceLedger")
            seam_certificate = (operation.get("seam_certificate")
                                or operation.get("certificate")
                                or operation.get("seam"))
            if seam_certificate is None and isinstance(hypothesis, dict):
                seam_certificate = (hypothesis.get("seam_certificate")
                                    or hypothesis.get("certificate")
                                    or hypothesis.get("seam"))
            out = self.glue(right_ledger, hypothesis=hypothesis,
                            seam_certificate=seam_certificate,
                            child_state=new_state)
            out.conditions = list(out.conditions)
            if operation.get("lift_witnesses"):
                right_state = operation.get("right_state")
                if isinstance(parent_state, CodeState) and isinstance(right_state, CodeState):
                    from machine.constructors import lift_glue_witnesses
                    lifted = lift_glue_witnesses(
                        parent_state,
                        right_state,
                        seam_checks=operation.get("seam_checks", ()),
                        state=new_state,
                        left_ledger=self,
                        right_ledger=right_ledger,
                    )
                    for side in ("X", "Z"):
                        for w in lifted.get(side, ()):
                            out.record_witness(
                                new_state, side, w["support"],
                                source=w.get("source", "E-GLUE lifted witness"),
                            )
        else:
            raise Malformed("unknown operation %s" % op)

        for side in ("X", "Z"):
            out.witnesses[side] = out._valid_witnesses(new_state, side)
            observed = observations.get(side)
            if observed:
                out.record_witness(new_state, side, observed,
                                   source="supplied post-step logical witness")
                out.witnesses[side] = out._valid_witnesses(new_state, side)
            upper = min((w["value"] for w in out.witnesses[side]), default=None)
            current = out.sector[side]
            delta_empty_extend = (op == "E-EXTEND"
                                     and not tuple(operation.get("new_qubits", ())))
            if op == "C-ADD-CHECK" or delta_empty_extend:
                # Old upper endpoints are stale; rebuild from witnesses only,
                # and from the gauging pin when one was supplied (T4).
                out.sector[side] = _transport_interval(
                    current.lower, _min_upper(add_pinned_upper.get(side), upper))
            else:
                # Carry the licensed upper endpoint and tighten with
                # witnesses. A witness is only ever an upper bound: it may
                # tighten what the transition rule proved, and never widen or
                # discard it -- not even when the caller supplies it as an
                # observation.
                out.sector[side] = _transport_interval(
                    current.lower, _min_upper(current.upper, upper)
                )

        if new_state.k() == 0:
            out.full = Interval(None, None)
            out.sector = {side: Interval(None, None) for side in ("X", "Z")}
        else:
            sector_upper = _min_upper(out.sector["X"].upper, out.sector["Z"].upper)
            if op == "C-ADD-CHECK":
                out.full = _transport_interval(out.full.lower, sector_upper)
            else:
                out.full = _transport_interval(
                    out.full.lower, _min_upper(out.full.upper, sector_upper)
                )
        if extinction_applied and new_state.k() != 0:
            out.full = _transport_interval(
                out.full.lower, _min_upper(out.full.upper, extinction_factor)
            )
        if new_state.k() != 0:
            close_sector_uppers(out)
        return out

    def decide(self, target):
        if (not isinstance(target, int) or isinstance(target, bool)
                or target < 1):
            raise Malformed("target must be a positive integer")
        if self.full.lower is None or self.full.lower >= target:
            return "certify"
        # spec/JUDGMENT_LAYER.md section 2b: `prune` when the upper endpoint
        # is finite and below the target, and nothing else.  The verdict reads
        # the interval only.  A witness confidence label is a record of search
        # depth and does not gate it: every upper endpoint in a
        # ledger already comes from a validated witness or a licensed rule.
        if self.full.upper is not None and self.full.upper < target:
            return "prune"
        return "re-measure"

    def has_deep_witness(self):
        """Whether some carried witness is labeled ``deep``.  Descriptive:
        no verdict reads it."""
        return self._has_deep_witness()

    def _has_deep_witness(self):
        for side in ("X", "Z"):
            for witness in self.witnesses.get(side, []):
                if isinstance(witness, dict) and witness.get("confidence") == "deep":
                    return True
        return False

    def as_json(self):
        return {
            "d": self.full.as_json(),
            "d_X": self.sector["X"].as_json(),
            "d_Z": self.sector["Z"].as_json(),
            "conditional_inputs": list(self.conditions),
            "witnesses": _copy_witnesses(self.witnesses),
        }

    def detect_inflation(self, state=None, *, reported_distance=None,
                         sector_distances=None, witnesses=None,
                         raise_on_contradiction=False):
        """Check whether reported distances or validated witnesses contradict the ledger.

        Distinguishes two contradiction classes:
        - ``inflated``: a reported full or sector distance exceeds the carried
          upper endpoint (i.e. claims more distance than a validated witness
          allows).
        - ``lower_contradiction``: a reported distance or a validated witness
          (requires ``state`` and ``validate_witness`` acceptance) falls below a
          carried lower endpoint.

        Never promotes a heuristic failure or a high reported distance to a
        lower bound.
        """
        inflation_reasons = []
        lower_reasons = []
        if reported_distance is not None:
            if (isinstance(reported_distance, bool)
                    or not isinstance(reported_distance, int)
                    or reported_distance < 0):
                raise Malformed("reported_distance must be a nonnegative integer")
            if self.full.upper is not None and reported_distance > self.full.upper:
                inflation_reasons.append(
                    f"reported distance {reported_distance} exceeds carried "
                    f"full upper bound {self.full.upper}"
                )
            if self.full.lower is None:
                lower_reasons.append("full lower bound is +inf on a finite reported distance")
            elif reported_distance < self.full.lower:
                lower_reasons.append(
                    f"reported distance {reported_distance} is below carried "
                    f"full lower bound {self.full.lower}"
                )
        if sector_distances is not None:
            if not isinstance(sector_distances, dict) or not set(sector_distances) <= {"X", "Z"}:
                raise Malformed("sector_distances must map 'X' and/or 'Z' to integers")
            for side, value in sector_distances.items():
                if value is None:
                    continue
                if isinstance(value, bool) or not isinstance(value, int) or value < 0:
                    raise Malformed("sector distance must be a nonnegative integer")
                upper = self.sector[side].upper
                if upper is not None and value > upper:
                    inflation_reasons.append(
                        f"{side} distance {value} exceeds carried "
                        f"{side} upper bound {upper}"
                    )
                lower = self.sector[side].lower
                if lower is None:
                    lower_reasons.append(f"{side} lower bound is +inf on a finite sector distance")
                elif value < lower:
                    lower_reasons.append(
                        f"{side} distance {value} is below carried "
                        f"{side} lower bound {lower}"
                    )
        if witnesses is not None:
            if not isinstance(witnesses, dict) or not set(witnesses) <= {"X", "Z"}:
                raise Malformed("witnesses must map 'X' and/or 'Z' to supports")
            if state is not None:
                for side, supports in witnesses.items():
                    if supports is None:
                        continue
                    for support in supports:
                        supp = tuple(sorted(support))
                        validate_witness(state, side, supp, len(supp))
                        lower = self.sector[side].lower
                        if lower is None or len(supp) < lower:
                            lower_reasons.append(
                                f"{side} witness of weight {len(supp)} is below carried "
                                f"{side} lower bound {lower}"
                            )
                        if self.full.lower is None or len(supp) < self.full.lower:
                            lower_reasons.append(
                                f"{side} witness of weight {len(supp)} is below carried "
                                f"full lower bound {self.full.lower}"
                            )
        reasons = inflation_reasons + lower_reasons
        if raise_on_contradiction and reasons:
            raise NoDerivation("; ".join(reasons))
        return {
            "inflated": bool(inflation_reasons),
            "lower_contradiction": bool(lower_reasons),
            "contradiction": bool(reasons),
            "inflation_reasons": inflation_reasons,
            "lower_contradiction_reasons": lower_reasons,
            "reasons": reasons,
            "full_lower": self.full.lower,
            "full_upper": self.full.upper,
        }

    @staticmethod
    def direct_sum(left, right):
        def min_intervals(a, b):
            lower = _min_upper(a.lower, b.lower)
            upper = _min_upper(a.upper, b.upper)
            return Interval(lower, upper)

        return DistanceLedger(
            min_intervals(left.full, right.full),
            {side: min_intervals(left.sector[side], right.sector[side])
             for side in ("X", "Z")},
            {"X": [], "Z": []},
            left.conditions + right.conditions,
        )

    def glue(self, other, hypothesis=None, seam_certificate=None, child_state=None,
             **kwargs):
        """E-GLUE ledger transport (JUDGMENT_LAYER.md sections 2b and 2e).

        Lower endpoints: in every sector and the full distance, the minimum
        of the two factors' lower endpoints, sound without a certificate
        (OPERATIONAL_SEMANTICS.md section 4.31); the full one is then raised
        to the minimum of the sector lower endpoints (``d = min(d_X, d_Z)``,
        `close_full_lower`), as the `C-ADD-CHECK` transport does.

        Upper endpoints, the Z sector's included, come only from witnesses
        that ``validate_witness`` accepts in the glued child. The seam
        certificate (equal move words plus an evidence reference) is still
        required for admission and is recorded as evidence for the
        family-level reading of section 4.31, but it sets no endpoint:
        d_Z(Q) <= min(d_A, d_B) holds exactly when a minimum-weight factor Z
        logical is still a Z logical of the child (section 4.33(ii)), and
        equal move words do not imply that (section 4.33 counterexample).

        ``child_state`` is the glued state. When it is supplied, both factors'
        witnesses are carried into the child and kept only where they are
        still logical there (section 2c: a witness certifies an upper bound in
        the state it is validated in); a surviving minimum-weight factor Z
        witness closes the Z interval (section 4.31, instance-wise equality).
        Without a child state no witness can be revalidated, so every upper
        endpoint is +inf (unknown): a factor witness may fail to commute with
        a seam check or be absorbed into the glued span, and an unrevalidated
        witness must not be presented as current.
        """
        left = self
        right = other
        if not isinstance(left, DistanceLedger) or not isinstance(right, DistanceLedger):
            raise Malformed("E-GLUE requires two DistanceLedger inputs")
        if child_state is not None and not isinstance(child_state, CodeState):
            raise Malformed("E-GLUE child_state must be a CodeState")
        hypothesis = hypothesis or kwargs.get("hypothesis") or {}
        if not isinstance(hypothesis, dict):
            raise Malformed("E-GLUE hypothesis must be an object")
        if seam_certificate is None:
            seam_certificate = (hypothesis.get("seam_certificate")
                                or hypothesis.get("seam")
                                or hypothesis.get("certificate")
                                or kwargs.get("seam_certificate")
                                or kwargs.get("certificate"))
        # Allow the certificate to be carried directly in the hypothesis.
        if seam_certificate is None and any(k in hypothesis for k in
                ("move_word_A", "move_word_B", "move_words", "word_A", "word_B",
                 "c_A", "c_B")):
            seam_certificate = hypothesis
        has_certificate = isinstance(seam_certificate, dict)
        if seam_certificate is not None and not has_certificate:
            raise Malformed("E-GLUE seam certificate must be an object")

        # E-GLUE is refused without an admissible seam certificate, even
        # though its lower endpoints are sound without one.
        if not has_certificate:
            raise NoDerivation("E-GLUE requires an admissible seam certificate")

        word_a = None
        word_b = None
        evidence = None
        if has_certificate:
            words = seam_certificate.get("move_words", seam_certificate.get("words"))
            word_a = seam_certificate.get("move_word_A")
            if word_a is None:
                word_a = seam_certificate.get("word_A", seam_certificate.get("word_a",
                          seam_certificate.get("c_A", seam_certificate.get("move_word_a"))))
            word_b = seam_certificate.get("move_word_B")
            if word_b is None:
                word_b = seam_certificate.get("word_B", seam_certificate.get("word_b",
                          seam_certificate.get("c_B", seam_certificate.get("move_word_b"))))
            if words is not None and (word_a is None or word_b is None):
                if isinstance(words, (list, tuple)) and len(words) == 2:
                    word_a, word_b = words
            if not (isinstance(word_a, str) and isinstance(word_b, str)):
                raise Malformed("E-GLUE seam certificate move words must be strings")
            if not (all(ch in "UDLR" for ch in word_a)
                    and all(ch in "UDLR" for ch in word_b)):
                raise Malformed("E-GLUE seam certificate move words must be "
                                "strings over {U,D,L,R}^*")
            if word_a != word_b:
                raise NoDerivation("E-GLUE seam certificate is inadmissible: move words differ")
            evidence = seam_certificate.get("evidence", seam_certificate.get("source"))
            if not (isinstance(evidence, str) and evidence.strip()):
                raise NoDerivation("E-GLUE seam certificate requires an evidence reference")

        # Lower endpoints are sound without any certificate (adding seam
        # checks never lowers a distance). No upper endpoint is set from the
        # seam certificate (§2e): each comes from a witness that validates in
        # the glued child. Equal move words are recorded evidence for the
        # family-level reading of §4.31, not a license for an endpoint.
        merged = _glue_transport(left, right, child_state)
        if has_certificate:
            merged.conditions.append({
                "cell": "E-GLUE seam certificate",
                "status": "conditional",
                "move_word": word_a,
                "evidence": evidence,
                "sets_endpoint": False,
            })
        try:
            from machine import entrypoints as _ep
        except Exception:
            try:
                import entrypoints as _ep
            except Exception:
                _ep = None
        if _ep is not None:
            hyp = hypothesis if isinstance(hypothesis, dict) else {}
            combined = {}
            if isinstance(seam_certificate, dict):
                combined.update(seam_certificate)
            combined.update(hyp)
            criteria_keys = ("odd_cycle", "has_odd_cycle", "bipartite",
                             "is_bipartite", "union_layout", "union_layout_bipartite",
                             "seam_graph", "signatures_agree", "signature_agree",
                             "boundary_signatures", "boundary_signatures_agree",
                             "signature_A", "signature_a", "signature_B",
                             "signature_b", "monotone", "monotone_top_to_bottom",
                             "top_to_bottom", "move_word_A", "move_word_B",
                             "move_word_a", "move_word_b", "word_A", "word_B",
                             "words", "move_words", "evidence", "source")
            supplied = any(k in combined for k in criteria_keys)
            if supplied:
                records, overall = _ep.positive_composition_criteria(
                    seam_certificate=combined)
                for rec in (records or []):
                    merged.conditions.append({
                        "cell": "E-GLUE %s" % rec.get("criterion", "positive composition"),
                        "status": "conditional",
                        "criterion": rec.get("criterion"),
                        "verdict": rec.get("verdict"),
                        "hypothesis": rec.get("hypothesis"),
                        "admissible": rec.get("admissible", False),
                        "inconclusive": rec.get("inconclusive", False),
                        "bound": rec.get("bound"),
                        "odd_cycle_table_omitted": True,
                        "certificate_producer_incomplete": True,
                        "circuit_preservation": "empirical",
                    })
                if overall:
                    merged.conditions.append({
                        "cell": "E-GLUE positive composition criteria",
                        "status": "conditional",
                        "verdicts": overall.get("verdicts"),
                        "all_admissible": overall.get("all_admissible", False),
                        "any_inconclusive": overall.get("any_inconclusive", False),
                        "odd_cycle_table_omitted": True,
                        "certificate_producer_incomplete": True,
                        "circuit_preservation": "empirical",
                    })
        return merged

    e_glue = glue

    def glue_lower_bounds(self, other, left_state, right_state, seams, child_state):
        """The certificate-free half of the `E-GLUE` interval transformer.

        Returns the ledger ``glue`` would return for the same factors and
        child, without the seam certificate ``glue`` requires and without
        anything the certificate records: lower endpoints in every sector and
        the full distance are the minimum of the two factors' lower endpoints
        (sound without a certificate, OPERATIONAL_SEMANTICS.md section 4.31;
        JUDGMENT_LAYER.md section 2b `E-GLUE` row), the full one raised to
        the sector minimum (``d = min(d_X, d_Z)``), and every upper endpoint
        comes only from the factors' witnesses that ``validate_witness``
        accepts in ``child_state`` (section 2c).

        The premise the lower endpoints need is checked, not trusted:
        ``child_state`` must equal the direct sum of ``left_state`` and
        ``right_state`` (the states this ledger and ``other`` describe) with
        ``seams`` added in order (`check_glue_child`); otherwise
        `NoDerivation` is raised. That the ledgers describe those factor
        states is the caller's input, as for every transport.

        This is **not** an admitted `E-GLUE` evaluation: ``glue`` still
        refuses without an admissible seam certificate (JUDGMENT_LAYER.md
        section 2e, *Dated note*), and nothing here checks or supplies one.
        A condition entry (``GLUE_LOWER_CONDITION``) records this; the
        factors' own conditions are carried, since the lower endpoints rest
        on them.
        """
        left = self
        right = other
        if not isinstance(left, DistanceLedger) or not isinstance(right, DistanceLedger):
            raise Malformed("E-GLUE lower endpoints require two DistanceLedger inputs")
        check_glue_child(left_state, right_state, seams, child_state)
        merged = _glue_transport(left, right, child_state)
        merged.conditions.append(dict(GLUE_LOWER_CONDITION))
        return merged

    def homotopy_transport(self, state, certificate):
        r"""Raise sector lower endpoints by a homotopy certificate (§2p).

        ``state`` is $B$, the state this ledger describes; ``certificate``
        names a reference state $A$ (``reference_state``), one sourced
        reference lower bound per supplied sector (``lower_bounds``), and
        either Lemma 2 homotopy data (``maps`` with ``f1``, ``f0``, ``g1``,
        ``g2``, ``h0``, ``h1``) or Lemma 1 maps (``L_X`` / ``L_Z`` per
        supplied sector).  Matrices are row-major 0/1 lists over positions
        in ``sorted(Q)``: ``f1`` is $|Q_A|\times|Q_B|$, ``f0`` is
        $|X_A|\times|X_B|$, ``g1`` is $|Q_B|\times|Q_A|$, ``g2`` is
        $|Z_B|\times|Z_A|$, ``h0`` is $|Q_B|\times|X_B|$, ``h1`` is
        $|Z_B|\times|Q_B|$ (counts are displayed-row counts).  The consumer
        recomputes the premise and the weights -- $\mathrm{cw}(f_1)$ for
        $Z$, $\mathrm{rw}(g_1)$ for $X$ in the Lemma 2 form, $\mathrm{cw}(L)$
        per sector in the Lemma 1 form -- and raises each supplied sector
        to $\max(L_\sigma, \lceil\ell_A/\mathrm{cw}\rceil)$; upper endpoints
        never move and the full lower endpoint is closed by
        ``close_full_lower``.  Only $\ell_A$ (with its source) is trusted.

        Returns a new ledger; ``self`` is unchanged, including on refusal.
        Wrong shapes, non-binary entries, a negative $\ell_A$, or a missing
        or empty source/evidence are `Malformed`.  A false premise or
        identity, $k_B=0$, $\ell_A=\mathtt{"inf"}$ with $k_B>0$, a zero
        weight with $k_B>0$, or a transported bound above a carried upper
        endpoint is `NoDerivation`.  This is not a `propagate` operation
        and mints no taxonomy identifier; planner integration is out of
        scope.
        """
        if not isinstance(state, CodeState):
            raise Malformed("homotopy transport takes the target CodeState B")
        if not isinstance(certificate, dict):
            raise Malformed("homotopy transport certificate must be an object")
        ref_state = certificate.get("reference_state",
                                    certificate.get("reference"))
        if not isinstance(ref_state, CodeState):
            raise Malformed(
                "homotopy transport certificate needs a reference_state CodeState A")
        evidence = certificate.get("evidence")
        if evidence is not None and (not isinstance(evidence, str)
                                     or not evidence.strip()):
            raise Malformed(
                "homotopy transport evidence, when supplied, must be a nonempty string")
        raw_bounds = certificate.get("lower_bounds")
        if not isinstance(raw_bounds, dict) or not raw_bounds:
            raise Malformed(
                "homotopy transport needs lower_bounds for at least one sector")
        if not set(raw_bounds) <= {"X", "Z"}:
            raise Malformed("homotopy transport lower_bounds keys must be 'X' and/or 'Z'")
        bounds = {}
        for side in sorted(raw_bounds):
            entry = raw_bounds[side]
            if not isinstance(entry, dict):
                raise Malformed(
                    "homotopy transport lower_bounds[%s] must be an object" % side)
            source = entry.get("source")
            if not isinstance(source, str) or not source.strip():
                raise Malformed(
                    "homotopy transport lower_bounds[%s] needs a nonempty source" % side)
            if "value" not in entry:
                raise Malformed(
                    "homotopy transport lower_bounds[%s] needs a value" % side)
            value = entry["value"]
            if value == "inf" and isinstance(value, str):
                bounds[side] = (None, source)
            elif isinstance(value, bool) or not isinstance(value, int) or value < 0:
                raise Malformed(
                    "homotopy transport lower_bounds[%s] value must be a "
                    "nonnegative integer or 'inf'" % side)
            else:
                bounds[side] = (value, source)

        n_a, n_b = len(ref_state.Q), len(state.Q)
        x_a = len(ref_state.sector_rows("X"))
        x_b = len(state.sector_rows("X"))
        z_a = len(ref_state.sector_rows("Z"))
        z_b = len(state.sector_rows("Z"))

        form = certificate.get("form")
        has_maps = "maps" in certificate
        has_l_maps = any(k in certificate for k in ("L_X", "L_Z"))
        if form is None:
            if has_maps and has_l_maps:
                raise Malformed("homotopy transport certificate carries both "
                                "Lemma 2 maps and Lemma 1 maps")
            form = "lemma2" if has_maps else "lemma1"
        if form not in ("lemma1", "lemma2"):
            raise Malformed("homotopy transport form must be 'lemma1' or 'lemma2'")
        if form == "lemma2" and not has_maps:
            raise Malformed("homotopy transport Lemma 2 form needs 'maps'")
        if form == "lemma1" and has_maps:
            raise Malformed("homotopy transport Lemma 1 form takes no 'maps'")

        weights = {}
        if form == "lemma2":
            maps = certificate.get("maps")
            if not isinstance(maps, dict):
                raise Malformed("homotopy transport maps must be an object")
            dims = {"f1": (n_a, n_b), "f0": (x_a, x_b), "g1": (n_b, n_a),
                    "g2": (z_b, z_a), "h0": (n_b, x_b), "h1": (z_b, n_b)}
            parsed = {}
            for name in ("f1", "f0", "g1", "g2", "h0", "h1"):
                if name not in maps:
                    raise Malformed("homotopy transport maps need %s" % name)
                parsed[name] = _parse_binary_matrix(
                    maps[name], dims[name][0], dims[name][1], name)
            # The three identities of §2p (over F2 subtraction is addition).
            hx_a = _positional_row_masks(ref_state, "X")
            hx_b = _positional_row_masks(state, "X")
            d2_a = _boundary_matrix_rows(ref_state, "Z")
            d2_b = _boundary_matrix_rows(state, "Z")
            identities = (
                ("d1^A f1 = f0 d1^B",
                 _mat_mul(hx_a, parsed["f1"]), _mat_mul(parsed["f0"], hx_b)),
                ("g1 d2^A = d2^B g2",
                 _mat_mul(parsed["g1"], d2_a), _mat_mul(d2_b, parsed["g2"])),
                ("g1 f1 + I = h0 d1^B + d2^B h1",
                 _mat_add(_mat_mul(parsed["g1"], parsed["f1"]),
                          [1 << i for i in range(n_b)]),
                 _mat_add(_mat_mul(parsed["h0"], hx_b),
                          _mat_mul(d2_b, parsed["h1"]))),
            )
            for label, left, right in identities:
                if left != right:
                    raise NoDerivation(
                        "homotopy transport Lemma 2 identity %s fails" % label)
            if "Z" in bounds:
                weights["Z"] = _col_weight(parsed["f1"], n_b)
            if "X" in bounds:
                weights["X"] = _row_weight(parsed["g1"])
            form_record = "lemma2"
        else:
            parsed_l = {}
            for side in sorted(bounds):
                key = "L_%s" % side
                if key not in certificate:
                    raise Malformed(
                        "homotopy transport Lemma 1 form needs %s for the %s bound"
                        % (key, side))
                parsed_l[side] = _parse_binary_matrix(
                    certificate[key], n_a, n_b, key)
            for side in sorted(bounds):
                if not _lemma1_premise_holds(ref_state, state, side, parsed_l[side]):
                    raise NoDerivation(
                        "homotopy transport Lemma 1 premise fails for sector %s" % side)
                weights[side] = _col_weight(parsed_l[side], n_b)
            form_record = "lemma1"

        k_b = state.k()
        if k_b == 0:
            raise NoDerivation(
                "homotopy transport refused: B has k = 0, so its distances "
                "are +inf by definition and no certificate is read")
        for side in sorted(bounds):
            ell, _src = bounds[side]
            if ell is None:
                raise NoDerivation(
                    "homotopy transport lower_bounds[%s] claims +inf on a "
                    "k > 0 target" % side)
            if weights[side] == 0:
                raise NoDerivation(
                    "homotopy transport %s weight is 0 with k_B > 0" % side)

        out = self.copy()
        new_lowers = {}
        for side in ("X", "Z"):
            current = out.sector[side]
            if side in bounds:
                ell = bounds[side][0]
                transported = -(-ell // weights[side])
                lowered = None if current.lower is None else max(current.lower,
                                                                  transported)
                out.sector[side] = _transport_interval(lowered, current.upper)
            new_lowers[side] = out.sector[side].lower
        full_lower = close_full_lower(out.full.lower, new_lowers["X"],
                                      new_lowers["Z"])
        out.full = _transport_interval(full_lower, out.full.upper)
        recorded_bounds = {}
        for side in sorted(bounds):
            ell, src = bounds[side]
            recorded_bounds[side] = {
                "value": "inf" if ell is None else ell, "source": src}
        condition = {
            "cell": "homotopy transport", "status": "conditional",
            "form": form_record,
            "reference_bounds": recorded_bounds,
            "weights": {side: weights[side] for side in sorted(weights)},
        }
        if form_record == "lemma2":
            if "Z" in weights:
                condition["cw_f1"] = weights["Z"]
            if "X" in weights:
                condition["rw_g1"] = weights["X"]
        if evidence is not None:
            condition["evidence"] = evidence
        out.conditions.append(condition)
        return out

    def equal_syndrome_weight_floor(self) -> Optional[int]:
        """Lower bound ceil(L_d / 2) on the equal-syndrome generator weight
        omega(C), transported by weakening (spec/JUDGMENT_LAYER.md §2h).

        Returns None (+infinity) when the full-distance lower endpoint is None
        (k = 0), and (L_d + 1) // 2 otherwise. Re-read at each state from the
        current full-distance lower endpoint, never substituted from a parent.
        """
        if self.full.lower is None:
            return None
        return (self.full.lower + 1) // 2

def _bare_weight_one_logicals(state, side):
    """Return sorted qubit labels q such that {q} is a validated weight-1
    ``side``-logical of ``state``: q appears in no opposite-sector displayed
    row and {q} lies outside the same-sector stabilizer span."""
    if side not in ("X", "Z"):
        raise Malformed("sector must be X or Z")
    opposite = opposite_sector_name(side)
    opp_touched = 0
    for row in state.sector_rows(opposite):
        opp_touched |= row.mask
    same_masks = tuple(row.mask for row in state.sector_rows(side))
    found = []
    for q in state.Q:
        bit = 1 << q
        if not (opp_touched & bit) and not in_span(bit, same_masks):
            found.append(q)
    return tuple(found)

CERTIFIED_LOWER_BOUND_TIERS = ("exact", "lower_bounded")


def challenge_lower_bound(document):
    """The sourced full-distance lower bound a challenge document states.

    A qldpc-challenge parent-pool record (``research/kit/parent_pool.py``)
    puts ``tier`` and ``lower_bound`` in its ``distance`` block: ``exact``
    with ``lower_bound`` equal to ``d``, ``lower_bounded`` with the bound a
    partial certificate proves, or ``upper_bound`` with ``lower_bound`` null.
    Returns ``{"value", "source", "tier"}`` for the first two. The source
    says what was read (the field, the tier, and the slug): no certificate
    file is opened, the manifest carries no certificate reference, and
    nothing shows that the document came from the board. The consumer checks
    the bound's shape, not its truth (`spec/JUDGMENT_LAYER.md` §2b, §2c).

    Returns ``None`` for any other tier or none. A bound stated there is
    uncertified and ignored (`uncertified_bound_reason`). A record of tier
    ``exact`` or ``lower_bounded`` whose ``lower_bound`` is not a
    nonnegative integer, or of tier ``exact`` whose ``lower_bound`` is not
    ``distance.d``, is `Malformed`.
    """
    distance = document.get("distance") if isinstance(document, dict) else None
    if not isinstance(distance, dict):
        return None
    tier = distance.get("tier")
    if tier not in CERTIFIED_LOWER_BOUND_TIERS:
        return None
    value = distance.get("lower_bound")
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise Malformed("a record of tier %s needs a nonnegative integer "
                        "distance.lower_bound, not %r" % (tier, value))
    if tier == "exact":
        d = distance.get("d")
        if isinstance(d, bool) or not isinstance(d, int) or value != d:
            raise Malformed("a record of tier exact needs distance.lower_bound"
                            " equal to distance.d, not %r and %r" % (value, d))
    read = "tier `%s`" % tier
    slug = document.get("slug")
    if isinstance(slug, str) and slug:
        read += ", slug `%s`" % slug
    return {"value": value, "tier": tier,
            "source": "`distance.lower_bound` of the document (%s)" % read}


def uncertified_bound_reason(document):
    """Why the document's stated lower bound is ignored, or ``None``.

    A ``distance.lower_bound`` other than null or 0 under a tier other than
    ``exact`` or ``lower_bounded`` is not read: the lower endpoint stays 0
    and the document still loads.
    """
    distance = document.get("distance") if isinstance(document, dict) else None
    if not isinstance(distance, dict):
        return None
    tier = distance.get("tier")
    value = distance.get("lower_bound")
    if tier in CERTIFIED_LOWER_BOUND_TIERS or value is None \
            or (type(value) is int and value == 0):
        return None
    return ("distance.lower_bound %r ignored: tier %r is not one of %s"
            % (value, tier, ", ".join(CERTIFIED_LOWER_BOUND_TIERS)))


def propagate_coequalize(
    ledger,
    new_state,
    *,
    witnesses=None,
    lower_bounds=None,
):
    """Propagate ``ledger`` across ``A-QUOTIENT`` self-zipping coequalizer
    ``coequalize(e; f, g)`` (`spec/JUDGMENT_LAYER.md` §2g, §4.62).

    No automatic distance cell is admitted; the constructed ledger starts at
    ``[0, +∞)`` and rises only through a sourced ``lower_bounds`` input or a
    validated witness (same treatment as ``quotient(e; α)``).
    """
    if not isinstance(ledger, DistanceLedger):
        raise Malformed("propagate_coequalize requires a DistanceLedger")
    if not isinstance(new_state, CodeState):
        raise Malformed("propagate_coequalize requires a CodeState")
    return DistanceLedger.for_constructed(
        new_state,
        witnesses=witnesses,
        lower_bounds=lower_bounds,
    )


def validate_witness(state, side, support, claimed_weight):
    if side not in ("X", "Z"):
        raise Malformed("witness side must be X or Z")
    if len(set(support)) != len(support) or not set(support) <= set(state.Q):
        raise NoDerivation("witness support is not a subset of Q")
    if len(support) != claimed_weight or not support:
        raise NoDerivation("witness weight does not match its support")
    vector = support_mask(support)
    same = "X" if side == "X" else "Z"
    opposite = "Z" if side == "X" else "X"
    if not commutes(vector, [row.mask for row in state.sector_rows(opposite)]):
        raise NoDerivation("witness does not commute with opposite-sector checks")
    if in_span(vector, [row.mask for row in state.sector_rows(same)]):
        raise NoDerivation("witness lies in the same-sector stabilizer span")
    return True

def _sector_interval_key(interval):
    """Order carried sector intervals for a consumer that wants the sector's
    distance large: by lower endpoint, then by upper endpoint, ``None``
    reading as +inf at either end (the vacuous k = 0 interval is the
    strongest lower endpoint; an unbounded upper endpoint is the loosest)."""
    lower = float("inf") if interval.lower is None else interval.lower
    upper = float("inf") if interval.upper is None else interval.upper
    return (lower, upper)


__all__ = [
    'Interval',
    '_min_upper',
    '_transport_interval',
    '_copy_small_mapping',
    '_copy_witnesses',
    '_copy_conditions',
    'DistanceLedger',
    'peel_unit_in_span',
    'CERTIFIED_LOWER_BOUND_TIERS',
    'challenge_lower_bound',
    'uncertified_bound_reason',
    'validate_witness',
    '_sector_interval_key',
    'close_full_lower',
    'close_sector_uppers',
    'glue_seam_states',
    'check_glue_child',
]
