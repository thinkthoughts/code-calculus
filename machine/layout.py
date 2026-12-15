"""Extracted module from machine/priced_calculus.py."""

import copy
import re
import itertools
import json
import math
from collections import deque
from dataclasses import dataclass, field
from decimal import Decimal
from fractions import Fraction
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

from machine.state import *

def _exact_coordinate(value):
    """The exact rational value of one layout coordinate.

    A ``Fraction`` passes through, an ``int`` is exact, a ``float`` is read
    at its exact binary value, and a string or ``Decimal`` is read at its
    exact decimal value.
    """
    if isinstance(value, Fraction):
        return value
    if isinstance(value, str):
        return Fraction(Decimal(value))
    return Fraction(value)

def _squared_distance(a, b):
    """Exact squared Euclidean distance between two layout points."""
    return sum((x - y) ** 2 for x, y in zip(a, b))

def _diameter_squared(coordinates, support):
    """Largest squared distance between two points of a check's support."""
    points = [tuple(_exact_coordinate(value) for value in coordinates[q])
              for q in support]
    widest = Fraction(0)
    for index, left in enumerate(points):
        for right in points[index + 1:]:
            span = _squared_distance(left, right)
            if span > widest:
                widest = span
    return widest

def interaction_radius_squared(coordinates, supports):
    """The exact maximum squared Euclidean diameter over a set of supports.

    The interaction radius is the square root of this quantity, and every
    comparison against a cap is made on the squared values
    (``r <= c`` iff ``r*r <= c*c`` for ``c >= 0``), so no square root is
    ever taken for a verdict. ``coordinates`` is a list indexed the same way
    as the qubit indices in ``supports``. Exactly computable: no search is
    involved, and nothing is trusted.
    """
    widest = Fraction(0)
    for support in supports:
        span = _diameter_squared(coordinates, support)
        if span > widest:
            widest = span
    return widest

def radius_decimal(squared, decimals):
    """The decimal round-up of the radius, computed exactly.

    ``squared`` is the exact maximum squared diameter. The result is the
    float nearest to the least decimal ``k / 10**decimals`` that is at
    least the exact radius ``sqrt(squared)``, where ``k`` is computed by
    integer arithmetic on the rational squared value. The *decimal* is an
    upper bound on the real radius -- not on a floating-point measurement
    of it -- and the verifier parses the same decimal, so the claim and the
    entry cannot drift apart. The float nearest that decimal can sit one
    ulp below it; no comparison in this module reads the float.
    """
    if squared <= 0:
        return 0.0
    numerator = squared.numerator * 10 ** (2 * decimals)
    denominator = squared.denominator
    # The least integer k with k*k >= numerator/denominator is
    # isqrt((numerator - 1) // denominator) + 1.
    k = math.isqrt((numerator - 1) // denominator) + 1
    return k / 10 ** decimals

def radius_nearest_decimal(squared, decimals):
    """A decimal nearest-rounding of the radius, computed exactly.

    ``squared`` is the exact maximum squared diameter. The result is the
    nearest decimal ``k / 10**decimals`` to the exact radius
    ``sqrt(squared)`` (ties round up), computed by integer arithmetic on the
    rational squared value. This is a display convention only: no comparison
    reads it. The exported claim uses ``radius_decimal``, which rounds up
    so that it bounds the real value.
    """
    if squared <= 0:
        return 0.0
    numerator = squared.numerator * 10 ** (2 * decimals)
    denominator = squared.denominator
    # floor(sqrt(numerator/denominator)) == isqrt(numerator // denominator).
    k = math.isqrt(numerator // denominator)
    # Nearest rounding, ties round up: round up when the squared radius is
    # at least (k + 1/2)^2 in units of 1/10**decimals, i.e.
    # 4 * numerator >= (4*k*k + 4*k + 1) * denominator.
    if 4 * numerator >= (4 * k * k + 4 * k + 1) * denominator:
        k += 1
    return k / 10 ** decimals

def _radius_claim(squared):
    """Round the exact radius *up* to four decimals, for the qLDPC claim.

    The claim is an upper bound on the exact radius, and the qLDPC verifier
    compares the claim against the radius at full precision, so rounding
    down could reject an honest entry. Because the round-up is computed on
    the exact squared diameter (see ``radius_decimal``), it bounds the real
    value and not merely a floating-point measurement of it.
    """
    return radius_decimal(squared, 4)

def child_layout(parent, state):
    """The child's layout: the parent's layout restricted to the surviving qubits.

    Every transition either preserves the qubit namespace (`C-SKIP`,
    `C-DELETE-CHECK`, `C-ADD-CHECK`) or removes one qubit from it
    (`E-GRAFT`), and the state keeps the parent's qubit labels, so the
    child's coordinates are the parent's coordinates read at the child's
    qubits. Returns ``None`` when the parent carries no usable layout.
    """
    locality = parent.get("locality")
    if not isinstance(locality, dict):
        return None
    coordinates = locality.get("coordinates")
    if not isinstance(coordinates, list) or len(coordinates) != parent["n"]:
        return None
    for qubit in state.Q:
        if qubit >= len(coordinates):
            return None
    try:
        # Transport is exact: a coordinate travels as the exact rational
        # `_exact_coordinate` reads it (a decimal string at its exact decimal
        # value, a float at its exact binary value), never through a float
        # round-trip, so "0.1" stays Fraction(1, 10). Fractions are an
        # internal consumer form only; the export boundary serializes them
        # to JSON numbers (see `export_challenge_entry`).
        exact_coordinates = [[_exact_coordinate(value)
                              for value in coordinates[qubit]]
                             for qubit in state.Q]
    except (TypeError, ValueError, ArithmeticError):
        return None
    child = {"coordinates": exact_coordinates}
    layers = locality.get("layers")
    if isinstance(layers, int):
        child["layers"] = layers
    modules = locality.get("modules")
    if isinstance(modules, list) and len(modules) == parent["n"]:
        child["modules"] = [modules[qubit] for qubit in state.Q]
    if "contributed_by" in locality:
        child["contributed_by"] = copy.deepcopy(locality["contributed_by"])
    return child

def radius_squared_in_layout(parent, state):
    """The squared interaction radius of a state in the parent's layout, or None.

    The state's rows carry the parent's qubit labels and the parent's
    coordinates are indexed the same way, so the two can be read against
    each other directly -- before and after a transition alike. As in
    `child_layout`, a state whose qubits fall outside the parent's layout has
    no radius here, rather than an out-of-range read. The exact squared
    value is returned so callers can compare against caps without a square
    root.
    """
    locality = parent.get("locality")
    if not isinstance(locality, dict):
        return None
    coordinates = locality.get("coordinates")
    if not isinstance(coordinates, list) or len(coordinates) != parent["n"]:
        return None
    for qubit in state.Q:
        if qubit >= len(coordinates):
            return None
    return interaction_radius_squared(coordinates, [row.support for row in state.rows])

LOCALITY_CLASS_CAPS = (
    (1, 4.0, "local-2d-single"),
    (2, 7.0, "local-2d-bilayer"),
)

def _coordinate_to_number(value):
    """Convert a layout coordinate to an int or float when it is textual."""
    if isinstance(value, bool):
        return value
    if isinstance(value, int):
        return value
    if isinstance(value, float):
        return value
    if isinstance(value, str):
        text = value.strip()
        try:
            if "." in text or "e" in text.lower():
                return float(text)
            return int(text)
        except ValueError:
            return value
    return value

def layout_is_honest(coordinates, layers):
    """Whether a coordinate list is honest (spec/JUDGMENT_LAYER.md section 2d.3).

    A layout is honest when at most ``layers`` qubits share a site and
    distinct sites are at least 1 apart. Both conditions are decided
    exactly: the coordinates are read as exact rationals
    (`_exact_coordinate`) and the spacing condition is the squared-distance
    comparison ``|p - q|^2 >= 1``, so no verdict depends on a square root or
    a tolerance. A point that is not a coordinate list, or a layer count that
    is not a positive integer, makes the layout dishonest rather than raising.
    """
    if isinstance(layers, bool) or not isinstance(layers, int) or layers < 1:
        return False
    occupancy = {}
    for point in coordinates:
        if not isinstance(point, (list, tuple)):
            return False
        try:
            site = tuple(_exact_coordinate(value) for value in point)
        except (TypeError, ValueError, ArithmeticError):
            return False
        occupancy[site] = occupancy.get(site, 0) + 1
    if any(count > layers for count in occupancy.values()):
        return False
    sites = list(occupancy)
    for index, left in enumerate(sites):
        for right in sites[index + 1:]:
            if len(left) != len(right) or _squared_distance(left, right) < 1:
                return False
    return True

# The challenge board's float-spacing band is a spacing of 1 - 1e-9
# (`verify/qldpc_verify.py` at the pinned challenge commit; see
# spec/JUDGMENT_LAYER.md section 2d.4 for the board/consumer divergence).
# The band is borrowed below only as a diagnostic and as the grid for the
# opt-in supplied-layout repair. It is not a tolerance in any verdict:
# `layout_is_honest` above takes none, and neither helper feeds
# `locality_class`.
_FLOAT_NOISE_SPACING = Fraction(10 ** 9 - 1, 10 ** 9)
_FLOAT_NOISE_SPACING_SQUARED = _FLOAT_NOISE_SPACING ** 2
_RESCALE_GRID_DENOMINATOR = 10 ** 9

def _coordinate_to_json_number(value, original=None):
    """Serialize one exact coordinate as a plain JSON number.

    This is the export boundary and the only place an internal ``Fraction``
    becomes an emitted coordinate: fractions and decimals are not JSON
    serializable, and the challenge export emits JSON numbers, never a
    decimal string (spec/JUDGMENT_LAYER.md section 2d.1). An integral exact
    value is emitted as an ``int`` unless ``original`` -- the parent's
    coordinate this value was transported from -- was in float form (a
    ``float``, or a decimal string carrying a fraction or exponent), in
    which case it stays a ``float``; a non-integral exact value is emitted
    as ``float(value)``. With no rescaling that reproduces the numeric
    form the parent carried, so the default export is unchanged.
    """
    exact = _exact_coordinate(value)
    if exact.denominator == 1:
        if isinstance(original, float):
            return float(exact)
        if isinstance(original, str):
            text = original.strip()
            if "." in text or "e" in text.lower():
                return float(exact)
        return int(exact)
    return float(exact)

def _site_as_json_numbers(site):
    """One exact site as a list of plain JSON numbers (report form)."""
    return [_coordinate_to_json_number(value) for value in site]

def _exact_points(coordinates):
    """The exact sites of a coordinate list, or ``None`` when malformed.

    Mirrors the parsing half of `layout_is_honest`: every point must be a
    list or tuple of coordinates `_exact_coordinate` can read exactly.
    """
    try:
        points = list(coordinates)
    except (TypeError, ValueError):
        return None
    exact = []
    for point in points:
        if not isinstance(point, (list, tuple)):
            return None
        try:
            exact.append(tuple(_exact_coordinate(value) for value in point))
        except (TypeError, ValueError, ArithmeticError):
            return None
    return exact

def _layouts_equal_exactly(left, right):
    """Whether two coordinate lists are equal at their exact rational values.

    The provenance comparison in `export_challenge_entry` needs this
    because the transported child layout holds ``Fraction`` coordinates
    while the parent may carry ints, floats or decimal strings: `1`,
    `1.0` and ``"1.0"`` are the same site, and a raw ``!=`` across those
    forms (or at all, once one side is a ``Fraction``) would misreport an
    unchanged layout as a restricted one. Malformed input on either side
    is simply not equal.
    """
    if not isinstance(left, (list, tuple)) or not isinstance(right, (list, tuple)):
        return False
    if len(left) != len(right):
        return False
    try:
        for left_point, right_point in zip(left, right):
            if not isinstance(left_point, (list, tuple)) \
                    or not isinstance(right_point, (list, tuple)) \
                    or len(left_point) != len(right_point):
                return False
            if any(_exact_coordinate(a) != _exact_coordinate(b)
                   for a, b in zip(left_point, right_point)):
                return False
    except (TypeError, ValueError, ArithmeticError):
        return False
    return True

def layout_honesty_report(coordinates, layers):
    """Diagnose a layout's honesty without deciding anything (section 2d.3).

    A diagnostic beside `layout_is_honest`, never a verdict and never an
    input to `locality_class`: ``exact_honest`` is the section 2d.3
    predicate read exactly, and the remaining fields explain a failure.
    ``min_spacing_squared_exact`` is the exact minimum squared spacing
    between distinct sites as a string (``Fraction`` does not serialize to
    JSON), ``min_spacing_float`` its square root as a float.
    ``within_float_noise`` is the exact comparison
    ``min_spacing_squared >= (1 - 1e-9)^2`` -- the board's float band,
    borrowed as a diagnostic only -- so an honest layout, whose minimum
    spacing squared is at least 1, also lies in the band; it says the
    spacing is not below the band, not that a repair is owed.
    ``offending_pairs`` names the distinct-site pairs closer than 1 and
    ``occupancy_violations`` the sites holding more than ``layers``
    qubits. Malformed input (the cases `layout_is_honest` rejects, and a
    non-iterable coordinate list) reports ``exact_honest`` False without
    raising.
    """
    report = {
        "exact_honest": False,
        "layers": layers if isinstance(layers, int) and not isinstance(layers, bool) else None,
        "layers_valid": not isinstance(layers, bool)
        and isinstance(layers, int) and layers >= 1,
        "malformed": False,
        "min_spacing_squared_exact": None,
        "min_spacing_squared_float": None,
        "min_spacing_float": None,
        "within_float_noise": False,
        "offending_pairs": [],
        "occupancy_violations": [],
    }
    exact = _exact_points(coordinates)
    if exact is None:
        report["malformed"] = True
        return report
    occupancy = {}
    for site in exact:
        occupancy[site] = occupancy.get(site, 0) + 1
    if report["layers_valid"]:
        report["occupancy_violations"] = [
            {"site": _site_as_json_numbers(site), "count": count,
             "layers": layers}
            for site, count in occupancy.items() if count > layers
        ]
    dimensions = {len(site) for site in exact}
    if len(dimensions) > 1:
        report["malformed"] = True
        return report
    sites = list(occupancy)
    min_spacing_squared = None
    for index, left in enumerate(sites):
        for right in sites[index + 1:]:
            squared = _squared_distance(left, right)
            if min_spacing_squared is None or squared < min_spacing_squared:
                min_spacing_squared = squared
            if squared < 1:
                report["offending_pairs"].append(
                    [_site_as_json_numbers(left), _site_as_json_numbers(right)])
    if min_spacing_squared is not None:
        report["min_spacing_squared_exact"] = str(min_spacing_squared)
        try:
            squared_float = float(min_spacing_squared)
        except OverflowError:
            squared_float = float("inf")
        report["min_spacing_squared_float"] = squared_float
        report["min_spacing_float"] = math.sqrt(squared_float)
        report["within_float_noise"] = bool(
            min_spacing_squared >= _FLOAT_NOISE_SPACING_SQUARED)
    report["exact_honest"] = bool(
        report["layers_valid"] and not report["occupancy_violations"]
        and not report["offending_pairs"])
    return report

def honest_rescale(coordinates, layers):
    """Repair a supplied layout's spacing by one exact uniform rescaling.

    A consumer-side supplied-layout repair (the precedent is the
    consumer-side layout provider of spec/JUDGMENT_LAYER.md section 2d.5):
    the rescaled layout is a *different* supplied layout, so its honesty
    and radius are recomputed on it, never carried from the original --
    and every distance scales by the factor, so a squared radius scales
    by its square, exactly.

    Returns ``(scaled_coordinates, factor)`` with coordinates as exact
    ``Fraction`` lists, or ``None`` when the layout cannot be repaired
    this way: a malformed coordinate list, an invalid layer count, sites
    of mixed dimension, or a site holding more than ``layers`` qubits
    (scaling cannot fix occupancy). Otherwise ``factor`` is the least
    multiple of ``1e-9`` -- found by integer arithmetic, the pattern of
    `radius_decimal` -- that is at least 1 and makes the exact minimum
    distinct-site squared spacing at least 1; an already-honest layout
    takes factor 1.
    """
    if isinstance(layers, bool) or not isinstance(layers, int) or layers < 1:
        return None
    exact = _exact_points(coordinates)
    if exact is None or len({len(site) for site in exact}) > 1:
        return None
    occupancy = {}
    for site in exact:
        occupancy[site] = occupancy.get(site, 0) + 1
        if occupancy[site] > layers:
            return None
    sites = list(occupancy)
    if len(sites) < 2:
        return ([list(site) for site in exact], Fraction(1))
    min_spacing_squared = min(
        _squared_distance(left, right)
        for index, left in enumerate(sites) for right in sites[index + 1:])
    if min_spacing_squared <= 0:
        return None
    # The least integer k with (k / 1e9)^2 * min_sq >= 1 is the ceiling
    # square root of 1e18 / min_sq, by the integer pattern of
    # `radius_decimal`; the factor never drops below 1.
    target = Fraction(_RESCALE_GRID_DENOMINATOR ** 2, 1) / min_spacing_squared
    k_needed = math.isqrt((target.numerator - 1) // target.denominator) + 1
    factor = Fraction(max(_RESCALE_GRID_DENOMINATOR, k_needed),
                      _RESCALE_GRID_DENOMINATOR)
    scaled = [[factor * value for value in site] for site in exact]
    return (scaled, factor)

def layout_honest(parent):
    """Whether the parent's layout satisfies the honesty requirements (2d.3).

    A document without a layout is vacuously honest: there is nothing to be
    dishonest about, and no class is assigned without a radius. Otherwise the
    verdict is `layout_is_honest` at the document's layer count, read as
    `layout_layers` reads it; an invalid layer count gives no class, and the
    layout is reported dishonest.

    Until 2026-11-10 this function only required the sites to be distinct,
    which read a two-layer layout with two qubits on one site as dishonest
    and a pair of sites closer than 1 as honest; both disagreed with section
    2d.3, and the transcription was fixed to the prose.
    """
    locality = parent.get("locality") if isinstance(parent, dict) else None
    if not isinstance(locality, dict):
        return True
    coordinates = locality.get("coordinates")
    if not isinstance(coordinates, list):
        return True
    layers = layout_layers(parent)
    if layers is None:
        return False
    return layout_is_honest(coordinates, layers)

def layout_planar(parent):
    """Whether the parent's layout is two-dimensional (2d.4)."""
    locality = parent.get("locality") if isinstance(parent, dict) else None
    if not isinstance(locality, dict):
        return True
    coordinates = locality.get("coordinates")
    if not isinstance(coordinates, list):
        return True
    for point in coordinates:
        if not isinstance(point, (list, tuple)) or len(point) > 2:
            return False
    return True

def locality_class(radius_squared, layers, *, planar=True, honest=True):
    """The consumer's locality class for a squared radius and a layer count.

    The tightest class the caps admit; `unrestricted` otherwise, and also
    for a state with no layout at all. The classes nest by radius, not by
    layer count: a code qualifies for every class whose layer cap and radius
    cap it satisfies, and the caps are checked tightest first.

    The comparison is exact: the squared radius is compared against the
    squared cap (``r <= c`` iff ``r*r <= c*c`` for ``c >= 0``), so neither a
    square root nor a tolerance is involved
    (spec/JUDGMENT_LAYER.md section 2d.1, 2026-10-25).

    The class is assigned only when the layout is planar and honest
    (section 2d.3-2d.4); otherwise the verdict is `unrestricted`.
    """
    if radius_squared is None or layers is None or not planar or not honest:
        return "unrestricted"
    for max_layers, cap, name in LOCALITY_CLASS_CAPS:
        if layers <= max_layers and radius_squared <= cap * cap:
            return name
    return "unrestricted"

def layout_layers(parent):
    """The parent's layer count, or 1 when it states none.

    A boolean or non-positive layer count is not a valid layer count, so it
    yields ``None`` and the layout receives no locality class.
    """
    locality = parent.get("locality")
    if not isinstance(locality, dict):
        return 1
    layers = locality.get("layers")
    if isinstance(layers, bool) or not isinstance(layers, int) or layers <= 0:
        return None
    return layers

LOCALITY_CLASS_ORDER = tuple(name for _, _, name in LOCALITY_CLASS_CAPS) + (
    "unrestricted",)


@dataclass(frozen=True, eq=False)
class PlacedLayout:
    """A checked layout read at one state's qubits: consumer ledger data.

    ``coordinates`` maps qubit label to an exact point.  Build one with
    ``place_layout`` and move it to a child with ``restrict_layout``; the
    ``honest`` flag is computed there and is not a caller input.
    """

    coordinates: Dict[int, tuple]
    layers: Optional[int]
    honest: bool
    _verdicts: dict = field(default_factory=dict, compare=False, repr=False)


def place_layout(layout, state):
    """Check a caller's layout against a state and read it at its qubits.

    ``layout`` is a ``locality`` block: ``coordinates`` (a list indexed by
    qubit label, or a mapping from label, as an integer or its decimal string,
    to point) and ``layers``.  A
    ``PlacedLayout`` is restricted instead of rechecked.  Raises
    ``Malformed`` unless every qubit of the state has a point and all points
    have one dimension.  Without a valid layer count the layout has a radius
    but no locality class.
    """
    if isinstance(layout, PlacedLayout):
        child = restrict_layout(layout, state)
        if child is None:
            raise Malformed("the layout does not cover the state's qubits")
        return child
    if not isinstance(layout, dict) or "coordinates" not in layout:
        raise Malformed("a layout is a locality block with 'coordinates'")
    raw = layout["coordinates"]
    if not isinstance(raw, (list, tuple, dict)):
        raise Malformed("layout coordinates must be a list or a mapping")
    coordinates = {}
    for qubit in state.Q:
        if isinstance(raw, dict):
            # A mapping read from JSON has string keys.
            keys = [key for key in (qubit, str(qubit)) if key in raw]
            if len(keys) > 1:
                raise Malformed("the layout places qubit %r twice" % (qubit,))
        else:
            keys = [qubit] if qubit < len(raw) else []
        if not keys:
            raise Malformed("the layout has no point for qubit %r" % (qubit,))
        point = raw[keys[0]]
        if (not isinstance(point, (list, tuple)) or not point
                or any(isinstance(value, bool) for value in point)):
            raise Malformed("qubit %r has no usable point" % (qubit,))
        try:
            coordinates[qubit] = tuple(_exact_coordinate(v) for v in point)
        except (TypeError, ValueError, ArithmeticError):
            raise Malformed("qubit %r has a non-numeric coordinate" % (qubit,))
    if len({len(point) for point in coordinates.values()}) > 1:
        raise Malformed("layout points must all have the same dimension")
    layers = layout_layers({"locality": layout})
    honest = (layers is not None
              and layout_is_honest(list(coordinates.values()), layers))
    return PlacedLayout(coordinates, layers, honest)


def restrict_layout(layout, state):
    """The child's layout (section 2d.2), or None when it is not inherited.

    A child whose qubits are all placed keeps those points.  A child with a
    new qubit (``E-EXTEND``) needs a supplied layout, so it gets none.  A
    restriction of an honest layout is honest; a dishonest one is rechecked,
    since removing a qubit can remove the violation.
    """
    if layout is None or any(q not in layout.coordinates for q in state.Q):
        return None
    coordinates = {q: layout.coordinates[q] for q in state.Q}
    honest = layout.honest or (
        layout.layers is not None
        and layout_is_honest(list(coordinates.values()), layout.layers))
    return PlacedLayout(coordinates, layout.layers, honest)


def layout_verdict(layout, state):
    """Radius and locality class of a state in its placed layout, or None."""
    if layout is None:
        return None
    supports = tuple(row.support for row in state.rows)
    verdict = layout._verdicts.get(supports)
    if verdict is None:
        squared = interaction_radius_squared(layout.coordinates, supports)
        planar = all(len(point) <= 2 for point in layout.coordinates.values())
        verdict = layout._verdicts[supports] = {
            "radius_squared": squared,
            "radius": radius_nearest_decimal(squared, 4),
            "class": locality_class(squared, layout.layers, planar=planar,
                                    honest=layout.honest),
        }
    return dict(verdict)


def export_challenge_entry(parent, state, ledger, name, construction, date,
                          trials=None, witness_trials=None, certified=False,
                          exact=False, oracle=False, seeds=None, depths=None,
                          staged=False, layout_aware=False, provenance=None,
                          repair_float_noise=False, **kwargs):
    """Export only witness-backed upper bounds; interval lower bounds stay local.

    The entry's ``provenance`` starts from ``provenance`` when given, else from
    the parent's block; ``construction``, ``date``, ``notes`` and ``origin``
    are then set here. The board requires ``authors``, which this function
    never invents and does not check (the board's validator does): a parent
    with no provenance block (a constructor-seeded code, or a board record
    exported without one) needs ``provenance=``, and is refused with
    `Malformed` otherwise instead of failing with a ``KeyError``.

    ``repair_float_noise=True`` opts in to the consumer-side supplied-layout
    repair of `honest_rescale`: when the inherited layout is dishonest only
    by a spacing inside the board's ``1e-9`` float band (and its occupancy
    is within its layers), the exported layout is the rescaled layout --
    a different supplied layout, named with its exact factor in the
    provenance notes, at the layer count the export already carries -- and
    exact honesty is asserted on the rescaled fractions and on the emitted
    JSON numbers before anything is written. The default is off and the
    inherited layout is exported unchanged.
    """
    if provenance is not None and not isinstance(provenance, dict):
        raise Malformed("provenance= must be a mapping (a board provenance "
                        "block), not %s" % type(provenance).__name__)
    base_provenance = provenance if provenance is not None else parent.get("provenance")
    if not isinstance(base_provenance, dict):
        raise Malformed(
            "export needs a provenance block: the parent carries none, so pass "
            "provenance={'authors': [...]} (the board requires authors, and "
            "the export does not invent them)")
    relabel = {q: index for index, q in enumerate(state.Q)}
    # Support search is mandatory before export. If the ledger
    # carries no valid witness for a side, run a bounded search first; only
    # raise if the search still finds nothing.
    missing_sides = [side for side in ("X", "Z")
                     if not ledger._valid_witnesses(state, side)]
    search_error = None
    if missing_sides:
        try:
            from machine.planner import (tighten_ledger_with_search,
                                          MINIMUM_SUPPORT_SEARCH_BUDGET)
            ledger, _ = tighten_ledger_with_search(
                state, ledger, sectors=tuple(missing_sides),
                max_weight=None,
                budget=max(MINIMUM_SUPPORT_SEARCH_BUDGET, 4096))
        except Exception as exc:  # noqa: BLE001 - export must not crash on a
            # contradicted/failed search; the missing witness is reported below.
            search_error = repr(exc)
        # The enumeration above cannot reach logicals of a large code's
        # distance (weight-ordered supports, a fixed budget). For any side it
        # still misses, anneal the sector's logical coset by linear algebra.
        # Each candidate is validated against the child before it is used.
        for side in missing_sides:
            if ledger._valid_witnesses(state, side):
                continue
            try:
                from machine.witness_search import coset_witness
                support = coset_witness(state, side)
                if support is not None:
                    ledger = ledger.propagate(
                        {"op": "C-SKIP"}, state,
                        observations={side: list(support)})
            except Exception as exc:  # noqa: BLE001 - as above
                search_error = repr(exc)
    side_witnesses = {}
    for side in ("X", "Z"):
        valid = ledger._valid_witnesses(state, side)
        if not valid:
            raise ValueError("qLDPC export needs a current %s logical witness" % side)
        best = min(valid, key=lambda witness: witness["value"])
        _trials = trials if trials is not None else witness_trials
        _confidence = "upper_bound"
        if _trials is not None:
            from machine.entrypoints import witness_confidence as _witness_confidence
            _confidence = "%s (%s)" % (_confidence, _witness_confidence(_trials))
        side_witnesses[side] = {
            "value": best["value"],
            "confidence": _confidence,
            "witness": [relabel[q] for q in best["support"]],
        }
        if _trials is not None:
            side_witnesses[side]["trials"] = _trials
            side_witnesses[side]["witness_confidence"] = _witness_confidence(_trials)
    _exported_d = min(side_witnesses["X"]["value"], side_witnesses["Z"]["value"])
    _child_params = "[[%d,%d,%d]]" % (state.n(), state.k(), _exported_d)
    if isinstance(name, str):
        _stripped = re.sub(r"^\s*\[\[\s*\d+\s*,\s*\d+\s*,\s*\d+\s*\]\]\s*", "", name)
        name = ("%s %s" % (_child_params, _stripped)).strip() if _stripped else _child_params
    else:
        name = _child_params
    exported = {
        "schema_version": "0.5",
        "name": name,
        "code_type": "CSS",
        "n": state.n(),
        "k": state.k(),
        "checks": state.to_challenge_checks(relabel),
        "distance": {
            "d": min(side_witnesses["X"]["value"], side_witnesses["Z"]["value"]),
            "X": side_witnesses["X"],
            "Z": side_witnesses["Z"],
        },
        "provenance": copy.deepcopy(base_provenance),
    }
    exported["provenance"]["construction"] = construction
    exported["provenance"]["date"] = date
    exported["provenance"]["notes"] = (
        "Generated by the priced construction calculus. Distance is reported "
        "only with witness-backed upper bounds; lower interval bounds are kept "
        "in the separate local ledger."
    )
    exported["provenance"]["origin"] = "submission"
    # The layout is inherited from the parent and restricted to the qubits the
    # child kept, and the interaction radius is recomputed against the child's
    # own check set -- it is a function of that check set, so a parent's claim
    # cannot be carried into a child whose checks differ. The radius is
    # measured on the exported entry, in the same index space the verifier
    # reads, so the claim and the entry cannot drift apart.
    layout = child_layout(parent, state)
    if layout is not None:
        from collections import Counter
        coords = layout.get("coordinates") or []
        if coords:
            max_mult = max(Counter(tuple(c) for c in coords).values())
            layers = layout.get("layers")
            if (not isinstance(layers, int) or isinstance(layers, bool)
                    or layers < max_mult):
                layout["layers"] = max(max_mult, 1)
        supports = exported["checks"]["X"] + exported["checks"]["Z"]
        # The transported coordinates are exact Fractions internally; they
        # become plain JSON numbers only here, at the export boundary.
        # `parent_coordinates` is kept for the hints that preserve the
        # parent's int/float numeric form and for the exact provenance
        # comparison below.
        exact_coordinates = layout.get("coordinates") or []
        parent_locality = parent.get("locality") if isinstance(parent, dict) else None
        parent_coordinates = (parent_locality.get("coordinates")
                              if isinstance(parent_locality, dict) else None)
        child_qubits = list(state.Q)

        def _emit(points):
            emitted = []
            for index, point in enumerate(points):
                row = []
                for coord_index, value in enumerate(point):
                    original = None
                    try:
                        original = parent_coordinates[child_qubits[index]][coord_index]
                    except (TypeError, IndexError, KeyError):
                        original = None
                    row.append(_coordinate_to_json_number(value, original))
                emitted.append(row)
            return emitted

        repaired_factor = None
        if repair_float_noise and coords:
            effective_layers = layout.get("layers")
            report = layout_honesty_report(exact_coordinates, effective_layers)
            if (report["within_float_noise"] and not report["exact_honest"]
                    and not report["occupancy_violations"]):
                rescaled = honest_rescale(exact_coordinates, effective_layers)
                if rescaled is not None:
                    scaled_coordinates, factor = rescaled
                    if factor != 1:
                        emitted_coordinates = _emit(scaled_coordinates)
                        assert layout_is_honest(scaled_coordinates, effective_layers)
                        assert layout_is_honest(emitted_coordinates, effective_layers)
                        layout["coordinates"] = emitted_coordinates
                        repaired_factor = factor
        if repaired_factor is None:
            layout["coordinates"] = _emit(exact_coordinates)
        layout["interaction_radius"] = _radius_claim(
            interaction_radius_squared(layout["coordinates"], supports)
        )
        exported["locality"] = layout
        if repaired_factor is not None:
            exported["provenance"]["notes"] += (
                " The layout is inherited from the parent and rescaled by "
                "exact factor %s (=%s), the least multiple of 1e-9 that "
                "repairs its float-noise spacing: the rescaled layout is a "
                "different supplied layout, and its interaction radius was "
                "recomputed against this entry's own checks."
                % (repaired_factor, float(repaired_factor))
            )
        elif not _layouts_equal_exactly(exact_coordinates, parent_coordinates):
            exported["provenance"]["notes"] += (
                " The layout is inherited from the parent and restricted to the "
                "qubits the child kept."
            )
        else:
            exported["provenance"]["notes"] += (
                " The layout is inherited from the parent; its interaction "
                "radius was recomputed against this entry's own checks."
            )
    if certified or exact or oracle:
        try:
            from machine.priced_calculus import certified_distance as _cd
        except Exception:
            _cd = None
        try:
            _dists = _cd(state) if _cd is not None else None
        except Exception:
            _dists = None
        if _dists is not None:
            exported["distance"]["certified"] = _dists
            exported["distance"]["certified_distance"] = _dists.get("d")
            for side in ("X", "Z"):
                if side in exported["distance"] and isinstance(exported["distance"][side], dict):
                    exported["distance"][side]["confidence"] = "certified (exact)"
    if search_error is not None:
        exported["support_search_error"] = search_error
    if staged:
        try:
            from machine import planner as _planner
            _claimed = None
            try:
                _claimed = min(side_witnesses["X"]["value"], side_witnesses["Z"]["value"])
            except Exception:
                _claimed = None
            exported["staged_distance_check"] = _planner.staged_distance_check(
                state, claimed=_claimed, depths=depths, seeds=seeds, layout=parent,
                layout_aware=layout_aware)
        except Exception as exc:
            exported["staged_distance_check_error"] = repr(exc)
    return exported


__all__ = [
    '_exact_coordinate',
    '_squared_distance',
    '_diameter_squared',
    'interaction_radius_squared',
    'radius_decimal',
    'radius_nearest_decimal',
    '_radius_claim',
    'child_layout',
    'radius_squared_in_layout',
    'LOCALITY_CLASS_CAPS',
    '_coordinate_to_number',
    '_coordinate_to_json_number',
    'layout_is_honest',
    'layout_honesty_report',
    'honest_rescale',
    'layout_honest',
    'layout_planar',
    'locality_class',
    'layout_layers',
    'LOCALITY_CLASS_ORDER',
    'PlacedLayout',
    'place_layout',
    'restrict_layout',
    'layout_verdict',
    'export_challenge_entry',
]
