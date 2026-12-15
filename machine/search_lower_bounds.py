"""Lower endpoints in the frontier search: where they come from, how they
are reported, and what happens when a witness contradicts one.

The search itself only ever lowers upper endpoints (witness search). A
lower endpoint reaches a candidate in one way: its parent's ledger held one,
as a **supplied input**, and the consumer's own transport
(`DistanceLedger.propagate`, a constructor cell) carried it to the child.
The search lower-bound audit of 2026-12-06 lists, per
operation, what that transport gives. This module adds nothing to it:

- `PoolSeeds` loads seed parents and factors from a parent-pool manifest
  with `parent_pool.ledger_from_record`, which reads a record's certified
  tier (``exact`` or ``lower_bounded``) as a sourced lower bound. A board
  entry file's ``distance.d`` is an upper-bound-tier value and is never read
  as a lower endpoint.
- `lower_fields` is what a report says about a ledger with a nonzero lower
  endpoint: the endpoints and the ledger's ``conditions``, which name every
  input they rest on.
- `witness_clashes` says which carried lower endpoints a validated witness
  falls below. `FrontierSearch` gives such a candidate the status
  ``contradicted``: one of the inputs behind its lower endpoint is false.
  `mark_inputs` records those inputs for the rest of the run, and
  `withdraw_lower` gives a later candidate resting on one of them a ledger
  with every lower endpoint set back to 0 (always sound: it only discards a
  supplied input). `group_by_input` is the report's view of the
  contradictions per input, which is what a maintainer corrects.

**Reading a reported lower endpoint.** It is conditional on every input in
``d_lower_basis``. The consumer checks the shape of a supplied bound, not
its truth, so ``d_lower`` is not a verified distance, and an interval with
``d_lower == d`` is closed relative to those inputs, nothing more. Search
control only: a lower endpoint does not change which candidates the search
calls promising.
"""

import json
import re

from machine.intervals import DistanceLedger, Interval
from machine.parent_pool import ledger_from_record, load_pool, record_tier
from machine.state import Malformed, NoDerivation

CLOSED = "closed relative to the listed inputs"
INPUT_CELLS = ("input lower bound", "supplied distance interval")
_TIER = re.compile(r"tier `([A-Za-z_]+)`")
CONFLICT = ("the reported d is below the carried lower endpoint: an input "
            "behind the lower endpoint or the reported value is wrong")


def _positive(value):
    return isinstance(value, int) and not isinstance(value, bool) and value > 0


def _intervals(ledger):
    """``[(name, interval)]`` of a ledger: ``d`` and, on the CSS sort, the
    sector intervals ``d_X`` and ``d_Z``. A stabilizer-sort ledger (no
    ``sector`` attribute, line ``stdStab-1``) carries the one Pauli
    interval ``d``."""
    sector = getattr(ledger, "sector", None)
    if sector is None:
        return [("d", ledger.full)]
    return [("d", ledger.full), ("d_X", sector["X"]), ("d_Z", sector["Z"])]


def has_lower(ledger):
    """Whether ``ledger`` holds a nonzero finite lower endpoint."""
    return any(_positive(interval.lower) for _, interval in _intervals(ledger))


def _jsonable(value):
    return json.loads(json.dumps(value, default=str))


def is_input(condition):
    """Whether a ledger condition is a supplied input (a sourced bound or a
    conditional cell), as opposed to a structural transport record."""
    return isinstance(condition, dict) and (
        condition.get("cell") in INPUT_CELLS or condition.get("status") == "conditional")


def input_key(condition):
    """A stable key for an input condition. ``property`` is left out: a
    record that is false is false for every property it bounds."""
    return json.dumps({k: v for k, v in condition.items() if k != "property"},
                      sort_keys=True, default=str)


def basis_inputs(ledger):
    """``{key: condition}`` for the supplied inputs in ``ledger``'s
    conditions."""
    if ledger is None:
        return {}
    return {input_key(c): _jsonable(c) for c in ledger.conditions if is_input(c)}


def input_qualifier(condition):
    """A short label for what an input is: a parent-pool record's tier
    (``tier lower_bounded``), a ``conditional`` cell, or a supplied input."""
    match = _TIER.search(str(condition.get("source", "")))
    if match:
        return "tier %s" % match.group(1)
    if condition.get("status") == "conditional":
        return "conditional cell"
    return "supplied input"


def closed_interval(ledger):
    """The ``d_interval`` value: `CLOSED` with the inputs' qualifiers next
    to it, so a reader of ``d_lower == d`` sees what the bound rests on."""
    labels = sorted({input_qualifier(c) for c in basis_inputs(ledger).values()})
    return "%s (%s)" % (CLOSED, ", ".join(labels or ["supplied input"]))


def lower_fields(ledger, d=None, contradicted=None):
    """Report fields for a ledger with a nonzero lower endpoint, else ``{}``.

    ``d`` is the distance the report shows for the candidate (its upper
    bound, possibly lowered by a verifier's answer). ``contradicted`` is a
    run's registry of contradicted inputs (`mark_inputs`): a ledger resting
    on one gets ``d_lower_contradicted_inputs`` and no ``d_interval``."""
    if ledger is None or not has_lower(ledger):
        return {}
    out = {"d_lower": ledger.full.lower}
    if getattr(ledger, "sector", None) is not None:
        out["d_lower_X"] = ledger.sector["X"].lower
        out["d_lower_Z"] = ledger.sector["Z"].lower
    out["d_lower_basis"] = _jsonable(ledger.conditions)
    broken = [c for key, c in basis_inputs(ledger).items() if key in (contradicted or {})]
    if broken:
        out["d_lower_contradicted_inputs"] = broken
    full = ledger.full.lower
    if _positive(full) and isinstance(d, int):
        if d == full and not broken:
            out["d_interval"] = closed_interval(ledger)
        elif d < full:
            out["d_lower_conflict"] = CONFLICT
    return out


def mark_inputs(registry, ledger, stage):
    """Record in ``registry`` (``{key: entry}``) every input behind
    ``ledger``'s lower endpoints as contradicted for the rest of the run.

    When several inputs are behind one clash, at least one of them is false
    and the code cannot say which, so all of them are marked: withdrawing a
    true input's lower endpoint loses information but is never unsound."""
    for key, condition in basis_inputs(ledger).items():
        entry = registry.setdefault(key, {"input": condition, "stage": stage,
                                          "candidates": 0, "children_withdrawn": 0})
        entry["candidates"] += 1


def withdraw_lower(ledger, registry):
    """``(ledger, withdrawn)``: when ``ledger`` carries a lower endpoint
    resting on an input in ``registry``, a copy with every lower endpoint 0
    (upper endpoints, witnesses and conditions kept) and the keys of those
    inputs; else ``ledger`` unchanged and ``[]``."""
    if not registry or ledger is None or not has_lower(ledger):
        return ledger, []
    keys = [key for key in basis_inputs(ledger) if key in registry]
    if not keys:
        return ledger, []
    if getattr(ledger, "sector", None) is None:
        out = ledger.copy()
        out.full = Interval(0, ledger.full.upper)
        return out, keys
    out = DistanceLedger(Interval(0, ledger.full.upper),
                         {side: Interval(0, ledger.sector[side].upper) for side in ("X", "Z")},
                         ledger.witnesses, ledger.conditions)
    return out, keys


def group_by_input(contradicted, registry):
    """The contradicted candidates grouped by the input behind them.

    A candidate resting on several inputs is listed under each, with
    ``other_inputs`` > 0: then at least one of them is false, not
    necessarily this one."""
    groups = {key: {"input": entry["input"], "first_stage": entry["stage"],
                    "children_withdrawn": entry["children_withdrawn"],
                    "candidates": []}
              for key, entry in registry.items()}
    for candidate in contradicted:
        record = candidate.get("contradiction") or {}
        keys = [input_key(c) for c in record.get("basis", []) if is_input(c)]
        for key in keys:
            if key not in groups:
                continue
            groups[key]["candidates"].append({
                "source": candidate.get("source"),
                "n": candidate["state"].n(), "k": candidate["state"].k(),
                "w": candidate["state"].w(), "stage": record.get("stage"),
                "clashes": record.get("clashes"),
                "other_inputs": len(set(keys)) - 1})
    return sorted(groups.values(), key=lambda g: (-len(g["candidates"]),
                                                  json.dumps(g["input"], sort_keys=True,
                                                             default=str)))


def witness_clashes(state, ledger, observations):
    """The carried lower endpoints of ``ledger`` that validated witnesses
    fall below.

    ``observations`` maps a sector to a witness support. The witnesses are
    first given to a ledger with no lower endpoint through the consumer's
    transport, which validates them; an endpoint clashes when the upper
    endpoint they license is below the lower endpoint ``ledger`` carries.
    Returns ``[]`` when the witnesses do not validate or nothing clashes."""
    if not observations:
        return []
    try:
        if getattr(ledger, "sector", None) is None:
            # Stabilizer sort: one Pauli witness under "P".
            from machine.pauli_search import fresh_ledger, observe_pauli_witness
            probe = fresh_ledger(ledger)
            for support in observations.values():
                probe = observe_pauli_witness(state, probe, support, "probe")
        else:
            probe = DistanceLedger.for_constructed(state).propagate(
                {"op": "C-SKIP"}, state, observations=observations)
    except (NoDerivation, Malformed):
        return []
    return ledger_clashes(ledger, probe)


def ledger_clashes(ledger, probe):
    """Lower endpoints of ``ledger`` above the upper endpoints of ``probe``
    (a ledger of the same state built from validated witnesses alone)."""
    out = []
    for (name, carried), (_, seen) in zip(_intervals(ledger), _intervals(probe)):
        if _positive(carried.lower) and isinstance(seen.upper, int) \
                and seen.upper < carried.lower:
            out.append({"property": name, "lower": carried.lower,
                        "witness_upper": seen.upper})
    return out


def contradiction_record(stage, clashes, ledger):
    """What a ``contradicted`` candidate carries: the stage that found the
    witness, the endpoints it falls below, and the inputs behind them."""
    return {"stage": stage, "clashes": clashes,
            "basis": _jsonable(ledger.conditions),
            "note": "a validated witness is lighter than a carried lower "
                    "endpoint, so an input in basis is false"}


class PoolSeeds:
    """Seed parents and factors read from a parent-pool manifest.

    ``manifest`` is what `parent_pool.load_pool` takes. `load` returns the
    search entry for a slug (``state``, ``ledger``, ``label``, ``tier``), or
    ``None`` when the manifest has no such record or the consumer refuses
    it; the caller then falls back to the board entry file, whose ledger has
    no lower endpoint. `report` counts what happened.
    """

    def __init__(self, manifest):
        self.records = {record["slug"]: record for record in load_pool(manifest)
                        if isinstance(record.get("slug"), str)}
        self.loaded = {}
        self.missing = []
        self.refused = {}

    def load(self, slug):
        record = self.records.get(slug)
        if record is None:
            self.missing.append(slug)
            return None
        try:
            state, ledger = ledger_from_record(record)
        except (Malformed, NoDerivation) as exc:
            self.refused[slug] = str(exc)
            return None
        tier = record_tier(record)
        self.loaded[slug] = {"tier": tier, "d_lower": ledger.full.lower}
        return {"state": state, "ledger": ledger, "label": slug, "tier": tier}

    def report(self):
        tiers = {}
        for item in self.loaded.values():
            tiers[item["tier"]] = tiers.get(item["tier"], 0) + 1
        return {"records": len(self.records), "loaded": len(self.loaded),
                "with_lower_endpoint": sum(1 for item in self.loaded.values()
                                           if _positive(item["d_lower"])),
                "by_tier": dict(sorted(tiers.items())),
                "missing": len(self.missing), "refused": dict(sorted(self.refused.items())),
                "note": "a lower endpoint read here is a supplied input: the "
                        "manifest's certified tier, not checked by this code"}
