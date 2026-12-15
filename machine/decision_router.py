"""Decision-model interface, router, fixed-allocation baseline and decision log.

Decision model interface and logging. This module is the seam
between a candidate batch exported by ``machine.discovery_export`` and a
budget-allocation policy. Backends (for example a learned model, an LLM, or
a hand-written heuristic) plug in behind ``DecisionRouter``; search code calls
the router, never a backend directly.

Boundary (the decision-guided harness design boundary):

- A policy only *orders* candidates for verification. It selects candidate
  ids from the export; it cannot create a candidate, change a parent or child
  state, change an interval, or change a verdict. The router rejects any
  selection that names an id outside the export.
- A policy score is advisory. It is never a distance value, a lower bound, or
  evidence that a candidate is or is not a witness. Verification (RIS/SAT or
  the challenge verifier) remains authoritative and is reported through
  ``attach_outcome``.
- ``uncertain`` stays uncertain: a verdict of ``re-measure`` in the export is
  never rewritten to ``certify`` by any policy.
"""

from __future__ import annotations

import hashlib
import json
import math
import time
from abc import ABC, abstractmethod
from dataclasses import dataclass
from typing import Any, Dict, List, Mapping, Optional, Sequence

from machine.discovery_export import validate_export

DECISION_LOG_SCHEMA = "code-calculus.decision-log"
DECISION_LOG_VERSION = "1.0.0"


class DecisionModel(ABC):
    """A budget-allocation policy over the candidates of one export.

    Subclasses implement ``score``. The default ``choice`` ranks candidates by
    descending score, breaking ties by the consumer's own batch order (lower
    ``rank`` first), and takes the first ``budget`` ids.
    """

    name: str = "abstract"
    version: str = "0"

    @abstractmethod
    def score(self, candidate: Mapping[str, Any], parent: Mapping[str, Any]) -> float:
        """A finite, advisory priority for verifying ``candidate``."""

    def choice(self, export: Mapping[str, Any], budget: int) -> List[str]:
        ranked = sorted(
            export["candidates"],
            key=lambda cand: (-self._checked_score(cand, export["parent"]), cand["rank"]),
        )
        return [cand["id"] for cand in ranked[:budget]]

    def _checked_score(self, candidate, parent) -> float:
        value = self.score(candidate, parent)
        if isinstance(value, bool) or not isinstance(value, (int, float)) or not math.isfinite(value):
            raise ValueError(f"policy {self.name!r} returned a non-finite score")
        return float(value)


class FixedAllocationBaseline(DecisionModel):
    """The consumer planner's own order, as a fixed allocation.

    ``plan`` already sorts its batch (certify before re-measure before prune,
    then its own key). The baseline keeps that order: the score is the negated
    batch rank, so the top ``budget`` candidates are the first ``budget`` in
    planner order. It is the reference any learned policy must beat on
    verified frontier improvements per unit compute.
    """

    name = "fixed-allocation-baseline"
    version = "1.0.0"

    def score(self, candidate, parent) -> float:
        return -float(candidate["rank"])


def _canonical_digest(doc: Mapping[str, Any]) -> str:
    blob = json.dumps(doc, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(blob).hexdigest()


def _softmax(values: Sequence[float]) -> List[float]:
    if not values:
        return []
    top = max(values)
    weights = [math.exp(v - top) for v in values]
    total = sum(weights)
    return [w / total for w in weights]


@dataclass
class Decision:
    """One routed allocation decision, ready to be logged."""

    backend: str
    backend_version: str
    step: Optional[int]
    budget: int
    selected: List[str]
    probabilities: Dict[str, float]
    compute_seconds: float
    export_digest: str
    parent_digest: str
    outcome: Optional[Dict[str, Any]] = None
    abstained: bool = False

    def as_log_record(self) -> dict:
        return {
            "schema": DECISION_LOG_SCHEMA,
            "schema_version": DECISION_LOG_VERSION,
            "step": self.step,
            "backend": self.backend,
            "backend_version": self.backend_version,
            "export_digest": self.export_digest,
            "parent_digest": self.parent_digest,
            "budget": self.budget,
            "selected": list(self.selected),
            "abstained": self.abstained,
            "probabilities": dict(self.probabilities),
            "compute_seconds": self.compute_seconds,
            "outcome": self.outcome,
        }


class DecisionRouter:
    """Dispatches a decision request to a named backend and checks its output."""

    def __init__(self, backends: Mapping[str, DecisionModel], default: str):
        if default not in backends:
            raise ValueError(f"default backend {default!r} is not registered")
        self._backends = dict(backends)
        self._default = default

    def backend_names(self) -> List[str]:
        return sorted(self._backends)

    def decide(self, export: Mapping[str, Any], *, budget: int,
               backend: Optional[str] = None, step: Optional[int] = None) -> Decision:
        validate_export(export)
        if isinstance(budget, bool) or not isinstance(budget, int) or budget < 0:
            raise ValueError("budget must be a nonnegative integer")
        name = self._default if backend is None else backend
        if name not in self._backends:
            raise ValueError(f"unknown backend {name!r}")
        model = self._backends[name]
        known = [cand["id"] for cand in export["candidates"]]

        started = time.perf_counter()
        selected = model.choice(export, budget)
        elapsed = time.perf_counter() - started

        if len(selected) > budget:
            raise ValueError(f"backend {name!r} selected more than the budget")
        if len(set(selected)) != len(selected):
            raise ValueError(f"backend {name!r} selected a candidate twice")
        unknown = [cid for cid in selected if cid not in known]
        if unknown:
            raise ValueError(f"backend {name!r} named candidates outside the export: {unknown}")

        scores = [model._checked_score(cand, export["parent"]) for cand in export["candidates"]]
        probabilities = {cid: p for cid, p in zip(known, _softmax(scores))}
        return Decision(
            backend=name,
            backend_version=model.version,
            step=step,
            budget=budget,
            selected=list(selected),
            probabilities=probabilities,
            compute_seconds=elapsed,
            export_digest=_canonical_digest(export),
            parent_digest=export["parent"]["digest"],
            abstained=not selected,
        )

    def score_candidate(self, export: Mapping[str, Any], candidate: Mapping[str, Any], *,
                        backend: Optional[str] = None) -> float:
        """The named backend's checked, advisory score for one export candidate.

        Used to compare candidates from different exports (for example, the
        next candidate of each family when one verifier budget is shared).
        The score orders candidates only; it is never a distance value.
        """
        return self._model(backend)._checked_score(candidate, export["parent"])

    def observe(self, export: Mapping[str, Any], record: Any, *,
                backend: Optional[str] = None, **kwargs: Any) -> bool:
        """Pass a verification outcome to a backend that learns from it.

        ``record`` is a ``Decision`` (with ``attach_outcome`` already applied)
        or a decision log record: a mapping whose ``outcome`` lists the
        candidates verification spoke about. The backend is ``backend``, else
        the record's own ``backend``, else the default. A backend without an
        ``observe_outcome`` method is left alone and ``False`` is returned.
        Feedback changes only the policy's future ordering; it never changes a
        verdict, an interval, or a recorded outcome.
        """
        if isinstance(record, Decision):
            record = record.as_log_record()
        if not isinstance(record, Mapping):
            raise ValueError("record must be a Decision or a decision log record")
        name = backend if backend is not None else record.get("backend")
        model = self._model(name)
        observe = getattr(model, "observe_outcome", None)
        if not callable(observe):
            return False
        observe(export, record, **kwargs)
        return True

    def _model(self, backend: Optional[str]) -> DecisionModel:
        name = self._default if backend is None else backend
        if name not in self._backends:
            raise ValueError(f"unknown backend {name!r}")
        return self._backends[name]


def attach_outcome(decision: Decision, outcome: Mapping[str, Any]) -> Decision:
    """Record what verification said about the selected candidates.

    ``outcome`` is stored verbatim as a JSON object. The router adds nothing
    to it: verification outcomes are the verifier's to state, and an outcome
    is never folded into a lower bound here.
    """
    if not isinstance(outcome, Mapping):
        raise ValueError("outcome must be an object")
    json.dumps(outcome, sort_keys=True)  # raises if not JSON-serializable
    decision.outcome = dict(outcome)
    return decision
