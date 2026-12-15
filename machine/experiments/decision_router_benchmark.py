"""Non-baseline ``DecisionRouter`` UCB policy and benchmark.

Implements ``UCBDecisionModel``, a lightweight adaptive ``DecisionModel`` over
``machine.discovery_export`` features that learns from ``attach_outcome``
feedback without altering verdicts or interval endpoints, and benchmarks it
against ``FixedAllocationBaseline`` on verified frontier improvements per unit
compute and cumulative regret.

Boundary (the decision-guided harness design boundary):
- Learned policies and oracle-backed benchmark evaluation live here in
  ``machine/experiments/``, never in ``machine/``'s normative consumer.
- ``UCBDecisionModel`` only orders candidate IDs; verification remains
  authoritative via ``discovery_step`` and ``attach_outcome``.
"""

from __future__ import annotations

import json
import math
import os
import sys
from collections import defaultdict
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Tuple

if __package__ is None:  # pragma: no cover - direct script execution
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))

from machine.decision_router import DecisionModel, DecisionRouter, FixedAllocationBaseline
from machine.discovery_loop import discovery_step
from machine.intervals import DistanceLedger
from machine.oracle import exact_distance
from machine.priced_calculus import CodeState


class UCBDecisionModel(DecisionModel):
    """UCB1 multi-armed bandit policy over ``discovery_export`` candidate features."""

    name = "ucb1-bandit"
    version = "1.0.0"

    def __init__(
        self,
        *,
        exploration: float = 1.4,
        arm_fn: Optional[Callable[[Mapping[str, Any], Mapping[str, Any]], Tuple[Any, ...]]] = None,
    ) -> None:
        self.exploration = float(exploration)
        def _default_arm(cand: Mapping[str, Any], _parent: Mapping[str, Any]) -> Tuple[Any, ...]:
            op = cand["operation"]
            op_name = op.get("op") if isinstance(op, Mapping) else str(op)
            return (op_name, cand["verdict"])
        self.arm_fn = arm_fn or _default_arm
        self.total_pulls = 0
        self.observations = 0
        self.arm_pulls: Dict[Tuple[Any, ...], int] = defaultdict(int)
        self.arm_rewards: Dict[Tuple[Any, ...], float] = defaultdict(float)

    def score(self, candidate: Mapping[str, Any], parent: Mapping[str, Any]) -> float:
        arm = self.arm_fn(candidate, parent)
        pulls = self.arm_pulls[arm]
        if pulls == 0:
            mean_reward = 1.0
        else:
            mean_reward = self.arm_rewards[arm] / pulls
        bonus = self.exploration * math.sqrt(math.log(self.total_pulls + 2) / (pulls + 1))
        verdict_prior = {"certify": 0.5, "re-measure": 0.0, "prune": -1.0}[candidate["verdict"]]
        return mean_reward + bonus + verdict_prior - 1e-6 * float(candidate["rank"])

    def observe_outcome(
        self,
        export: Mapping[str, Any],
        log_record: Mapping[str, Any],
        *,
        reward_fn: Optional[Callable[[Mapping[str, Any], Mapping[str, Any]], float]] = None,
    ) -> None:
        """Update arm statistics from an ``attach_outcome`` decision log record.

        ``observations`` counts the calls (one per observed decision record);
        ``total_pulls`` counts the candidate entries observed.
        """
        self.observations += 1
        outcome = log_record.get("outcome") or {}
        by_id = {cand["id"]: cand for cand in export["candidates"]}
        parent = export["parent"]
        for entry in outcome.get("candidates", []):
            cid = entry["id"]
            cand = by_id.get(cid)
            if cand is None:
                continue
            arm = self.arm_fn(cand, parent)
            if reward_fn is not None:
                reward = float(reward_fn(cand, entry))
            else:
                ver = entry.get("verifier") or {}
                passed = ver.get("passes") is True or entry.get("verdict_after") == "certify"
                reward = 1.0 if passed else 0.0
            self.total_pulls += 1
            self.arm_pulls[arm] += 1
            self.arm_rewards[arm] += reward


def _oracle_verifier(target: int) -> Callable[[CodeState], Dict[str, Any]]:
    """Exact-oracle verifier for benchmark episodes (strictly in experiments/)."""
    def _verify(state: CodeState) -> Dict[str, Any]:
        d_val = exact_distance(state)
        return {
            "passes": None if d_val is None else (d_val >= target),
            "distance": d_val,
            "witnesses": None,
            "source": "benchmark-exact-oracle",
        }
    return _verify


def _default_benchmark_parents() -> List[Tuple[str, CodeState, int]]:
    steane = CodeState.from_challenge({
        "n": 7,
        "k": 1,
        "checks": {
            "X": [[3, 4, 5, 6], [1, 2, 5, 6], [0, 2, 4, 6]],
            "Z": [[3, 4, 5, 6], [1, 2, 5, 6], [0, 2, 4, 6]],
        },
    })
    four_two_two = CodeState.from_challenge({
        "n": 4,
        "k": 2,
        "checks": {
            "X": [[0, 1, 2, 3]],
            "Z": [[0, 1, 2, 3]],
        },
    })
    return [
        ("steane-7-1-3", steane, 2),
        ("four-two-two", four_two_two, 1),
    ]


def run_benchmark(
    *,
    rounds: int = 3,
    budget: int = 3,
    parents: Optional[Sequence[Tuple[str, CodeState, int]]] = None,
    ucb_model: Optional[UCBDecisionModel] = None,
) -> Dict[str, Any]:
    """Compare ``UCBDecisionModel`` vs ``FixedAllocationBaseline`` via ``DecisionRouter``.

    The UCB policy learns through ``discovery_step``'s own feedback
    (``DecisionRouter.observe``, once per step); the benchmark does not call
    ``observe_outcome`` itself. ``ucb_model`` defaults to a fresh
    ``UCBDecisionModel``.
    """
    episodes = list(parents) if parents is not None else _default_benchmark_parents()
    if ucb_model is None:
        ucb_model = UCBDecisionModel()
    baseline_model = FixedAllocationBaseline()
    router = DecisionRouter(
        {"baseline": baseline_model, "ucb": ucb_model},
        default="baseline",
    )

    stats: Dict[str, Dict[str, Any]] = {
        "baseline": {
            "verified_improvements": 0,
            "verified_count": 0,
            "compute_seconds": 0.0,
            "cumulative_regret": 0.0,
            "steps": 0,
        },
        "ucb": {
            "verified_improvements": 0,
            "verified_count": 0,
            "compute_seconds": 0.0,
            "cumulative_regret": 0.0,
            "steps": 0,
        },
    }

    step_idx = 0
    for _ in range(rounds):
        for _label, state, target in episodes:
            step_idx += 1
            ledger = DistanceLedger.for_constructed(state)
            verifier = _oracle_verifier(target)

            # Compute hindsight best pass count among re-measure candidates up to budget.
            probe = discovery_step(
                state, ledger, router,
                target=target, budget=len(state.Q) + 16,
                verifier=verifier, backend="baseline", step=step_idx,
            )
            hindsight_passes = sorted(
                (1 if (c.verifier and c.verifier.get("passes") is True) else 0
                 for c in probe.candidates if c.action == "verified"),
                reverse=True,
            )
            oracle_best = sum(hindsight_passes[:budget])

            for backend_name in ("baseline", "ucb"):
                res = discovery_step(
                    state, ledger, router,
                    target=target, budget=budget,
                    verifier=verifier, backend=backend_name, step=step_idx,
                )
                # discovery_step has already fed this step's outcome to the
                # policy (feedback=True); observing it again would count it twice.
                passes_this_step = sum(
                    1 for c in res.candidates
                    if c.action == "verified" and c.verifier and c.verifier.get("passes") is True
                )
                verified_this_step = sum(1 for c in res.candidates if c.action == "verified")
                step_compute = res.decision.compute_seconds + sum(
                    c.compute_seconds for c in res.candidates
                )
                entry = stats[backend_name]
                entry["verified_improvements"] += passes_this_step
                entry["verified_count"] += verified_this_step
                entry["compute_seconds"] += step_compute
                entry["cumulative_regret"] += max(0, oracle_best - passes_this_step)
                entry["steps"] += 1

    for name, entry in stats.items():
        secs = max(entry["compute_seconds"], 1e-9)
        entry["improvements_per_compute_second"] = entry["verified_improvements"] / secs
        entry["improvements_per_cpu_hour"] = entry["verified_improvements"] / (secs / 3600.0)

    return {
        "rounds": rounds,
        "budget": budget,
        "backends": stats,
        "ucb_arms_learned": len(ucb_model.arm_pulls),
        "ucb_observations": ucb_model.observations,
    }


def main() -> int:
    report = run_benchmark()
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
