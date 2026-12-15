"""Yield-weighted allocation for `FrontierSearch`.

`FrontierSearch` picks a source by UCB1 over the share of each source's
evaluated candidates that the screen called promising. That share is a
prediction: in the v0.3.3 campaign the screen's ranking had no useful
correlation with the gate, while some moves (``A-PRODUCT`` chains,
``C-DELETE-CHECK`` chains) advanced the board on every gated candidate and
others on about a third. `YieldAllocation` spends the budget on what the gate
measured instead.

An **arm** is ``(source, move, parent family)``:

- ``move`` is the candidate's operation (``provenance["operation"]["op"]``),
  else its constructor (``provenance["constructor"]`` or the constructor of
  ``provenance["spec"]``), else the source name.
- ``parent family`` is the family of the beam entry the candidate was built
  from (``provenance["parent"]`` or ``provenance["cover_of"]``), where a beam
  entry's family is its explicit ``family``, else the family of its own
  parent (so a lineage keeps its root's family), else its constructor, else
  its operation, else ``"seed"``. A candidate built from a factor library is
  ``"factor-library"``; one sampled from nothing is ``"none"``; a parent label
  this policy never saw in the beam is ``"unknown"``.

Every candidate the search evaluated (past the admissibility, connectivity,
duplicate and refusal screens) is one **pull** of its arm. Its **reward** is 1
when, with a verifier configured, the gate passed it (the search returned
``promising`` after the verifier answered) and its point strictly advances
the board snapshot the search was built with: no snapshot entry is at least
as good on every axis, so a tie is not an advance (`board_strictly_advanced`,
the same rule as ``board_strict_improvement`` in
``machine/experiments/v033_campaign_pilot.py``). With no verifier the reward
falls back to the screen: a promising candidate that strictly advances the
snapshot. Everything else scores 0.

``reward="deepest"`` scores 1 only when the candidate also survived
the deepest stage the search is configured with
(`machine.verification_ladder`: confirmation, gate, deep check). A stage
whose verifier gave no answer is not survived. When the deep check is
deferred, a promising candidate is first scored on the deepest stage that
ran, and `YieldAllocation.revise` settles it when the deep check answers: a
reward for a find that was then refuted, or lowered until it no longer
advances the snapshot, is taken back (``revoked``). Arms then also count
``deep_checked`` and ``deep_survived``.

The default, ``reward=None``, resolves on the first observed candidate:
to ``"deepest"`` when the search has a deep verifier (otherwise the gate
rule would count a find the deep check refutes as a success), else to
``"gate"``. A search without a deep check therefore keeps the gate rule
and its report unchanged.

The policy does two things, both search control:

1. ``choose_source``: an untried source goes first (as in the default); then
   each active source scores the best UCB1 index among its arms, and a source
   with rounds but no pulls yet scores its exploration term over rounds.
2. ``feed``: the beam handed to a source is reordered so parents whose family
   scores best for that source come first (a family the source has not tried
   scores highest), and, with ``parent_feed`` set, truncated to that many.

Boundary (the decision-guided harness design boundary; the
docstring of `machine.decision_router`): an arm only orders which source runs
next and which beam parents a source sees. It never creates, removes or edits
a candidate, never changes a ledger, an interval endpoint, a status or a
verdict, and a reward is not evidence about any candidate's distance. The
policy uses no randomness, so a run under a fixed seed is reproducible.
"""

import math

EVALUATED_EXCLUDED = ("inadmissible", "disconnected", "duplicate", "refused")
"""Statuses decided before the witness search: not a pull of any arm."""

REWARDS = ("gate", "deepest")
"""Reward rules: ``gate`` and ``deepest`` (see the module docstring); the
default ``None`` resolves to ``deepest`` when the search has a deep
verifier, else to ``gate`` (`YieldAllocation.resolve_reward`)."""


def board_strictly_advanced(point, board):
    """Whether ``(n, k, d, w)`` strictly advances ``board``: no entry is at
    least as good on every axis (a tie is not an advance)."""
    n, k, d, w = point
    if None in (n, k, d, w):
        return False
    return not any(bn <= n and bk >= k and bd >= d and bw <= w
                   for bn, bk, bd, bw in board
                   if None not in (bn, bk, bd, bw))


def _provenance(item):
    provenance = item.get("provenance")
    return provenance if isinstance(provenance, dict) else {}


def _constructor(provenance):
    if provenance.get("constructor"):
        return str(provenance["constructor"])
    spec = provenance.get("spec")
    if isinstance(spec, dict) and spec.get("constructor"):
        return str(spec["constructor"])
    return None


def _operation(provenance):
    operation = provenance.get("operation")
    if isinstance(operation, dict):
        operation = operation.get("op") or operation.get("constructor")
    return None if operation is None else str(operation)


def candidate_move(candidate):
    """The move that built ``candidate``: operation, constructor, or source."""
    provenance = _provenance(candidate)
    return _operation(provenance) or _constructor(provenance) or str(candidate["source"])


def _parent_label(provenance):
    for key in ("parent", "cover_of"):
        if provenance.get(key) is not None:
            return provenance[key]
    return None


def _token(candidate):
    """What identifies a candidate between `observe` and `revise`."""
    return candidate.get("digest") or id(candidate)


class YieldAllocation:
    """A UCB1 bandit over ``(source, move, parent family)`` arms.

    Pass an instance as ``FrontierSearch(..., allocation=YieldAllocation())``.
    ``exploration`` is the UCB1 constant; ``parent_feed`` (``None`` = the
    whole beam) caps how many beam parents a source is handed per round;
    ``reward`` is one of `REWARDS`, or ``None`` (the default) for
    `resolve_reward`'s choice.
    """

    name = "yield"
    checkpoint_attrs = ("arms", "families", "_awaiting")   # `machine.search_checkpoint`

    def __init__(self, *, exploration=1.0, parent_feed=None, reward=None):
        if parent_feed is not None and parent_feed < 1:
            raise ValueError("parent_feed must be at least 1")
        if reward is not None and reward not in REWARDS:
            raise ValueError("unknown reward %r (one of %s)" % (reward, ", ".join(REWARDS)))
        self.exploration = exploration
        self.parent_feed = parent_feed
        self.reward = reward
        self.arms = {}
        self.families = {}
        # reward="deepest", deferred deep check: the arm and provisional
        # reward of each promising candidate awaiting its deep check.
        self._awaiting = {}

    def resolve_reward(self, search):
        """The reward rule in force for ``search``: the one given, else
        ``"deepest"`` when ``search`` has a deep verifier, else ``"gate"``.
        Fixed on the first call (`observe` makes it)."""
        if self.reward is None:
            deep = getattr(search, "deep_verifier", None) is not None
            self.reward = "deepest" if deep else "gate"
        return self.reward

    # -- families -------------------------------------------------------------

    def entry_family(self, entry):
        """The family of a beam entry (see the module docstring)."""
        if entry.get("family"):
            return str(entry["family"])
        provenance = _provenance(entry)
        parent = _parent_label(provenance)
        if parent is not None and parent in self.families:
            return self.families[parent]
        return (_constructor(provenance) or _operation(provenance)
                or ("seed" if not provenance else "unknown"))

    def candidate_family(self, candidate):
        """The family of the parent ``candidate`` was built from."""
        provenance = _provenance(candidate)
        parent = _parent_label(provenance)
        if parent is not None:
            return self.families.get(parent, "unknown")
        if provenance.get("factors") is not None:
            return "factor-library"
        return "none"

    def _learn_beam(self, beam):
        for entry in beam:
            label = entry.get("label")
            if label is not None and label not in self.families:
                self.families[label] = self.entry_family(entry)

    # -- scores ---------------------------------------------------------------

    def _total_pulls(self):
        return sum(arm["pulls"] for arm in self.arms.values())

    def _ucb(self, arm, total):
        mean = arm["advanced"] / arm["pulls"]
        return mean + self.exploration * math.sqrt(2 * math.log(max(total, 1)) / arm["pulls"])

    def _source_score(self, search, name, total):
        scores = [self._ucb(arm, total) for key, arm in self.arms.items()
                  if key[0] == name and arm["pulls"]]
        if scores:
            return max(scores)
        rounds = sum(search.stats[n]["rounds"] for n in search._active())
        return self.exploration * math.sqrt(2 * math.log(max(rounds, 1))
                                            / search.stats[name]["rounds"])

    def choose_source(self, search):
        active = search._active()
        if not active:
            return None
        untried = [name for name in active if search.stats[name]["rounds"] == 0]
        if untried:
            return untried[0]
        total = self._total_pulls()
        return max(active, key=lambda name: self._source_score(search, name, total))

    def feed(self, search, name):
        """The beam for source ``name``: best parent families first."""
        self._learn_beam(search.beam)
        total = self._total_pulls()

        def score(entry):
            family = self.families.get(entry.get("label"), self.entry_family(entry))
            tried = [self._ucb(arm, total) for key, arm in self.arms.items()
                     if key[0] == name and key[2] == family and arm["pulls"]]
            return max(tried) if tried else math.inf

        ordered = sorted(search.beam, key=lambda entry: -score(entry))
        if self.parent_feed is not None:
            ordered = ordered[:self.parent_feed]
        return ordered

    # -- feedback -------------------------------------------------------------

    def observe(self, search, candidate, status):
        """Record one evaluated candidate's outcome against its arm."""
        key = (str(candidate["source"]), candidate_move(candidate),
               self.candidate_family(candidate))
        self.resolve_reward(search)
        arm = self.arms.setdefault(key, {"proposed": 0, "pulls": 0, "gated": 0,
                                         "gate_passed": 0, "advanced": 0})
        if self.reward == "deepest":
            for counter in ("deep_checked", "deep_survived", "revoked"):
                arm.setdefault(counter, 0)
        arm["proposed"] += 1
        if status in EVALUATED_EXCLUDED:
            return
        arm["pulls"] += 1
        gated = "verifier" in candidate
        passed = gated and status == "promising"
        arm["gated"] += gated
        arm["gate_passed"] += passed
        point = candidate.get("point")
        advanced = (status == "promising" and point is not None
                    and board_strictly_advanced(point, search.board))
        # With a verifier, only a gate pass counts; without one, the screen.
        reward = (passed and advanced) if search.verifier is not None else advanced
        if self.reward == "deepest":
            reward = self._deepest_reward(search, candidate, key, status, advanced)
        arm["advanced"] += bool(reward)

    def _deepest_reward(self, search, candidate, key, status, advanced):
        """The reward under ``reward="deepest"`` for a candidate just evaluated."""
        stages = search.ladder_stages
        deep = stages[-1] == "deep"
        deferred = deep and search.deep_mode == "deferred"
        # The deepest stage that has run by now.
        last = stages[-2] if deferred else stages[-1]
        survived = status == "promising" and candidate.get("highest_stage") == last
        reward = bool(survived and advanced)
        if deferred:
            if status == "promising":
                self._awaiting[_token(candidate)] = (key, reward)
        elif deep and candidate.get("deep_checked"):
            self.arms[key]["deep_checked"] += 1
            self.arms[key]["deep_survived"] += survived
        return reward

    def revise(self, search, candidate, status):
        """Settle a candidate whose deferred deep check has answered.

        `FrontierSearch.deep_check_pending` calls this with the candidate's
        status after the check. Under ``reward="deepest"`` the arm's
        ``advanced`` count ends as if the check had run inline: a reward
        given before it is taken back (``revoked``) unless the candidate
        survived the deep check and still strictly advances the snapshot.
        Under the gate rule this does nothing.
        """
        key, rewarded = self._awaiting.pop(_token(candidate), (None, False))
        if key is None:
            return
        arm = self.arms[key]
        survived = (status == "promising"
                    and candidate.get("highest_stage") == search.ladder_stages[-1])
        arm["deep_checked"] += 1
        arm["deep_survived"] += survived
        final = survived and board_strictly_advanced(candidate["point"], search.board)
        if rewarded and not final:
            arm["advanced"] -= 1
            arm["revoked"] += 1
        elif final and not rewarded:
            arm["advanced"] += 1

    def report(self):
        """Per-arm counts and rates, JSON-serializable, in a fixed order."""
        def rate(num, den):
            return None if not den else round(num / den, 4)
        out = {
            "policy": self.name,
            "exploration": self.exploration,
            "parent_feed": self.parent_feed,
            "reward": ("advanced: gate passed and strictly advances the board "
                       "snapshot (without a verifier: promising and strictly "
                       "advances); advance_rate = advanced / pulls"),
            "arms": [dict(arm, source=key[0], move=key[1], family=key[2],
                          gate_pass_rate=rate(arm["gate_passed"], arm["gated"]),
                          gated_advance_rate=rate(arm["advanced"], arm["gated"]),
                          advance_rate=rate(arm["advanced"], arm["pulls"]))
                     for key, arm in sorted(self.arms.items())],
        }
        if self.reward == "deepest":
            out["reward"] = ("advanced: promising, survived the deepest configured "
                             "stage and strictly advances the board snapshot; a "
                             "reward a deferred deep check took back is counted in "
                             "revoked; advance_rate = advanced / pulls")
            out["reward_rule"] = self.reward
            for arm in out["arms"]:
                arm["deep_survival_rate"] = rate(arm["deep_survived"], arm["deep_checked"])
        return out


ALLOCATIONS = ("source-ucb", "yield")
"""Names accepted by `make_allocation`; ``source-ucb`` is the default rule."""


def make_allocation(name, **kwargs):
    """``None`` for the default ``source-ucb`` rule, else a policy object."""
    if name in (None, "source-ucb"):
        return None
    if name == "yield":
        return YieldAllocation(**kwargs)
    raise ValueError("unknown allocation %r (one of %s)" % (name, ", ".join(ALLOCATIONS)))


__all__ = ["ALLOCATIONS", "REWARDS", "YieldAllocation", "board_strictly_advanced",
           "candidate_move", "make_allocation"]
