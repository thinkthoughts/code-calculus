"""Check a candidate against the qldpc-challenge verifier.

`challenge_gate_verifier(root)` returns a verifier for
`machine.frontier_search.FrontierSearch` (and for `planner.plan`'s
``verifier`` hook) that writes a candidate as a challenge entry, runs the
challenge's own ``verify/qldpc_verify.py`` on it, and reads the report. A
CSS candidate passes when every structural check passes, the submitted
witnesses earn the claimed distance in both sectors, and the verifier's
randomized information-set search finds no lighter logical. That is the
standard the board applies to the ``upper_bound`` tier, which most of its
entries carry; it is not a proof of the exact distance.

The answer is a dict: ``d`` (the earned distance on a pass, the weight of a
lighter logical the verifier found, or ``None``), ``passes``, ``tier``
(the earned tier, such as ``upper_bound``), and ``failed`` (the names of
the checks that failed). Search control only: the answer is recorded
beside a candidate and never written into a ledger.

`challenge_deep_verifier(root, trials=...)` returns a deep verifier for
``FrontierSearch(deep_verifier=...)``: it runs ``certify`` of the challenge's
``verify/heuristic_certify.py`` (or, with ``engine="accelerated"``,
``estimate`` of ``verify/heuristic_distance.py`` with the gf2_fast
accelerator) and answers with the lightest weight found and the witnesses the
script reports. The search passes those witnesses through the consumer's
transport, which validates each one before a ledger changes; the weight alone
changes no ledger. A candidate that survives is not thereby shown to have its
claimed distance.
"""

import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
import time

from machine.state import Malformed, NoDerivation

_REFUTED = re.compile(r"found weight-(\d+) logical")


def candidate_document(state, ledger, *, name=None, construction="code-calculus frontier search",
                       date="1970-01-01", authors=("@code-calculus",)):
    """A challenge entry for ``state`` with the witnesses ``ledger`` carries.

    The document is for running the verifier locally, not for submission:
    its authors and date are placeholders.

    Qubits are relabeled ``0..n-1`` in the order of ``state.Q``.  The
    claimed distance in each sector is the lightest witness the ledger
    holds; a sector without one raises ``ValueError``, since the verifier
    accepts no claim without a witness.

    A stabilizer-sort state (line ``stdStab-1``) is written as
    a ``code_type: "stabilizer"`` entry (schema 0.4): ``checks.S`` and one
    Pauli-weight side ``distance.P`` whose witness is the lightest Pauli
    witness the ledger holds valid in the state. The board types a code
    that is CSS up to single-qubit Cliffords as CSS, and its verifier
    rejects such a stabilizer entry; that rejection is the gate's answer.
    """
    relabel = {q: index for index, q in enumerate(state.Q)}
    if not hasattr(state, "sector_rows"):
        return _stabilizer_document(state, ledger, relabel, name=name,
                                    construction=construction, date=date,
                                    authors=authors)
    distance = {}
    for side in ("X", "Z"):
        witnesses = [w for w in ledger.witnesses.get(side, ()) if w.get("support")]
        if not witnesses:
            raise ValueError("no %s witness to submit" % side)
        best = min(witnesses, key=lambda w: len(w["support"]))
        support = sorted(relabel[q] for q in best["support"])
        distance[side] = {"value": len(support), "confidence": "upper_bound",
                          "witness": support}
    distance = {"d": min(distance["X"]["value"], distance["Z"]["value"]), **distance}
    n, k = state.n(), state.k()
    return {
        "schema_version": "0.2",
        "name": name or "[[%d,%d,%d]] code-calculus candidate" % (n, k, distance["d"]),
        "code_type": "CSS",
        "n": n,
        "k": k,
        "checks": state.to_challenge_checks(relabel),
        "distance": distance,
        "provenance": {"authors": list(authors), "origin": "submission",
                       "construction": construction, "date": date},
    }


def _stabilizer_document(state, ledger, relabel, *, name, construction, date, authors):
    """The stabilizer-entry branch of `candidate_document`."""
    from machine.pauli_search import lightest_witness
    witness = lightest_witness(state, ledger)
    if witness is None:
        raise ValueError("no Pauli witness to submit")
    value = len(set(witness["x"]) | set(witness["z"]))
    n, k = state.n(), state.k()
    return {
        "schema_version": "0.4",
        "name": name or "[[%d,%d,%d]] code-calculus stabilizer candidate" % (n, k, value),
        "code_type": "stabilizer",
        "n": n,
        "k": k,
        "checks": state.to_challenge_checks(relabel),
        "distance": {"d": value, "P": {
            "value": value, "confidence": "upper_bound",
            "witness": {"X": sorted(relabel[q] for q in witness["x"]),
                        "Z": sorted(relabel[q] for q in witness["z"])}}},
        "provenance": {"authors": list(authors), "origin": "submission",
                       "construction": construction, "date": date},
    }


_LIMIT_NAMES = ("BASE_MAX_N", "MAX_N", "EXT_MAX_CHECK_WEIGHT", "EXT_MAX_D",
                "MAX_CHECK_WEIGHT")


def _effective_timeout(timeout, deadline):
    """The subprocess timeout when a round ``deadline`` (a `time.monotonic`
    value) also bounds the run: the smaller of the two, and `TimeoutError`
    when the deadline has already passed (so a caller that defers on
    expiry sees the same outcome as a subprocess killed by it)."""
    if deadline is None:
        return timeout
    remaining = deadline - time.monotonic()
    if remaining <= 0:
        raise TimeoutError("verifier deadline has passed")
    return remaining if timeout is None else min(timeout, remaining)


def _deadline_expired(deadline):
    return deadline is not None and time.monotonic() >= deadline


def board_limits_from_checkout(challenge_root):
    """The blocklength and weight limits a checkout's verifier enforces.

    Reads the module-level constants of ``verify/qldpc_verify.py``, so a
    search that also runs that verifier applies the same limits.  Raises
    ``ValueError`` if a constant is missing.
    """
    path = os.path.join(str(challenge_root), "verify", "qldpc_verify.py")
    with open(path) as fh:
        text = fh.read()
    limits = {}
    for name in _LIMIT_NAMES:
        match = re.search(r"^%s\s*=\s*([0-9_]+)\s*$" % name, text, re.M)
        if match is None:
            raise ValueError("%s not found in %s" % (name, path))
        limits[name] = int(match.group(1).replace("_", ""))
    return limits


def make_dem_witness_backend(fast, logical_basis, matrix, *, threads=8):
    """A witness backend on gf2_fast's DEM kernel, for testing without a build.

    ``fast.dem_rand_witness(H, L, trials, seed, pair_depth, threads)``
    finds the lightest ``e`` with ``H e = 0`` and ``L e != 0`` — exactly
    one sector's logical search when ``H`` is the opposite sector's
    checks and ``L`` a basis of the opposite sector's logicals (odd
    overlap with one is nontriviality). ``logical_basis(A, B)`` and
    ``matrix(supports, n)`` are the checkout's `gf2.logical_basis` and
    `heuristic_distance._matrix`. The backend follows the
    `machine.witness_search.information_set_witness` contract (its own
    stream for a given seed; `stop_at` is not passed to the kernel,
    which has no early-stop knob, and the caller still validates any
    returned support).
    """

    cache = {"state": None}

    def _entry(state):
        # One-entry cache: the same state is queried across prune
        # stages and both sectors, and matrices/logical bases do not
        # depend on trials or seed. Holding the state keeps its id
        # unique for as long as the entry lives.
        entry = cache.get("entry")
        if entry is None or entry[0] is not state:
            import numpy as np

            labels = list(state.Q)
            relabel = {q: index for index, q in enumerate(labels)}
            n = state.n()
            checks = state.to_challenge_checks(relabel)
            entry = (state, labels,
                     np.asarray(matrix(checks["X"], n), dtype=np.int8),
                     np.asarray(matrix(checks["Z"], n), dtype=np.int8), {})
            cache["entry"] = entry
        return entry

    def backend(state, side, *, trials, seed, stop_at=None):
        if isinstance(trials, bool) or not isinstance(trials, int) or trials < 0:
            raise ValueError("trials must be a nonnegative integer")
        if side not in ("X", "Z"):
            raise ValueError("side must be 'X' or 'Z'")
        if trials == 0:
            return None, 0
        import numpy as np

        _state, labels, hx, hz, logicals_by_side = _entry(state)
        h_ker, h_same = (hz, hx) if side == "X" else (hx, hz)
        if side not in logicals_by_side:
            logicals_by_side[side] = np.asarray(
                logical_basis(h_same, h_ker), dtype=np.int8)
        logicals = logicals_by_side[side]
        if logicals.size == 0 or logicals.shape[0] == 0:
            return None, 0
        _weight, support = fast.dem_rand_witness(
            h_ker, logicals, int(trials), int(seed or 0) & ((1 << 64) - 1),
            8, int(threads))
        if not support:
            return None, int(trials)
        return tuple(labels[int(i)] for i in support), int(trials)

    def prune_both(state, d_star, *, trials, seed):
        """Both sectors in one accelerator call, for `reach_prune`.

        `distance_rand_witness(..., stop_below=d_star)` searches X,
        then Z unless X already found a witness below the threshold,
        and returns the lightest witness overall. Returns
        ``({side: support}, trials_run)`` with at most one sector —
        enough for the prune drop decision (any validated witness
        below d*); the other sector's witness, when kept, comes from
        the search stage. Avoids the per-sector logical-basis
        computation entirely.
        """
        if isinstance(trials, bool) or not isinstance(trials, int) or trials < 0:
            raise ValueError("trials must be a nonnegative integer")
        if trials == 0 or not hasattr(fast, "distance_rand_witness"):
            return {}, 0
        _state, labels, hx, hz, _logicals = _entry(state)
        _weight, side, support = fast.distance_rand_witness(
            hx, hz, int(trials), int(seed or 0) & ((1 << 64) - 1),
            8, int(threads), int(d_star))
        if side not in ("X", "Z") or not support:
            return {}, int(trials)
        return {side: tuple(labels[int(i)] for i in support)}, int(trials)

    backend.prune_both = prune_both
    backend.name = "gf2_fast(dem)"
    return backend


def challenge_witness_backend(challenge_root, *, python=None, threads=8):
    """A witness backend on a checkout's gf2_fast accelerator, in-process.

    Loads ``<challenge_root>/verify/heuristic_distance.py`` under this
    interpreter and binds its ``dem_rand_witness`` kernel (see
    `make_dem_witness_backend`). The build must be loadable by *this*
    interpreter (``make fast`` in the checkout with it); a ``python``
    naming a different interpreter is refused rather than silently
    bridged. Returns a backend for
    `machine.witness_search.information_set_witness(..., backend=...)`,
    usable for the neighbourhood prune and the frontier search/confirm
    stages.
    """
    if python is not None and os.path.abspath(str(python)) != os.path.abspath(sys.executable):
        raise Malformed(
            "the gf2_fast witness backend runs in-process, so it needs a build for this "
            "interpreter (%s), not %s; run with that interpreter or omit python"
            % (sys.executable, python))
    directory = os.path.join(str(challenge_root), "verify")
    script = os.path.join(directory, "heuristic_distance.py")
    if not os.path.isfile(script):
        raise FileNotFoundError("no heuristic_distance.py under %s" % challenge_root)
    spec = importlib.util.spec_from_file_location("cc_challenge_heuristic_distance", script)
    module = importlib.util.module_from_spec(spec)
    inserted = directory not in sys.path
    if inserted:
        sys.path.insert(0, directory)
    try:
        spec.loader.exec_module(module)
    finally:
        if inserted:
            try:
                sys.path.remove(directory)
            except ValueError:
                pass
    fast = getattr(module, "_fast", None)
    if fast is None or not hasattr(fast, "dem_rand_witness"):
        raise FileNotFoundError(
            "gf2_fast with dem_rand_witness is not loadable by %s under %s: run `make fast` "
            "there with that interpreter" % (sys.executable, challenge_root))
    return make_dem_witness_backend(fast, module.gf2.logical_basis, module._matrix,
                                    threads=threads)


def read_gate_report(report):
    """The verifier answer read from a ``qldpc_verify.py`` JSON report."""
    checks = {c["check"]: c for c in report.get("checks", [])}
    failed = sorted(name for name, c in checks.items() if not c.get("ok"))
    earned = (report.get("earned_distance") or {}).get("d") or {}
    refuted = None
    refute = checks.get("distance_not_refuted")
    if refute is not None and not refute.get("ok"):
        match = _REFUTED.search(refute.get("detail", ""))
        refuted = int(match.group(1)) if match else None
    passes = bool(report.get("ok")) and not failed
    d = earned.get("value") if passes else refuted
    return {"d": d, "passes": passes, "tier": earned.get("tier") if passes else None,
            "failed": failed}


def challenge_gate_verifier(challenge_root, *, timeout=900, python=None):
    """A verifier that runs ``<challenge_root>/verify/qldpc_verify.py``.

    The verifier takes ``(state, ledger)`` and returns the dict of
    `read_gate_report`; it returns ``None`` when the candidate cannot be
    written (a sector without a witness) or the verifier does not answer.
    It takes a round ``deadline`` (`takes_deadline`): the subprocess
    timeout is then the smaller of ``timeout`` and the time left, and a
    deadline expiry raises `TimeoutError` instead of answering ``None``,
    so the search defers the candidate rather than counting the gate.
    """
    script = os.path.join(str(challenge_root), "verify", "qldpc_verify.py")
    if not os.path.isfile(script):
        raise FileNotFoundError("no qldpc_verify.py under %s" % challenge_root)
    interpreter = python or sys.executable

    def verify(state, ledger, deadline=None):
        effective = _effective_timeout(timeout, deadline)
        try:
            document = candidate_document(state, ledger)
        except ValueError:
            return None
        with tempfile.TemporaryDirectory(prefix="cc-gate-") as directory:
            path = os.path.join(directory, "candidate.json")
            with open(path, "w") as fh:
                json.dump(document, fh)
            try:
                done = subprocess.run([interpreter, script, path], capture_output=True,
                                      text=True, timeout=effective)
            except subprocess.TimeoutExpired:
                if _deadline_expired(deadline):
                    raise TimeoutError("gate verifier passed its deadline") from None
                return None
            except OSError:
                return None
        try:
            report = json.loads(done.stdout)
        except ValueError:
            return None
        return read_gate_report(report)

    verify.takes_ledger = True
    verify.takes_deadline = True
    return verify


# Runs ``certify`` of a checkout's verify/heuristic_certify.py on a document:
# argv = verify directory, document path, trials, seed, output path.
_DEEP_DRIVER = """\
import json, sys
sys.path.insert(0, sys.argv[1])
import heuristic_certify
with open(sys.argv[2]) as fh:
    doc = json.load(fh)
out = heuristic_certify.certify(doc, trials=int(sys.argv[3]), seed=int(sys.argv[4]))
with open(sys.argv[5], "w") as fh:
    json.dump(out, fh, default=int)
"""


def read_deep_report(report, labels):
    """The deep-check answer read from a ``heuristic_certify.certify`` or
    wrapped ``heuristic_distance.estimate`` result.

    ``labels[i]`` is the qubit the document called ``i``. The answer holds
    ``d`` (the lightest logical weight any method found, or ``None``),
    ``verdict`` (the script's: ``refuted``, ``corroborated`` or
    ``inconclusive``), ``witnesses`` (per sector, the lightest support a
    method reported, in the state's labels), ``trials`` (of the
    information-set method) and ``methods`` (each method's ``d`` and
    ``verdict``).
    """
    methods = report.get("methods") or {}
    found = [m.get("d") for m in methods.values()
             if isinstance(m.get("d"), int) and not isinstance(m.get("d"), bool)]
    witnesses = {}
    for method in methods.values():
        for side, block in (method.get("sides") or {}).items():
            support = (block or {}).get("witness")
            if side in ("X", "Z") and support and (
                    side not in witnesses or len(support) < len(witnesses[side])):
                witnesses[side] = tuple(labels[i] for i in support)
    return {"d": min(found, default=None), "verdict": report.get("verdict"),
            "witnesses": witnesses,
            "trials": (methods.get("ris") or {}).get("trials"),
            "methods": {name: {"d": m.get("d"), "verdict": m.get("verdict")}
                        for name, m in methods.items()}}


def combine_deep_reports(seed_answers):
    """One deep-check answer from the answers of several seeds.

    ``seed_answers`` is a list of ``(seed, answer)`` pairs, ``answer`` a dict
    of `read_deep_report` or ``None`` when that seed's run did not answer.
    Returns ``None`` when no seed answered. Otherwise:

    * ``d`` is the lightest weight any seed found (an upper bound, as for one
      seed; combining seeds never raises it);
    * ``verdict`` is ``refuted`` when some seed refuted, ``corroborated``
      only when every seed answered and corroborated, and ``inconclusive``
      otherwise;
    * ``witnesses`` holds, per sector, the lightest support any seed found;
    * ``trials`` is the sum of the seeds' information-set trials (``None``
      when no seed reported a count);
    * ``methods`` holds, per method, its lightest ``d`` over the seeds and
      the verdict combined by the rule above over the seeds that ran it;
    * ``seed_reports`` lists each seed's ``seed``, ``d``, ``verdict``,
      ``witnesses`` and ``trials``, with ``answered: False`` for a seed whose
      run did not answer.
    """
    answered = [(seed, a) for seed, a in seed_answers if a is not None]
    if not answered:
        return None

    def combined_verdict(verdicts, every_answered):
        if "refuted" in verdicts:
            return "refuted"
        if every_answered and verdicts and all(v == "corroborated" for v in verdicts):
            return "corroborated"
        return "inconclusive"

    found = [a["d"] for _, a in answered if a.get("d") is not None]
    witnesses = {}
    for _, answer in answered:
        for side, support in (answer.get("witnesses") or {}).items():
            if side not in witnesses or len(support) < len(witnesses[side]):
                witnesses[side] = tuple(support)
    counts = [a["trials"] for _, a in answered
              if isinstance(a.get("trials"), int) and not isinstance(a.get("trials"), bool)]
    methods = {}
    for name in sorted({name for _, a in answered for name in (a.get("methods") or {})}):
        runs = [a["methods"][name] for _, a in answered if name in (a.get("methods") or {})]
        weights = [m.get("d") for m in runs if m.get("d") is not None]
        methods[name] = {"d": min(weights, default=None),
                         "verdict": combined_verdict([m.get("verdict") for m in runs],
                                                     len(runs) == len(seed_answers))}
    reports = []
    for seed, answer in seed_answers:
        if answer is None:
            reports.append({"seed": seed, "answered": False})
        else:
            reports.append({"seed": seed, "answered": True, "d": answer.get("d"),
                            "verdict": answer.get("verdict"),
                            "witnesses": dict(answer.get("witnesses") or {}),
                            "trials": answer.get("trials")})
    return {"d": min(found, default=None),
            "verdict": combined_verdict([a.get("verdict") for _, a in answered],
                                        len(answered) == len(seed_answers)),
            "witnesses": witnesses,
            "trials": sum(counts) if counts else None,
            "methods": methods,
            "seed_reports": reports}


def attach_deep_witnesses(answer, state, ledger, *, source):
    """Record ``answer["witnesses"]`` on ``ledger`` through
    `DistanceLedger.record_witness`, which re-validates each support in
    ``state``.

    A support the validation refuses is not attached; nor is one lighter
    than the ledger's carried lower endpoint for its sector or for the full
    distance, which would contradict that endpoint: the contradiction is
    left to the caller (the search's ``contradicted`` status), not written
    into the ledger. Adds ``witnesses_attached`` (sectors attached),
    ``witnesses_dropped`` (count refused by validation) and
    ``witnesses_conflicting`` (sector to support, the ones below a carried
    lower endpoint) to ``answer``.
    """
    attached, dropped, conflicting = [], 0, {}
    for side, support in sorted((answer.get("witnesses") or {}).items()):
        lowers = [ledger.sector[side].lower, ledger.full.lower]
        if any(lower is not None and len(support) < lower for lower in lowers):
            conflicting[side] = tuple(support)
            continue
        try:
            ledger.record_witness(state, side, support, source=source,
                                  trials=answer.get("trials"))
        except (NoDerivation, Malformed):
            dropped += 1
            continue
        attached.append(side)
    answer["witnesses_attached"] = attached
    answer["witnesses_dropped"] = dropped
    answer["witnesses_conflicting"] = conflicting
    return answer


_ACCEL_PROBE = """\
import sys
sys.path.insert(0, sys.argv[1])
import heuristic_distance
if getattr(heuristic_distance, "_fast", None) is None:
    raise SystemExit(1)
"""

_ACCEL_DRIVER = """\
import json, sys
sys.path.insert(0, sys.argv[1])
import heuristic_distance
if getattr(heuristic_distance, "_fast", None) is None:
    raise SystemExit("gf2_fast is not built for this interpreter")
with open(sys.argv[2]) as fh:
    doc = json.load(fh)
r = heuristic_distance.estimate(doc, seed=int(sys.argv[4]), fast_trials=int(sys.argv[3]))
out = {"verdict": r["verdict"],
       "methods": {"ris": {"d": r["d_heuristic"], "verdict": r["verdict"],
                           "trials": r["trials"], "sides": r["sides"]}}}
with open(sys.argv[5], "w") as fh:
    json.dump(out, fh, default=int)
"""
"""The accelerated deep check: the checkout's own ``estimate`` (the search
``submit`` runs) with its gf2_fast accelerator, not ``certify``."""

ACCELERATED_PYTHON_TRIALS = 20000
"""``estimate``'s pure-Python budget per side; the accelerator is used only
when its budget exceeds this."""


def challenge_deep_verifier(challenge_root, *, trials, seed=0, timeout=None, python=None,
                            engine="ris", seeds=None, attach_witnesses=False):
    """A deep verifier that runs ``certify`` of
    ``<challenge_root>/verify/heuristic_certify.py`` with ``trials`` trials.

    ``engine="accelerated"`` runs ``estimate`` of ``verify/heuristic_distance.py``
    instead, the search ``submit`` uses, with ``trials`` as the gf2_fast
    accelerator's budget on top of ``estimate``'s fixed pure-Python pass
    (`ACCELERATED_PYTHON_TRIALS` per side) and orbit fold (``trials`` must
    exceed `ACCELERATED_PYTHON_TRIALS`). At construction it probes
    ``python`` to confirm ``heuristic_distance`` imports with ``_fast``
    loaded (``make fast`` in the checkout) and refuses to start otherwise,
    catching both a missing build and an ABI mismatch before any check runs.
    When the accelerated pass lowers a side's weight, ``estimate`` returns a
    validated witness support in ``sides[side]["witness"]``, which
    `read_deep_report` relabels into the state's qubit names; as with
    ``engine="ris"``, the ladder passes returned witnesses through the
    consumer's transport (which validates each one before a ledger changes),
    while a weight without a witness changes no ledger. In the challenge's
    experience this pass finds lighter logicals than 200,000 pure-Python
    trials at a fraction of the time, but it is a different search, not a
    superset.

    The verifier takes ``(state, ledger, d)``, with ``d`` the distance the
    candidate claims, and returns the dict of `read_deep_report`, or
    ``None`` when the script does not answer (within ``timeout`` seconds,
    when one is given). It takes a round ``deadline`` (`takes_deadline`)
    bounding every seed's subprocess by the time left; a deadline expiry
    raises `TimeoutError`, so the search defers the check instead of
    counting an unanswered one. It writes nothing under ``challenge_root``:
    the document and the result are in a temporary directory, and the
    interpreter is told not to write bytecode. Deterministic for a fixed
    ``seed``.

    ``seeds`` (a nonempty list of integers) runs the check once per seed and
    returns the answer of `combine_deep_reports`, with ``seed_reports``
    beside ``methods``; a seed that refutes makes the answer ``refuted``
    even when another corroborates. ``None`` (the default) runs ``seed``
    alone and returns the single-seed answer, with no ``seed_reports`` key.
    ``attach_witnesses=True`` records the answer's witnesses on the ledger
    the verifier is handed (`attach_deep_witnesses`), so they cannot be lost
    between the report and the ledger; by default nothing is attached, and
    the search's ladder passes witnesses through its own transport.
    """
    directory = os.path.join(str(challenge_root), "verify")
    if engine not in ("ris", "accelerated"):
        raise Malformed("deep engine must be 'ris' or 'accelerated', not %r" % (engine,))
    if seeds is not None:
        if (not isinstance(seeds, (list, tuple)) or not seeds
                or any(isinstance(s, bool) or not isinstance(s, int) for s in seeds)):
            raise Malformed("seeds must be a nonempty list of integers")
        if len(set(seeds)) != len(seeds):
            raise Malformed("seeds must be distinct")
    script = "heuristic_distance.py" if engine == "accelerated" else "heuristic_certify.py"
    if not os.path.isfile(os.path.join(directory, script)):
        raise FileNotFoundError("no %s under %s" % (script, challenge_root))
    interpreter = python or sys.executable
    if engine == "accelerated":
        if trials <= ACCELERATED_PYTHON_TRIALS:
            raise Malformed("the accelerator is used only above %d trials, not %d"
                            % (ACCELERATED_PYTHON_TRIALS, trials))
        try:
            probe = subprocess.run(
                [interpreter, "-c", _ACCEL_PROBE, directory],
                capture_output=True, text=True, timeout=timeout,
                env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise FileNotFoundError(
                "could not probe gf2_fast with %s under %s: %s"
                % (interpreter, directory, exc)) from exc
        if probe.returncode != 0:
            raise FileNotFoundError(
                "gf2_fast is not loadable by %s under %s: run `make fast` "
                "there with that interpreter" % (interpreter, directory))
    driver = _ACCEL_DRIVER if engine == "accelerated" else _DEEP_DRIVER

    def run_once(state, labels, d, run_seed, deadline=None):
        effective = _effective_timeout(timeout, deadline)
        relabel = {q: index for index, q in enumerate(labels)}
        n, k = state.n(), state.k()
        document = {"name": "[[%d,%d,%d]] code-calculus candidate" % (n, k, d),
                    "code_type": "CSS", "n": n, "k": k,
                    "checks": state.to_challenge_checks(relabel),
                    "distance": {"d": int(d)}}
        with tempfile.TemporaryDirectory(prefix="cc-deep-") as scratch:
            path = os.path.join(scratch, "candidate.json")
            out = os.path.join(scratch, "result.json")
            with open(path, "w") as fh:
                json.dump(document, fh)
            try:
                subprocess.run(
                    [interpreter, "-c", driver, directory, path, str(trials),
                     str(run_seed), out],
                    capture_output=True, text=True, timeout=effective, cwd=scratch,
                    env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))
                with open(out) as fh:
                    report = json.load(fh)
            except subprocess.TimeoutExpired:
                if _deadline_expired(deadline):
                    raise TimeoutError("deep verifier passed its deadline") from None
                return None
            except (OSError, ValueError):
                return None
        try:
            return read_deep_report(report, labels)
        except (AttributeError, IndexError, TypeError):
            return None     # not the report `certify` or wrapped `estimate` writes

    def verify(state, ledger, d, deadline=None):
        labels = list(state.Q)
        if seeds is None:
            answer = run_once(state, labels, d, seed, deadline)
        else:
            answer = combine_deep_reports(
                [(s, run_once(state, labels, d, s, deadline)) for s in seeds])
        if answer is not None and attach_witnesses and ledger is not None:
            attach_deep_witnesses(answer, state, ledger,
                                  source="deep check (%s, %d trials)" % (engine, trials))
        return answer

    verify.trials = trials
    verify.takes_deadline = True
    verify.engine = engine
    verify.seeds = None if seeds is None else list(seeds)
    verify.attach_witnesses = attach_witnesses
    return verify
