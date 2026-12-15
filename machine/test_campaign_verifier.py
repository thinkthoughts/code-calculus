"""Deep-verify compatibility, the verifier hook, and the campaign example."""

import ast
import glob
import io
import json
import os
import sys
import tempfile
import textwrap
import unittest
import warnings

from machine.planner import (
    DeepVerifyDisabledWarning,
    NoVerifierWarning,
    VerifierUnansweredWarning,
    command_verifier,
    deep_verify_candidates,
    new_applicability_record,
    plan,
    run_campaign,
)
from machine.priced_calculus import CodeState, DistanceLedger, Malformed

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIXTURE = os.path.join(ROOT, "machine", "fixtures", "qldpc_10_2_3_b.json")
EXPERIMENTS = os.path.join(ROOT, "machine", "experiments")
SEARCH = {"budget": 64, "max_weight": 3}


def _parent():
    with open(FIXTURE) as handle:
        document = json.load(handle)
    state = CodeState.from_challenge(document)
    return document, state, DistanceLedger.from_challenge(state, document)


def _quiet_plan(*args, **kwargs):
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        return plan(*args, **kwargs)


class DeepVerifyTrueTests(unittest.TestCase):
    """``deep_verify=True`` warns and searches, never fails."""

    def test_plan_accepts_true_with_a_warning(self):
        _, state, ledger = _parent()
        with self.assertWarns(DeepVerifyDisabledWarning):
            flagged = plan(state, ledger, 2, support_search=SEARCH,
                           deep_verify=True)
        plain = _quiet_plan(state, ledger, 2, support_search=SEARCH)
        self.assertTrue(flagged)
        self.assertEqual([c["operation"] for c in flagged],
                         [c["operation"] for c in plain])
        self.assertTrue(all(c["verified_distance"] is None for c in flagged))

    def test_campaign_with_true_still_finds_and_warns_once(self):
        _, state, ledger = _parent()
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            history = run_campaign(state, ledger, 2, steps=2,
                                   support_search=SEARCH, deep_verify=True)
        disabled = [w for w in caught
                    if issubclass(w.category, DeepVerifyDisabledWarning)]
        self.assertEqual(len(disabled), 1)
        self.assertTrue(any(r.get("slug") for r in history))
        self.assertFalse(any(r["verifier"] for r in history))

    def test_aliases_with_true_warn_too(self):
        _, state, ledger = _parent()
        for key in ("deep_check", "deep_verify_before_staging"):
            with self.assertWarns(DeepVerifyDisabledWarning):
                plan(state, ledger, 2, **{key: True})

    def test_non_callable_is_malformed(self):
        _, state, ledger = _parent()
        with self.assertRaises(Malformed):
            plan(state, ledger, 2, verifier="./qldpc submit --dry-run")


class FirstPartyCallersTests(unittest.TestCase):
    """No script or example in this repository passes a
    boolean as a verifier, and every experiment script still compiles
    against the current code."""

    KEYS = {"deep_verify", "deep_check", "deep_verify_before_staging",
            "verifier"}

    def _python_sources(self):
        for path in sorted(glob.glob(os.path.join(ROOT, "machine", "**",
                                                  "*.py"), recursive=True)):
            if os.path.basename(path).startswith("test_"):
                continue
            yield path

    def test_no_boolean_true_verifier_in_first_party_code(self):
        offenders = []
        for path in self._python_sources():
            with open(path) as handle:
                tree = ast.parse(handle.read(), path)
            for node in ast.walk(tree):
                if not isinstance(node, ast.Call):
                    continue
                for keyword in node.keywords:
                    if (keyword.arg in self.KEYS
                            and isinstance(keyword.value, ast.Constant)
                            and keyword.value.value is True):
                        offenders.append("%s:%d" % (
                            os.path.relpath(path, ROOT), node.lineno))
        self.assertEqual(offenders, [])

    def test_no_boolean_true_verifier_in_markdown_examples(self):
        # Only fenced code blocks: an example someone would copy. Prose that
        # names the old call (the decision log, the changelog) is not an example.
        offenders = []
        for path in glob.glob(os.path.join(ROOT, "**", "*.md"),
                              recursive=True):
            if "/archive/" in path or "/.claude/" in path:
                continue
            fenced = False
            with open(path, encoding="utf-8") as handle:
                for number, line in enumerate(handle, 1):
                    if line.lstrip().startswith("```"):
                        fenced = not fenced
                        continue
                    if fenced and "deep_verify=True" in line:
                        offenders.append("%s:%d" % (
                            os.path.relpath(path, ROOT), number))
        self.assertEqual(offenders, [])

    def test_every_experiment_script_compiles(self):
        for path in sorted(glob.glob(os.path.join(EXPERIMENTS, "*.py"))):
            with open(path) as handle:
                compile(handle.read(), path, "exec")


class VerifierHookTests(unittest.TestCase):
    """The documented ``verifier`` hook."""

    def test_a_contradicting_verifier_refutes_the_children_it_contradicts(self):
        _, state, ledger = _parent()
        diagnostics = new_applicability_record()
        kept = _quiet_plan(state, ledger, 2, support_search=SEARCH,
                           diagnostics=diagnostics,
                           verifier=lambda child: 1)
        # Only children whose witnessed upper endpoint is already 1 agree
        # with a verifier that answers 1; every other child is refuted.
        self.assertTrue(all(c["ledger"].full.upper == 1 for c in kept))
        self.assertGreater(sum(f["deep_refuted"] for f in diagnostics.values()),
                           0)
        plain = _quiet_plan(state, ledger, 2, support_search=SEARCH)
        self.assertTrue(any(c["ledger"].full.upper == 2 for c in plain))

    def test_an_agreeing_verifier_keeps_and_records(self):
        _, state, ledger = _parent()
        seen = []

        def agree(child):
            seen.append(child.n())
            return {"d": 2}

        candidates = _quiet_plan(state, ledger, 2, support_search=SEARCH,
                                 verifier=agree)
        self.assertTrue(seen)
        with_upper_two = [c for c in candidates
                          if c["ledger"].full.upper == 2]
        self.assertTrue(with_upper_two)
        self.assertTrue(all(c["verified_distance"] == 2
                            for c in with_upper_two))

    def test_a_verifier_that_cannot_answer_refutes_nothing(self):
        _, state, ledger = _parent()

        def broken(child):
            raise RuntimeError("dry-run crashed")

        plain = _quiet_plan(state, ledger, 2, support_search=SEARCH)
        for verifier in (lambda child: None, broken):
            kept = _quiet_plan(state, ledger, 2, support_search=SEARCH,
                               verifier=verifier)
            self.assertEqual(len(kept), len(plain))

    def test_two_different_verifiers_are_malformed(self):
        _, state, ledger = _parent()
        with self.assertRaises(Malformed):
            plan(state, ledger, 2, verifier=lambda s: 2,
                 deep_verify=lambda s: 2)

    def test_the_same_verifier_under_two_names_is_fine(self):
        _, state, ledger = _parent()
        hook = lambda s: None  # noqa: E731
        _quiet_plan(state, ledger, 2, verifier=hook, deep_verify=hook)

    def test_a_bound_method_under_two_names_is_the_same_verifier(self):
        class Checker:
            def check(self, state):
                return None

        checker = Checker()
        _, state, ledger = _parent()
        _quiet_plan(state, ledger, 2, verifier=checker.check,
                    deep_verify=checker.check)

    def test_deep_verify_candidates_with_true_warns_and_runs(self):
        _, state, ledger = _parent()
        with self.assertWarns(DeepVerifyDisabledWarning):
            self.assertTrue(deep_verify_candidates(True, state, ledger, 2,
                                                   support_search=SEARCH))

    def test_the_verifier_never_moves_a_ledger(self):
        _, state, ledger = _parent()
        before = ledger.as_json()
        _quiet_plan(state, ledger, 2, support_search=SEARCH,
                    verifier=lambda child: 2)
        self.assertEqual(ledger.as_json(), before)

    def test_campaign_passes_the_verifier_to_every_step(self):
        _, state, ledger = _parent()
        calls = []

        def agree(child):
            calls.append(child.n())
            return None

        # This hook never answers, so the campaign also says so.
        with self.assertWarns(VerifierUnansweredWarning):
            history = run_campaign(state, ledger, 2, steps=2,
                                   support_search=SEARCH, verifier=agree)
        self.assertTrue(all(r["verifier"] for r in history))
        self.assertTrue(calls)


class BrokenVerifierTests(unittest.TestCase):
    """A review finding: a verifier that never answers is not
    reported as a screen."""

    def _broken_hooks(self):
        def boom(state):
            raise RuntimeError("dry-run crashed")

        return {"raises": boom,
                "wrong key": lambda state: {"dist": 1},
                "missing command": command_verifier(
                    ["/nonexistent/qldpc", "submit"])}

    def test_plan_counts_and_warns(self):
        _, state, ledger = _parent()
        for name, hook in self._broken_hooks().items():
            diagnostics = new_applicability_record()
            with self.assertWarns(VerifierUnansweredWarning, msg=name):
                plan(state, ledger, 2, support_search=SEARCH,
                     diagnostics=diagnostics, verifier=hook)
            answered = sum(f["verifier_answered"] for f in diagnostics.values())
            missed = sum(f["verifier_unanswered"] + f["verifier_errors"]
                         for f in diagnostics.values())
            self.assertEqual(answered, 0, name)
            self.assertGreater(missed, 0, name)
            if name == "raises":
                self.assertGreater(sum(f["verifier_errors"]
                                       for f in diagnostics.values()), 0)

    def test_campaign_warns_once_and_records_counts(self):
        _, state, ledger = _parent()
        hook = self._broken_hooks()["raises"]
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            history = run_campaign(state, ledger, 2, steps=2,
                                   support_search=SEARCH, verifier=hook)
        unanswered = [w for w in caught
                      if issubclass(w.category, VerifierUnansweredWarning)]
        self.assertEqual(len(unanswered), 1)
        self.assertTrue(all(r["verifier_answered"] == 0 for r in history))
        self.assertGreater(sum(r["verifier_errors"] for r in history), 0)

    def test_an_answering_verifier_does_not_warn(self):
        _, state, ledger = _parent()
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            run_campaign(state, ledger, 2, steps=1, support_search=SEARCH,
                         verifier=lambda child: 2)
        self.assertFalse([w for w in caught if issubclass(
            w.category, VerifierUnansweredWarning)])


class _NoCache(dict):
    """A verifier cache that keeps nothing: the uncached baseline."""

    def __setitem__(self, key, value):
        pass


class VerifierCacheTests(unittest.TestCase):
    """A campaign asks its verifier once per distinct child."""

    def _counting(self):
        from machine.oracle import exact_distances
        calls = []

        def verifier(child):
            calls.append(child)
            return exact_distances(child)["d"]

        return verifier, calls

    def _summary(self, history):
        keys = ("step", "operation", "verdict", "n", "k", "w", "candidates",
                "survivors", "slug", "verified_distance", "full",
                "stop_reason", "verifier_answered", "verifier_unanswered",
                "verifier_errors")
        return [{key: record.get(key) for key in keys} for record in history]

    def test_campaign_reuses_answers_and_chooses_the_same(self):
        _, state, ledger = _parent()
        cached_hook, cached_calls = self._counting()
        plain_hook, plain_calls = self._counting()
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            cached = run_campaign(state, ledger, 2, steps=3,
                                  support_search=SEARCH, verifier=cached_hook)
            plain = run_campaign(state, ledger, 2, steps=3,
                                 support_search=SEARCH, verifier=plain_hook,
                                 verifier_cache=_NoCache())
        self.assertEqual(self._summary(cached), self._summary(plain))
        self.assertLess(len(cached_calls), len(plain_calls))
        hits = sum(r["verifier_cached"] for r in cached)
        self.assertEqual(hits, len(plain_calls) - len(cached_calls))
        self.assertEqual(sum(r["verifier_cached"] for r in plain), 0)

    def test_a_raise_is_not_cached(self):
        _, state, ledger = _parent()
        calls = []

        def boom(child):
            calls.append(child)
            raise RuntimeError("dry-run crashed")

        cache = {}
        diagnostics = new_applicability_record()
        for _ in range(2):
            _quiet_plan(state, ledger, 2, support_search=SEARCH,
                        verifier=boom, verifier_cache=cache,
                        diagnostics=diagnostics)
        self.assertEqual(cache, {})
        errors = sum(f["verifier_errors"] for f in diagnostics.values())
        self.assertEqual(errors, len(calls))
        self.assertEqual(sum(f["verifier_cached"]
                             for f in diagnostics.values()), 0)

    def test_none_is_cached_and_a_cache_must_be_a_dict(self):
        _, state, ledger = _parent()
        calls = []

        def unsure(child):
            calls.append(child)
            return None

        cache = {}
        _quiet_plan(state, ledger, 2, support_search=SEARCH, verifier=unsure,
                    verifier_cache=cache)
        first = len(calls)
        self.assertTrue(first)
        diagnostics = new_applicability_record()
        _quiet_plan(state, ledger, 2, support_search=SEARCH, verifier=unsure,
                    verifier_cache=cache, diagnostics=diagnostics)
        self.assertEqual(len(calls), first)
        self.assertEqual(sum(f["verifier_cached"] for f in diagnostics.values()),
                         sum(f["verifier_unanswered"]
                             for f in diagnostics.values()))
        with self.assertRaises(Malformed):
            plan(state, ledger, 2, verifier=unsure, verifier_cache=[])


class NoVerifierWarningTests(unittest.TestCase):
    """A distance-raising campaign without a verifier warns."""

    def test_raising_campaign_without_verifier_warns(self):
        _, state, ledger = _parent()
        with self.assertWarns(NoVerifierWarning):
            run_campaign(state, ledger, 4, steps=1, support_search=False)

    def test_no_warning_when_not_raising_or_verified(self):
        _, state, ledger = _parent()
        for kwargs in ({"target": 3}, {"target": 4,
                                       "verifier": lambda s: None}):
            target = kwargs.pop("target")
            with warnings.catch_warnings(record=True) as caught:
                warnings.simplefilter("always")
                run_campaign(state, ledger, target, steps=1,
                             support_search=False, **kwargs)
            self.assertFalse([w for w in caught
                              if issubclass(w.category, NoVerifierWarning)])


class CommandVerifierTests(unittest.TestCase):

    def _script(self, body):
        handle = tempfile.NamedTemporaryFile("w", suffix=".py", delete=False)
        with handle:
            handle.write(textwrap.dedent(body))
        self.addCleanup(os.unlink, handle.name)
        return [sys.executable, handle.name]

    def test_reads_the_distance_from_json_stdout(self):
        argv = self._script("""
            import json, sys
            doc = json.load(open(sys.argv[1]))
            print(json.dumps({"distance": {"d": doc["n"] - 8}}))
        """)
        _, state, _ = _parent()
        self.assertEqual(command_verifier(argv)(state), 2)

    def test_failure_modes_give_none(self):
        _, state, _ = _parent()
        for body in ("import sys; sys.exit(3)",
                     "print('not json')",
                     "import time; time.sleep(5)"):
            verifier = command_verifier(self._script(body), timeout=1)
            self.assertIsNone(verifier(state))

    def test_custom_parse(self):
        argv = self._script("print('would write codes/9-3-2.json')")
        verifier = command_verifier(
            argv, parse=lambda out: int(out.strip().split("-")[2][0]))
        _, state, _ = _parent()
        self.assertEqual(verifier(state), 2)

    def test_empty_command_is_malformed(self):
        with self.assertRaises(Malformed):
            command_verifier([])


class CampaignLogTests(unittest.TestCase):

    def test_log_lines_are_the_records_without_state(self):
        _, state, ledger = _parent()
        with tempfile.TemporaryDirectory() as root:
            log = os.path.join(root, "log.jsonl")
            history = run_campaign(state, ledger, 2, steps=2,
                                   support_search=SEARCH, staged=True,
                                   staged_depths=(200,), log_path=log,
                                   return_states=True)
            with open(log) as handle:
                lines = [json.loads(line) for line in handle]
        self.assertEqual(len(lines), len(history))
        for line, record in zip(lines, history):
            self.assertNotIn("state", line)
            self.assertNotIn("ledger", line)
            self.assertEqual(line["step"], record["step"])
            self.assertEqual(line["slug"], record["slug"])
        self.assertTrue(all("state" in r for r in history if r.get("slug")))

    def test_default_history_round_trips_through_json(self):
        _, state, ledger = _parent()
        with tempfile.TemporaryDirectory() as root:
            log = os.path.join(root, "log.jsonl")
            history = run_campaign(state, ledger, 2, steps=2,
                                   support_search=SEARCH, staged=True,
                                   staged_depths=(200,), log_path=log)
            with open(log) as handle:
                lines = [json.loads(line) for line in handle]
        self.assertTrue(any(r.get("slug") for r in history))
        text = json.dumps(history)
        self.assertEqual(json.loads(text), lines)


class CampaignExampleTests(unittest.TestCase):
    """The end-to-end example runs on the maintained path."""

    def _load(self):
        sys.path.insert(0, EXPERIMENTS)
        self.addCleanup(sys.path.remove, EXPERIMENTS)
        import campaign_with_gate
        return campaign_with_gate

    def test_ungated_run_stages_what_it_logs(self):
        example = self._load()
        with tempfile.TemporaryDirectory() as root:
            summary = example.run(FIXTURE, target=2, steps=2,
                                  staged_depths=(200,), staging=root,
                                  date="2026-11-28", out=io.StringIO())
            with open(summary["log"]) as handle:
                logged = [json.loads(line) for line in handle]
            files = sorted(name for name in os.listdir(root)
                           if name.endswith(".json"))
        self.assertEqual([s["slug"] for s in summary["steps"]],
                         [line["slug"] for line in logged])
        staged = [s["staging"]["slug"] for s in summary["steps"]
                  if s.get("staging", {}).get("written")]
        self.assertTrue(staged)
        self.assertEqual(files, sorted(slug + ".json" for slug in staged))

    def test_gated_run_goes_through_coordination(self):
        example = self._load()
        with tempfile.TemporaryDirectory() as checkout:
            kit = os.path.join(checkout, "research", "kit")
            os.makedirs(kit)
            os.makedirs(os.path.join(checkout, "verify"))
            with open(os.path.join(kit, "coordination.py"), "w") as handle:
                handle.write(textwrap.dedent("""
                    import json, os
                    GATED = []
                    class PreflightFailure(RuntimeError):
                        pass
                    class VerdictCache:
                        def __init__(self, root=None):
                            self.root = root
                    def staging_dir(rid=None, *, root=None, create=True):
                        path = os.path.join(root, "run")
                        os.makedirs(path, exist_ok=True)
                        return path
                    def unique_path(path, doc=None):
                        return path
                    def gate_and_record(path, *, cache=None, **kwargs):
                        GATED.append((path, cache.root))
                        out = path[:-5] + ".verdict.json"
                        with open(out, "w") as fh:
                            json.dump({"passed": True}, fh)
                        return {"passed": True}, out
                """))
            sys.modules.pop("coordination", None)
            self.addCleanup(sys.modules.pop, "coordination", None)
            staging = os.path.join(checkout, "stage")
            summary = example.run(FIXTURE, target=2, steps=2,
                                  staged_depths=(200,), staging=staging,
                                  qldpc_challenge=checkout,
                                  date="2026-11-28", out=io.StringIO())
            import coordination
            self.assertEqual(len(coordination.GATED),
                             sum(1 for s in summary["steps"]
                                 if s.get("exported")))
            for path, cache_root in coordination.GATED:
                self.assertTrue(path.startswith(staging))
                self.assertEqual(cache_root,
                                 os.path.join(staging, ".verdicts"))
            self.assertTrue(all(s["gate"]["passed"] for s in summary["steps"]
                                if "gate" in s))


if __name__ == "__main__":
    unittest.main()
