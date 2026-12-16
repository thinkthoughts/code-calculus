# RLT-CALCULUS-001 — Independent correspondence audit of the CSS transformation calculus

**Status:** ROADMAP / NOT_RUN (December 15, 2026)  
**Fork:** https://github.com/thinkthoughts/code-calculus  
**Pinned baseline:** `e6140ec80af6e9e8d1e2f9c2b447ce73917596c8` (fork `main`)  
**Work branch (proposed):** `rlt-calculus-001`  
**Research focus:** Lean soundness and executable judgment preservation

## Question and boundaries

Can we independently reproduce the specified behavior, prove selected mathematical relationships where feasible, and establish a faithful correspondence from upstream claims to pinned executable evidence?

**Scope caution:** Gates 0–7 ratified is a governance statement, not a full machine proof. Lean is partial. Keep `false`, `no derivation`, `unavailable`, and `not yet defined` distinct; do not promote a hand proof or audit to machine proof.

## Upstream entry points

- [`README.md`](https://github.com/thinkthoughts/code-calculus/tree/main/README.md)
- [`spec/GATES.md`](https://github.com/thinkthoughts/code-calculus/tree/main/spec/GATES.md)
- [`spec/OBLIGATIONS.md`](https://github.com/thinkthoughts/code-calculus/tree/main/spec/OBLIGATIONS.md)
- [`spec/OPERATIONAL_SEMANTICS.md`](https://github.com/thinkthoughts/code-calculus/tree/main/spec/OPERATIONAL_SEMANTICS.md)
- [`AXIOMS.md`](https://github.com/thinkthoughts/code-calculus/tree/main/AXIOMS.md)
- [`lean/CodeCalculus/AxiomAudit.lean`](https://github.com/thinkthoughts/code-calculus/tree/main/lean/CodeCalculus/AxiomAudit.lean)

## Milestones

### RLT-CALCULUS-001-001A

Pin the source, toolchains, Lean project and Python runner; replay targeted baseline; inventory each theorem, formal claim, open obligation and known limit.

**Gate:** record exact commands, inputs, outputs and verdicts; proceed to the next phase only with its limitations explicitly documented.

### RLT-CALCULUS-001-001B

Independently specify finite CSS state and selected transformations, starting with direct sum, deletion, addition and composition; define explicit premises and postconditions.

**Gate:** record exact commands, inputs, outputs and verdicts; proceed to the next phase only with its limitations explicitly documented.

### RLT-CALCULUS-001-001C

Replay relevant Lean developments, audit actual axioms, and compare the proved statements against the hand derivations and operational-semantics definitions. Recheck the meaning of `used` and state equality.

**Gate:** record exact commands, inputs, outputs and verdicts; proceed to the next phase only with its limitations explicitly documented.

### RLT-CALCULUS-001-001D

Generate accepted/rejected/missing-derivation cases and compare the executable consumer with the mathematical judgments; include cases where distance bounds are expressly unavailable.

**Gate:** record exact commands, inputs, outputs and verdicts; proceed to the next phase only with its limitations explicitly documented.

### RLT-CALCULUS-001-001E

Publish exact reproduction commands, proof/claim correspondence, disagreements, and limitations; propose a minimal upstream fix only if evidence supports it.

**Gate:** record exact commands, inputs, outputs and verdicts; proceed to the next phase only with its limitations explicitly documented.

## RLT evidence and verdict contract

The four records are: **convention** (the language, model and assumptions), **written expression** (exact artifact under inspection), **proved relationship** (formal or independently established result and its scope), and **physical record** (execution logs, inputs, outputs, manifests and hashes). A successful runtime is not a proof of the mathematical claim. Every result records the input hash, source SHA, toolchain, command, expected outcome, observed outcome, kernel/validator and reviewer independence.

Use **PASS**, **FAIL**, **BLOCKED**, **INCONCLUSIVE**, **NOT_RUN**. Separately track upstream acceptance, independent reproducibility, and proof status. No completed RLT tests or proofs are asserted by this roadmap.

## Research artifact layout (planned)

```text
research/rlt-calculus-001/
  README.md
  manifest.json
  input-hashes.txt
  oracle/
  lean/
  fixtures/
  logs/
  results.jsonl
  SHA256SUMS
  REPORT.md
```

At minimum REPORT.md will give the pinned source and versions, verdict rules, per-kernel/replay counts, and an unchanged list of disagreements. Publish failed or blocked checks as findings, not omissions.

## Attribution and upstream practice

Upstream research and software remain credited to their respective maintainers and contributors. Develop independent RLT artifacts in a dedicated branch; do not alter upstream-derived semantics while establishing the baseline. No upstream issue, PR, or public claim of a defect is warranted by this roadmap alone.


## First concrete task

Freeze and replay milestone 001A, then prepare a bounded sample for independent comparison. The roadmap is not evidence that these actions have already been executed.
