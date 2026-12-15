# code-calculus

[![Supported By-Unitary Foundation](https://img.shields.io/badge/Supported%20By-Unitary%20Foundation-FFFF00.svg)](https://unitary.foundation)
[![License](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](https://github.com/unitaryfoundation/code-calculus/blob/main/LICENSE)
[![Validation](https://img.shields.io/badge/validation-workflow-lightgrey.svg)](https://github.com/unitaryfoundation/code-calculus/actions/workflows/ci.yml)
[![Contributor Covenant](https://img.shields.io/badge/Contributor%20Covenant-2.1-4baaaa.svg)](https://github.com/unitaryfoundation/code-calculus/blob/main/CODE_OF_CONDUCT.md)

> A formal calculus of transformations on CSS quantum error-correcting codes.

**code-calculus** is a research artifact (Apache 2.0) that treats code
transformations as a typed language rather than as a library of procedures. It
specifies:

- a **state model** for a presented CSS code,
- a **term language** whose closed terms denote transformation sequences,
- a **partial operational semantics** (absence of a derivation is part of the
 semantics, not a failure),
- a **judgment layer** that records, for each property and each transformation,
 whether that property carries, does not carry, is not yet defined, or is
 deliberately withheld (`unavailable`).

Alongside the specification there is an executable consumer
(`machine/priced_calculus.py`) that propagates distance **intervals** through
construction steps and asks for re-measurement only when the current bounds
cannot decide a target. It is evidence about whether the interface is useful; it
does not establish the calculus's soundness theorem.

**Status.** Gates 0–7 are ratified (Gates 2–6 on 2026-11-19; Gate 7 for
`stdCSS-3` on 2026-11-26). The
calculus is intended to be sound and deliberately incomplete. No soundness
claim is machine-proved in full: the named obligations have dated hand
derivations in `spec/OPERATIONAL_SEMANTICS.md` §4, and the Lean development
under `lean/` is partial. See `spec/GATES.md` and `spec/VERSIONING.md`.

---

## What is a CSS code?

A **CSS (Calderbank–Shor–Steane) code** is a quantum error-correcting code
defined by two families of commuting Pauli checks, one **X-type** and one
**Z-type**, acting on a finite set of physical qubits. Its headline parameters
are:

- **n** — number of physical qubits,
- **k** — number of logical qubits (`k = n − rank(X) − rank(Z)`),
- **d** — distance, the minimum weight of a logical operator (and its
 X/Z-sector variants `d_X`, `d_Z`).

The calculus is **phase-insensitive**: it records supports and row spaces, not
stabilizer phases. It also tracks derived, display-relative quantities such as
the maximum stabilizer weight **w**, the interaction radius **r** (relative to a
supplied layout), and Tanner connectivity of the displayed rows. Distance is
never a state field and is never silently recomputed by a transition — see
[Distance is opaque](#distance-is-opaque).

## Why this exists

The aim is not to compute distances. It is to make two things **syntactic
objects that can be checked rather than re-argued**:

1. **which facts survive which transformation** (and which do not), and
2. **what each step is permitted to assume**.

In particular the calculus distinguishes four different kinds of "no": a
proposition can be **false**, **not derivable**, **unavailable** (withheld by
design commitment), or **not yet defined** (outside the current assertion
language). Collapsing these is the usual source of overclaim in code-construction
work, and the calculus refuses to do it.

## A first look

A state is a presented CSS code:

```json
{
 "Q": [0,1,2,3,4,5,6,7,8,9],
 "rows": [
 {"id": "a_1", "sector": "X", "support": [0,4,5,7,8,9]},
 {"id": "a_2", "sector": "X", "support": [0,1,5,6,8,9]},
 {"id": "b_1", "sector": "Z", "support": [0,1,2,3,5,6]}
 ],
 "used": ["a_1", "a_2", "b_1"]
}
```

`Q` is the qubit namespace; `rows` is the displayed generator set (unordered);
`used` is every identifier ever minted on this state. The row spaces `X` and
`Z` are the spans of the displayed rows. See `spec/REPRESENTATION.md`.

A transformation is a term, not a procedure. The grammar has two categories:

```
e ::= S | e₁ ⊕ e₂ | glue(e₁, e₂; u)
 | hgp(H₁, H₂) | lift_G(A, B) | twoblock_G(a, b) | concat(e_O, e_I; B)
 | product(e_A, e_B) | double(e; w, s) | balanced_G(H₁, α₁; H₂, α₂)
 | tanner(n; Λ_X, Λ_Z; ι_X, ι_Z) | tile(τ; α; β) | nested(H_X, H_Z)
 | cone(∂_A, ∂_B, f₁, f₀) | empty | free(Q)
 | pullback(e₁, e₂, e_I; φ₁, φ₂) | pushout(e₁, e₂, e_S; ψ₁, ψ₂)
 | pair_partition(p; B_X, B_Z) | pp_scale(e; P)
 | bruhat(M; w₁, …, w_r; p) | monomial(m; Δ; Γ) | bootstrap(H₁, …, H_p; q, w; sols)
 | sheaf(X, F; i) | clifford(n; b; U; S) | quotient(e; α) | coequalize(e; f, g)
m ::= skip | delete_r | addStab_r | graft(q, τ; [r₁,…])
 | peel(q, τ; r) | puncture_q | extend(Δ; u) | hadamard_T | rebase(τ; M)
 | cnotSwap_U | split(Q_A; R) | relabel_σ | decouple(L; q; A; γ; T_X, T_Z)
 | m₁ ; m₂
```

A **closed construction term** is `m ▷ e`: evaluate the state expression `e`,
then execute command `m`. For example

```
(delete_a ; addStab_b) ▷ S
```

deletes generator `a` and then adds generator `b`. `C-DIRECT-SUM` (`⊕`),
`E-GLUE` (`glue`), and the admitted expression constructors (`L-HGP`,
`L-LIFTED`, `L-GROUP-ALGEBRA`, `A-CONCAT`, `A-PRODUCT`, `A-DOUBLE`,
`L-BALANCED`, `L-TANNER`, `L-TILE`, `L-NESTED-CSS`, `L-MAPPING-CONE`,
`L-EMPTY`, `L-FREE`, `A-PULLBACK`, `A-PUSHOUT`, `L-PAIR-PARTITION`,
`PP-SCALE`, `L-BRUHAT`, `L-MONOMIAL`, `L-BOOTSTRAP`, `L-SHEAF`,
`L-CLIFFORD-IMAGE`, `A-QUOTIENT`) are expression constructors, not commands over
an existing state.

Three outcomes are kept distinct, and the fixture suite keeps them distinct:

- **malformed** — rejected by the grammar or the encoding alone;
- **no derivation** — a well-typed term whose premises do not hold for this
 state (e.g. `delete_a ▷ S` when `a` is not displayed in `S`). This is not
 an error; absence of a derivation is part of the semantics;
- **a result state** — the term evaluates.

## Core concepts

### State

A state is `C = (Q, X, Z, pres, used)`:

| Field | Meaning |
| --- | --- |
| `Q` | finite physical-qubit namespace |
| `X`, `Z` | X- and Z-type row spaces (`X⊥Z`) |
| `pres` | the presentation: displayed generators, identifiers, sector labels |
| `used` | every identifier ever minted (live ∪ retired) |

`used` is **semantic**, not provenance: it participates in state equality and in
the canonical mint. Two states with the same rows but different `used` sets are
different states. Rows are unordered; row order is not identity. See
`spec/STATE_MODEL.md`.

### Operational semantics

The semantics is a **partial big-step relation** `Eval(m, e) = C'`. It is
partial by design: a term with no applicable rule simply has no derivation.
Evaluation contexts (holes) are absent because the relation evaluates closed
terms directly. The rules for the kernel and the in-scope construction moves are
in `spec/OPERATIONAL_SEMANTICS.md` §2.

### Judgment layer

For each property and each transformation, the calculus records one of
**carries**, **does not carry**, **not yet defined**, or **unavailable**, scoped
per evaluation. The carry table for the five kernel primitives:

| Property | `C-SKIP` | `C-DIRECT-SUM` | `C-DELETE-CHECK` | `C-ADD-CHECK` | `C-SEQUENCE` |
| --- | --- | --- | --- | --- | --- |
| `n` | carries, `n'=n` | `n = n_A+n_B` | carries | carries | carries |
| `k` | carries | `k = k_A+k_B` | `k'=k+1` | `k'=k-1` | carries |
| `w` (max weight) | carries | `max(w_A,w_B)` | `≤ w` (exact) | `max(w, wt(r))` | carries |
| Tanner connectivity | carries | always disconnected | can drop | cannot drop | composition |
| `r` (radius) | carries | `max(r_A,r_B)` | `≤ r` (exact) | `max(...)` | composition |
| `d_X`, `d_Z`, `d` | carries | `min` of factors | upper bound `≤`; exact unavailable | lower bound; strict improvement conditional | composition (open) |

`C-DIRECT-SUM` is exact but **terminal for connected codes**: the two blocks
share no qubit, so the Tanner graph is disconnected and no calculus move
reconnects them.

Three claims do not carry unconditionally:

| Claim | Status | Why |
| --- | --- | --- |
| A claim referencing a **deleted generator** | `unavailable` | judgment transport is per-evaluation, not per-state (`W13`) |
| A **row-referencing certificate** through delete→add | `unavailable` | information-losing at the context level, even when the row space is restored |
| **Strict improvement** of distance under addition | `conditional` | carries `d' ≥ d+1` only with a supplied minimum-weight-class enumeration |

Everything outside the table (certificates, interface/metric/logical-witness
judgments, support-sensitive predicates under rebasing, circuit/DEM/realization
predicates) is **not yet defined**. See `spec/JUDGMENT_LAYER.md`.

### Distance is opaque

`d_X`, `d_Z`, `d` are **not** state fields and **not** functions of the row
space. No rule computes an exact distance from a state update; exact distance is
a minimum-weight-codeword problem. Transitions transport only the bounds the
semantics licenses (for example, deletion gives an upper bound; unpriced
deletion resets the lower endpoint to 0). Input witnesses support upper bounds
only. This is a ratified design position (`spec/VOCABULARY.md`, *Opaque
distance term*), not an implementation gap.

### Priced construction moves

Beyond the five kernel primitives, the calculus admits **conditional cells** that
carry only when the consumer supplies a stated hypothesis:

| Move | Carries when | Hypothesis (consumer-supplied) |
| --- | --- | --- |
| `C-DELETE-CHECK` (priced) | exact `d' = min(d, w_del, w_exp)` | minima `w_del`, `w_exp` over promoted/exposed sets |
| `E-GRAFT` | sector-wise bounds | exposure minimum in the non-spliced sector + coverage condition |
| `E-PEEL` (priced) | exact `d_τ' = w_avoid,τ(q)`, `d_σ' = min(d_σ, w_expose,σ(q))` | avoidance and exposure minima `w_avoid`, `w_expose` |
| `E-GLUE` | `d_Z ≥ min(d_Z(A), d_Z(B))` (lower bounds unconditional); the upper half `d_Z ≤ min(…)` only from a minimum-weight factor `Z` representative validated in the glued child | admissible planar seam certificate (admission premise; sets no endpoint) + child-validated factor witness (`spec/JUDGMENT_LAYER.md` §2e) |
| `C-ADD-CHECK` (strict improvement) | `d' ≥ d+1` | exact old `d` + exhaustive minimum-weight-class enumeration |
| `C-ADD-CHECK` (sector gauging) | raised sector lower bound | sector minima `w_X`, `w_Z` |
| `C-ADD-CHECK` (direct-sum extinction) | `d' = d_B` | trusted factor distance `d_B` + structural side conditions |
| `E-GRAFT`, `E-PEEL`, `E-PUNCTURE`, `E-EXTEND`, `E-GLUE`, `P-REBASE`, constructors (radius) | exact radius `r` | honest supplied layout where required (`spec/JUDGMENT_LAYER.md` §2d.5) |
| `A-CONCAT` towers | deletion/exposure price input | tower structure (`machine/tower_prices.py`; separate from the `A-CONCAT` expression constructor) |
| Admitted expression constructors (`L-HGP`, `L-LIFTED`, `L-GROUP-ALGEBRA`, `A-CONCAT`, `L-BALANCED`, `L-TANNER`, `L-TILE`, `A-PRODUCT`, `A-DOUBLE`, `L-NESTED-CSS`, `L-MAPPING-CONE`, `L-EMPTY`, `L-FREE`, `A-PULLBACK`, `A-PUSHOUT`, `L-PAIR-PARTITION`, `PP-SCALE`) | exact `n` and `k`; ledger starts at `[0, +∞)` | sourced lower bounds and child-valid witnesses only (`spec/JUDGMENT_LAYER.md` §2g); conditional lower-bound cells from sourced factor bounds for five of them (`L-HGP`, `L-NESTED-CSS`, `A-CONCAT`, `A-PRODUCT`, `A-DOUBLE`; §2g.1) |

Without the hypothesis the corresponding cell is `unavailable`, not a guess. The
consumer checks that inputs are present and records their evidence reference; it
does **not** establish their truth. See `spec/JUDGMENT_LAYER.md` §2a–§2g.

## What is tracked

The property signature is fixed and small:

- `n`, `k` — dimensions,
- `d_X`, `d_Z`, `d` — distances (opaque; transported as bounds),
- `w` — maximum stabilizer weight (derived, exact, carried),
- `r` — interaction radius relative to a supplied layout (derived, exact,
 carried; a state with no layout has no radius),
- Tanner connectivity of the displayed rows (derived, exact, carried).

Consumer-supplied hypotheses (`w_del`, `w_exp`, `w_X`, `w_Z`, exposure minima,
enumerations, trusted factor distances) are **judgment inputs**, not state
fields: they are not part of state identity, not minted, and not transported by
`used`.

## Status

- **Gates:** Gate 0 (record completeness) and Gate 1 (formal syntax) are
 ratified. Gates 2–6 are ratified (2026-11-19); Gate 7 is ratified for
 `stdCSS-3` (2026-11-26). The extended-state layer stays outside the stopping
 point of `stdCSS`; the two symplectic moves are admitted on the separate line
 `stdStab-1` (2026-12-11). See `spec/GATES.md`.
- **Obligations:** every obligation in scope has a dated hand derivation in
 `spec/OPERATIONAL_SEMANTICS.md` §4; the ledger is `spec/OBLIGATIONS.md`.
 Machine-checked soundness is **not** claimed in full. `OBL-JUDGMENT-SOUNDNESS`
 is `proved` by hand derivation; its Lean form (`judgment_soundness_of_term`,
 `TermSoundness.lean`) derives the evaluation chain from the closed term's
 evaluation, discharges the `k` cells via `ranksFit_of_wf`, and takes
 `MeasureMonotone` (discharged for the exact sector distance in
 `judgment_soundness_exact`, `ExactDistance.lean`) as its single distance
 hypothesis.
- **Mechanization:** `lean/` is partial and certifies only the theorems it
 states (`lean/README.md`, `AXIOMS.md`). The build is green (`0 sorry`) on
 `main`.
- **Scope:** the calculus is deliberately incomplete: `unavailable` is withheld
 by design commitment, and no artifact describes the calculus as aiming at
 completeness. See `spec/GATES.md` §11 and `spec/VERSIONING.md`.

## Repository layout

Four layers. One authority per topic: the same fact is not stated twice.

| Layer | Holds | Authority |
| --- | --- | --- |
| `spec/` | Normative calculus: representation, state model, term language, operational semantics, judgment layer, claims, obligations | Wins every disagreement |
| `machine/` | `state.json`, `semantics.json`, `consumer.json`, executable interval consumer, fixtures | Derived; where it disagrees with prose, prose wins and the transcription is fixed |
| `lean/` | Partial Lean 4 mechanization (`AXIOMS.md` records the accepted Lean assumptions; none remain) | Certifies only the theorems it states |
| root | Framing and process: `README.md`, `AGENTS.md`, `AUTHORITY.md`, `AXIOMS.md`, `CHANGELOG.md`, `CONTRIBUTING.md` | Process only |

`CHANGELOG.md` is the dated record of notable changes across releases. `spec/`
also holds `spec/VOCABULARY.md`, `spec/CLAIMS.md`, `spec/VERSIONING.md`, and
`spec/TAXONOMY.md`.

## Running and reproducing

Python 3.12 or newer.

```sh
python -m pip install -r machine/requirements.txt
sh scripts/lint_docs.sh
python -m pytest -q machine/
python3 machine/fixture_conformance.py
```

Lean (toolchain pinned in `lean/lean-toolchain`):

```sh
cd lean && lake build
```

The pinned qLDPC replay and the full discovery-loop stress battery additionally
need the challenge repository at a pinned commit and its verifier's dependency:

```sh
git clone https://github.com/unitaryfoundation/qldpc-challenge ../qldpc-challenge
cd ../qldpc-challenge && git checkout 9d30c66a43bf7c275196267d369ddab171bfd72f
cd ../code-calculus && python -m pip install numpy==2.3.5
python3 machine/experiments/pinned_challenge_replay.py ../qldpc-challenge
python3 machine/experiments/stress_campaign.py --challenge-root ../qldpc-challenge
```

## Challenge entries: CSS only

`qldpc-challenge` has two entry types, named by `code_type`; an absent
`code_type` means `CSS`.

| Entry type | Check lists | Parent in this calculus |
| --- | --- | --- |
| `CSS` | `checks.X` and `checks.Z`, no `checks.S` | yes, when it ingests ([`spec/REPRESENTATION.md`](spec/REPRESENTATION.md) §9.2) |
| `stabilizer` | `checks.S`, no `checks.X` or `checks.Z` | no; a stabilizer-sort search seed (below) |

To `CodeState.from_challenge` and to the filter below, any other `code_type`,
or check lists that do not match the type, is **malformed**. `ingest` follows
[`spec/REPRESENTATION.md`](spec/REPRESENTATION.md) §9, which does not read
`code_type`; sort entries with the filter before ingesting them.

**Stabilizer entries are outside the CSS state model.**
`CodeState.from_challenge` and `ingest` report them as malformed, and no
interval ledger is built from their Pauli distance (`distance.P`). This says
nothing about the code itself.

The one route from a stabilizer code to a CSS parent is `L-CLIFFORD-IMAGE`
([`spec/OPERATIONAL_SEMANTICS.md`](spec/OPERATIONAL_SEMANTICS.md) §4.55): the
caller writes the `checks.S` generators as Pauli strings and declares the block
size and block Cliffords. Nothing searches for them. The result is the CSS image
under its own check display, and no distance claim of the entry is carried to
it. The board requires a code that is CSS after single-qubit Cliffords to be
submitted as `CSS`, so an accepted `stabilizer` entry would need larger blocks,
and may have none. The model in `machine/symplectic_calculus.py` is not
normative and is not a second route.

**Stabilizer-sort search (line `stdStab-1`).** The frontier search can seed
a campaign with stabilizer entries (`SymplecticState.from_challenge`, whose
ledger's upper endpoint is the entry's validated Pauli witness and whose lower
endpoint is 0) and with CSS parents crossed by `X-SYMPLECTIC-HALVE`
([`machine/README.md`](machine/README.md)). This is search control on the
admitted stabilizer sort, not ingestion into the CSS state model above. Its
board route is **direct**: a stabilizer-sort find is checked by the challenge's
verifier as a `code_type: "stabilizer"` entry (`checks.S`, one Pauli-weight
witness `distance.P`) against the stabilizer leaderboard, and a find that
`X-SYMPLECTIC-DOUBLE` returns to the CSS sort is checked as a `CSS` entry
against the CSS one. A code that is CSS after single-qubit Cliffords belongs
on the CSS board; the verifier rejects it as a stabilizer entry, and the
search records that as `rejected`. A direct stabilizer submission is for codes
with no such image.

To sort a challenge checkout into CSS parents, stabilizer entries, and refused
documents:

```sh
python3 machine/challenge_entries.py ../qldpc-challenge/codes
python3 machine/challenge_entries.py ../qldpc-challenge/codes --list css
```

A stabilizer entry is classified by its type, its check keys, and `checks.S`
being a list; its rows are not validated. Every CSS entry is ingested, so a full
board takes a few minutes.

## Where to read next (humans)

- **Start with the calculus:** `spec/REPRESENTATION.md` (how a code is written
 down) → `spec/STATE_MODEL.md` → `spec/TERM_LANGUAGE.md` →
 `spec/OPERATIONAL_SEMANTICS.md` → `spec/JUDGMENT_LAYER.md`.
- **Then reference:** `spec/CLAIMS.md` (admission schema and evidence
 vocabulary), `spec/OBLIGATIONS.md` (the obligation ledger),
 `spec/GATES.md` (proof gates and non-goals), `spec/TAXONOMY.md` (operation
 inventory), `spec/VERSIONING.md`.
- **The consumer:** `machine/README.md` and `machine/priced_calculus.py`.
- **The mechanization:** `lean/README.md` and `AXIOMS.md`.
- **Gates and non-goals:** `spec/GATES.md` and `spec/VERSIONING.md`.

Agents should read `AGENTS.md` first (read order, hard rules, validation).

## Non-goals

No complete move set, no target family, no judgment-completeness theorem, no
inferability claim, no unconditional exact deletion distance, no circuit realizations, no
DEM-level distance equality, no software code generator beyond the admitted
consumer, and no load-bearing category theory. The executable consumer is a
discovery aid whose hypotheses remain explicit and whose traces do not prove
soundness. See `spec/VERSIONING.md`.

## Provenance

Seeded from an earlier proposal draft; this copy is the living document. The
formal-design packages FD0–FD7 are closed, and their artifacts are superseded by
`spec/`. Where a conditional cell cites an external theorem or a companion
derivation, the reproduced derivation in `spec/OPERATIONAL_SEMANTICS.md` §4 is
the authoritative statement in this repository, so the normative content of
`spec/` is self-contained.

## Contributing

See `CONTRIBUTING.md` for the contribution process and `CODE_OF_CONDUCT.md` for
community standards. Mathematical claims (a theorem that does not hold, a
derivation error) are reported as normal issues, not security issues — see
`SECURITY.md`. Decisions belong in pull requests or `CHANGELOG.md`, not
amended into the artifact they concern.

## Citation

If you use code-calculus in your work, please cite the repository:

```bibtex
@software{rennela2026codecalculus,
 title = {code-calculus: A formal calculus of transformations on CSS quantum error-correcting codes},
 author = {Mathys Rennela},
 year = {2026},
 version = {0.4.0},
 publisher = {Unitary Foundation},
 url = {https://github.com/unitaryfoundation/code-calculus},
 license = {Apache-2.0}
}
```

A manuscript describing the calculus is in preparation; once it is available,
this citation will be updated to point to it.

## AI Acknowledgement

We used generative AI tools during parts of the research, software-development,
and writing workflow for this project. These tools assisted with code generation
and review, implementation analysis, documentation editing, and checks of
selected derivations or arguments. All substantive design, validation, and
release decisions were made by the human contributors.

## Funding

This work was supported by the Unitary Foundation.

## License

Apache 2.0 — see `LICENSE`.