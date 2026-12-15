# Roadmap

**Role:** non-normative design note. This document indexes every operation,
constructor, and judgment extension on the calculus's admission ladder
([`spec/CLAIMS.md`](../spec/CLAIMS.md) §1), showing what is already admitted,
what is staged as a candidate, and what is deferred. Where this note and
[`spec/`](../spec/) disagree, `spec/` wins.

---

## The admission ladder

Restated from [`spec/CLAIMS.md`](../spec/CLAIMS.md) §1:

```text
taxonomy-only → syntax-candidate → transition-defined → state-sound
  → contract-stated → contract-proved → mechanized
```

A candidate or planned transition is not an admitted calculus rule until it
lands in [`spec/`](../spec/).

---

## 1. The kernel (rung 6 — `contract-proved`)

All five kernel operations are at rung 6 (`contract-proved`), backed by typed
transitions, complete applicability premises, exact state/context updates,
conditional carry cells, and hand derivations in
[`spec/OPERATIONAL_SEMANTICS.md`](../spec/OPERATIONAL_SEMANTICS.md) §4
(including quotient-level logical-sector exact sequences in §4.39 and
`stdCSS-3` re-discharge records in §4.40).

| Operation | Rung | Transition & applicability | State/context update & carry cells | Derivations |
| --- | --- | --- | --- | --- |
| `C-SKIP` | 6 — `contract-proved` | `m ::= skip`; no premises ([`spec/OPERATIONAL_SEMANTICS.md`](../spec/OPERATIONAL_SEMANTICS.md) §1–§2) | Identity on $Q$, display, and `used`; all carry cells unconditional identity ([`spec/JUDGMENT_LAYER.md`](../spec/JUDGMENT_LAYER.md) §2, §2b, §2d.5, §2h) | §4.6–§4.8, §4.11, §4.13, §4.21–§4.22, §4.37, §4.40 |
| `C-DIRECT-SUM` | 6 — `contract-proved` | `e ::= e₁ ⊕ e₂`; $Q_A \cap Q_B = \varnothing$, $\mathsf{used}_A \cap \mathsf{used}_B = \varnothing$ (§2) | Disjoint union of $Q$, display, `used` (no mint); exact `min` distance & structural cells; conditional honest merged layout for $r$ (§2d.3, §2d.5) and `OBL-FRAME-LAW` (§4.9) | §4.4, §4.7–§4.9, §4.11, §4.13, §4.21–§4.22, §4.37, §4.39, §4.40 |
| `C-DELETE-CHECK` | 6 — `contract-proved` | `m ::= delete_r`; `DisplayedGenerator` + `Independent` (§2) | Removes $r$, retires ID in `used`; non-increase upper bound `[proved]`, unpriced exact `unavailable`; conditional full-distance price $d' = \min(d, w_{\mathrm{del}}, w_{\mathrm{exp}})$ (§2a–§2c) | §4.1, §4.5, §4.7–§4.11, §4.13, §4.15–§4.19, §4.21–§4.22, §4.37, §4.39, §4.40 |
| `C-ADD-CHECK` | 6 — `contract-proved` | `m ::= addStab_r`; $\mathrm{supp}(r) \subseteq Q$ (`W22`), opposite-sector commutation, same-sector independence, H-4 capacity (§2) | Appends $r$ with canonical mint in `used`; nondecrease lower bound `[proved]`, exact `unavailable` (2026-12-11); three conditional cells (§2a–§2c): strict improvement, sector-aware gauging, direct-sum extinction | §4.2–§4.3, §4.7–§4.11, §4.13, §4.16–§4.19, §4.21–§4.22, §4.37, §4.39, §4.40 |
| `C-SEQUENCE` | 6 — `contract-proved` | `m ::= m₁ ; m₂`; left-to-right composition of premises (`W10`, §1–§2) | Intermediate state feeds $m_2$; structural persistence & single-polarity composition `[proved]` (§4.11; `W13` `unavailable`); conditional step-wise interval composition (`OBL-PRICED-INTERVAL-SOUNDNESS`, §4.13) | §4.6–§4.8, §4.10–§4.11, §4.13, §4.15, §4.17, §4.21–§4.23, §4.37, §4.40 |

Rung 6 records hand-derivation evidence (`proved`). Full machine-checked
soundness (rung 7 — `mechanized`) remains open; Gate 7 is ratified for
`stdCSS-3` (2026-11-26, [`spec/GATES.md`](../spec/GATES.md)).

---

## 2. Admitted extensions and expression constructors

### Conditional CSS extensions and `P-REBASE`

These operations have defined transitions and conditional carry cells in
[`spec/JUDGMENT_LAYER.md`](../spec/JUDGMENT_LAYER.md) §2f (with `E-GRAFT` at
§2a–§2c). Each carries only when the consumer supplies the stated hypotheses;
otherwise distance cells remain `unavailable` or `not yet defined`. Interval
transformer soundness under these hypotheses (`OBL-GATE6-CSS-EXTENSIONS`) is
discharged by hand derivation in §4.32 and mechanized conditionally in
[`lean/CodeCalculus/Gate6Soundness.lean`](../lean/CodeCalculus/Gate6Soundness.lean).
By the 2026-12-02 ladder audit, every admitted operation below rung 6 other
than `E-GLUE` is at rung 4 (`state-sound`).

| Entry | Rung | Notes |
| --- | --- | --- |
| `E-GLUE` | 5 — `contract-stated` | Binary-only expression constructor `glue(e₁, e₂; seams)` ([`spec/TERM_LANGUAGE.md`](../spec/TERM_LANGUAGE.md) §1–§2). Both witness fields are defined ([`spec/STATE_MODEL.md`](../spec/STATE_MODEL.md) §1a; [`WitnessFields.lean`](../lean/CodeCalculus/WitnessFields.lean)). Algebraic extraction, `AdmissibleSeam` $\to$ `glueField` equality, and the closure of the `glueLedger` Z upper endpoint by a witness validated in the glued child are mechanized across `ExactGlue*.lean`, `LogicalWitness.lean`, `AdmissibleSeamFamily.lean`, `Gate6Exact.lean`, and `GlueExtraction.lean`; the remaining geometric step (planar move words $\to$ `AdmissibleSeam`) is recorded in [`ADMISSIBLE_SEAM_FAMILY.md`](ADMISSIBLE_SEAM_FAMILY.md). |
| `E-GRAFT` | 6 — `contract-proved` (2026-12-02, for its proved properties) | Conditional construction extension; exact post-graft full distance stays `open`/`unavailable` without a supplied price; `OBL-GRAFT-TRANSITION-SOUNDNESS`, `OBL-PRICED-INTERVAL-SOUNDNESS`, and `OBL-PRICED-INPUT-SEMANTICS` discharged by hand derivation (§4.12–§4.14). |
| `E-PEEL`, `E-PUNCTURE` | 4 — `state-sound` | Typed transitions and carry/refutation derivations in [`spec/OPERATIONAL_SEMANTICS.md`](../spec/OPERATIONAL_SEMANTICS.md) §4.28–§4.29; exact peel relations mechanized in [`ExactPeel.lean`](../lean/CodeCalculus/ExactPeel.lean). |
| `E-EXTEND` | 4 — `state-sound` | Patch growth / breeding (§4.30), with conditional `extend_distance_loss` cell (`OBL-EXTEND-DISTANCE-LOSS`). |
| `E-LOCAL-HADAMARD` | 4 — `state-sound` | Sector swap on $T = Q$ and split-subset $\varnothing \subsetneq T \subsetneq Q$ under the splitting guard (§4.27); involution, conjugation, and split-subset distance laws mechanized in [`DualityAdjunction.lean`](../lean/CodeCalculus/DualityAdjunction.lean) and [`SplitHadamard.lean`](../lean/CodeCalculus/SplitHadamard.lean). |
| `E-SPLIT` | 4 — `state-sound` | Separating deletion `split(Q_A; R)` derived over `C-DELETE-CHECK` and `C-SEQUENCE` (§4.48; conditional block-interval cell; [`SplitCommand.lean`](../lean/CodeCalculus/SplitCommand.lean)). Two-state projection is refused. |
| `C-COLUMN-CNOT` | 4 — `state-sound` | Invertible CSS-preserving column map `cnotSwap(U)` (§4.42; [`ColumnCnot.lean`](../lean/CodeCalculus/ColumnCnot.lean)). |
| `P-RELABEL` | 4 — `state-sound` | Qubit relabeling as the command `relabel(σ)` (admitted 2026-11-27; [`spec/OPERATIONAL_SEMANTICS.md`](../spec/OPERATIONAL_SEMANTICS.md) §4.56, exact carry in [`spec/JUDGMENT_LAYER.md`](../spec/JUDGMENT_LAYER.md) §2n); `OBL-PRESENTATION-CONJUGATION` discharged on its stated scope as a law about commands ([`Relabel.lean`](../lean/CodeCalculus/Relabel.lean)). |
| `E-DECOUPLE` | 4 — `state-sound` | Certificate-checked translation-invariant decoupling `decouple(L; q; A; γ; T_X, T_Z)` (admitted 2026-11-27; [`spec/TAXONOMY.md`](../spec/TAXONOMY.md) §2.19, [`spec/OPERATIONAL_SEMANTICS.md`](../spec/OPERATIONAL_SEMANTICS.md) §4.57, [`spec/JUDGMENT_LAYER.md`](../spec/JUDGMENT_LAYER.md) §2m), derived over `E-EXTEND` and `C-COLUMN-CNOT`; the source paper's criterion is not an input. |
| `P-REBASE` | 4 — `state-sound` | Presentation rebasing `rebase(τ; M)` (§4.26, discharging `OBL-REBASE-GENERATION`); rank preservation mechanized in [`RebaseRankSector.lean`](../lean/CodeCalculus/RebaseRankSector.lean). |

### Expression constructors (rung 4 — `state-sound`)

All 23 expression constructors below are admitted (rung 3) and, by the
2026-12-02 ladder audit, promoted to rung 4 (`state-sound`), with productions in
[`spec/TERM_LANGUAGE.md`](../spec/TERM_LANGUAGE.md) §1–§2, cards in
[`spec/OPERATIONAL_SEMANTICS.md`](../spec/OPERATIONAL_SEMANTICS.md) §2, and
default distance intervals $[0, +\infty)$ per
[`spec/JUDGMENT_LAYER.md`](../spec/JUDGMENT_LAYER.md) §2g (with conditional
distance cells and witness lifting at §2g.1; no automatic unconditional
distance lower-bound rules):

- **`stdCSS-3` construction family:** `L-HGP`, `L-LIFTED` (finite abelian,
  nonabelian, and subgroup coset inputs $\mathrm{lift}_{G;H}(A, B)$),
  `L-GROUP-ALGEBRA` (finite abelian and nonabelian groups), `A-CONCAT` (CSS
  factors only; symplectic inner inputs refused), `L-BALANCED` (abelian and
  nonabelian groups), `L-TANNER`, `L-TILE`, `A-PRODUCT` (CSS tensor product),
  `A-DOUBLE` (two-sheet cover), `L-NESTED-CSS`, `L-MAPPING-CONE`,
  `L-PAIR-PARTITION`, and `PP-SCALE`
  ([`spec/OPERATIONAL_SEMANTICS.md`](../spec/OPERATIONAL_SEMANTICS.md)
  §4.34–§4.36, §4.41, §4.44–§4.47, §4.49; consumer support in
  [`machine/constructors.py`](../machine/constructors.py); Lean well-formedness
  and rank bookkeeping in [`lean/CodeCalculus/`](../lean/CodeCalculus/) and
  [`AXIOMS.md`](../AXIOMS.md)).
- **Nullary and interface constructors:** `L-EMPTY`, `L-FREE`, `A-PULLBACK`,
  and `A-PUSHOUT` ([`spec/OPERATIONAL_SEMANTICS.md`](../spec/OPERATIONAL_SEMANTICS.md)
  §4.43; [`NULLARY_AND_INTERFACE_CONSTRUCTORS.md`](NULLARY_AND_INTERFACE_CONSTRUCTORS.md)).
- **Admitted 2026-11-27:** `L-BRUHAT`, `L-MONOMIAL`, `L-BOOTSTRAP`
  (§4.50–§4.52), `L-SHEAF` (§4.54), `L-CLIFFORD-IMAGE` (§4.55), and the
  CSS-preserving instance of `A-QUOTIENT`, `quotient(e; α)` (§4.58), none with a
  distance rule ([`spec/OPERATIONAL_SEMANTICS.md`](../spec/OPERATIONAL_SEMANTICS.md)).

### Gate-realization and family-level judgment rows

- **Gate-realization rows ([`GATE_REALIZATION_ROWS.md`](GATE_REALIZATION_ROWS.md)):**
  Codespace preservation $\mathsf{preserves}_U(C)$ on CSS displays (with its
  any-angle `C-ADD-CHECK` cell for rational angles $\theta_j \in \pi\mathbb{Q}$),
  the equal-syndrome generator weight floor $\omega(C) \ge \lceil d(C)/2 \rceil$
  (carried by weakening as $\lceil L_d / 2 \rceil$), and the frame-reading
  predicates $\mathsf{preserves}_U(C \mid F)$, $\mathsf{phase}_U(C \mid F) = z$,
  $\mathsf{image}_U(C; e) \equiv P$, and $\mathsf{addresses}_U(C; F, A)$ (Rows
  C–F, reading the logical-witness field as a supplied frame) are admitted in
  [`spec/JUDGMENT_LAYER.md`](../spec/JUDGMENT_LAYER.md) §2, §2h, and §7.1–§7.4
  and derived in §4.37. Because CSS displays determine the phase $(-i)^m$ of
  any product of $X$- and $Z$-rows sharing $m$ qubits, phase-insensitivity of
  the CSS state model does not block CSS gate-preservation checks.
- **Conditional family-level level-map transport:** Yuan's one-shot
  hollowed-tensor level map is recorded in
  [`spec/JUDGMENT_LAYER.md`](../spec/JUDGMENT_LAYER.md) §2j ($k' = k$
  conditional on Lemma 118, $n$ inflation beyond $m \cdot n$ per tower level,
  and an upper ceiling on region-graph failure probability), with amplified
  distance lower bounds remaining `unavailable`.

---

## 3. Deferred and candidate work

### Deferred CSS-layer operations (rung 1 — `taxonomy-only`)

None. `P-RELABEL` and `A-QUOTIENT` were the two entries of this table; both
were admitted on 2026-11-27 (§2 above). `A-QUOTIENT` is admitted for its
CSS-preserving instance only; the conditional monomial-quotient transfer-theorem
slot of [`spec/JUDGMENT_LAYER.md`](../spec/JUDGMENT_LAYER.md) §2i is unchanged.

### Extended-state (non-CSS) layer and line `stdStab-1`

The extended-state layer requires a two-sorted state model (general stabilizer
codes presented by symplectic check matrices alongside CSS codes). The
2026-11-18 refusal still holds for `stdCSS`, whose state model stays
`C = (Q, X, Z, pres, used)`. On 2026-12-11 the maintainer admitted the
two-sorted model as the separate line `stdStab-1`: a signless stabilizer sort
([`spec/STATE_MODEL.md`](../spec/STATE_MODEL.md) §7), the embedding relation
from `stdCSS-3` ([`spec/VERSIONING.md`](../spec/VERSIONING.md) §4.3), and
`X-SYMPLECTIC-DOUBLE` and `X-SYMPLECTIC-HALVE` at `state-sound`
([`spec/CLAIMS.md`](../spec/CLAIMS.md)), with Lean evidence in
[`StabilizerSort.lean`](../lean/CodeCalculus/StabilizerSort.lean),
[`StabilizerSigns.lean`](../lean/CodeCalculus/StabilizerSigns.lean), and
[`SymplecticHalving.lean`](../lean/CodeCalculus/SymplecticHalving.lean). What
the line owed above `state-sound`, `OBL-STDSTAB-1-CONTRACT`
([`spec/OBLIGATIONS.md`](../spec/OBLIGATIONS.md)), is `proved` since
2026-12-13: the Pauli-model bridge is derived in the finite operator model
([`spec/OPERATIONAL_SEMANTICS.md`](../spec/OPERATIONAL_SEMANTICS.md)
§4.101.1), and on the §4.101.2 audit both symplectic moves are at
`contract-proved`. The stabilizer-sort kernel commands (skip, delete, add,
direct sum) are admitted, with Pauli-distance and weight cells. The consumer
model in [`machine/symplectic_calculus.py`](../machine/symplectic_calculus.py),
with its Pauli-distance ledger and conformance harness, is now a derived
transcription of the cards, and its interval rules stand in
[`spec/JUDGMENT_LAYER.md`](../spec/JUDGMENT_LAYER.md) §2o.

| Entry | Role and promotion prerequisite |
| --- | --- |
| `X-SYMPLECTIC-DOUBLE` | Admitted on `stdStab-1` (`contract-proved` since 2026-12-13). General stabilizer $\to$ CSS ($n'=2n$, $k'=2k$, $d \le d' \le 2d$). |
| `X-SYMPLECTIC-HALVE` | Admitted on `stdStab-1` (`contract-proved` since 2026-12-13). CSS $\to$ general stabilizer via fixed-point-free involution $\pi$ with $\pi(S_X) = S_Z$ ($n'=n/2$, $k'=k/2$, $\lceil d/2\rceil \le d' \le d$). |
| `X-LOCAL-CLIFFORD` | General local Clifford conjugation (CSS-preserving single-qubit instance is `E-LOCAL-HADAMARD`). Stays `taxonomy-only`. |
| `X-DRESSED-QUOTIENT` | Commuting-projector dressed quotient from higher-form/cup-polynomial backgrounds. Its output is a state of neither sort of `stdStab-1`, so it needs a third sort (2026-12-11). |
| `X-SUBSYSTEM`, `X-GAUGE-FIX` | Subsystem and gauge-fixing extensions. |
| `X-WEIGHT-REDUCTION` | 3-local subsystem weight reduction via layer codes. |
| `X-EAQLRC` | Entanglement-assisted CSS-like constructor: two classical codes (dual-containment dropped) plus $c = \mathrm{rank}(H_X H_Z^T)$ ebits with noiseless receiver halves $B$, giving extended rows that are CSS on $Q \sqcup B$ ([`spec/TAXONOMY.md`](../spec/TAXONOMY.md) §4.9). Stays at rung 1 (2026-11-26): the non-CSS stabilizer sort is not its blocker; it waits on a subset-relative distance and locality property (counted on $Q$ only) and a typed noiseless-register designation. Both were written out and are not pursued (2026-12-09): nothing in the calculus produces such a state, and they have no use for code discovery. |
| Two-sorted state model | Admitted as line `stdStab-1` (2026-12-11): I1–I5 read for the CSS sort, J1–J5 for the stabilizer sort; sector distances ($d_X, d_Z$) are CSS-sort only, Pauli distance $d$ on the stabilizer sort. |

### Other candidate constructions and judgment extensions

These candidates are tracked in design notes and consumer experiments; none is
admitted to [`spec/`](../spec/) without a formal promotion decision:

| Candidate | Summary & current status |
| --- | --- |
| **Mapping-cone constructor** | Formulated and audited in [`MAPPING_CONE_CONSTRUCTOR.md`](MAPPING_CONE_CONSTRUCTOR.md) with consumer prototype in [`machine/experiments/mapping_cone.py`](../machine/experiments/mapping_cone.py). Needs resolution of distance-formula hypotheses and `L-` placement. |
| **Decoupling of translation-invariant CSS codes** | Formulated in [`DECOUPLING_CONSTRUCTOR.md`](DECOUPLING_CONSTRUCTOR.md) as a certificate-checked SUM/SWAP circuit relation with prototype in [`machine/experiments/translation_invariant_decoupling.py`](../machine/experiments/translation_invariant_decoupling.py). Admitted 2026-11-27 as the command `E-DECOUPLE` (§2 above), not as a constructor; the torus is read from the argument, so the state model is unchanged. |
| **Multi-band patch count** | Construction metadata prototype in [`machine/experiments/multi_band_patch_count.py`](../machine/experiments/multi_band_patch_count.py); physical check-structure reconstruction from geometry remains open. |
| **Positive composition criteria & insufficiency** | Baseline seam certificate and no-go obstruction are in [`spec/JUDGMENT_LAYER.md`](../spec/JUDGMENT_LAYER.md) §2e; richer interface classification and boundary-signature certificates remain candidate extensions. |
| **CNOT-disguised direct sums & depth-one equality** | Conditional presentation-transform judgment candidates; must preserve Hamming-weight non-invariance under general Clifford conjugation. |
| **Hole punch (`E-PUNCTURE` pricing)** | Full hole price remains `unavailable` in [`spec/JUDGMENT_LAYER.md`](../spec/JUDGMENT_LAYER.md) §2f. A per-puncture conditional cell on supplied minima was admitted 2026-11-28 (§2a) and uses no closed form; a geometric hole-price cell waits on acceptance of a strict-interior lower bound. |
| **Graphlike exposure & arbitrary-$k_{\mathrm{in}}$ tower pricing** | Price-provider extensions documented in [`DERIVED_RELATIONS.md`](DERIVED_RELATIONS.md) §2a and §3a; column-weight-three hardness stays out of the graphlike provider. |

### Evaluator and Lean mechanization status

- **Evaluator ([`machine/`](../machine/)):** [`machine/priced_calculus.py`](../machine/priced_calculus.py)
  executes the admitted subset and passes pinned state and judgment conformance
  harnesses in CI. Adding new admitted transitions requires wiring them through
  the evaluator with fixtures.
- **Formalization ([`lean/`](../lean/)):** The Lean 4 development covers the
  presented state, identifier enumeration, presentation equality $\equiv$,
  invariants I1–I5, `EvalExpr`/`Eval`, interval ledger, `Transport.lean`,
  `Gate6Soundness.lean`, `Gate6Exact.lean`, `GlueExtraction.lean`,
  `DualityAdjunction.lean`, and constructor well-formedness/rank theorems.
  The four classical rank axioms are discharged ([`AXIOMS.md`](../AXIOMS.md)).
  Completing full soundness across all extensions remains open.

---

## 4. Promotion and pull rules

- **Promotion rule:** Every roadmap entry must state a concrete promotion
  criterion (typed signature, applicability premises, well-formedness and
  judgment derivations); entries without a concrete criterion are dropped
  rather than parked.
- **Release pull rule:** At each release boundary ([`spec/VERSIONING.md`](../spec/VERSIONING.md)),
  entries whose promotion criteria are now satisfied are reviewed for promotion,
  with accepted changes recorded in [`CHANGELOG.md`](../CHANGELOG.md).
