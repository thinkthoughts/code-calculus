# Proof-Obligation Ledger

## Evidence

**Evidence lives with its obligation, not in a separate worked-examples file.**
An obligation that records *what is claimed* but not *what was worked out* cannot
be assessed, and the worked cases were doing that work from 584 lines away.

**Evidence is never proof.** Agreement between an example and a rule is evidence,
never confirmation (`AGENTS.md`, *Hard rules*). Every entry below is an
worked case: it *falsifies* the design or it does not.

**The instances are in [`machine/fixtures/mvp_fixtures.json`](../machine/fixtures/mvp_fixtures.json).**
That file defines two sets: the **acceptance surface is `W0`–`W16`**
(`acceptance_surface: true`) and the **supplementary probes are `W21`–`W28`**
(`acceptance_surface: false`, executed but not part of that surface). Every count
below and elsewhere in the repository cites those two sets rather than
restating a number. The JSON is what an evaluator reads.

Later-layer probes `W17`–`W20` are recorded in the fixture file.

| Evidence | Establishes | For |
| --- | --- | --- |
| `W7` | delete-then-add on $r$ with $s$ in the surviving span restores the row space but is **not** a state identity: $A_3\not\equiv A$, and `used` grows | `OBL-ROW-REPLACEMENT-FACTOR` |
| `W7` | a row-referencing certificate is invalidated at the deletion step although the final code equals the original — **information-losing at the context level** | `OBL-ROW-REPLACEMENT-FACTOR` |
| `W8` | one order applies and the other does not: **the moves do not permute**. Conditional permutation cannot be claimed | `OBL-CROSS-SECTOR-PERMUTATION` |
| `W13` | a claim referring to a deleted generator does not transport; distance values are true of the state but **deliberately underivable** | `OBL-JUDGMENT-TRANSPORT` |
| `W14` | direct-sum distance law holds, with the equality level corrected to **literal** $\equiv$ — the defect that survived six days and two red-team dispositions | `OBL-DIRECT-SUM-LAWS` |
| `W21` | an implementation checking only **qubit** disjointness is insufficient; `used` sets must also be disjoint | `OBL-FRAME-LAW` |
| `W22` | an implementation reading the `C-ADD-CHECK` commutation premise as a bare dot product is insufficient; complements are taken inside $\mathbb{F}_2^Q$, so $\mathrm{supp}(r)\subseteq Q$ is required | `OBL-WELL-FORMEDNESS-PRESERVATION` |
| `W10` | a later command failing after an earlier one succeeds yields **no derivation**, not a stuck residual — the semantics exposes no partial state | `OBL-SEQUENCE-ASSOCIATIVITY` |

**What this is not.** Eight worked cases out of the 25 records in that file. The
remaining seventeen are applicability and well-formedness cases whose expected outcome is
recorded in the fixture itself; there is no claim riding on them that is not
already in the rule. Nothing here discharges an obligation.

---

## Entry format

Each entry records:

- stable name and taxonomy operation IDs;
- semantic-contract field and evidence status, when applicable;
- statement;
- hypotheses;
- conclusion;
- dependencies;
- classification as definition, lemma, theorem, or metatheorem;
- known edge cases and counterexamples;
- intended mechanization status;
- `introduced-in` release, when later than `stdCSS-1`;
- `discharged-through` release, for a tracked re-discharge status.

Entries are obligations; an entry is not a proved result. The ledger covers
every intended obligation of the work plan.

Every entry records, as requires:

- stable name and taxonomy operation IDs;
- semantic-contract field and evidence status, when applicable;
- statement;
- hypotheses;
- conclusion;
- dependencies;
- classification as definition, lemma, theorem, or metatheorem;
- known edge cases and counterexamples;
- intended mechanization status;
- `introduced-in` release, when later than `stdCSS-1`;
- `discharged-through` release, for a tracked re-discharge status.

Version conventions are defined in [`spec/VERSIONING.md`](VERSIONING.md): absence of
`introduced-in` means `stdCSS-1`, and `discharged-through` does not advance until
the obligation is re-established for the named release.

Classification convention: a **lemma** or **theorem** is a statement about CSS
codes and their transformations; a **metatheorem** is a statement about the
calculus's own transition system (derivability, order of evaluation,
reachability).

Evidence statuses follow [`CLAIMS.md`](CLAIMS.md):
`conjectural` marks a claim with a proof sketch that cannot be discharged before
 fixes the operational semantics; `open` marks a claim with no available
argument yet.

## Re-discharge status of metatheorems (`stdCSS-3`, 2026-11-18)

Per [`VERSIONING.md`](VERSIONING.md) §4, every metatheorem scoped to the
operation set carries a re-discharge obligation across release bumps, satisfied
either by extending its proof to the expanded operation set or by explicitly
restricting its statement. The table below indexes the `discharged-through`
field of all thirteen metatheorems (plus `OBL-WELL-FORMEDNESS-PRESERVATION`),
backed by the dated hand-derivation audit at
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.40. Hand-derivation
re-discharge establishes `proved`, not rung 7 (`mechanized`) and not Gate 2–7
ratification.

| Obligation | `introduced-in` | `discharged-through` | Re-discharge disposition (§4.40) |
| --- | --- | --- | --- |
| `OBL-WELL-FORMEDNESS-PRESERVATION` | `stdCSS-1` | `stdCSS-3` (admitted operations and constructors) | **Discharged** for kernel five (§4.7), `E-GRAFT` (§4.12), six Gate 6 CSS cells (§4.26–§4.31), ten 2026-11-18 `stdCSS-3` constructors (§4.34–§4.36), `C-COLUMN-CNOT` (§4.42), `E-SPLIT` (§4.48, 2026-11-25; mechanized by `wf_of_eval_all` through `wf_deleteAll`, which derives I1–I5 from the parent rather than restating a premise), and all v0.3.x `stdCSS-3` constructors (`L-MAPPING-CONE` §4.41; `L-EMPTY`, `L-FREE`, `A-PULLBACK`, `A-PUSHOUT` §4.43; nonabelian group inputs for `L-LIFTED`, `L-GROUP-ALGEBRA`, `L-BALANCED` §4.44; `L-PAIR-PARTITION` §4.46; `PP-SCALE` §4.47; `L-BRUHAT`, `L-MONOMIAL`, `L-BOOTSTRAP` §4.50–§4.52, 2026-11-27); **restricted** away from unadmitted candidates (`open`); mechanized across all `Command` constructors by `wf_of_eval_all` (`EvalWellFormedness.lean`), which derives I1–I5 of every child from the parent's well-formedness through each rule's lemma — no `Eval` rule carries an output well-formedness premise (question Q1, §4.85): `wf_rebaseState` for `P-REBASE`; `wf_cnotSwapState` (`CnotWellFormedness.lean`) for `Command.cnotSwap` from the invertibility of $U$, §4.42; `wf_hadamardState`, `wf_punctureState`, and `wf_peelState` (`Gate6WellFormedness.lean`) for `E-LOCAL-HADAMARD` at $T = Q$ and $T = \varnothing$, `E-PUNCTURE`, and `E-PEEL`; `wf_extendState` for `E-EXTEND`; and `wf_splitHadamardState` for the split-subset Hadamard — and across all `StateExpr` constructors by `wf_of_evalExpr` (`ExpandedSoundness.lean`), whose `E-GLUE` case is `wf_glueState_of_seamsAdmissible` from the seam conditions the rule takes; **2026-11-27:** `P-RELABEL` (§4.56, derived in Lean by `wf_relabelState`, so `Eval.relabel` carries no well-formedness premise), `E-DECOUPLE` (§4.57, from its `E-EXTEND` and `C-COLUMN-CNOT` factors; `wf_of_eval_all` covers it through the inner evaluation), and `A-QUOTIENT` (§4.58, `evalExpr_quotient_wf`; its commutation premise is derived from typing, freeness and invariance by `quotient_commute`, so `wf_quotientState` needs no commutation hypothesis, and the rule no longer carries the premise, maintainer decision 2026-12-11, §4.86); **`E-GLUE` output well-formedness (§4.76, §4.85):** the glued state's well-formedness is derived from the factors' well-formedness and the order-wise seam conditions of §4.31 (`wf_glueState_of_seamsAdmissible`; necessary as well, `wf_glueState_iff_seamsAdmissible`), not from the factors alone (`glue_seamVsFactor_insufficient`); since the 2026-12-11 maintainer decision (Q1) `EvalExpr.glue` takes those seam conditions in place of the glued state's well-formedness, and no `Eval` rule carries an output well-formedness premise |
| `OBL-PRIMITIVE-DETERMINISM` | `stdCSS-1` | `stdCSS-3` (fixed presentations; $\equiv$-invariance scoped) | **Discharged** as single-valuedness on fixed presentations across all `stdCSS-3` commands (including `C-COLUMN-CNOT`, §4.42, and `E-SPLIT`, §4.48, 2026-11-25, which is also $\equiv$-invariant under row-order permutations) and all twenty admitted `stdCSS-3` constructors (§4.34–§4.36, §4.41–§4.47, §4.50–§4.52; H-4 capacity is a domain restriction), and the coset input of `L-LIFTED` (§4.49, 2026-11-26) by hand derivation only, which `evalExpr_unique` does not cover; **restricted** away from $\equiv$-input invariance for display-order-reading ops (`P-REBASE`, `A-PRODUCT`, `A-DOUBLE`, `A-CONCAT`, `A-PULLBACK`, `A-PUSHOUT`, `PP-SCALE`). Mechanized across every `StateExpr` constructor by `evalExpr_unique` (`ExpandedSoundness.lean`), across every `Command` (including `Command.cnotSwap` and `Command.split`) by `eval_unique` (`Eval.lean`), `eval_deterministic` (`KernelObligations.lean`), and `eval_cnotSwap_unique` (`ColumnCnot.lean`), and for closed terms by `evalTerm_unique`; **2026-11-27:** `P-RELABEL` and `E-DECOUPLE` (`eval_unique`, `eval_deterministic`) and `A-QUOTIENT` (`evalExpr_unique`; display-order-reading, so restricted away from $\equiv$-input invariance like `A-PRODUCT`), §4.56–§4.58 |
| `OBL-SKIP-IDENTITY` | `stdCSS-1` | `stdCSS-3` | **Discharged** across all `stdCSS-3` commands including `C-COLUMN-CNOT` and `E-SPLIT` (§4.6, §4.40 item 3, §4.42, §4.48: no admitted command reads `steps`), mechanized for every command by `eval_skip_seq_iff` / `eval_seq_skip_iff` (`Gate6WellFormedness.lean`), over `Command.cnotSwap` by the instances `eval_cnotSwap_skip_left` / `eval_cnotSwap_skip_right` (`ColumnCnot.lean`), and over `Command.split` by the `Command`-parametric laws of `KernelObligations.lean` |
| `OBL-SEQUENCE-ASSOCIATIVITY` | `stdCSS-1` | `stdCSS-3` | **Discharged** across all `stdCSS-3` commands including `C-COLUMN-CNOT` and `E-SPLIT` (§1a, §4.8, §4.40 item 4, §4.42, §4.48: parametric in `Command`, single-valuedness holds for every `stdCSS-3` command), mechanized over the full `Command` type (including `Command.cnotSwap` and `Command.split`) by `seq_assoc_fwd`, `seq_assoc_bwd` (`KernelObligations.lean`), `denote_eval`, `denote_seq_assoc` (`Eval.lean`), and `eval_cnotSwap_seq_assoc` (`ColumnCnot.lean`) |
| `OBL-DIRECT-SUM-LAWS` | `stdCSS-1` | `stdCSS-3` | **Discharged** through `stdCSS-3` (§4.8, re-evidenced for `Q` 2026-10-29; state model unchanged across `stdCSS-1`–`stdCSS-3`; §4.37 span properties, including the frame-reading predicates of §2h Rows C–F, respect $\approx$ and $\equiv$, §4.53) |
| `OBL-ORDER-INDEPENDENT-DELETION` | `stdCSS-1` | `stdCSS-3` (scoped) | **Explicitly restricted** to pure `C-DELETE-CHECK` / `C-SEQUENCE` batches; unchanged under `Q` in $\equiv$ and H-4 capacity (§4.15); excludes `C-COLUMN-CNOT` and v0.3.x constructors ; as a command law under observational equivalence $\cong$ (§1b, observing the full $\equiv$ as the maintainer decided on 2026-12-11) it is sound with no side condition (§4.66) and, with the structural and failure laws, complete on the deletion-only fragment, where $\cong$ is decidable (§4.69, `EquivalenceLaws.lean`); on the whole kernel fragment those laws are not complete (§4.69 Theorem 3), and $\cong$ is decidable by a finite probe family (§4.73 Theorem 8, mechanized in §4.78, `cmdEquiv_kernel_iff`, `KernelEquivDecision.lean`; status move signed off by the maintainer on 2026-12-11, recorded in the decision log); a complete system and a normal form exist trivially with a law whose decidable side condition runs that decision (§4.91 Proposition 10, `decidedLawDerivable_iff`), for bounds $k \le \mathtt{totalIdentifiers} - 4$ no set of laws of at most $k$ atoms per side is complete and no normal form is reached by rewriting with such rules (§4.91 Theorem 9 and Corollary 9.1′, mechanized for every $k$ with $k + 4 \le \mathtt{totalIdentifiers}$ for the system `SysDerivable` of §4.91 *Mechanization* and for the `LawDerivable`-shaped system of §4.69.2, which restricts to it on derivations from $L_k$: `not_sysDerivable_swap`, `not_lawDerivableWith_swap`, `no_bounded_normal_form`, `KernelBoundedLaws.lean`; at a bound of about $2 \cdot \mathtt{totalIdentifiers}$ a complete bounded system exists vacuously, and in the unbounded-identifier idealization the refutation holds for every bound), and for schemata with command metavariables (§4.91.4): with side conditions computable from the instantiating atom lists (Variant A) one schema is complete, trivially (Proposition 11, `decidedSchema_complete`), and with first-order side conditions (Variant B, the definition of "syntactic" adopted by the maintainer on 2026-12-12 and narrowed the same day: it does not express the parity conditions of the existing laws, so it is strictly weaker than their side conditions; the definition includes the occurrence condition, every metavariable occurs in a pattern, added by the maintainer on 2026-12-12) no finite set of schemata is complete, and no normal form is reached by rewriting with such schemata (§4.98 Theorem 13: the parity family $L_{b,n} \cong R_{b,n}$, its two-element class, the critical step and the bumped twin mechanized in `KernelParityFamily.lean`, `parClass`, `not_sysDerivable_par`, `schemata_not_derive_par`, `schemata_no_normal_form_par`; the first-order indistinguishability of the twin, Lemma 13.4, is a hand derivation from the Ehrenfeucht–Fraïssé theorem and the theorem on linear orders, both `proposed (classical)`; status move `open` → refuted signed off by the maintainer on 2026-12-12, recorded in the decision log); Variant B with an even-overlap relation and a practical procedure remain `open`, as new questions outside the normal-form and axiomatization questions of §4.91 |
| `OBL-CROSS-SECTOR-PERMUTATION` | `stdCSS-1` | `stdCSS-3` (scoped) | **Explicitly restricted** to opposite-sector kernel single-check pairs (`C-DELETE-CHECK`, `C-ADD-CHECK` under `C-SEQUENCE`); exhaustive four-case partition and side condition $\Pi$ stand under H-4 capacity (§4.10); excludes `C-COLUMN-CNOT` and v0.3.x constructors; mechanized over `Eval` with applicability premises in `KernelPermutation.lean`, the add/add case in the corrected form of Case 2 (`add_add_results_transpose`) |
| `OBL-FIXED-NAMESPACE-REACHABILITY` | `stdCSS-1` | `stdCSS-3` (scoped) | **Explicitly restricted** to fixed-namespace kernel `C-DELETE-CHECK` / `C-ADD-CHECK` / `C-SEQUENCE` paths up to canonical minting under remaining H-4 capacity ($\ge \dim X_1 + \dim Z_1$; §4.17); excludes `C-COLUMN-CNOT` and v0.3.x constructors |
| `OBL-PRESENTATION-CONJUGATION` | `stdCSS-1` | `stdCSS-3` (scoped; `P-RELABEL` admitted 2026-11-27) | **Discharged as a law about commands** (§4.56): $m;\ \mathrm{relabel}_{\sigma_m}$ and $\mathrm{relabel}_\sigma;\ \sigma m$ have the same evaluations, where $\sigma_m$ is $\sigma$ restricted to the namespace of $m$'s child, for $m$ among `C-SKIP`, `C-ADD-CHECK`, `C-DELETE-CHECK`, `C-SEQUENCE`, `E-GRAFT` (§4.25), `E-SPLIT`, and `P-RELABEL` with a permutation of $Q$; unrestricted, the law is false for `E-GRAFT` (§4.56); `C-DIRECT-SUM` keeps §4.25's expression-level congruence; composition and inverse of relabelings are a separate law; $\sigma$ leaves `used` untouched, so H-4 capacity is invariant; the addition clause holds for a support presented on the namespace ($S \subseteq Q$, sorted; §4.25) and the split clause for a part $Q_A \subseteq Q$ and the graft clause for $q \in Q$ (§4.25, §4.56); every clause and the composition and inverse law mechanized (`relabel_delete_comm`, `relabelConj_skip`, `relabelConj_seq`, `relabel_add_comm`, `relabel_relabel_comm`, `relabel_split_comm`, `relabel_compose_comm`, `relabel_inverse_skip`, `Relabel.lean`; `relabel_graft_comm`, `RelabelGraft.lean`); **explicitly restricted** away from `C-COLUMN-CNOT` (positional argument), `E-DECOUPLE`, `P-REBASE`, the other Gate 6 cells, and all expression constructors (`open`) |
| `OBL-DERIVED-TERM-FACTORIZATION` | `stdCSS-1` | `stdCSS-3` (scoped) | **Explicitly restricted** to derived commands over the kernel five for a fixed ordered elementary expansion (§4.23; excludes primitive extensions, `C-COLUMN-CNOT`, and expression constructors); `E-SPLIT` (2026-11-25, §4.48) is an admitted instance factoring over `C-DELETE-CHECK` and `C-SEQUENCE` (`eval_split_iff_eval_splitCommand`); **2026-11-27:** `E-DECOUPLE` (§4.57) is an admitted instance factoring as `extend(Δ; ancillas) ; cnotSwap(U_γ)` under its certificate premise, by its `Eval` rule; it lies outside the kernel-five fragment (it factors over primitive extensions) |
| `OBL-CERTIFICATE-PATH-KEYING` | `stdCSS-1` | `stdCSS-3` (Gate 5 questions open) | **Discharged** for $(C, P, \sigma)$ keying and syntax-directed route-scoping matching `CertificateChecker.lean` (§4.24); the three Gate 5 design questions remain open |
| `OBL-JUDGMENT-SOUNDNESS` | `stdCSS-1` | `stdCSS-3` (unconditional L3 inventory; hand derivation) | **Discharged** for unconditional L3 rules over kernel five (full property signature + §4.39 quotients + $\mathsf{gen}_i$), `E-GRAFT`, Gate 6 structural/`Ann.gen` (including `E-SPLIT`, §4.48, 2026-11-25), `C-COLUMN-CNOT` ($n, k, \mathsf{wf}, \mathsf{gen}_i$, §4.42), and all twenty admitted `stdCSS-3` constructors' structural/WF rows (§4.34–§4.36, §4.41, §4.43–§4.47, §4.50–§4.52: including `L-MAPPING-CONE`, `L-EMPTY`, `L-FREE`, `A-PULLBACK`, `A-PUSHOUT`, nonabelian `L-LIFTED`/`L-GROUP-ALGEBRA`/`L-BALANCED`, `L-PAIR-PARTITION`, `PP-SCALE`, `L-BRUHAT`, `L-MONOMIAL`, `L-BOOTSTRAP`), and the coset input of `L-LIFTED` ($n$, $k$, $\mathsf{wf}$, §4.49, 2026-11-26) by hand derivation only, outside `ext_judgment_soundness_of_term`, and Row A's any-angle `C-ADD-CHECK` cell and the frame-reading predicates of §2h Rows C–F (at-state rules and positive carry cells, §4.37, §4.53, §4.74) by hand derivation, with Lean statements of the tests, the groups they read, and the cells but not of the predicates (*Frame-reading gate predicates* below), outside `ext_judgment_soundness_of_term`; §2h Row B, the $\omega$ floor and its transport by weakening, read as an instance by maintainer decision (2026-12-11), by hand derivation (§4.37, §4.87) with a Lean statement of the row itself (`GateWeightFloor.lean`), outside `ext_judgment_soundness_of_term`; the split-subset `E-LOCAL-HADAMARD` distance rules $d'=d$ and $d_\sigma'\ge d$ (§4.27(b), L3 rules by the same decision), inside it as `instHadamardSplitD`, `instHadamardSplitDX` and `instHadamardSplitDZ` (§4.87); **restricted** away from conditional priced/certificate/layout-honesty cells (including sector-split deletion price cells, `OBL-CONDITIONAL-CONSTRUCTOR-CELLS`, and `C-COLUMN-CNOT`'s §2k distance window), §2j family-level transport, `A-QUOTIENT` (§2i), and unadmitted candidates; Lean mechanization in `lean/CodeCalculus/ExpandedSoundness.lean` (`ExtDerives`, `TermModels`, `ext_judgment_soundness_of_term` and its `_exact*` instances, covering `Command.cnotSwap` — `instCnotSwapWF` (via `wf_of_eval_all`) and `eval_cnotSwap_k` read I1–I5 preservation under invertible $U$ (§4.42) through `wf_cnotSwapState` (`CnotWellFormedness.lean`), derived from the parent's well-formedness, since `Eval.cnotSwap` carries no output well-formedness premise — the `Command.split` structural, distance non-increase, WF, and `genSplit` rows, and every `StateExpr` constructor's structural carry rows) and `ColumnCnot.lean`; the output premises of `Eval.extend` and `Eval.hadamardSplit` are derived from the parent's well-formedness (`wf_extendState`, `wf_splitHadamardState`, `stateK_splitHadamardState`); **2026-11-27:** structural rows of `P-RELABEL` ($n$, $k$, $w$, $\kappa$ exact, $\mathsf{gen}_i$ via `Derives.genRelabel`), `E-DECOUPLE` ($n$, $k$ exact via `eval_decouple_n` / `eval_decouple_k`; $\mathsf{gen}_i$ via `Derives.genDecouple`; distance window §2m mechanized for the exact distance, with its transformer, in `DecoupleWindow.lean`, §4.72), and `A-QUOTIENT` ($n$, $k$, WF, §4.58); **owed property cells (§4.86):** the `E-PEEL` exact carry under $e_q\in S_\tau$ (§4.61) as `instPeelUnit` (`exactDist_peel_unit`), and the property theorems `Locality.components_relabel`, `Locality.components_split_ge_two`, `evalExpr_ppScale_k`, `evalExpr_ppScale_w`, `evalExpr_double_k`, `evalExpr_liftTable_k`, `evalExpr_twoblockTable_k`, `evalExpr_balancedTable_k`, `evalExpr_empty_w`/`_kappa`/`_r`, `evalExpr_free_w`/`_kappa`/`_r` and `evalExpr_quotient_w_le`, named as the `ExtDerives` rows `instPpScaleK`, `instPpScaleW`, `instDoubleK`, `instLiftTableK`, `instTwoblockTableK`, `instBalancedTableK`, `instEmptyW`, `instEmptyKappa`, `instFreeW`, `instFreeKappa`, `instQuotientW` (maintainer decision 2026-12-11; the $r=0$ cells stay theorems) |
| `OBL-JUDGMENT-TRANSPORT` | `stdCSS-1` | `stdCSS-3` (single-state command sequences) | **Discharged** for positive transport (structural + single-polarity distance + surviving $\mathsf{gen}_i$) and `W13` refusal/seam condition across kernel, `E-GRAFT`, unary Gate 6 (including `E-SPLIT`), and `C-COLUMN-CNOT` command chains (§4.11, §4.37, §4.42, §4.48; `Transport.lean`, `SeamChains.lean`, `ExpandedSoundness.lean`), and for the frame-reading predicates of §2h Rows C–F across `C-SKIP`, `C-ADD-CHECK`, and `C-SEQUENCE` by hand derivation (§4.53); mixed opposite-polarity distance chains settled (§4.65, 2026-12-09: the shape-only composite is `false` and `not derivable` in L3; the row-restoring addition gives a `conditional` equality, `MixedPolarity.lean`); **restricted** away from expression constructors (expression position only), future-$\Pi$ certificate context mutation, and any Row A or Row C–F claim across `C-DELETE-CHECK`, `E-GRAFT`, unary Gate 6, or `C-COLUMN-CNOT` (§4.53); **2026-11-27:** `P-RELABEL` and `E-DECOUPLE` chains are single-state command chains; neither retires an identifier, so `W13` is unchanged (§4.56, §4.57) |
| `OBL-PRICED-INTERVAL-SOUNDNESS` | `stdCSS-2` | `stdCSS-3` (core §8.3 slice) | **Explicitly restricted** to core §8.3 transformers (`C-SKIP`, `C-ADD-CHECK`, `C-DELETE-CHECK` including sector-split price cells, `E-GRAFT`, `C-DIRECT-SUM`, `C-SEQUENCE`, §4.13); Gate 6 (including `E-SPLIT`, §4.48) covered by `OBL-GATE6-CSS-EXTENSIONS` (§4.32, §4.48), `C-COLUMN-CNOT` by §2k/§4.42 (reset in `propagateCmd`; the §2k and §2m window transformers proved sound for the exact distance in `DecoupleWindow.lean`, §4.72), `stdCSS-3` constructors initialize at $[0, +\infty)$ (§2g) with conditional distance cells covered by `OBL-CONDITIONAL-CONSTRUCTOR-CELLS` (§4.45, `PricedInterval.lean`), and §2h–§2j alter no distance interval endpoint |

**Line `stdStab-1` commands and the restricted metatheorems (2026-12-11).**
The rows above are statements about `Eval` on the CSS sort; `stdStab-1` is a
new line, so no `discharged-through` value moves. For
[`VERSIONING.md`](VERSIONING.md) §4.2 item 6, each metatheorem restricted to a
named fragment, namely `OBL-ORDER-INDEPENDENT-DELETION`,
`OBL-CROSS-SECTOR-PERMUTATION`, `OBL-FIXED-NAMESPACE-REACHABILITY`,
`OBL-PRESENTATION-CONJUGATION`, `OBL-DERIVED-TERM-FACTORIZATION`,
`OBL-JUDGMENT-SOUNDNESS`, `OBL-JUDGMENT-TRANSPORT` and
`OBL-PRICED-INTERVAL-SOUNDNESS`, has a fragment of CSS → CSS commands. The two
cross-sort commands `X-SYMPLECTIC-DOUBLE` and `X-SYMPLECTIC-HALVE`, and the
four stabilizer-sort kernel rules, lie outside every one of these fragments:
their signatures are stabilizer → CSS, CSS → stabilizer and
stabilizer → stabilizer. In particular the fragments that name `C-DELETE-CHECK`
or `C-ADD-CHECK` name their CSS-sort readings; the stabilizer-sort readings of
the same taxonomy IDs are outside them
([`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.92 (9); Lean
`cssOnly_crossFree` and the `not_cssOnly_*` theorems, `StabilizerKernel.lean`).
The rows of the table claim nothing for them. What is claimed for the four
stabilizer-sort kernel rules, including `OBL-JUDGMENT-SOUNDNESS` and
`OBL-JUDGMENT-TRANSPORT`, is the separate re-discharge on line `stdStab-1` in
*Stabilizer-sort re-discharge audit (2026-12-12)* below. It moves no
`discharged-through` value of `stdCSS-3`, and the two cross-sort commands stay
outside it; their own audit is *Cross-sort re-discharge audit (2026-12-13)*
below. The unrestricted laws are re-proved across sorts
where they apply: `OBL-SEQUENCE-ASSOCIATIVITY` and the skip laws of
`OBL-SKIP-IDENTITY` by `xeval_xseq_assoc`, `xeval_sskip_xseq` and
`xeval_xseq_sskip`; single-valuedness by `xeval_sdouble_det`,
`xeval_shalve_det`, `xeval_sdelete_det` and `xeval_sadd_det`, on fixed
presentations: `sdouble` reads the written order of $Q$, so it is restricted
away from $\equiv$-input invariance like the display-order-reading operations
above (maintainer decision of 2026-12-12); output
well-formedness by `xeval_sdouble_wf`, `xeval_shalve_wf`, `xeval_sdelete_wf`,
`xeval_sadd_wf` and `stabEvalExpr_wf`.

**Stabilizer-sort re-discharge audit (2026-12-12).** For the four
stabilizer-sort kernel rules of line `stdStab-1`,
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.95 records, for each
row of the table above and for `OBL-PARTIAL-INVERSE-LAWS` and `OBL-FRAME-LAW`,
which have no row in it, either a derivation of the stabilizer-sort case or
an explicit restriction:
- `OBL-JUDGMENT-SOUNDNESS`: discharged for the sort's unconditional inventory;
- `OBL-JUDGMENT-TRANSPORT`: discharged for single-polarity chains;
- `OBL-PARTIAL-INVERSE-LAWS` and `OBL-DIRECT-SUM-LAWS`: discharged;
- `OBL-FRAME-LAW`: the deletion clause is discharged, applicability included
  (`stab_frame_delete_applicable`, `xeval_stab_frame_delete_left`,
  `xeval_stab_frame_delete_right`), and the addition clause is restricted;
- direct-sum commutation holds up to $\equiv$ but does not carry across
  `sdouble`, for which $\equiv$ is not a congruence.

The Lean is `StabilizerAudit.lean`. These are statements about line
`stdStab-1`; no `discharged-through` value of `stdCSS-3` moves.

**Cross-sort re-discharge audit (2026-12-13).** For the two cross-sort
commands `X-SYMPLECTIC-DOUBLE` and `X-SYMPLECTIC-HALVE`,
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.101.2 records the
same, modelled on §4.95:
- `OBL-JUDGMENT-SOUNDNESS`: discharged for their unconditional §2o
  inventory, with $r$, $\kappa$, §2h predicates and certificates not carried;
- `OBL-JUDGMENT-TRANSPORT`: discharged for chains in which each cross-sort
  command is one link with its own transformer (composition across sorts by
  hand), and across the embedding $\iota$ by E1–E4;
- `OBL-PARTIAL-INVERSE-LAWS`: discharged by hand (double then halve along the
  copy pairing, and halve then double), not mechanized;
- `OBL-DIRECT-SUM-LAWS` and $\equiv$: restricted, since `sdouble` reads the
  written order of $Q$ and neither command distributes over $\oplus$;
  `OBL-FRAME-LAW` is not claimed for them.

These are statements about line `stdStab-1`; no `discharged-through` value
of `stdCSS-3` moves. On this audit and on `OBL-STDSTAB-1-CONTRACT` the
maintainer decided on 2026-12-13 to move both commands to `contract-proved`
under these restrictions ([`CLAIMS.md`](CLAIMS.md)).

**`E-PUNCTURE` hole-price cell (2026-11-28).** The cell lies
outside the core §8.3 slice of `OBL-PRICED-INTERVAL-SOUNDNESS` and outside
`OBL-JUDGMENT-SOUNDNESS`, which is restricted away from conditional priced
cells. Its soundness is `OBL-PUNCTURE-HOLE-PRICE`. The cell's relation is
hand-derived only; its interval bookkeeping is mechanized conditional on that
relation (`puncture_hole_price_interval_soundness`). The Lean
`gate6_interval_soundness` covers the unpriced `E-PUNCTURE` reset. No
`discharged-through` value moves.

**Carry tightenings T1–T4 (2026-12-11).** By maintainer
decision, four cells are tightened (`OPERATIONAL_SEMANTICS.md` §4.84): the
`E-GRAFT` lower endpoints (T1, in the core §8.3 slice of
`OBL-PRICED-INTERVAL-SOUNDNESS`), the `E-PUNCTURE` conditional upper carry
(T2, governed by `OBL-GATE6-CSS-EXTENSIONS`, and its cap on the one-minimum
hole-price cell under `OBL-PUNCTURE-HOLE-PRICE`), the sector-upper clause of
the reduced-product closure (T3, `JUDGMENT_LAYER.md` §8.8, applied after
every step), and the sector-aware gauging pin (T4, a conditional
`C-ADD-CHECK` cell, outside the slice as before). §4.84 re-derives the
soundness of each tightened case for every sound input; T1–T3 are proved
sound over the exact distance in `lean/CodeCalculus/CarryTightenings.lean`,
beside the coarser transformers, which stay sound; T4 has no Lean
counterpart. No evidence status and no `discharged-through` value moves.

**`E-EXTEND` distance-loss cell (2026-11-26).** The cell
lies outside the core §8.3 slice of `OBL-PRICED-INTERVAL-SOUNDNESS` and
outside `OBL-JUDGMENT-SOUNDNESS`, which is restricted away from conditional
priced cells. Its soundness is
`OBL-EXTEND-DISTANCE-LOSS`, by hand derivation only. The Lean
`gate6_interval_soundness` covers the unpriced `E-EXTEND` transformer and not
this cell; the cell's own Lean theorem is `extend_loss_transformer_sound`
(2026-11-28), conditional on the supplied relation. No `discharged-through`
value moves.

**Coset inputs for `L-LIFTED` (2026-11-26).** The rows above
cover this instance as follows. `OBL-WELL-FORMEDNESS-PRESERVATION`,
`OBL-PRIMITIVE-DETERMINISM` and `OBL-JUDGMENT-SOUNDNESS` cover it by the hand
derivation of [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.49
and by its `StateExpr.liftCoset` case in Lean: `evalExpr_unique`,
`wf_of_evalExpr` (through `evalExpr_liftCoset_wf`), and the $n$ and $k$ rows
of `ext_judgment_soundness_of_term` (`instLiftCosetN`, `instLiftCosetK`).
Every restricted fragment in the table excludes it, as it excludes every
expression constructor. No `discharged-through` value moves.

**`L-BRUHAT`, `L-MONOMIAL`, `L-BOOTSTRAP` (2026-11-27).**
The rows above cover these three constructors by the hand derivations of
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.50–§4.52 and by
their `StateExpr` cases in Lean: `evalExpr_unique`, `wf_of_evalExpr`, and the
$n$ rows of `ext_judgment_soundness_of_term` (`instBruhatN`,
`instMonomialN`, `instBootstrapN`). The Lean rules carry commutation as a
premise. For `L-MONOMIAL` and `L-BOOTSTRAP` the premise is derived, from no
hypothesis and from the typing and the bootstrap equation respectively
(`monomial_naturalCommute`, `bootstrap_naturalCommute`). For `L-BRUHAT` the
premise is derived on a certified class of finite Coxeter matrices, every
finite crystallographic type of rank at most three, $A_4$, and $D_4$, $B_4$, $C_4$, $F_4$ and $A_5$
in one labelling each (`bruhat_naturalCommute_certified`, §4.79, §4.88 and
§4.96), and on every labelling of those types
(`bruhat_naturalCommute_relabelCertified`, §4.100). The general
implication from
thinness to commutation is hand-derived only outside that class, an accepted
boundary of v1.0.0 tracked separately (`OBL-BRUHAT-MONOMIAL-BOOTSTRAP`,
*Boundary*). Every restricted fragment in the table
excludes them, as it excludes every expression constructor. No
`discharged-through` value moves.

**`L-CLIFFORD-IMAGE` (2026-11-27, option 2).** A new expression
constructor of the CSS model with a stabilizer-code input, admitted as
patch-level `stdCSS-3` inventory under [`VERSIONING.md`](VERSIONING.md) §4.2.
`OBL-WELL-FORMEDNESS-PRESERVATION`: discharged by hand at
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.55 and mechanized by
`evalExpr_cliffordImage_wf` and its case of `wf_of_evalExpr`.
`OBL-PRIMITIVE-DETERMINISM`: single-valuedness on fixed presentations, as for
the other expression constructors. `OBL-JUDGMENT-SOUNDNESS`: the rank form of
$k$ is mechanized (`evalExpr_cliffordImage_k`) and enters
`ExpandedSoundness.lean` as `instCliffordImageN` and `instCliffordImageK` under
`ext_judgment_soundness_of_term`; the identification with $n - \mathrm{rank}\,S$
is hand-derived (§4.55 (g)). No `discharged-through`
value moves, and the distance ledger starts at $[0, +\infty)$ (§2g).

**`L-SHEAF` (2026-11-27).** A new expression constructor of an
existing form, admitted as patch-level `stdCSS-3` inventory under the instance
contract of [`VERSIONING.md`](VERSIONING.md) §4.2. The rows above cover it as
follows. `OBL-WELL-FORMEDNESS-PRESERVATION`: discharged by hand at
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.54 and mechanized by
`evalExpr_sheaf_wf` and its case of `wf_of_evalExpr`.
`OBL-PRIMITIVE-DETERMINISM`: single-valuedness on fixed presentations by §4.54
and its case of `evalExpr_unique`; it takes no state input, so
$\equiv$-input invariance does not arise. `OBL-SKIP-IDENTITY`
and `OBL-SEQUENCE-ASSOCIATIVITY`: not applicable (an expression, not a
command). `OBL-JUDGMENT-SOUNDNESS`: the structural rows ($n$, $k$,
well-formedness) by §4.54, mechanized in `ExpandedSoundness.lean` by
`instSheafN` and `instSheafK` under `ext_judgment_soundness_of_term`; the
reading $k = \dim H^i$ is hand-derived. Every restricted fragment in the table
excludes it, as it excludes every expression constructor, and the distance
ledger starts at $[0, +\infty)$ (§2g), outside `OBL-PRICED-INTERVAL-SOUNDNESS`.
No `discharged-through` value moves.

**Scope of `stdCSS-3` in this table (updated 2026-11-25).** The
dispositions above now cover the complete `stdCSS-3` inventory, including every
item published in `v0.3.0` and `v0.3.1` ([`VERSIONING.md`](VERSIONING.md)
§5.2): `C-COLUMN-CNOT`, `L-MAPPING-CONE`, `L-EMPTY`, `L-FREE`, `A-PULLBACK`,
`A-PUSHOUT`, the sector-split `C-DELETE-CHECK` price cells,
`L-PAIR-PARTITION`, `PP-SCALE`, the nonabelian group inputs for `L-LIFTED`,
`L-GROUP-ALGEBRA`, and `L-BALANCED`, and the conditional constructor cells
(`OBL-CONDITIONAL-CONSTRUCTOR-CELLS`). Every item meets the instance contract
of [`VERSIONING.md`](VERSIONING.md) §4.2, and no `discharged-through` value
moves. Separately, the Gate 7 obligation
`OBL-ELEMENTARY-COMPLETENESS` (opened 2026-11-25; folded into
`stdCSS-3` / `v0.3.2` by maintainer decision 2026-11-26) does not enter the
discharged metatheorem rows above. Its v0.3.2 statement remains unchanged and
has outcome `false`: the generation clause fails at `empty` because its
fragment omits `C-SKIP` (§4.59, `empty_needs_skip`). The distinct corrected
theorem is `OBL-ELEMENTARY-CODE-REACHABILITY`, targeted for `stdCSS-3` /
`v0.3.3`; its proof has no `discharged-through` value.

**Gate 7 ratification (2026-11-26).** Gate 7 is ratified for
`stdCSS-3` ([`GATES.md`](GATES.md) §10, *Gate 7*). The ratification admits
nothing: no `discharged-through` value in the table above moves, and no
`stdCSS-3` claim rung changes. The Tier 2 decisions it relies on are recorded
where each landed, and this ledger already reflects them: `E-SPLIT` in the
rows above (§4.48), `C-COLUMN-CNOT` likewise (§4.42), and
`OBL-ELEMENTARY-COMPLETENESS`, which was `open` in `stdCSS-3` / `v0.3.2` at
the ratification and is now refuted by the empty-code counterexample. The
distinct `OBL-ELEMENTARY-CODE-REACHABILITY` is proved, as stated in the
previous paragraph. Neither obligation has a `discharged-through` value. The
three Gate 7 questions bear on this ledger as follows.

- **Typed inputs.** The required, optional, and derived verdicts of
  [`TAXONOMY.md`](TAXONOMY.md), *Typed-input decision matrix*, stand. Typed
  inputs stay arguments of their production or command and are never fields of
  $C$. No obligation is opened or restricted, and priced hypotheses remain
  judgment inputs under `OBL-PRICED-INPUT-SEMANTICS`.
- **Family closure.** The verdicts of [`TAXONOMY.md`](TAXONOMY.md),
  *Family-closure matrix*, are code-level membership facts, not soundness
  results. They enter no judgment cell and no `discharged-through` value. Its
  `open` and `not yet defined` cells keep those readings, and no obligation in
  this ledger is opened for them.
- **Completeness.** No judgment-completeness theorem is claimed for
  `stdCSS-3`. The statement recorded as `OBL-ELEMENTARY-COMPLETENESS` in
  `stdCSS-3` / `v0.3.2` remains unchanged and has outcome `false`: its
  generation clause fails at `empty` because its fragment omits `C-SKIP`
  (§4.59, `empty_needs_skip`). The distinct corrected statement is
  `OBL-ELEMENTARY-CODE-REACHABILITY` (§4.59), proved by hand derivation and in
  Lean; it is code-level reachability, not judgment completeness or distance
  inferability. Relative completeness in the sense of §4.59 is `false` for
  the sector distances (§4.67, Proposition 9, 2026-12-10) and for the full
  distance (§4.75, Proposition 13, 2026-12-11); this opens no obligation and
  changes no cell.

**Split-subset `E-LOCAL-HADAMARD` (2026-11-26).** The
split-subset instance widens the input domain of an existing command
($\varnothing\subsetneq T\subsetneq Q$ under the row-space splitting guard)
and keeps the canonical-mint rule. It is admitted under the instance contract
of [`VERSIONING.md`](VERSIONING.md) §4.2. Per row of the table above:

- `OBL-WELL-FORMEDNESS-PRESERVATION`: discharged by hand at
  [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.27(b). In Lean
  the rule `Eval.hadamardSplit` carries well-formedness as a checked premise,
  as the other Gate 6 rules do, and `wf_splitHadamardState`
  (`lean/CodeCalculus/SplitHadamardWellFormedness.lean`) derives it from the
  parent's well-formedness and the splitting guard.
- `OBL-PRIMITIVE-DETERMINISM`: discharged both as single-valuedness on fixed
  presentations (`eval_deterministic` covers the new rule) and as
  $\equiv$-input invariance (`splitHadamardState_equiv` in
  `SplitHadamard.lean`): the canonical update reads displayed rows in
  identifier order (the order of the fixed identifier enumeration) both for the
  seed and for the mixed-row pass, making no choice and depending on no display
  order. It is not restricted away from $\equiv$-input invariance.
- `OBL-SKIP-IDENTITY` and `OBL-SEQUENCE-ASSOCIATIVITY`: covered. No production
  is added, and `hadamard(T)` reads no `steps`.
- `OBL-DIRECT-SUM-LAWS` and `OBL-CERTIFICATE-PATH-KEYING`: unaffected.
- `OBL-ORDER-INDEPENDENT-DELETION`, `OBL-CROSS-SECTOR-PERMUTATION`,
  `OBL-FIXED-NAMESPACE-REACHABILITY`, `OBL-PRESENTATION-CONJUGATION` and
  `OBL-DERIVED-TERM-FACTORIZATION`: the instance lies outside their restricted
  fragments.
- `OBL-JUDGMENT-SOUNDNESS`: the structural rows ($n$, $k$, well-formedness)
  and the $\mathsf{gen}_i$ sourcing row are discharged and mechanized
  (`ExtDerives.instHadamardN`/`K`/`WF`, `genHadamardSplit`). The distance
  rows $d'=d$ and $d_\sigma'\ge d$ are discharged by hand (§4.27(b)) and,
  since the maintainer decision of 2026-12-11, are rows of
  `ExtDerives` (`instHadamardSplitD`, `instHadamardSplitDX`,
  `instHadamardSplitDZ`), sound through the law
  `ExtMeasureLaws.hadamard_split`, which `extMeasureLaws_exact` discharges
  from `exactDist_splitHadamardState` (§4.87). The Lean rule `instHadamardD`
  and the swap rules are restricted to the global instance.
- `OBL-JUDGMENT-TRANSPORT`: the seam condition holds, because every output row
  is sourced (mechanized in `derives_gen_of_displayed` and its `ExtDerives`
  counterpart). The distance transport is a single-polarity carry of $d$.
- `OBL-PRICED-INTERVAL-SOUNDNESS` / `OBL-GATE6-CSS-EXTENSIONS`: the transformer
  is sound by hand (§4.32). Lean proves `splitLedger` sound for the exact
  distance (`exactDist_splitHadamardState`); it floors each sector at the full
  lower endpoint only.

**Frame-reading gate predicates (2026-11-26; folded into
`stdCSS-3` / `v0.3.2`).** The frame-reading gate predicates of
[`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2h, Rows C–F, were
admitted on 2026-11-26 and folded into `stdCSS-3` / `v0.3.2` by maintainer
decision ([`VERSIONING.md`](VERSIONING.md) §5.3). The §4 re-discharge audit
against Rows C–F and Row A's any-angle `C-ADD-CHECK` cell is
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.53 (2026-11-27).
`OBL-DIRECT-SUM-LAWS`, `OBL-JUDGMENT-SOUNDNESS`, and
`OBL-JUDGMENT-TRANSPORT` are extended to the new cells, the last with an
explicit restriction: no claim of these rows is transported across
`C-DELETE-CHECK`, `E-GRAFT`, a unary Gate 6 command, or `C-COLUMN-CNOT`.
Every other row of the table is unaffected, because the additions define no
transition and change no state field, premise, or interval endpoint. Each
`discharged-through` value stays at `stdCSS-3`, which now reads on the whole
`stdCSS-3` / `v0.3.2` inventory. The cells' evidence is the hand derivations
of §4.37 (Lemmas 5–11), §4.53, §4.74, §4.87, and §4.93. Lean covers the
tests, the groups they read, and the cells
(`lean/CodeCalculus/GateRealization.lean`, `GateFrames.lean`,
`GateFrameGroup.lean`, and `GateDirectSum.lean`), and, in the finite
operator model of §4.93, the at-state rules of Rows A and C–F in both
directions (`PauliModel.lean`, `PauliModelConverse.lean`); no `sorry`, no
`axiom`, no `native_decide`. Row B is stated in Lean as the row itself
(`GateWeightFloor.lean`), since its predicate needs no Hilbert space. Angles
are `num * π / den` with natural numerators and a
common denominator, so every test is exact integer arithmetic.

- *Row A.* The any-angle test `preservesTest` (Lemma 7) and its cells across
  `C-SKIP` (`preserves_skip`), `C-ADD-CHECK` (`preserves_addCheck`,
  Corollary 7.1, with the commuting case `preserves_addCheck_commuting`),
  and `C-SEQUENCE` by composition (`preserves_run`); the `C-DELETE-CHECK`
  counterexample (`preservesTest_deletion_counterexample`).
- *The frame group (Lemma 8).* `frameSign`, the sign function of
  $\mathcal{S}_F(C)$, decided by elimination with one sign bit per
  generator. (F2) in that form is (F2) as stated (`sectorConsistent_iff`);
  under it the sign is well defined (`signedIn_unique`,
  `sectorSign_complete`); the empty frame gives $\mathcal{S}(C)$
  (`frameSign_nil`); and $\mathcal{S}(C)\subseteq\mathcal{S}_F(C)$
  (`stabSign_refines_frameSign`).
- *The generated groups (§4.74, Proposition 2).* `GenBy` is the set of
  products of a list of generators and `InGroup` its membership up to phase.
  Lemma 1 at the state: `inStabGroup_iff`, with $-I\notin\mathcal{S}(C)$
  (`negOne_not_inStabGroup`). Lemma 8, membership: `inFrameGroup_iff`, for a
  frame with (F1), (F2), and (W1) on the generators (`GensCommute`, derived
  from I1, `LogField.Sound`, and (F1) by `gensCommute_of`); and
  `frameGroup_negOne_iff`: $-I$ lies in the frame group iff (F2) fails.
  The set $\Lambda(\mathcal{S}^*,J)$ of Lemma 6, defined from the generated
  group (`InLambda`), is the set the tests compute
  (`realized_frameSign_iff`, `realized_stabSign_iff`), so each test is its
  stated condition over the group (`preservesTest_iff_lambda`,
  `preservesFrameTest_iff_lambda`, `phaseFrameTest_iff_lambda`,
  `imageSignTest_iff_lambda`, `imageQuarterTest_iff_group`).
- *At-state tests.* Row C `preservesFrameTest` (Lemma 9, equal to Row A's
  test for the empty frame, `preservesFrameTest_nil`), Row D
  `phaseFrameTest` (Lemma 10), Row E `imageSignTest` and `imageQuarterTest`
  (Lemma 11, cases 2 and 1), and Row F `addressesTest`.
- *Carry cells.* `C-SKIP` (`preservesFrame_skip`, `phaseFrame_skip`,
  `imageSign_skip`, `imageQuarter_skip`, `addresses_skip`); `C-ADD-CHECK` in
  case 3 (`preservesFrame_addCheck`, `phaseFrame_addCheck`), with the
  inclusion $\mathcal{S}_F(C)\subseteq\mathcal{S}_{F'}(C')$ decided from
  the generators (§4.74, Proposition 1: `frameInclBool`,
  `frameInclBool_iff`, and over the generated groups `frameInclBool_iff_groups`,
  `preservesFrame_addCheck_decided`,
  `phaseFrame_addCheck_decided`; it passes when the transport keeps every
  entry, `frameInclBool_addCheck_kept`, and fails on the case 2
  counterexample, `frameIncl_addCheck_case2`), Row E for
  every kept entry (`imageSign_addCheck`, `imageQuarter_addCheck`), and Row F
  (`addresses_addCheck`, `addresses_addCheck_transport`); `C-SEQUENCE` by
  composition (`FrameRun.carry`, `preservesFrame_run`, `phaseFrame_run`,
  `imageSign_run`, `addresses_run`); `C-DIRECT-SUM` with the gate on $Q_1$
  and the frame $F_1\oplus F_2$ extended by zero (§4.74, Proposition 3:
  `frameSign_directSum`, `stabSign_directSum`), where the sum's verdict
  equals the first summand's for Rows A, C, and D and Row E at an entry of
  $F_1$ (`preservesTest_directSum`, `preservesFrameTest_directSum`,
  `phaseFrameTest_directSum`, `imageSignTest_directSum_left`), an entry of
  $F_2$ has image $f_e$ (`imageSignTest_directSum_right`), and Row F carries
  for $A\subseteq F_1$ (`addressesTest_directSum`); Row A with the gate on the
  second summand $Q_B$ (§4.87, Proposition 3: `stabSign_directSum_right`,
  `preservesTest_directSum_right`), which needs no frame. `FrameRun` has no constructor for
  deletion, graft, a unary Gate 6 command, or `C-COLUMN-CNOT`, which keeps
  the restriction above.
- *Invariance (§4.53 item 5).* Under `≡` on one qubit list
  (`frameSign_equiv` and the tests' `_equiv` lemmas), under the set of frame
  entries and so the order of the list (`frameSign_eq_of_entries`,
  `frameSign_perm`), and under simultaneous relabeling (`frameSign_relabel`
  and the tests' `_relabel` lemmas).
- *Row B (maintainer decision 2026-12-11; §4.87).* Families are
  lists of Hermitian operators (`Pauli.Herm`) with one common nonempty
  `syndrome` (`EqualSyndrome`), nontrivial when a product $G_1G_j$ lies
  outside the generated group $\mathcal{S}(C)$ up to sign (`Nontrivial`).
  $\omega(C)$ is `omegaOf`, computed over phase-normalized pairs and shown to
  be the least $w_{\max}$ over all families (`omegaOf_le_family`,
  `omegaOf_attained`, `omegaOf_eq_none_iff`). Lemma 4: `dist_le_wt_add`,
  `dist_le_two_wmax`, and at the state `omegaOf_ge_ceilHalf`, with
  $\omega=+\infty$ when $d=+\infty$ (`omegaOf_eq_none_of_dist_none`).
  Transport by weakening: `omegaFloor_sound` for any ledger sound for the
  exact distance, monotone in the lower endpoint (`omegaFloor_mono`), with
  the cells `omegaFloor_skip`, `omegaFloor_addCheck`, `omegaFloor_step` (every
  kernel command and the graft through the consumer transport, so the
  recomputed floor of `C-DELETE-CHECK`), and `omegaFloor_directSum`;
  `C-SEQUENCE` is `omegaFloor_sound` at each state. The parent's value does
  not substitute across `C-DELETE-CHECK` (`shor_omega_not_carried`, the
  nine-qubit Shor code of §4.37).
- *Counterexamples.* `frameRows_deletion_counterexample` (`C-DELETE-CHECK`),
  `frameRows_addCheck_case2_counterexample`, and
  `frame_addCheck_case1_inconsistent` (§4.37).

- *Link 1 in the operator model (§4.93).* `PauliModel.lean`
  states the predicates over every commutative ring with $i$, no
  $2$-torsion, and a phase map $\zeta$ for the gate's denominator
  (`Scalars`, `Phases`; $\mathbb{C}$ is one, by the hand step of §4.93,
  Proposition 1, and $\mathbb{F}_{17}$ a finite one, `scalars17`,
  `phases17`). The Pauli action is a homomorphism (`act_mul`, `act_comm`).
  Lemma 5: `act_gateOp`, and at angle $\pi/4$ `gateOp_quarter`. The gate on
  the joint eigenspaces: `gateOp_proj`, `eq_of_proj`, `gateOp_injective`.
  Lemma 6, step 1: `proj_eq_zero_of_not_realized`. Lemma 2, $\Rightarrow$,
  for the generated frame group: `act_of_inFrameGroup`,
  `act_of_frameSign`; $\Leftarrow$ on a well-formed display:
  `stabSign_of_fixes`, both directions `fixesCode_iff`. The at-state rules,
  test $\Rightarrow$ predicate: Row A `preserves_of_test`, Row C
  `preservesFrame_of_test`, Row D `phaseFrame_of_test`, Row E (case 2)
  `imageSign_of_test`, Row F `addresses_of_test`; from the condition over the
  generated group, `preservesFrame_of_lambda` and `phaseFrame_of_lambda`.
  Lemma 3 at angle $\pi/4$, both directions, against the Lemma 3 test
  `quarterPreservesTest` (not the any-angle `preservesTest`):
  `preserves_quarter_iff`.
- *Link 1, predicate $\Rightarrow$ test (§4.93, Proposition 3).*
  `PauliModelConverse.lean`. Lemma 6, the half that reads
  $E_l\mathcal{V}^*\neq 0$, by a trace instead of positivity: the trace of
  $E_l\tilde\Pi$ is a power of two for every realized $l$ (`trace_sector`),
  so a scalar identity on the $l$-component of the frame sector holds
  outright (`scalar_eq_of_sector`). Lemma 2, both directions, for every
  consistent frame group: `fixesSector_iff`. The gate on the eigenspaces of
  $J(p)$: `gateOp_projJ`. With $\zeta$ of exact order $2\,\mathit{den}$
  (`Phases.Primitive`, a property of $\zeta$ and not of the ring: over
  $\mathbb{C}$ the intended $\zeta(m) = \exp(i\pi m/\mathit{den})$ has it,
  while $\zeta(m) = i^m$ at $\mathit{den} = 6$ is a phase map without it;
  $\mathbb{F}_{17}$ with $\zeta(m) = 3^m$ has it at $\mathit{den} = 8$,
  `phases17_primitive`),
  each predicate implies its test and each at-state rule holds in both
  directions: Row A `test_of_preserves`, `preserves_iff`; Row C
  `test_of_preservesFrame`, `preservesFrame_iff`; Row D
  `test_of_phaseFrame`, `phaseFrame_iff`; Row E, case 2,
  `test_of_imageSign`, `imageSign_iff`; Row F `test_of_addresses`,
  `addresses_iff`, `addresses_iff_of_sound`. Rows E and F take entries
  that commute with the displayed rows, which a sound frame has
  (`entry_commutes_rows`). Row E, case 1 of Lemma 11, at angle $\pi/4$,
  both directions: `imageQuarter_iff`. For a phase map without exact order
  the direction predicate $\Rightarrow$ test is false in the model, over
  any ring that carries such a map, $\mathbb{C}$ included:
  `converse_fails_without_order` exhibits it over $\mathbb{F}_{17}$ with
  $\zeta(m) = i^m$ at $\mathit{den} = 6$.

The instance $R=\mathbb{C}$ of the model is a hand step (§4.93,
Proposition 1), so §4.37 stays `proved` by hand derivation, with the model
as machine-checked evidence for every step after that instance.

---

## `OBL-ORDER-INDEPENDENT-DELETION` — Order-independent deletion

**Taxonomy IDs:** `C-DELETE-CHECK`, `C-SEQUENCE`

**Semantic-contract field:** `C-DELETE-CHECK` fields 3 (state update) and 11
(provenance); `C-SEQUENCE` annotation transport.

**Claim shape:** `equality`

**Evidence status:** `proved` (state-level part); `proved` under the
fixed-reference-set hypothesis (annotation-transport part) — hand derivation
`spec/OPERATIONAL_SEMANTICS.md` §4.15, 2026-10-20.

**Classification:** metatheorem

**Discharged through:** `stdCSS-3` (explicitly restricted to pure
`C-DELETE-CHECK` / `C-SEQUENCE` batches with no interleaved extension or
presentation commands; `spec/OPERATIONAL_SEMANTICS.md` §4.15, §4.40,
2026-11-18).

**Ledger status:** proved (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.15, 2026-10-20).

**Intended mechanization status:** Lean theorem in the deletion and sequencing
slices after explicit authorization; feeds Gates 2–3 and the multi-row deletion
note in [`spec/TAXONOMY.md`](TAXONOMY.md) §2.3.

**Statement.** Let $S$ be a finite set of displayed generator identifiers of a
well-formed presented CSS state, over either stabilizer type or both. For any two
enumeration orders of $S$, the corresponding `C-DELETE-CHECK` sequences under
`C-SEQUENCE` are both applicable and produce the same final presented state and
the same transported context: identical qubit namespace, surviving displayed rows
with their identifiers, surviving row spaces, and annotation updates. A
simultaneous deletion of $S$ is therefore well-defined as an unordered batch
operation.

**Hypotheses.**

- The input is a well-formed phase-insensitive presented CSS state whose
 displayed generators are independent per type.
- $S$ is a finite set of displayed generator identifiers; each deleted row is
 displayed and independent at its deletion step, which is automatic for subsets
 of an independent displayed set.
- No presentation operation intervenes between the deletions (interleaved
 `P-RELABEL` or `P-REBASE` is excluded and covered by the
 presentation-conjugation obligation).
- The context-update table specifies annotation invalidation, which
 follows the **fixed-reference-set model**: each
 certificate or witness $c$ carries a reference set $\mathrm{Ref}(c)$ of
 generator identifiers, and deleting identifier $r$ updates the valid set by
 $V\mapsto V\setminus\{c : r\in\mathrm{Ref}(c)\}$. This update family is
 pairwise commuting and idempotent, and its composition depends only on the
 deleted-identifier set $S$.

**Conclusion.**

- Both enumeration orders are applicable and yield equal final presented states
 and equal transported context, up to the ordering of provenance step records.
- Annotation invalidation is determined by $S$ as a set, not by the deletion
 order: certificates and witnesses mentioning one or more deleted rows are
 invalidated exactly once.
- Multi-row deletion factors as a derived batch operation equal to any
 sequential enumeration of $S$ (the `spec/TAXONOMY.md` §2.3 instance).

**Dependencies.** (presented-state identity, context inventory);
(`C-DELETE-CHECK` update and inapplicability rules, context-update table,
intermediate-state behavior); the `C-DELETE-CHECK` and `C-SEQUENCE` semantic
contracts; presentation conjugation (for the excluded interleavings).

**Known edge cases and counterexamples.**

- Dependent-generator deletion ( required example) is inapplicable: the
 result is scoped to sets of displayed identifiers; a dependent target row is
 an applicability failure, not an order-dependence.
- A certificate referencing two rows of $S$ must be invalidated once, not
 twice; under the fixed-reference-set model this is automatic (the certificate
 is removed from $V$ once, and further deletions find it already absent), which
 is why this model — not bare idempotence — is the hypothesis on the
 context-update table.
- Provenance chains record individual steps in execution order; the final
 records agree only up to step ordering, or the batch form must record $S$ as a
 set.
- Mixed-type sets: state-level agreement is immediate per type, but cross-sector
 annotation transport is where an implementation would surface errors;
 should include a mixed-type example.
- **Disposition.** The qualification below is confirmed: idempotence alone does
 not suffice. Adopt the **fixed-reference-set model** as the hypothesis
 replacing bare idempotence: each certificate carries
 $\mathrm{Ref}(c)$, with invalidation
 $V\mapsto V\setminus\{c : r\in\mathrm{Ref}(c)\}$. This family is
 pairwise commuting (the updates remove disjoint singletons for distinct $r$),
 idempotent, and its composition depends only on the deleted-identifier set —
 exactly what the annotation-transport conclusion needs. Bare-idempotence-only
 formulations are rejected; the abstract countermodel below is retained as the
 motivation. The hypothesis block above is restated accordingly. Scoping:
 annotation invalidation is a **future-$\Pi$** effect; the definition is to be
 recorded in
 [`STATE_MODEL.md`](STATE_MODEL.md) §1 (proposed
 field-type sketches) at the next revision — the §6 matrix itself is not
 extended in the MVP. The state-level (MVP projection) statement is untouched.
 The earlier "pending disposition" framing is superseded by this block.
- **Countermodel retained as motivation:** the
 extended-context / annotation-transport part of the conclusion is not
 supported by the idempotence hypothesis alone. Idempotence of annotation
 updates does not imply they commute. Abstract countermodel:
 $V\subseteq\{p,q\}$ valid certificates; $f(V)=V\setminus\{p\}$;
 $g(V)=V\setminus\{q\}$ if $p\in V$ else $V$; both $f$ and $g$ are idempotent
 and only invalidating, but from $\{p,q\}$: $(f\circ g)(\{p,q\})=\emptyset$
 while $(g\circ f)(\{p,q\})=\{q\}$.

---

## `OBL-ROW-REPLACEMENT-FACTOR` — Row-replacement factorization

**Taxonomy IDs:** `C-DELETE-CHECK`, `C-ADD-CHECK`. **`P-REBASE` removed
2026-10-11** by the split below; its residual obligation is
`OBL-REBASE-GENERATION`.

**Semantic-contract field:** `C-DELETE-CHECK` field 10 (partial inverse).

**Claim shape:** `equality`

**Evidence status:** `proved` for the loop (hand derivation
`spec/OPERATIONAL_SEMANTICS.md` §4.16, 2026-10-20) and for the generation
conjunct (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.18, 2026-10-20,
with the classical citation recorded there), up to canonical identifier
allocation and `used`-set growth.

**Classification:** lemma

**Ledger status:** proved (loop in §4.16; generation conjunct in §4.18),
up to canonical identifier allocation and `used`-set growth. Worked
example `W7` (§4.2) present and
re-evidenced 2026-09-26. **Split 2026-10-11.** The entry had three claims of two polarities: two computable over

the MVP primitives (the loop applies and restores the row space; it is *not* a
presentation identity), and one quantifying over `P-REBASE` ("the row-replacement
special case of `P-REBASE` factors through core moves… these generate all basis
changes"). The third is **not stateable**: `P-REBASE` has no grammar production
and is neither command nor quotient in the MVP
([`TERM_LANGUAGE.md`](TERM_LANGUAGE.md) §2), so it has no cases to
take cases of, and the contract row it would depend on is itself
`not-yet-defined` / `not-applicable`
([`CLAIMS.md`](CLAIMS.md), *Claim inventory*). It is
minted separately as `OBL-REBASE-GENERATION`. This entry keeps **the name and
the numbering**, so every existing citation remains correct: each of them cites
the delete/add loop or the generation result, both of which stay here. The cut
is between *"core moves generate the basis-change group"* (a statement about
`C-DELETE-CHECK` / `C-ADD-CHECK`, retained) and *"therefore `P-REBASE` does"*
(a statement about `P-REBASE`, deferred) — not between the loop and the
generation result.

**Intended mechanization status:** Lean lemma joining the deletion and addition
slices after explicit authorization. **No longer an input to the Gate 6
`P-REBASE` decision**: that dependency is now carried by
`OBL-REBASE-GENERATION`.

**Statement.** Let $r$ be a displayed independent generator of one stabilizer
type in a well-formed presented CSS state, and let $s$ lie in the span of the
surviving displayed generators of the same type. Then `C-DELETE-CHECK` on $r$
followed by `C-ADD-CHECK` on $r+s$ (binary sum) is applicable, and the final row
space is the original row space with the displayed basis obtained by replacing
$r$ with $r+s$. The composite is a semantic loop: the code is unchanged and $k$
returns to its original value, while the presentation changes by the row
replacement $r \mapsto r+s$ with fresh row identifiers. The composite is **not** a
state identity: the final state carries a fresh row identifier and a strictly
larger `used` set.

**Hypotheses.**

- Well-formed phase-insensitive presented CSS state; $r$ is displayed,
 independent, and of known type.
- $s$ is in the span of the displayed same-type rows other than $r$; $r+s$ is
 the characteristic-two sum.
- No intervening presentation operations; the deleted identifier is not reused
 for the added row.

**Conclusion.**

- The deletion is applicable by displayed independence; the addition is
 applicable because $r+s$ lies in the unchanged opposite-sector orthogonality
 complement and is independent of the surviving rows.
- The final row space spanned by the surviving rows and $r+s$ equals the
 original row space spanned by the surviving rows and $r$; the intermediate
 state has $k$ incremented by one and the final state has the original $k$.
- Row replacements generate elementary basis changes, and these generate all
 basis changes of a fixed row space over the binary field, up to row-identifier
 conventions. This conjunct is a statement about `C-DELETE-CHECK` /
 `C-ADD-CHECK` and is **retained here**; the identification of `P-REBASE`'s
 case set with it is `OBL-REBASE-GENERATION`, minted on the split above.

**Dependencies.** (applicability and inapplicability behavior of both
moves); the partial-inverse laws ( relational core); an worked example.

**Known edge cases and counterexamples.**

- Row-referencing certificates are invalidated at the deletion step even though
 the final code equals the original: the loop is information-losing at the
 context level, a counterexample to any claim that semantic identity preserves
 certificates.
- The loop is not a presentation identity: the new row receives a fresh
 identifier and provenance records a two-step history, a counterexample to
 deriving `P-REBASE` as a presentation operation rather than at the row-space
 level.
- $s = 0$ degenerates to delete-then-readd, the converse-order case of the partial-inverse law: it restores the row space and displayed supports, not the state (fresh identifier; `used` grows).
- If $s$ involves rows deleted elsewhere in a surrounding sequence, the
 hypotheses must be re-checked at the intermediate state; this links to
 `OBL-ORDER-INDEPENDENT-DELETION`.

---

## `OBL-REBASE-GENERATION` — Completeness of core-move generation of `P-REBASE`

**Taxonomy IDs:** `P-REBASE`.

**Semantic-contract field:** `P-REBASE` contract field 3 (the `P-REBASE` route
in [`CLAIMS.md`](CLAIMS.md), *Claim inventory*), now `transition-defined`
(§4.26).

**Claim shape:** `equality`

**Evidence status:** `proved` (hand derivation
`spec/OPERATIONAL_SEMANTICS.md` §4.26, 2026-10-23). The earlier reading, that
the second conjunct was not stateable, was superseded on 2026-10-23 when the
Gate 6 decision admitted `P-REBASE` as a conditional cell with the §2
transition. The result is evidence, not a machine-checked proof.

**Classification:** `lemma`.

**Ledger status:** discharged
`spec/OPERATIONAL_SEMANTICS.md` §4.26. **Minted 2026-10-11** (maintainer
decision) by splitting
[`OBL-ROW-REPLACEMENT-FACTOR`](#obl-row-replacement-factor--row-replacement-factorization),
whose third claim mixed a statement about the core moves with a statement about
`P-REBASE`. The entry keeps the name and the number, so existing citations
remain correct. The "deferred, and out of scope" status recorded before the
Gate 6 decision is superseded; the obligation is in scope as the generative
claim about the admitted conditional cell.

**Intended mechanization status:** / rank-preservation slice, tracked by
. Machine-checked (Lean 4): rank preservation under
`rebaseMatrix_ok` — `sectorRank_rebaseState` and `stateK_rebaseState` in
`lean/CodeCalculus/RebaseRankSector.lean` (theorem depends on `propext` and
`Quot.sound` only; no `sorry`/`native_decide`). The
mechanized result is rank preservation under `rebaseMatrix_ok`, not the
transformation-set equality stated by this obligation's conjunct 2; that
equality remains the hand derivation at `spec/OPERATIONAL_SEMANTICS.md`
§4.26.

**Statement.** Two conjuncts.

1. *(Stateable, classical; retained in `OBL-ROW-REPLACEMENT-FACTOR`.)* For a
 fixed row space $R$ of rank $m$ over the binary field, the group generated by
 row replacements $r \mapsto r+s$ — each realized as the
 `C-DELETE-CHECK` / `C-ADD-CHECK` loop — is the full basis-change group
 $\mathrm{GL}(m,2)$ acting on displays of $R$, up to row-identifier
 conventions.
2. *(Stateable since 2026-10-23.)* `P-REBASE`'s transformation set coincides
 with the basis-change group of a fixed row space, up to row-identifier
 conventions.

**Hypotheses.** Conjunct 1 needs $R$ fixed across the replacements and the
identifier conventions of I3; conjunct 2 needs the `P-REBASE` transition, which
§2 supplies for $M\in\mathrm{GL}(m,2)$ per sector.

**Conclusion.** Discharged by §4.26: conjunct 1 is proved at §4.18; conjunct 2
holds because the admitted transition's output rows are $V_\tau M$ for
$M\in\mathrm{GL}(m,2)$, so its transformation set is the basis-change group
per sector, modulo the canonical mint.

**Dependencies.** The `P-REBASE` contract (`transition-defined`, §4.26) and
`OBL-ROW-REPLACEMENT-FACTOR` for conjunct 1.

**Known edge cases and counterexamples.**

- **The discharge is modulo minting.** It is a set identification, not an
 equivalence of labeled states: the loop and the rebase command emit different
 identifiers on distinct paths, and their outputs are not $\equiv$ (§4.26,
 *Not claimed*). Factorization of a semantically labeled derivation is
 `OBL-DERIVED-TERM-FACTORIZATION`, not this entry.
- **The pre-2026-10-23 reading is superseded.** Before the Gate 6 decision,
 `P-REBASE` had no grammar production and conjunct 2 could not be phrased;
 that reading is retained here only as history.
- **The MVP half is not evidence for this.** `W7` shows the loop is not a
 presentation identity ($A_3\not\equiv A$; `used` grows) — evidence against the
 presentation-level comparison, and nothing about the row-space-level
 identification.
- **D-6's `candidate` cap is unaffected.** This obligation is not the
 canonicalization transport that lifts the cap; that is
 `OBL-PRESENTATION-CONJUGATION` together with the judgment-transport condition
 in §4.

---

## `OBL-FIXED-NAMESPACE-REACHABILITY` — Fixed-namespace reachability and connectivity

**Taxonomy IDs:** `C-DELETE-CHECK`, `C-ADD-CHECK`, `C-SEQUENCE`

**Semantic-contract field:** not applicable as a per-operation contract claim;
metatheorem over the transition system. It grounds the fixed-namespace
reachability tier of §2.

**Claim shape:** metatheorem entry (explicit schema exception — see
[`CLAIMS.md`](CLAIMS.md) *Claim shape and evidence
status*; a red-team review).

**Evidence status:** `proved` (hand derivation `spec/OPERATIONAL_SEMANTICS.md`
§4.17, 2026-10-20).

**Classification:** metatheorem

**Discharged through:** `stdCSS-3` (explicitly restricted to fixed-namespace
kernel `C-DELETE-CHECK` / `C-ADD-CHECK` / `C-SEQUENCE` paths up to canonical
identifier allocation under remaining H-4 identifier capacity;
`spec/OPERATIONAL_SEMANTICS.md` §4.17, §4.40, 2026-11-18).

**Ledger status:** proved (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.17, 2026-10-20), scoped to the all-deletions-first route.

**Intended mechanization status:** Lean metatheorem after the kernel slices; it is the
fixed-namespace reachability tier of §2, which
`OBL-ELEMENTARY-CODE-REACHABILITY` (the corrected Gate 7 reachability theorem) extends
across qubit namespaces.

**Statement.** Let $C_0$ and $C_1$ be well-formed phase-insensitive CSS states
on the same finite qubit namespace. Then $C_1$ is reachable from $C_0$ by a
finite `C-SEQUENCE` of `C-DELETE-CHECK` and `C-ADD-CHECK` applications,
starting from any presentation of $C_0$ and reaching the **supports** of any
presentation of $C_1$ with canonically minted identifiers ( disposition:
scoped to canonical identifier allocation; exact labeled reachability is out of
scope). At the level of row-space effects, the connecting path can be chosen
with all deletions first and all additions after.

**Hypotheses.**

- Both endpoints are well-formed (each sector's rows lie in the orthogonality
 complement of the other) over the same qubit namespace; the namespace is
 fixed, and `n`-changing moves of the `E-*` layer are out of scope.
- The phase-insensitive state model of [`STATE_MODEL.md`](STATE_MODEL.md); the intersection of the $X$- and
 $Z$-row spaces need not be trivial (the glossary allows $Y$-type products).
- Basis adaptation along the path uses the row-replacement loop of
 `OBL-ROW-REPLACEMENT-FACTOR`.
- No metric requirement is imposed on the path.

**Conclusion.**

- Connectivity: the well-formed state space at fixed namespace is connected
 under the core row moves — a generation-completeness (reachability) result at
 fixed $n$.
- Explicit path: **superseded by the all-deletions-first route**
 (delete every displayed row to the zero state, then add all of $C_1$'s rows),
 which passes through the zero row space and needs neither basis adaptation
 nor cross-sector permutation. The earlier contraction-to-intersection path
 (contract to the intersection, then expand) is retained as a pointer only.
- Basis transitivity: any target presentation is reachable, since
 row-replacement loops generate all basis changes of a fixed row space over the
 binary field (as in `OBL-ROW-REPLACEMENT-FACTOR`), up to canonical identifier
 allocation (disposition, below).

**Dependencies.** `OBL-ROW-REPLACEMENT-FACTOR` (basis adaptation); cross-sector
conditional permutation (applicability of the contraction-first serialization);
; .

**Known edge cases and counterexamples.**

- The claim is structural only. Connecting paths may raise $k$ substantially —
 deletion phases raise $k$ — and may destroy distance entirely: a counterexample
 to reading this as distance-safe reachability. Distance-safe reachability is a
 strictly harder question, constrained by the hardness of exact distance
 ( §3.1).
 **Correction (a red-team review — adopted, disposition below):** $k$ is bounded at
 fixed $n$: since $X\subseteq Z^\perp$ implies $\dim X+\dim Z\le n$, every
 valid intermediate state has $0\le k\le n$. Path length and the number of
 oscillations may be unbounded; $k$ itself is not.
- When neither endpoint row space contains the other, no $k$-monotone path
 exists; any claim of monotone reachability is false.
 **Correction (a red-team review — adopted, disposition below):** the original
 parenthetical explanation ("the bridge forces a pass through the
 intersection") is false for arbitrary paths. Witness: on $Q=\{1,2\}$, $Z=0$,
 $X_0=\mathrm{span}\{1\}$, $X_1=\mathrm{span}\{2\}$: add an $X$-row
 on qubit 2, then delete the original row on qubit 1 — the path passes through
 $\mathrm{span}\{1,2\}$ and never through $X_0\cap X_1=0$, with $k$
 values $1,0,1$. What remains correct, and what the entry claims, is the
 nonexistence of a **monotone-$k$** path for incomparable endpoints: every
 non-skip command changes $k$ by exactly one, so monotonicity forces
 exclusively additions or exclusively deletions, which implies componentwise
 inclusion one way.
- The bridge may pass through extreme states, e.g. both row spaces trivial when
 the endpoint spaces intersect only at zero; well-formedness permits this.
- The hypotheses exclude `n`-changing moves (peeling, puncturing) and
 extended-state (subsystem) models entirely.
- **Disposition.** Both corrections above are adopted into the edge-case
 statements. The reachability claim is **scoped to canonical identifier
 allocation**, replacing the earlier "up to row-identifier conventions"
 phrase:

 - *Row-space-level reachability (adopted).* The all-deletions-first argument
 is valid: delete all displayed rows, add an independent target $X$ basis,
 then an independent target $Z$ basis; at most $2n$ commands. It requires
 **remaining capacity in the finite identifier enumeration** (I3; the H-4
 decision of 2026-10-31 replaced the earlier infinite-enumeration
 assumption, and the capacity premise is carried by the minting rules since
 2026-11-11): the path mints one identifier per addition, at most
 $n$ in all, so it exists whenever at least $n$ identifiers are unused, and
 past capacity the add step is inapplicable (§4.17). `used` stays finite along
 every path, since each command mints finitely many identifiers and paths are
 finite (the review disposition).
 - *Endpoint comparison (made explicit).* The constructed path reaches the
 target basis **supports** with canonically minted identifiers — not an
 arbitrary assignment of target identifiers or retirement history. Claims
 about labeled endpoints must state which of the two they mean.
 - *Exact labeled reachability (out of scope).* It has a concrete obstruction:
 on $Q=\{1\}$, a source with an $X$-row on qubit 1 with identifier $a$ and a
 target with a $Z$-row on qubit 1 with identifier $a$ is unreachable even
 modulo $\approx$: no command changes a surviving identifier's sector and
 deletion retires permanently (I3). The conclusion's basis-transitivity
 clause is therefore read "up to canonical identifier allocation."
 - The weaker argument needs neither cross-sector permutation nor row
 replacement and makes no distance guarantee. The earlier "pending
 disposition" framing is superseded by this block.

---

## Inventory stubs

The entries below complete the inventory (work plan *Resolve* list and
relational-core table). They were **sharpened on 2026-09-23**, after the /
artifacts landed and the walkthrough rulings fixed the naming and comparison
conventions. Each statement is now precise and asserts no more than its `open`
evidence status licenses (no available argument yet).

**Sharpening conventions (fixed 2026-09-23).**

- $\equiv$ — observational equality of states: **identical `Q`, identical
 labeled rows, and identical `used`**, per [`STATE_MODEL.md`](STATE_MODEL.md)
 §2, which is the authority for equality; row order is not read, and `Q` is
 read as a set. The `steps` log may differ, being semantically inert
 ([`STATE_MODEL.md`](STATE_MODEL.md) §2, §5). Obligation statements quantify
 states modulo $\equiv$. The `Q` clause was added 2026-10-29;
 the three entries that conclude in $\equiv$ (`OBL-PRIMITIVE-DETERMINISM`,
 `OBL-FRAME-LAW`, `OBL-DIRECT-SUM-LAWS`) carry their re-evidence inline.
 **Corrected 2026-10-13.** This bullet previously read *"identical `Q`,
 `rows_*`, `id`, and `sector` fields"* and omitted `used`. That wording is
 fixed 2026-09-23 and **predates the disposition**, which made
 `used` semantic and put it inside $\equiv$. It is superseded and kept only for
 provenance; nothing may cite it. No obligation statement changes meaning — the
 rest of this file already read $\equiv$ in the corrected sense, citing `used`
 growth as what *breaks* equality in `OBL-ROW-REPLACEMENT-FACTOR`
 ($A_3\not\equiv A$) and `OBL-PARTIAL-INVERSE-LAWS` (add-then-delete endpoint
 not $\equiv$), and enumerating the `used` set among the unions in
 `OBL-DIRECT-SUM-LAWS`. This bullet was the sole outlier.
- $\approx$ — presentation equivalence: relabeling transport of qubits,
 displayed rows, identifiers, and sector labels (proposal §3.2).
- Fresh identifiers are minted by the canonical rule (I3), so every MVP
 primitive is deterministic; displayed rows are finite unordered sets. The
 determinism claim made in this convention is discharged per primitive by
 `OBL-PRIMITIVE-DETERMINISM`.

The entries are ordered roughly by the plan's dependency order and preserve the
entry format above.

## `OBL-PRIMITIVE-DETERMINISM` — Functional update of every MVP primitive

**Taxonomy IDs:** `C-SKIP`, `C-DIRECT-SUM`, `C-DELETE-CHECK`, `C-ADD-CHECK`,
`C-SEQUENCE`.

**Semantic-contract field:** per-primitive fields 3 (state update) and 4
(presentation update) of the contract schema; admission rule item 2
(applicability domain).

**Claim shape:** `equality` — **Evidence status:** `proved` (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.8, 2026-10-20).

**Classification:** metatheorem.

**Discharged through:** `stdCSS-3` (single-valuedness on fixed presentations
discharged across all admitted `stdCSS-3` commands — including `C-COLUMN-CNOT`,
§4.42 — and all twenty admitted `stdCSS-3` constructors, §4.34–§4.36,
§4.41–§4.47 and §4.50–§4.52; $\equiv$-input invariance under row-order permutations explicitly
restricted away from display-order-reading operations `P-REBASE`, `A-PRODUCT`,
`A-DOUBLE`, `A-CONCAT`, `A-PULLBACK`, `A-PUSHOUT`, and `PP-SCALE`;
`spec/OPERATIONAL_SEMANTICS.md` §4.8, §4.40, §4.42; mechanized by
`evalExpr_unique` and `evalTerm_unique` in
`lean/CodeCalculus/ExpandedSoundness.lean`, `eval_unique` in `Eval.lean`,
`eval_deterministic` in `KernelObligations.lean`, and `eval_cnotSwap_unique`
in `ColumnCnot.lean`).

**Ledger status:** added 2026-09-30 (logical-framework panel, §5.3) — statement fixed; proved by hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.8; evidence status `proved`. The provenance of this entry differs from those
around it: it is **not** from the work plan's *Resolve* list or
relational-core table. It formalizes a commitment the cards and
[`STATE_MODEL.md`](STATE_MODEL.md) §3 already make, and
so does not depend on the pending logical-framework decision.

**Intended mechanization status:** one Lean lemma per primitive across the
kernel slices; input to Gates 2–4. The derivation system for the annotation
layer is `not-yet-defined` until Gate 5, so no judgment-level form is claimed
here.

**Re-evidenced 2026-10-29.** The equality now reads $Q$. Each
primitive's output is a function of the semantic input state and the term
(§4.8), so two outputs agree on $Q$ as on every other field, and the
conclusion $S_1'\equiv S_2'$ stands with the added clause; status unchanged.
Lean: `eval_deterministic` gives literal equality, which implies $\equiv$
(`codeStateEquiv_of_eq`).

**Statement.** For every MVP primitive $p$ — the commands `C-SKIP`,
`C-DELETE-CHECK`, `C-ADD-CHECK`, `C-SEQUENCE`, and the expression constructor
`C-DIRECT-SUM` (two-input, not a unary command) — and every well-formed input on
which $p$ is applicable, at most one output state is produced: if
$\mathrm{Eval}(p,S,S_1')$ and $\mathrm{Eval}(p,S,S_2')$ both hold
($\mathrm{EvalExpr}(e_1\oplus e_2,S_A\oplus S_B,S')$ for the constructor),
then $S_1'\equiv S_2'$. Equivalently, the transition relation of each MVP
primitive is functional on its applicability domain.

The obligation concerns **uniqueness of the output, not its existence**: an
inapplicable command has no output, which is not nondeterminism.

**Hypotheses.**

- $S$ satisfies I1–I5 ([`STATE_MODEL.md`](STATE_MODEL.md) §3).
- The applicability premises of the primitive's card
 ([`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2) hold.
- Identifier allocation is canonical (I3): the mint is the first element of the
 fixed enumeration not in `used`, and no MVP primitive takes a mint parameter.
- Every MVP primitive is parameterised entirely by explicit term data, and its
 update is a function of that data together with the complete semantic input
 state. `used` is semantic and read by the mint; `steps` is semantically inert
 and read by no rule (inventory §3), so it cannot affect the output.

**Dependencies.** (inventory §2–§3, I3); per-primitive cards;
`OBL-CROSS-SECTOR-PERMUTATION` (its case 2 is order dependence, not
nondeterminism — canonical minting removes nondeterminism, not order dependence,
per the disposition); `OBL-DIRECT-SUM-LAWS` for the direct-sum laws, whose
value claim was corrected 2026-09-30 independently of this entry.

**Known edge cases and counterexamples.**

- `C-ADD-CHECK` takes no mint parameter: the fresh identifier is fixed by the
 canonical rule over `used`. Without I3 this obligation **fails** — that was
 a red-team review's finding, and the disposition is what makes it
 hold. `Eval` is deterministic outright; there is no fresh-name choice.
- `C-DIRECT-SUM` is determined for an ordered pair once the qubit- and
 used-set-disjointness premises hold, since no renaming is performed. An
 identifier collision makes the constructor **inapplicable**, not
 nondeterministic (I3; `W15`). Corrected 2026-09-30: the card previously read
 "unique up to relabeling equivalence", which overstated the indeterminacy.
- `C-SEQUENCE` inherits determinism from its parts. When a middle command is
 inapplicable both bracketings are undefined together (`W10`) — a statement
 about the domain, not a counterexample.
- **What would falsify this.** An operation that must select among candidates
 with no canonical rule and no state field to select on. The admitted
 `E-GRAFT` transition declares its ordered row-chain in the term, so its
 operation-specific determinism is part of
 `OBL-GRAFT-TRANSITION-SOUNDNESS`. Remaining examples include `E-PUNCTURE`
 (repair choice) and `X-GAUGE-FIX` (gauge-set choice); neither may be admitted
 without declaring the choice in the term or fixing a canonical rule.

## `OBL-WELL-FORMEDNESS-PRESERVATION` — Output well-formedness of every primitive

**Taxonomy IDs:** `C-SKIP`, `C-DIRECT-SUM`, `C-DELETE-CHECK`, `C-ADD-CHECK`, `C-SEQUENCE`, `C-COLUMN-CNOT`, `E-SPLIT` (2026-11-25, §4.48);
constructor instances `L-HGP`, `L-LIFTED`, `L-GROUP-ALGEBRA`, `A-CONCAT`
(2026-11-11), `L-BALANCED`, `L-TANNER`, `L-TILE`, `A-PRODUCT`,
`A-DOUBLE` (2026-11-11), `L-NESTED-CSS` (2026-11-13), `L-MAPPING-CONE` (2026-11-18), `L-EMPTY`, `L-FREE`, `A-PULLBACK`, `A-PUSHOUT` (2026-11-19), `L-PAIR-PARTITION`, `PP-SCALE` (2026-11-22), and `L-BRUHAT`, `L-MONOMIAL`, `L-BOOTSTRAP`, `L-SHEAF`, `L-CLIFFORD-IMAGE` (2026-11-27).

**Semantic-contract field:** admission rule item 4 (`state-sound`).

**Claim shape:** `preservation` — **Evidence status:** `proved` (MVP instances:
`C-SKIP`, `C-DELETE-CHECK`, `C-ADD-CHECK`, `C-DIRECT-SUM`, `C-SEQUENCE`);
`proved` for the four typed constructors admitted 2026-11-11 (`L-HGP`,
`L-LIFTED`, `L-GROUP-ALGEBRA`, `A-CONCAT`; hand derivation
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.34, generalized to
finite nonabelian groups for `L-LIFTED` and `L-GROUP-ALGEBRA` in §4.44:
the retained display is independent and spans, and the natural rows of each
constructor have pairwise even overlap); `proved` for the five typed
constructors admitted the same day (`L-BALANCED`, `L-TANNER`,
`L-TILE`, `A-PRODUCT`, `A-DOUBLE`; hand derivation §4.35, generalized to
finite nonabelian groups for `L-BALANCED` in §4.44: the overlap is
derived for `A-PRODUCT` and `L-BALANCED` and is an applicability premise of
the other three), `A-PRODUCT` under repair (a) (see below); `proved` for
`L-NESTED-CSS`, admitted 2026-11-13 (hand derivation §4.36:
the overlap is the applicability premise); `proved` for `L-EMPTY`, `L-FREE`,
`A-PULLBACK`, and `A-PUSHOUT`, admitted 2026-11-19 (hand
derivation §4.43); `proved` for `L-PAIR-PARTITION`, admitted 2026-11-22 (hand
derivation §4.46: paired relative-affine orthogonality and retained display;
Lean `evalExpr_pairPartition_wf`), and `PP-SCALE`, promoted 2026-11-22 (hand
derivation §4.47; Lean `evalExpr_ppScale_wf`); `proved` for `L-BRUHAT`,
`L-MONOMIAL`, and `L-BOOTSTRAP`, admitted 2026-11-27 (hand derivations
§4.50–§4.52: thinness, the downset conditions, and the bootstrap equation;
Lean `evalExpr_bruhat_wf`, `evalExpr_monomial_wf`, `evalExpr_bootstrap_wf`
from the commutation premise, which `wf_monomialState` and `wf_bootState`
derive for `L-MONOMIAL` and `L-BOOTSTRAP`, §4.71); `proved` for `L-SHEAF`, admitted 2026-11-27
(hand derivation §4.54: the natural-row overlap is the cochain condition
$\delta^i \delta^{i-1} = 0$, an applicability premise; Lean
`evalExpr_sheaf_wf`). The instance is
`open` for any later-layer constructor not yet admitted.

**Ledger status:** MVP instances proved by dated hand derivation
`spec/OPERATIONAL_SEMANTICS.md` §4.7; statement fixed against
the conventions above. The later-layer constructor instance is `proved` for
the nine constructors admitted 2026-11-11 (§4.34, §4.35, and §4.44), for
`L-NESTED-CSS` (§4.36), for `L-EMPTY`, `L-FREE`,
`A-PULLBACK`, and `A-PUSHOUT` (§4.43), for `L-PAIR-PARTITION` (§4.46), for
`PP-SCALE` (§4.47), for `L-BRUHAT`, `L-MONOMIAL`, `L-BOOTSTRAP`
(§4.50–§4.52), for `L-SHEAF` (§4.54), and for `L-CLIFFORD-IMAGE` (§4.55).

**Discharged through:** `stdCSS-3` (discharged for all admitted operations and
constructors: kernel five §4.7, `E-GRAFT` §4.12, six Gate 6 CSS cells
§4.26–§4.31, and ten `stdCSS-3` constructors §4.34–§4.36; explicitly restricted
away from unadmitted candidates, which remain `open`;
`spec/OPERATIONAL_SEMANTICS.md` §4.40, 2026-11-18). The v0.3.x inventory of `spec/VERSIONING.md` §5.2 is derived at §4.41–§4.47, and the 2026-11-27 constructors of §5.3a at §4.50–§4.52.

**Intended mechanization status:** one Lean lemma per kernel slice; input to
Gates 2–4. Machine-checked (Lean 4, `lean/CodeCalculus/WellFormedness.lean`,
no `sorry`, no `native_decide`): the `C-SKIP`, `C-DELETE-CHECK`,
`C-ADD-CHECK`, and `C-SEQUENCE` instances, as `wf_deleteState` (any
deletion), `wf_addState` (under the `C-ADD-CHECK` premises), and `wf_of_eval`
and `wf_of_eval_all` (`lean/CodeCalculus/EvalWellFormedness.lean`: every
evaluation, sequencing by induction on the evaluation, the Gate 6 cells and
`Command.cnotSwap` through their derived lemmas; no `Eval` rule carries an
output well-formedness premise, §4.85). The `C-DIRECT-SUM` instance is mechanized as
`directSum_wellFormed`; the
graft's preservation (§4.12) is mechanized as `wf_graftState` and
`wf_graft_of_eval` (`lean/CodeCalculus/GraftWellFormedness.lean`,
no `sorry`, no `native_decide`) under the transition's premises, with I2
derived by rank counting from the `k`-preservation premise and the dimension
bound `ranksFit_of_wf` (`lean/CodeCalculus/RanksFit.lean`);
`wf_of_eval_all` there lifts preservation to every command. The rebase's
output well-formedness, which `Eval.rebase` carries as a premise, is derived
from the parent's well-formedness and the matrix's invertibility by
`wf_rebaseState` (`lean/CodeCalculus/RebaseWellFormedness.lean`,
no `sorry`, no `native_decide`), so that premise is redundant for the rebase
(`eval_rebase_of_wf`). The same holds for `E-LOCAL-HADAMARD` at $T = Q$ and
$T = \varnothing$, `E-PUNCTURE`, and `E-PEEL`: `wf_hadamardState`,
`wf_punctureState`, and `wf_peelState`
(`lean/CodeCalculus/Gate6WellFormedness.lean`, no `sorry`, no
`native_decide`) derive the child's well-formedness from the parent's, with
introduction lemmas `eval_hadamard_of_wf`, `eval_puncture_of_wf`, and
`eval_peel_of_wf`. The peel derivation does not use the rule's zero-check
guard. Since 2026-12-11 the rules carry no output well-formedness premise
(§4.85). `wf_extendState`
(`lean/CodeCalculus/ExtendWellFormedness.lean`) derives it for `E-EXTEND`
from the parent's well-formedness and `extend_ok`, and
`wf_splitHadamardState` and `stateK_splitHadamardState`
(`lean/CodeCalculus/SplitHadamardWellFormedness.lean`) derive the
child's well-formedness and $k'=k$ for `Eval.hadamardSplit` from the parent's
well-formedness and the splitting guard (neither is a premise of the rule
since 2026-12-11), with introduction lemmas `eval_extend_of_wf` and
`eval_hadamardSplit_of_wf`. Mint capacity stays a premise.
For `Eval.cnotSwap`, `wf_cnotSwapState`
(`lean/CodeCalculus/CnotWellFormedness.lean`) derives the child's
well-formedness from the parent's and the invertibility of $U$ (§4.42),
with the introduction lemma `eval_cnotSwap_of_wf`. No `Eval` rule carries
an output well-formedness premise (maintainer decision 2026-12-11,
question Q1, §4.85): `wf_of_eval_all`
(`lean/CodeCalculus/EvalWellFormedness.lean`) proves every `Eval` child
well formed from the parent's well-formedness through these lemmas. For
`E-GLUE`, `EvalExpr.glue` takes the order-wise seam conditions of §4.31
(`SeamsAdmissible`) as its premise; `wf_glueState_of_seamsAdmissible`
derives the glued state's well-formedness from them and the factors',
`wf_glueState_iff_seamsAdmissible` shows the conditions are also necessary,
and `glue_seamVsFactor_insufficient` shows the seam-against-factor checks
alone do not suffice (§4.76).
The later-layer constructor instance is mechanized in part for
the four admitted constructors (
`lean/CodeCalculus/ConstructorWellFormedness.lean` and
`ConstructorOrthogonality.lean`): the retained display is well-formed when
the natural rows have pairwise even overlap, and that overlap is proved for
all four: for `L-HGP` in `ConstructorOrthogonality.lean`, and for
`L-LIFTED`, `L-GROUP-ALGEBRA`, and `A-CONCAT` in `ConstructorOverlap.lean`
(including the nonabelian Cayley-table left/right regular representation overlap
`cayleyTwoblock_naturalOrthogonal`, `cayleyLift_naturalOrthogonal`,
`wf_cayleyTwoblockState`, `wf_cayleyLiftState`, and `s3_twoblock_wf`), so every
evaluation of the four yields a well-formed state
with no hypothesis. Of the closed forms for $k$, those of
`L-GROUP-ALGEBRA` and of `A-DOUBLE` with the empty wiring are proved
(`ConstructorRankTyped.lean`, `ConstructorRank.lean`), that of `A-CONCAT`
is proved together with the retention of every natural row
(`ConcatRetention.lean`), and those of `L-HGP` and `A-PRODUCT`
are proved in `ClosedK.lean`. The four rank statements they rest on
(`hgp_rankX`, `hgp_rankZ`, `product_rankX`, `product_rankZ`) were axioms
of `lean/extra/ClosedK.lean` from 2026-11-16 and are theorems since
2026-11-24 (`AXIOMS.md`). The five constructors of
have Lean productions since
(`lean/CodeCalculus/ConstructorAssembly.lean`): the overlap is proved for
`A-PRODUCT`, is a premise of the rules of `A-DOUBLE`, `L-TANNER`, and
`L-TILE`, and is proved for `L-BALANCED` on every typed input
(`BalancedOverlap.lean`), so every evaluation of the five
yields a well-formed state with no hypothesis.
`L-NESTED-CSS` has a Lean production whose rule carries the
overlap as a premise (`evalExpr_nested_wf`).
Evidence status unchanged.

**Independent-display repair (a).** A later-layer algebraic constructor whose
natural rows may be redundant returns an **independent display** and carries
retained-presentation data of `P-REBASE` shape
([`TAXONOMY.md`](TAXONOMY.md) §2.13). I2, I5, and the `C-ADD-CHECK`
independence premise are unchanged. The constructor depends on its input
presentation, and any judgment transport over it inherits that dependence
(`OBL-JUDGMENT-TRANSPORT`). The repair discharges nothing by itself: each
admitted constructor's well-formedness rests on its own derivation, cited
above (`A-PRODUCT`, the CSS tensor product instance of that record: §4.35).
Other product structures have no production, and the obligation is `open` for
them.

**Statement (restated per the disposition).** For each MVP *command*
(`C-SKIP`, `C-DELETE-CHECK`, `C-ADD-CHECK`, `C-SEQUENCE`) and every applicable
transition $\mathrm{Eval}(\mathit{op},S,S')$, and for the expression
constructor `C-DIRECT-SUM` every applicable two-input judgment
$\mathrm{EvalExpr}(e_1\oplus e_2,\ S_A\oplus S_B)$ (it is not a unary
command), the output satisfies `WellFormedCSS`: invariants I1–I5 hold of $S'$
after the field updates of
[`STATE_MODEL.md`](STATE_MODEL.md) §4.

**Disposition.** The original
one-$\mathrm{Eval}$ form quantified over a unary judgment that direct sum
does not have; the restated statement splits the two judgment forms, matching
the `C-DIRECT-SUM` card's worked derivation shape
([`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2). The earlier
"well-formedness preservation scope" qualification at
 is superseded
by this block.

**Hypotheses.** $S$ satisfies I1–I5; the applicability premises of the
primitive's card ([`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2) hold.

**Dependencies.** (`spec/STATE_MODEL.md §3`); cards.

**Known edge cases and counterexamples.**

- Deletion cannot violate $X\perp Z$ (removing rows shrinks a row space);
 addition relies on its opposite-sector commutation premise; direct sum on
 qubit- and identifier-disjointness (`W15`).

## `OBL-SKIP-IDENTITY` — Skip identity

**Taxonomy IDs:** `C-SKIP`, `C-SEQUENCE`.

**Claim shape:** `equality` — **Evidence status:** `proved`.

**Classification:** metatheorem.

**Discharged through:** `stdCSS-3` (discharged for all admitted commands of
`stdCSS-3`, including `C-COLUMN-CNOT`, since no admitted command reads `steps`;
`spec/OPERATIONAL_SEMANTICS.md` §4.6, §4.40 item 3, §4.42; mechanized for
every command by `eval_skip_seq_iff` and `eval_seq_skip_iff` in
`lean/CodeCalculus/Gate6WellFormedness.lean`, of which
`eval_cnotSwap_skip_left` and `eval_cnotSwap_skip_right` in
`lean/CodeCalculus/ColumnCnot.lean` are instances).

**Ledger status:** sharpened 2026-09-23 — statement fixed against the
conventions above; **proof discharged** at
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4. The evidence status
moves `open` → `proved` because a derivation is now in this repository
(`AGENTS.md`, *Claim-status discipline*: `proved` is the evidence status,
`established` its proposal-side tag). **No promotion occurs here**: `promoted` is
a review disposition requiring an independent review and maintainer confirmation
(`AUTHORITY.md` §B1–§B2), and the claim is `proved` and not yet `promoted` — the
normal state. The derivation is re-derived mechanically in Lean
(*Intended mechanization status*).

**Intended mechanization status:** Lean theorem in the sequencing slice; Gate 3 input.

**Statement.** For every command $m$ and well-formed $S$:
$\mathrm{Eval}(m,S,S')$ holds if and only if
$\mathrm{Eval}(\mathrm{skip};m,S,S'')$ if and only if
$\mathrm{Eval}(m;\mathrm{skip},S,S''')$, where $S''$ and $S'''$
agree with $S'$ up to $\equiv$ (they add only a `skip` record to `steps`).

**Hypotheses.** $m$ well-typed; $S$ satisfies I1–I5.

**Dependencies.** [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2 (`C-SEQUENCE` card).

**Known edge cases and counterexamples.**

- $\mathrm{skip};\mathrm{skip}$ is the degenerate case; the `steps`
 records differ across the three forms, which is why the statement is modulo
 $\equiv$.

## `OBL-SEQUENCE-ASSOCIATIVITY` — Sequencing associativity and denotational adequacy

**Taxonomy IDs:** `C-SEQUENCE`.

**Claim shape:** `equality` — **Evidence status:** `proved` (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.8, 2026-10-20).

**Classification:** metatheorem.

**Discharged through:** `stdCSS-3` (discharged for all admitted commands of
`stdCSS-3`, including `C-COLUMN-CNOT`: associativity is parametric in `Command`,
and denotational adequacy holds via single-valuedness of `Eval`;
`spec/OPERATIONAL_SEMANTICS.md` §1a, §4.8, §4.40 item 4, §4.42; mechanized
over `Command.cnotSwap` by `seq_assoc_fwd`, `seq_assoc_bwd`, `denote_eval`,
`denote_seq_assoc`, and `eval_cnotSwap_seq_assoc`).

**Ledger status:** proved (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.8, 2026-10-20).

**Intended mechanization status:** Lean theorem in the sequencing slice; Gate 3 input.

**Statement.** $(m_1;m_2);m_3\equiv m_1;(m_2;m_3)$ as partial state
transformers — literally equal, `steps` included, since step-log concatenation
is associative — and the big-step relation is adequate for the conventional
left-to-right reading (proposal §4: associativity and denotational adequacy are
proof obligations, not assumed equations).

**Note.** The denotation the adequacy half is stated
against is the derived denotation at
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §1a:
$\llbracket m\rrbracket(S) = \mathsf{some}\ S'$ iff
$\mathrm{Eval}(m,S,S')$. This note adds the pointer only; the
obligation's status is unchanged.

**Hypotheses.** Well-typed commands; $S$ satisfies I1–I5.

**Dependencies.** (`C-SEQUENCE` card).

**Known edge cases and counterexamples.**

- When a middle command is inapplicable, both bracketings must be undefined
 together (`W10`).

## `OBL-CROSS-SECTOR-PERMUTATION` — Cross-sector conditional permutation

**Taxonomy IDs:** `C-DELETE-CHECK`, `C-ADD-CHECK`, `C-SEQUENCE`.

**Claim shape:** `equality` — **Evidence status:** `proved` (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.10, 2026-10-20).

**Classification:** metatheorem.

**Discharged through:** `stdCSS-3` (explicitly restricted to opposite-sector
kernel single-check commands `C-DELETE-CHECK` and `C-ADD-CHECK` under
`C-SEQUENCE`, excluding `E-GRAFT` and Gate 6 commands; exhaustive four-case
classification and side condition $\Pi$ stand under H-4 capacity;
`spec/OPERATIONAL_SEMANTICS.md` §4.10, §4.40, 2026-11-18).

**Ledger status:** proved (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.10, 2026-10-20).

**Disposition.** The three-case analysis is confirmed non-exhaustive. Adopt the
missing fourth case rather than strengthen the equivalence: the outputs of case
2 differ only in canonical identifier allocation, and no admitted equivalence
identifies them — $\equiv$ requires identical labeled rows, and $\approx$
transports sector labels with their rows (relabeling preserves sectors), so the
identifier-to-sector assignment is invariant under both. Making them equivalent
would require quotienting identifier allocation, contradicting the ratified
identifier-visibility ruling. Canonical minting removes
nondeterminism, not order dependence. The statement below is restated
accordingly; the earlier "pending disposition" correction is superseded by this
block.

**Intended mechanization status:** Lean theorem joining the generic-core slices; input to Gate 5 judgment transport.
Mechanized over `Eval`, with the applicability premises of each order, in
`lean/CodeCalculus/KernelPermutation.lean`. Delete/delete:
`eval_delete_delete_iff` and `delete_delete_applicable_iff`, with
`cmdAgree_delete_delete` (`CommandEquivalence.lean`) for Case 1.
Delete/add: `delete_add_results_eq` (Case 1 whenever both orders apply, so
never Case 2), `eval_add_delete_to_delete_add` (no reverse single-order
case when the deleted identifier is not the minted one; the mint-binding
counterexample is `not_cmdEquiv_add_delete_minted`), and, for a row of the
opposite sector, `delete_add_applicable_iff`, `delete_add_case3_iff` and
`delete_add_cases` (Case 3 exactly when delete-then-add applies and the
added support anticommutes with the deleted row). Add/add:
`add_add_applicable_iff`, `add_add_applicable_comm` (never Case 3),
`add_add_not_applicable_of_odd` (Case 4), and `add_add_results_transpose`:
when both orders apply, the results share $Q$ and $\mathsf{used}$, are
$\equiv$-equal after transposing the two minted identifiers, and are not
$\equiv$-equal (Case 2, never Case 1). The H-4 capacity premise is carried
as the mint-capacity conjunct of the `C-ADD-CHECK` premises.

**Statement (restated per the disposition).** For commands $m_1, m_2$ whose
applicability on any state is order-independent, exactly one of the following
holds for $m_1;m_2$ and $m_2;m_1$:

1. both apply and the outputs are $\equiv$-equal;
2. both apply and the outputs are **not** $\equiv$- or $\approx$-related —
 under the canonical mint this arises exactly when both orders are applicable
 but the identifier-to-sector allocation differs;
3. exactly one order applies (identifying which);
4. neither applies.

The characterization must show every pair falls into exactly one case and
identify side conditions $\Pi(m_X,m_Z,S)$ that select case 1 over case 2.

**Hypotheses.** $m_X$ and $m_Z$ are single MVP commands of opposite sector type
over the same well-formed $S$; applicability as in the cards
([`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2).

**Dependencies.** ; `OBL-SEQUENCE-ASSOCIATIVITY`.

**Known edge cases and counterexamples.**

- `W8` is case 3 (the earlier case (b)): one order applies and the other has
 no derivation. Any candidate $\Pi$ must classify this pair correctly.
- **Counterexample (a red-team review) — now the case-2 witness:** $Q=\{1,2\}$, no
 displayed rows, no used identifiers; $m_X$ adds an $X$-row on qubit 1 and
 $m_Z$ adds a $Z$-row on qubit 2. Both orders apply; $m_X;m_Z$ allocates
 $(X,1)\mapsto i_0,(Z,2)\mapsto i_1$ and $m_Z;m_X$ the swap. The outputs are
 neither $\equiv$ (the identifier-to-sector assignments differ) nor $\approx$
 (qubit relabeling preserves sector labels and identifiers). Retained as the
 motivating witness for case 2.
- The earlier "required correction" bullet (add the fourth case, or weaken the
 comparison) is superseded by the disposition above: the fourth case is
 adopted.

## `OBL-PARTIAL-INVERSE-LAWS` — Partial-inverse laws

**Taxonomy IDs:** `C-ADD-CHECK`, `C-DELETE-CHECK`.

**Claim shape:** `equality` — **Evidence status:** `proved` (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.9, 2026-10-20).

**Classification:** lemma.

**Ledger status:** sharpened 2026-09-23 — statement fixed against the conventions above; proved by hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.9; evidence status `proved`.

**Intended mechanization status:** Lean lemmas joining the deletion and addition slices;
input to the `C-DELETE-CHECK` partial-inverse contract field.

**Statement.** `C-ADD-CHECK` followed by `C-DELETE-CHECK` on the added row
restores the displayed rows and row space exactly (the endpoint differs from
the start only in `used` and `steps`; see the identifier-history edge case
below); the converse order restores the row space and displayed rows but mints
a fresh identifier (I3), so it fails
$\equiv$-identity exactly by the renaming the ratified identifier-visibility
reading forbids. Multiplicity is recorded.

**Correction ( disposition, 2026-09-26).** Under the disposition the
add-then-delete clause is **not** a state identity: the endpoint's `used` set
strictly grows (the minted identifier is retired but retained), and $\equiv$
now requires identical `used`. The clause holds as an identity of displayed
rows and row spaces only; any state-level identity claim is dropped. This
correction is in force; the statement above has been aligned with it.

**Hypotheses.** Retained-row provenance data (`steps`,
[`STATE_MODEL.md`](STATE_MODEL.md)); identifier
non-reuse and the canonical mint (I3).

**Dependencies.** [`STATE_MODEL.md`](STATE_MODEL.md) provenance rules; `OBL-ROW-REPLACEMENT-FACTOR`.

**Known edge cases and counterexamples.**

- The $s=0$ degenerate case of the row-replacement loop (`W7`) is the converse-order case: row space and displayed supports are restored, the state is not.
- Fresh identifiers make the inverse non-unique: the presentation is not
 recovered without retained data.
- Identifier history (a red-team review — RESOLVED, disposition 2026-09-26): the
 add-then-delete endpoint is **not** $\equiv$ to the start: retirement is
 recorded semantically in `used` (which strictly grows), and $\equiv$ requires
 identical `used`. The clause is therefore read as an identity of displayed
 rows and row space, not of states; the earlier "pending disposition"
 qualification is superseded by the correction above.

## `OBL-FRAME-LAW` — Frame law for direct-sum blocks

**Taxonomy IDs:** `C-DIRECT-SUM`, `C-DELETE-CHECK`, `C-ADD-CHECK`, `C-SEQUENCE`.

**Claim shape:** `equality` — **Evidence status:** `proved` (deletion clause); `conditional` (addition clause, subject to the allocation-compatibility premise) — hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.9, 2026-10-20.

**Classification:** lemma.

**Ledger status:** proved (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.9, 2026-10-20).

**Disposition.** The addition clause is confirmed false as written (additions
take typed vectors, not live generator identifiers). Adopt the **split** into a
 deletion clause and a conditional addition clause with different hypothesis
shapes, rather than a weakened uniform statement. The disposition
supplies what the red-team observation said was missing: `used` is semantic and
`C-DIRECT-SUM` disjointness is over complete used-sets, so the historical
variant below is either rejected at the sum or handled by the
allocation-compatibility premise. The statement below is restated accordingly;
the earlier "pending disposition" correction is superseded by this block.

**Intended mechanization status:** Lean lemma joining direct sum with the
deletion and addition slices; input to
 composition judgments. Machine-checked (Lean 4,
`lean/CodeCalculus/KernelObligations.lean`, no `sorry`, no `native_decide`):
the deletion clause at the state level, `frame_law_delete_left` and
`frame_law_delete_right`; the addition clause, `frame_law_add`: applicability splits per block (`frame_law_add_applicable_iff`)
and, under the premise `canonicalMint (A.used ++ B.used) = canonicalMint
A.used`, the result is `A' ⊕ B` up to `≡` (`frame_law_add_equiv`), with
`A' ⊕ B` a derivable direct sum (`frame_law_add_directSum_evalExpr`). The
premise is characterized by `canonicalMint_append_eq_iff` and shown necessary
by the two-state witness `frame_law_add_needs_mint_premise`. Hypotheses beyond
the `C-DIRECT-SUM` premises: the candidate support lies in $Q_A$, and the
displayed supports of each summand lie in that summand's namespace (a conjunct
of well-formedness, taken on its own). Evidence status unchanged: this is
mechanization progress, not a status upgrade.

**Re-evidenced 2026-10-29.** The equality now reads $Q$. The
deletion clause is a literal equality of states (`frame_law_delete_left`,
`frame_law_delete_right`); in the addition clause both sides have namespace
$Q_A\sqcup Q_B$, since `addStab` keeps the namespace and the sum unions it, so
`frame_law_add_equiv` carries the new clause by reflexivity and the status is
unchanged.

**Statement (restated per the disposition).**

- **Deletion clause (unconditional).** $\mathrm{delete}_r$ with $r$ a
 displayed row of $A\oplus B$ is applicable iff $r$ is displayed in exactly one
 summand, and then $\mathrm{Eval}(\mathrm{delete}_r,\ A\oplus B,\
 C_A'\oplus B)$ where $C_A'$ is the summand's deletion result. Proof shape:
 displayedness and independence are per-block; the used-set bookkeeping is
 per-block (the retired identifier stays in the owning summand's `used`).
- **Addition clause (conditional).** $\mathrm{addStab}_r$ with
 $\mathrm{supp}(r)\subseteq Q_A$ is applicable on $A\oplus B$ iff it is
 applicable on $A$ (orthogonality and membership split per block because $r$
 annihilates $Z_B$ and cannot meet $X_B$), and then the result is $A'\oplus B$
 **provided the allocation-compatibility premise holds**:
 $\mathrm{mint}(\mathsf{used}_A)\notin\mathsf{used}_B$, equivalently
 $\mathrm{mint}(\mathsf{used}_A\cup
 \mathsf{used}_B)=\mathrm{mint}(\mathsf{used}_A)$, so the sum's mint
 equals the summand's mint. Every identifier before
 $\mathrm{mint}(\mathsf{used}_A)$ in the fixed enumeration lies in
 $\mathsf{used}_A$, so under used-set disjointness the premise says that
 $\mathsf{used}_B$ starts strictly after $\mathrm{mint}(\mathsf{used}_A)$.
 Identifier-disjointness of the summands does **not** imply the premise: with
 $\mathsf{used}_A=\{0\}$, $\mathsf{used}_B=\{1\}$ the sets are disjoint and
 $\mathrm{mint}(\mathsf{used}_A)=1\in\mathsf{used}_B$. Without the premise the
 sum's `addStab` is still applicable but mints a different identifier, and the
 right-hand side is not a `C-DIRECT-SUM` output. The premise is therefore a
 hypothesis, not a consequence of the kernel premises (witness
 `frame_law_add_needs_mint_premise`; characterization
 `canonicalMint_append_eq_iff`).

**Hypotheses.** `C-DIRECT-SUM` premises on both sides (qubit- and
identifier-disjointness, [`STATE_MODEL.md`](STATE_MODEL.md) §4).

**Dependencies.** `OBL-DIRECT-SUM-LAWS`; `OBL-WELL-FORMEDNESS-PRESERVATION`.

**Known edge cases and counterexamples.**

- A move naming a row of the other summand must be inapplicable blockwise.
- **Counterexample (a red-team review) — retained as the motivation for the
 addition clause's hypotheses:** additions accept typed vectors, not live
 generator identifiers. Witness: empty $A$ on $\{1\}$, empty $B$ on $\{2\}$;
 adding an $X$-row on qubit 12 to the sum is applicable but names no displayed
 row of either summand; even a local addition of an $X$-row on qubit 1 to empty
 $A$ applies while naming nothing.
- **Historical variant (a red-team review):** $B$ with no live rows but a retired
 $i_0$ makes the right-hand sum either rejected or differently-identified
 under either reading of collision. Under the disposition this variant is
 resolved: used-set disjointness rejects the colliding sum outright, and the
 non-colliding case is governed by the allocation-compatibility premise.
- The earlier "required correction" bullet (split into deletion and addition
 clauses with support-locality and allocation-compatibility hypotheses) is
 superseded by the disposition above: the split is adopted.
- **Historical variant (a red-team review):** $B$ with no live rows but a retired
 $i_0$ makes the right-hand sum either rejected or differently-identified
 under either reading of collision.

## `OBL-PRESENTATION-CONJUGATION` — Presentation conjugation and relabeling congruence

**Taxonomy IDs:** `P-RELABEL`, `P-REBASE`.

**Claim shape:** `equality` — **Evidence status:** `proved` (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.25, 2026-10-23).
**Classification:** metatheorem.

**Discharged through:** `stdCSS-3` (2026-11-27: with `P-RELABEL`
admitted as the command $\mathrm{relabel}_\sigma$, discharged as a law about
commands on `C-SKIP`, `C-ADD-CHECK`, `C-DELETE-CHECK`, `C-SEQUENCE`,
`E-GRAFT`, `E-SPLIT`, and `P-RELABEL` with a permutation of $Q$, with the
relabeling after $m$ restricted to the child's namespace; `C-DIRECT-SUM` keeps
the expression-level congruence of §4.25; excluding `C-COLUMN-CNOT`, `E-DECOUPLE`, `P-REBASE`, the other Gate 6 cells,
and every expression constructor; H-4 capacity is relabeling-invariant;
`spec/OPERATIONAL_SEMANTICS.md` §4.25, §4.40, §4.56. Previously restricted to
the kernel five and `E-GRAFT` as a meta-level congruence, 2026-11-18).

**Ledger status:** proved (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.25, 2026-10-23).

**Disposition.** The same-command congruence is confirmed false for additions.
Adopt the **transported-command congruence**: deletions are identifier-stable,
additions must transport the support ($\sigma m$), and expression congruence is
scoped to relabelings that preserve the summand decomposition. The statement
below is restated accordingly; the earlier "pending disposition" correction and
the separate expression-congruence qualification are superseded by this block
(the scoping is absorbed into the statement).

**Intended mechanization status:** Lean metatheorem after the kernel slices; input to
Gate 6. **Progress (2026-11-27):** `Command.relabel` is mechanized with derived
well-formedness (`wf_relabelState`), and the deletion clause is a law about
commands (`relabel_delete_comm`, from `eval_delete_relabel` /
`eval_delete_of_relabel`, `lean/CodeCalculus/Relabel.lean`). **Progress
(2026-11-28):** the `C-SKIP` and `C-SEQUENCE` clauses are
mechanized for commands that keep the namespace (`relabelConj_skip`,
`relabelConj_seq`, over the predicate `RelabelConj`), so the law holds in
Lean for every sequence of skips and deletions. **Progress
(2026-12-10):** the addition clause is mechanized on a well-formed state for a
support presented on the namespace, inside $Q$ and sorted
(`relabel_add_comm`). It needs $S \subseteq Q$ for the same reason as the
split clause, and sortedness only because supports are presented sorted
(`relabel_add_unsorted_witness`). The permutation clause is mechanized on a
well-formed state (`relabel_relabel_comm`). The `E-SPLIT` clause is
mechanized for a part $Q_A \subseteq Q$ (`relabel_split_comm`); without it
the backward half fails (`relabel_split_outside_witness`). The composition
and inverse law is mechanized (`relabel_compose_comm`,
`relabel_inverse_skip`). The `E-GRAFT` clause is mechanized for $q \in Q$,
with the restriction of $\sigma$ to $Q \setminus \{q\}$ after the graft
(`relabel_graft_comm`, `lean/CodeCalculus/RelabelGraft.lean`). Every clause
of the law is now mechanized.
The exact interval carry of §4.56 is mechanized for the exact distance
(`exactDist_relabel`, `relabel_interval_soundness_exact`,
`lean/CodeCalculus/RelabelLedger.lean`); `propagateCmd` and `propagateGate6`
keep the sound reset for `relabel`.

**Statement as a law about commands (2026-11-27, §4.56).** For $m$ in the
scope above and $\sigma$ applicable to $S$:
$\mathrm{Eval}(m;\ \mathrm{relabel}_{\sigma_m}, S, T) \iff
\mathrm{Eval}(\mathrm{relabel}_\sigma;\ \sigma m, S, T)$, where $\sigma m$ is
the transported command below and $\sigma_m$ is $\sigma$ restricted to the
namespace of $m$'s child. That namespace is $Q(S)$ except after a graft, which
removes its qubit. The restriction is needed: unrestricted, the law is
**false** for `E-GRAFT`, because the relabeling after the graft is refused on
the smaller namespace (§4.56). The clauses below are the meta-level form it
rests on.

**Statement (restated per the disposition).** For a permitted qubit
relabeling $\sigma$ with $\tilde S=\sigma S\approx S$:

- **Deletions (identifier-stable).** $\mathrm{Eval}(\mathrm{delete}_r,
 S, S')$ iff $\mathrm{Eval}(\mathrm{delete}_r, \tilde S,
 \widetilde{S'})$, with the same identifier $r$ on both sides: identifiers
 transport with their rows, and displayedness/independence are
 relabeling-invariant.
- **Additions (support-transported).** $\mathrm{Eval}(\mathrm{addStab}_r,
 S, S')$ iff $\mathrm{Eval}(\mathrm{addStab}_{\sigma r}, \tilde S,
 \widetilde{S'})$, where $\sigma r$ is the transported support vector. The
 transported command **must** be used; minted identifiers agree because
 relabeling leaves `used` unchanged.
- **Sequences and skip** compose pointwise from the two clauses.
- **Split (identifier-stable, block-transported; 2026-11-27).**
 $\mathrm{Eval}(\mathrm{split}_{Q_A;R}, S, S')$ iff
 $\mathrm{Eval}(\mathrm{split}_{\sigma Q_A;R}, \tilde S, \widetilde{S'})$.
- **Relabeling itself (2026-11-27).** $\mathrm{relabel}_\sigma;\
 \mathrm{relabel}_\tau = \mathrm{relabel}_{\tau\circ\sigma}$, and
 $\mathrm{relabel}_\sigma;\ \mathrm{relabel}_{\sigma^{-1}}$ has the
 evaluations of $\mathrm{skip}$.
- **Expression congruence (scoped).** For $\oplus$, the congruence holds for
 relabelings applied uniformly to the whole sum: a global bijection preserves
 disjointness ($\sigma Q_A\cap\sigma Q_B=\sigma(Q_A\cap Q_B)$), and used-set
 disjointness is label-invariant. Per-summand relabelings are covered by
 composing with the sum's embedding. Relabelings that cut across a summand
 boundary are outside the congruence's scope; this scoping is part of the
 disposition.

`P-REBASE` remains deferred in the MVP: its clause cannot be exercised until
support-sensitive applicability is formalized. `C-COLUMN-CNOT` is excluded
because its argument $U$ is indexed by the position of a qubit in $Q$: a
$\sigma$ that does not preserve the order of $Q$ conjugates $U$ by the
re-sorting permutation, and that clause is not stated.

**Hypotheses.** The presentation equivalence of proposal §3.2; the
identifier-visibility reading, ratified at the walkthrough.

**Dependencies.** `OBL-DIRECT-SUM-LAWS`; .

**Known edge cases and counterexamples.**

- `W11` records the ratified reading and its rejected alternative.
- **Counterexample (a red-team review) — retained as the motivation for the
 transported-command form:** the congruence with the same command $m$ on both
 sides fails for additions. Witness: $S$ on $\{1,2\}$ has only a $Z$-row on
 qubit 1 with identifier $b$; $\sigma$ swaps qubits 1 and 2;
 $S\approx\sigma S$; the command $m$ adding an $X$-row on qubit 2 applies to
 $S$ ($2\cdot 1=0$) but fails on $\sigma S$ ($2\cdot 2=1$).
- The earlier "required correction" (transport $\sigma m$) and "additional
 qualification" (expression-congruence scoping) bullets are superseded by the
 disposition above: the transported-command form is adopted and the scoping is
 absorbed into the statement.
- `P-REBASE` is deferred in the MVP: its clause of the obligation cannot be
 exercised until support-sensitive applicability is formalized.

## `OBL-DIRECT-SUM-LAWS` — Direct-sum laws

**Taxonomy IDs:** `C-DIRECT-SUM`.

**Claim shape:** `equality` — **Evidence status:** `proved` (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.8, 2026-10-20).

**Classification:** metatheorem.

**Discharged through:** `stdCSS-3` (discharged through `stdCSS-3`: state model
and $\equiv$ unchanged after the 2026-10-29 $Q$ re-evidencing, all `stdCSS-3`
constructors yield states on this model, and the §4.37 span properties respect
$\approx$, including the frame-reading predicates of `JUDGMENT_LAYER.md` §2h
Rows C–F; `spec/OPERATIONAL_SEMANTICS.md` §4.8, §4.40, 2026-11-18; §4.53,
2026-11-27).

**Ledger status:** proved (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.8, 2026-10-20).

**Intended mechanization status:** Lean theorem in the sequencing slice; Gate 3 input.

**Re-evidenced 2026-10-29.** The equality now reads $Q$;
$Q_A\sqcup Q_B$ is a set union, associative and commutative, so both laws
stand with the added clause and the status is unchanged. Lean now carries
commutativity up to $\equiv$ (`directSum_comm_equiv`) and associativity up to
$\equiv$ (`directSum_assoc_equiv`), where before it stated only the three list
permutations.

**Statement.** On unordered presentations with the disjointness premises, direct
sum is associative and commutative as **literal equality** of states
($\equiv$): $Q$, the displayed rows, the `id` assignment, the `sector` labels, and
the `used` set are each set unions of disjoint sets, so
$(C_A\oplus C_B)\oplus C_C\equiv C_A\oplus(C_B\oplus C_C)$ and
$C_A\oplus C_B\equiv C_B\oplus C_A$. No relabeling is involved — each summand's
rows keep their own identifiers, sectors, and supports, and a summand's embedding
into the disjoint union is the identity on that summand. Separately, the
structural judgments of §7.1 respect $\approx$ (relabeling congruence), which is a
statement about presentation equivalence and not about the direct-sum laws.

**Disposition.**
This statement previously opened "Direct sum is associative and commutative up to
$\approx$", citing proposal §3.2, which said the laws hold "not by literal equality
of labeled states". The two artifacts disagreed, and this entry also disagreed
with itself: its next sentence already said both bracketings and both orders
"literally agree". Resolved in favour of literal equality, on the ground that the
$\approx$ wording is a vestige of the pre- matrix presentation, where a row
permutation was the only difference a relabeling could absorb. 's collection
convention (inventory §2: displayed rows are unordered sets, so state identity does
not depend on row order or matrix layout) removed that need, and the second
sentence of this entry already reflects the corrected view — so this was stale
propagation from a design change rather than a mathematical disagreement. Proposal
§3.2 is corrected in the same change. The $\approx$ clause on the structural
judgments is **retained**. `W14`, which already checks the laws at $\equiv$, is
unaffected and no longer in tension with this entry; the equivalence level recorded
in the qualification below is superseded by this disposition.

**Equivalence level (logical-framework panel, 2026-09-30 — recorded, then
dispositioned the same day). Superseded by the disposition above; retained as the
record of the disagreement, per `AGENTS.md`.** Two normative artifacts stated
these laws at different equivalence levels, and the direct-sum determinism
correction initially declined to choose between them:

- this entry: on unordered presentations with the disjointness premises, "both
 bracketings and both orders **literally agree** up to the summand embeddings'
 relabeling";
- the original proposal draft (an internal document that does not ship),
 §3.2: "Direct sum is associative and commutative up to this explicit
 relabeling equivalence, **not by literal equality of labeled states**."

On disjoint namespaces the summand embeddings are the identity on each summand,
so no relabeling is available to absorb and the two statements do not agree.
Evidence pointing toward literal equality: displayed rows are unordered sets
whose order does not affect state identity
([`STATE_MODEL.md`](STATE_MODEL.md) §3, *Collection
convention*); the `used`-set union is order-independent (I3); and `W14` checks
associativity and commutativity at $\equiv$. Evidence the other way: no field is
named whose presentation could differ. The statement above was left verbatim
pending a dated decision. The separately-corrected claim that the
value of $C_A\oplus C_B$ for an ordered pair is determined does not depend on
this question; see [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2,
`C-DIRECT-SUM`. **Resolution:** the ledger and proposal §3.2 are brought into
agreement with each other and with [`STATE_MODEL.md`](STATE_MODEL.md)'s collection convention by the disposition
above, which fixes the laws at $\equiv$.

**Hypotheses.** Qubit- and identifier-disjointness at each $\oplus$
([`STATE_MODEL.md`](STATE_MODEL.md) §4);
presentation equivalence.

**Dependencies.** ; `OBL-WELL-FORMEDNESS-PRESERVATION`.

**Known edge cases and counterexamples.**

- `W14` agrees with the statement but is not proof.
- `W15` shows disjointness is a premise, not a consequence.

## `OBL-JUDGMENT-TRANSPORT` — Judgment transport through sequences

**Taxonomy IDs:** `C-SEQUENCE`.

**Semantic-contract field:** not applicable as a per-operation contract claim;
metatheorem over the transition system.

**Claim shape:** `preservation` — **Evidence status:** `proved` (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.11, 2026-10-20).

**Classification:** metatheorem.

**Discharged through:** `stdCSS-3` (discharged for single-state command
sequences over the kernel five, `E-GRAFT`, and the five unary Gate 6 commands,
with `stdCSS-3` expression constructors entering at chain position $0$;
mixed opposite-polarity distance compositions settled by §4.65 (2026-12-09):
the composite read off the chain's shape is `false`, it is `not derivable` in
L3 on every mixed chain, and the row-restoring addition gives a `conditional`
equality; explicitly restricted away from future-$\Pi$ certificate context
mutation by `Eval`,
with `W13` relative to the recorded L3 inventory;
`spec/OPERATIONAL_SEMANTICS.md` §4.11, §4.37, §4.40, 2026-11-18; extended to
the frame-reading predicates of `JUDGMENT_LAYER.md` §2h Rows C–F along
`C-SKIP` / `C-ADD-CHECK` / `C-SEQUENCE` chains and restricted away from
carrying them across any other command, §4.53, 2026-11-27).

**Ledger status:** proved (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.11, 2026-10-20).

The shape is `preservation` (established judgments survive sequencing), not the
reserved evidence status `not-applicable` — a red-team review, dispositioned
2026-09-26.

**Intended mechanization status:** Lean metatheorem in the sequencing slice; input to
Gate 5. First slice landed 2026-10-27
(`lean/CodeCalculus/Transport.lean`; no `sorry`, no `native_decide`;
`propext` and `Quot.sound` only). Positive half: two
valid chains sharing their seam state compose to a valid chain
(`chain_append`); a derivation over either segment is a derivation over the
composed chain, unchanged for the first segment and with every atom position
shifted past it for the second (`Derives.weaken`, `Derives.shift`); and the
seam compositions of §4.11 are theorems (`transport_eq_eq` for equalities by
substitution, `transport_le_le_down` and `transport_le_le_up` for one-sided
bounds of one polarity, `transport_le_eq` and `transport_eq_le` for the mixed
chains), closed by `judgment_soundness` on the composed chain
(`transport_models`). The schema-composition condition is, in that encoding,
position bookkeeping: a sentence derived over a segment mentions chain
positions of that segment. Fixed-reference-set model (§4.15): over an
arbitrary certificate type with reference sets, deletion-wise invalidation is
pairwise commuting and idempotent, and its composition depends only on the
deleted identifiers as a set (`invalidate_comm`, `invalidate_idem`,
`invalidateAll_set_determined`, `invalidateAll_perm`); a certificate that
refers to a deleted identifier is absent from the transported context
(`not_mem_invalidateAll_of_ref`), and one that refers to none survives
(`mem_invalidateAll_of_survives`). `W13` shape: a sentence false of a
well-formed chain has no derivation over it (`not_derivable_of_false`); on a
delete-then-add chain the two one-sided distance bounds are derivable and
neither composite bound is (`not_derivable_mixed_le`,
`not_derivable_mixed_ge`), and no equality between distance atoms at two
positions is derivable in a chain without an identity step, for any choice of
the measure (`not_derivable_distance_eq`). The derivation-level `W13` half
proper landed 2026-11-11 with the generator-referencing claim
of `JUDGMENT_LAYER.md` §4 (`Ann.gen`; rows `Derives.genMint`, `genSkip`,
`genDelete`, `genAdd`, sound in `judgment_soundness`): a claim that refers
to a generator has no derivation at the output of the step that deletes it
(`not_derivable_gen_of_deleted`), while it transports across the deletion
of another generator (`derives_gen_across_other_deletion`,
`not_derivable_gen_across_own_deletion`). The source rule for the rows of
the input display and the graft's effect on the claim landed 2026-11-11: `Derives.genInput`; `Derives.genGraft` for a generator
outside the graft's chain, with the support `graftSupport`;
`Derives.genGraftMint` for the minted rows; `not_derivable_gen_of_grafted`
for the generators the graft retires; and `Derives.shift_gen`, which
transports a derivation over the second segment under the seam condition
`SeamRowsDerived`, with `Derives.shift` restated for sentences that are not
generator-referencing claims. The Gate 6 rows for the claim are
`Derives.genExtend`, `genExtendMint`, `genPeel` (with
`peelSupport_eq_graftSupport_of_eval` in `Soundness.lean`), `genPuncture`,
`genHadamard`, `genRebase`, and `genRebaseMint`, with refusals
`not_derivable_gen_of_peeled`, `not_derivable_gen_of_punctured` (support form),
`not_derivable_gen_of_punctured_id` (identifier form, arbitrary $\sigma, S$),
and `not_derivable_gen_of_rebased` (identifier form, arbitrary $\sigma, S$),
plus worked instances for all five Gate 6 commands (`Transport.lean`). The seam condition is discharged on every chain of single
(non-sequence) steps and on every command evaluation trace (recorded in `lean/CodeCalculus/SeamChains.lean`): `derives_gen_of_displayed` derives,
at every position of such a chain, the claim of every row the state displays,
`seamRowsDerived_of_stepChain` and `seamRowsDerived_of_prefix_stepChain`
discharge the seam condition, `stepChain_append` and `Trace.stepChain` connect
`StepChain` to `Trace` (`seamRowsDerived_of_trace`, `Derives.shift_gen_of_trace`),
and `derives_gen_iff_displayed` / `derives_gen_iff_displayed_of_trace` state
that on a well-formed single-step chain or command trace the claim is derivable
exactly when the row is displayed, exercised on a three-step Gate 6 seam chain
(`derives_gate6_seam_row3`, `derives_gate6_seam_row5`,
`not_derivable_gate6_seam_peeled_minted`). Not mechanized:
the connection of
the fixed-reference-set model to `Eval`, since no normative artifact fixes
what a non-deletion command does to a context. Each refutation is relative to
the slice's `Derives` inventory: no derivation closes, not none can (F7
disposition, second cost).

**Statement.** Structural judgments compose through valid sequences; a claim
that refers to a deleted generator is not transported automatically (proposal
§4 judgment transport).

*Instance reading (2026-10-28).* The positive half is restated as the
composition schema ( `JUDGMENT_LAYER.md` §7.2.4) and the interval
composition theorem ( §8.5); verdict monotonicity is §9.2. No status
change.

**Hypotheses.** Persistence conditions on annotations (proposal §7.4); the
annotation-invalidation design of the future context inventory.

**Dependencies.** ; `OBL-SEQUENCE-ASSOCIATIVITY`;
`OBL-ORDER-INDEPENDENT-DELETION` (annotation-transport part; per the
disposition there, proposed 2026-09-26, the transported-context conclusion
rests on the fixed-reference-set model — pairwise commuting, set-determined
invalidation — rather than on bare idempotence).

**Known edge cases and counterexamples.**

- `W13`: claims about deleted rows are unavailable as transported claims, which
 must not be confused with falsity.
- **Open question (F7, recorded 2026-10-05) — superseded 2026-10-11** by the
 F7 disposition (`JUDGMENT_LAYER.md` §4); expressibility settled
 there. Kept as a pointer, not deleted, per `AGENTS.md`.

## `OBL-DERIVED-TERM-FACTORIZATION` — Factorization of derived terms

**Taxonomy IDs:** future derived commands over `C-SKIP`, `C-DIRECT-SUM`,
`C-DELETE-CHECK`, `C-ADD-CHECK`, `C-SEQUENCE`.

**Semantic-contract field:** contract schema item on factorization for derived
operations.

**Claim shape:** `equality` — **Evidence status:** `proved` (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.23, 2026-10-23).

**Classification:** metatheorem.

**Discharged through:** `stdCSS-3` (explicitly restricted to derived commands
over the five kernel primitives for a fixed ordered elementary expansion,
excluding primitive conditional extensions `E-GRAFT` / Gate 6 and expression
constructors; `spec/OPERATIONAL_SEMANTICS.md` §4.23, §4.40, 2026-11-18;
`E-SPLIT` admitted 2026-11-25 as a derived command over `C-DELETE-CHECK` and
`C-SEQUENCE`, §4.48, mechanized as `eval_split_iff_eval_splitCommand` in
`lean/CodeCalculus/SplitCommand.lean`).

**Ledger status:** proved (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.23, 2026-10-23).

**Intended mechanization status:** Lean metatheorem after the kernel slices; Gate 6 input.

**Statement.** Every later derived command must be proved equivalent to its
sequence of elementary commands before admission (proposal §4 factorization),
where equivalence is $\equiv$ or $\approx$ as the derived signature indicates
and mints are canonical (I3). Instances already identified: multi-row deletion
as a batch operation (`spec/TAXONOMY.md` §2.3, via
`OBL-ORDER-INDEPENDENT-DELETION`) and the row-replacement loop
(`OBL-ROW-REPLACEMENT-FACTOR`).

**Hypotheses.** The derived command's signature and its equivalence notion are
fixed at admission time.

**Dependencies.** `OBL-ORDER-INDEPENDENT-DELETION`; `OBL-ROW-REPLACEMENT-FACTOR`;
`OBL-SEQUENCE-ASSOCIATIVITY`.

**Known edge cases and counterexamples.**

- Factorization is at the row-space level for row replacement; provenance
 behavior need not factor (`OBL-ROW-REPLACEMENT-FACTOR` edge cases).

## `OBL-CERTIFICATE-PATH-KEYING` — Certificate-path keying and checker route-scoping

**Taxonomy IDs:** not applicable — no MVP operation; a framework-level question.

**Semantic-contract field:** the reserved `certificate-checked` path of
[`CLAIMS.md`](CLAIMS.md) (*Reserved future status*).

**Claim shape:** `definition` — **Evidence status:** `proved`.

**Classification:** framework metatheorem (Gate 5 input).

**Discharged through:** `stdCSS-3` (discharged for $(C, P, \sigma)$ per-state
keying and syntax-directed route-scoping, aligned with `CertificateChecker.lean`
and the `stdCSS-3` admission of `certificate-checked`; the three Gate 5 design
questions of §4.24 remain open; `spec/OPERATIONAL_SEMANTICS.md` §4.24, §4.40,
2026-11-18).

**Ledger status:** minted 2026-10-05 by the framework ratification; statement
fixed, discharged at `spec/OPERATIONAL_SEMANTICS.md` §4.24; the three Gate 5 questions §4.24 lists stay open. Not
from the work plan's *Resolve* list or its relational-core table.

**Provenance.** Carried from the logical-framework panel's *Owed to the next
reader* item 3: the **certificate-path keying** (§8.2) and the **route-scoping a
checker would have to enforce** (§8.4) were deferred to Gate 5 rather than
answered. The 2026-10-05 ratification adopts the framework while deferring these
questions, so they are recorded here as obligations rather than left as loose
notes.

**Statement.** For the reserved `certificate-checked` path: (i) *keying* — what
identifies the instance a certificate speaks for, and what makes a certificate
evidencing one instance incapable of supporting an operation-contract claim;
(ii) *route-scoping* — the obligation a checker must discharge to establish that
a claim labelled `unavailable` on one route is not derivable on another. The review fixed
that `certificate-checked` attaches to per-state atomic judgments and never to an
operation contract; that distinction is the typing discipline this obligation
must make checkable.

**Hypotheses.** The schema-versus-instance typing ( [`CLAIMS.md`](CLAIMS.md));
the route-scoping of `unavailable`; the ratified D2 discipline.

**Dependencies.** [`CLAIMS.md`](CLAIMS.md); the ratified framework (D1, D2); the
`OBL-CERTIFICATE-PATH-KEYING` statement is a Gate 5 input and is **not** a
prerequisite for the kernel slices.

**Known edge cases and counterexamples.** None yet recorded — the claim shape
is `definition`, and the three Gate 5 questions §4.24 defers are recorded
there as `open` rather than `conjectural`.

**What is settled, and what is still Gate 5 work (entry minted 2026-10-05).**
Two questions about the `certificate-checked` path were open before
this entry existed: the **certificate-path keying** and the **route-scoping a
checker must enforce**. Ratification settled neither; §4.24 discharges both halves and sets the evidence status above.
Concretely, still
owed at Gate 5:

- What identifies the instance a certificate speaks for, such that a certificate
 evidencing **one** instance can never support an **operation-contract** claim.
The review fixed the schema-versus-instance distinction, and §4.24 writes the keying
 (the instance triple $(C, P, \sigma)$); whether that is the intended keying
 remains a Gate 5 decision.
- What a checker must discharge to establish that a claim labelled `unavailable`
 on one route is not derivable on another. Note that D2 (§6 distance opacity) and
 this route-scoping question interact: opacity forbids a rule from *computing* a
 distance, while route-scoping asks how the *absence* of such a derivation is
 verified. These are different obligations and neither discharges the other.
 §4.24 answers this half by re-running the derivability check on the other
 route; whether a checker must additionally discharge a non-derivability
 proof, and whether `certificate-checked` ever gains an operation-contract
 variant, remain Gate 5 decisions.

**Intended mechanization status:** none at MVP. It is not part of the W0–W16
acceptance surface, and no `C-*` card carries an `Underivability` entry for it,
because no MVP operation uses a certificate. Outside the MVP, the keying is
the shape of the mechanized checker's theorems (2026-11-11):
`certificate_lower_bound` and `certificate_equality` in
`lean/CodeCalculus/CertificateChecker.lean` conclude a fact about one state
term, the sector distance, and one sector. Route-scoping is not mechanized.

## `OBL-JUDGMENT-SOUNDNESS` — Annotated-judgment soundness

**Taxonomy IDs:** `C-SKIP`, `C-DIRECT-SUM`, `C-DELETE-CHECK`, `C-ADD-CHECK`,
`C-SEQUENCE`.

**Semantic-contract field:** every claimed theorem-level judgment (admission
rule).

**Claim shape:** metatheorem entry (explicit schema exception — see
[`CLAIMS.md`](CLAIMS.md) *Claim shape and evidence
status*; a red-team review) — **Evidence status:** `proved`
(hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.11, 2026-10-20;
re-discharged §4.40, 2026-11-18).

**Classification:** metatheorem.

**Discharged through:** `stdCSS-3` (hand-derivation discharge for the
unconditional L3 rule inventory over the kernel five, `E-GRAFT`, Gate 6
structural/`Ann.gen` rows, and `stdCSS-3` constructors' structural/WF rows,
including §4.37 and §4.39; explicitly restricted away from conditional
priced/certificate/honest-layout cells, §2j family-level transport,
`A-QUOTIENT` §2i, and unadmitted candidates; full Lean mechanization stays open
and Gate 5 remains unchecked; `spec/OPERATIONAL_SEMANTICS.md`
§4.11, §4.40, §4.42, 2026-11-18 / 2026-11-25; §4.53, 2026-11-27, for Row A's any-angle `C-ADD-CHECK` cell and `JUDGMENT_LAYER.md` §2h Rows C–F; §4.87, 2026-12-11, for §2h Row B and the split-subset `E-LOCAL-HADAMARD` distance rules). Covers the full `stdCSS-3` inventory including the v0.3.x items of `spec/VERSIONING.md` §5.2 and the `v0.3.2` fold of §5.3; see *Re-discharge status of metatheorems*, *Scope of `stdCSS-3`*.

**Ledger status:** proved (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.11, 2026-10-20).

**Intended mechanization status:** Lean metatheorem after Gate 4; this is the
Gate 5 obligation and the precondition of maintainer acceptance. First slice
landed 2026-10-25: the models predicate `Models` over the evaluation chain
the closed command unfolds through, the L3 rule inventory as the inductive
`Derives`, and the metatheorem `judgment_soundness` by induction on the
derivation, for a well-formed evaluation chain (`Chain cs` and
`WellFormedContext cs`). `Models` returns the chain hypothesis unchanged, so
the slice proves the `⊨` half under an assumed evaluation; the `Eval` conjunct
of the statement below is assumed rather than proved, and the chain hypothesis
cannot be dropped (`le_refl` and the pure order rows are derivable over any
list of states). The chain is supplied from the evaluation in
`lean/CodeCalculus/TermSoundness.lean` (2026-11-12):
`Trace m s cs t` is the list of states the command `m` passes through from
`s` to `t`, one per primitive step; a command has a trace exactly when it
evaluates (`eval_iff_trace`), the trace is unique (`Trace.unique`), and it
is a `Chain` from `s` to `t` (`Trace.chain`, `Trace.getLast`).
`judgment_soundness_of_eval` and `judgment_soundness_of_term` conclude
`Models` over that trace from `Eval m s t`, respectively `EvalTerm`, and the
well-formedness of the input state, with `_exact` forms for the exact
distance. The well-formedness of the state the term's expression evaluates
to stays the FD1 hypothesis.
The expanded-operation-set mechanization is
`lean/CodeCalculus/ExpandedSoundness.lean`: `ExtDerives` over
`ExtNat = ℕ ∪ {+∞}`, with `TermModels` / `ExtModels`,
`ext_judgment_soundness` and its `_exact`, `_exact_uncertified`, and
`_exact_admissible` instances; seam-certificate equality is retained as
`SeamCertSound` and proved for `AdmissibleSeam`. It covers the kernel
commands, `E-GRAFT`, all five unary Gate 6 moves, `Command.cnotSwap` (`instCnotSwapWF` and `eval_cnotSwap_k` read I1–I5 preservation under invertible $U$ (§4.42) through `wf_cnotSwapState` (`CnotWellFormedness.lean`), derived from the parent's well-formedness; the rule carries no output well-formedness premise), `C-DIRECT-SUM`,
`E-GLUE` (uncertified and certified under `seamCert`), and all twenty
admitted `StateExpr` constructors; the conditional priced cells are mechanized elsewhere
(`PricedInterval.lean`, `Gate6Exact.lean`). The `E-EXTEND` and split-subset
`E-LOCAL-HADAMARD` rows cover those commands through premises their rules
carry, which `wf_extendState`, `wf_splitHadamardState`, and
`stateK_splitHadamardState` derive from the parent's well-formedness. Since
the maintainer decision of 2026-12-11 (§4.87) the split-subset
distance facts are rows too (`instHadamardSplitD`, `instHadamardSplitDX`,
`instHadamardSplitDZ`), sound through the law `ExtMeasureLaws.hadamard_split`;
§2h Row B, an instance by the same decision, is stated in
`lean/CodeCalculus/GateWeightFloor.lean`, outside the metatheorem, as Rows A
and C–F are. The two derivation systems
are related by a proved translation (2026-11-28):
`Derives.toExt` (`lean/CodeCalculus/DerivesTranslation.lean`) turns every
derivation of `Derives` into one of `ExtDerives` on the same chain, and
`derives_sound_ext` concludes its truth from `ext_judgment_soundness`.
`Soundness.lean` / `TermSoundness.lean` keep the `Nat`-valued sentinel
reading for fixed-namespace rows. **The Lean statement to cite for this
obligation is `ext_judgment_soundness_of_term`**
(`lean/CodeCalculus/ExpandedSoundness.lean`); its hypotheses are listed in
`lean/README.md`, *The mechanized soundness statement*. It is a theorem about
the transcribed derivation system and does not make the calculus sound.
Scope of the slice: the instantiation cells proved are skip's
identity (every field of the §4.11 list — input and output state coincide, so
the identity holds under any reading of the distance fields: `dX` and `dZ` are
read through a supplied measure parameter the derivation constrains nowhere
else, and `d` is their minimum by definition)
and the `n` cells of deletion, addition, and the graft (`n' = n - 1`, under
the qubit-namespace nonduplication). The slice of 2026-10-26
adds the `k` cells (deletion, addition, graft) and the distance monotonicity
and bounds cells (deletion and addition, `d_X`/`d_Z`/`d`) as instantiation
rows that take the corresponding cell's truth at that evaluation as a premise:
a derivable `k` or distance annotation then means the cell is assumed at the
row, not discharged by a per-primitive lemma. The slice of 2026-10-27 (`lean/CodeCalculus/WellFormedness.lean`) adds the output well-formedness
cells as the sentence `Ann.wf`, with rows for skip, deletion, addition, and the
graft: the first three are discharged by the §4.7 preservation lemmas
(`wf_deleteState`, `wf_addState`, lifted to every graft-free evaluation by
`wf_of_eval`), and the graft's is discharged by `wf_graft_of_eval`
(`lean/CodeCalculus/GraftWellFormedness.lean`, 2026-10-28). The
same slice discharges the `k` cells of deletion and addition from the
transition's own independence premise through the rank-decrease lemmas
(`sectorRank_deleteState_same`, `sectorRank_addState_same`, bridged from the
vector-level premise to `rankBitmasks` by `inSpanRows_iff_inSpanMasks`), under
the dimension bound `RanksFit` (`rank X + rank Z ≤ |Q|`), which keeps the
truncated subtraction in `stateK` exact and which `ranksFit_of_wf`
(`lean/CodeCalculus/RanksFit.lean`, 2026-10-28) derives from
well-formedness, so no row takes it as a premise. `judgment_soundness_of_head`
derives the chain's well-formedness context from the input state alone on any
chain. The slice of 2026-10-29 removes the per-row premise from
the six distance rows and gives `judgment_soundness` one hypothesis in its
place, `MeasureMonotone dMeasure`: deletion does not raise either sector
distance and addition does not lower either, over every evaluation of the two
commands; the full-distance rows follow by monotonicity of `min`. The
row-space inclusions the two transitions produce are proved
(`sectorRows_deleteState_sublist`, `sectorRows_addState_sublist`), and the
span form `SpanMonotone` is bridged to the hypothesis by
`measureMonotone_of_spanMonotone`, so a concrete measure enters through the
set-inclusion argument of §4.3 and §4.5 alone. That discharge landed
2026-10-29: `exactMeasure`
is the exact sector distance over `F₂` vectors, with `|Q| + 1` standing for
`+∞`, `spanMonotone_exactMeasure` proves it span-monotone through the same
set-inclusion argument, and `judgment_soundness_exact` instantiates the
metatheorem with no measure hypothesis left. The measure parameter of
`judgment_soundness` itself stays uninterpreted. The `Nat` reading of `+∞`
is the sentinel `|Q| + 1`, kept by decision (2026-11-10) and
made exact: `exactDistance?` reads the exact distance in `Option Nat` with
`none` for `+∞`, `exactDistanceExt` in the domain `ExtNat`, the `Nat`
value is the `Option` reading with the sentinel as default
(`exactDistance_eq_getD`, `exactDistance_eq_sentinel_iff`), and on a common
namespace the `Nat` order is the `ExtNat` order (`exactDistance_le_iff_ext`),
which is the only comparison the distance rows make; the §4.3 and §4.5 laws
are restated in `ExtNat` (`exactDistanceExt_delete_le`,
`exactDistanceExt_add_le`). The slice of 2026-10-29 states the `k` cells of deletion and addition in the spec's exact
additive form (`k' = k + 1` and `k = k' + 1`, rows `instDeleteK` and
`instAddK`, through a new `add` term constructor) and keeps the truncated
`Nat` reading as separate rows (`instDeleteKSub`, `instAddKSub`), since
`TRANSITIVITY` composes two-step `k` chains only through a shared middle
term; before that slice only the truncated forms were rows, which are weaker
than the cell at `k' = 0`. The module note records three encoding notes: the
absorbing `min` under chain extension, the `Nat`-valued measure kept by
decision with the `+∞` value carried by `exactDistance?` (the connection of
`+∞` to `k = 0` for the exact distance is `exactDist_k0` in
`lean/CodeCalculus/ExactPeel.lean`, 2026-11-11), and the inventory's
lack of an arithmetic or congruence rule, so a two-graft `n` chain is not
derivable by `TRANSITIVITY`. Evidence status is unchanged.
`OBL-JUDGMENT-TRANSPORT` is mechanized in
`lean/CodeCalculus/Transport.lean`. Evidence status is unchanged
by these landings: they are mechanization progress, not a status upgrade.


**Statement.** $\Gamma\vdash \mathrm{Eval}(m,S,S') : R$ implies
$\mathrm{Eval}(m,S,S')$ and $(S,m,S')\models R$ (proposal §5): every
derivable annotation is true of the denoted command evaluation.

**Hypotheses.** $\Gamma$ contains only well-formedness assumptions of [`STATE_MODEL.md`](STATE_MODEL.md); the
derivation system for $\vdash$ is the L3 rule inventory of
[`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §3.4 and §3.4.1
(instantiation, `TRANSITIVITY`, `MIN-ORDER`, ambient order theory on
$\mathbb{N}\cup\{+\infty\}$).

**Dependencies.** derivation-rule inventory; `OBL-JUDGMENT-TRANSPORT`;
`OBL-WELL-FORMEDNESS-PRESERVATION`.

**Known edge cases and counterexamples.**

- Soundness is vacuous for `unavailable` properties (no derivable claims exist
 to falsify) and must not be read as completeness.
- Empirical agreement, including `W0`–`W16`, is not evidence for this
 obligation.

## `OBL-GRAFT-TRANSITION-SOUNDNESS` — Graft transition preserves the state model

**Taxonomy IDs:** `E-GRAFT`.

**Semantic-contract field:** applicability, state update, output
well-formedness, $n$, $k$, and logical-sector effects.

**Claim shape:** `preservation` — **Evidence status:** `proved` (hand derivation
`spec/OPERATIONAL_SEMANTICS.md` §4.12, 2026-10-20; general derivation under the
coverage guard).

**Classification:** theorem.

**Introduced in:** `stdCSS-2`.

**Ledger status:** added 2026-10-19 for `E-GRAFT`; the transition is specified
and executable, and its derivation under the applicability premises and coverage
guard is recorded at §4.12.

**Intended mechanization status:** well-formedness of the constructed state is
machine-checked (Lean 4, `lean/CodeCalculus/GraftWellFormedness.lean`, 2026-10-28, no `sorry`, no `native_decide`): `wf_graftState` and
`wf_graft_of_eval`, under the transition's premises. I2 is derived there by
rank counting from the `k`-preservation premise and the dimension bound
(`ranksFit_of_wf`, `lean/CodeCalculus/RanksFit.lean`), both output sectors being forced to full rank,
not by §4.12's lifting argument, and the coverage and opposite-sector guards are not
used. `n' = n - 1` is the `instGraftN` row of `judgment_soundness`
(`lean/CodeCalculus/Soundness.lean`); `k' = k` is the transition's own premise.
The §4.12 derivation is unchanged. Evidence status unchanged.

**Statement.** For every well-formed presented CSS state and applicable
`E-GRAFT(q,τ,vec r)` transition as specified in
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2, the constructed state
is well-formed, has $n'=n-1$ and $k'=k$, and satisfies the stated
selected-sector chain and opposite-sector shortening update. For a fixed input
state and fixed ordered command, the transition is deterministic.

**Hypotheses.** The command lists exactly all selected-sector rows touching
$q$ in chain order; the input display is independent; the output checks pass
CSS commutation and independence; each remaining qubit is touched by both
sectors; and the stated $k$ preservation check holds. The coverage condition
is an empirical guard in the source model, not a universal theorem.

**Dependencies.** `OBL-WELL-FORMEDNESS-PRESERVATION`; the `E-GRAFT` transition
definition; the source's coverage qualification recorded in
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.12.


**Known edge cases and counterexamples.** On the pinned qLDPC case
`10-2-3-b.json`, grafting qubit 0 through X rows `a1,a2` yields a valid
$(9,2)$ state under the executable checks. This is one empirical case only and
does not discharge the obligation.

The challenge fieldnote of 2026-10-19 (imported reference),
adds a *negative* case: over board parents, `E-GRAFT` produced **no
survivors** for $n \le 8$, and "grafting did not surface new survivors at the
sizes where exact witness search is affordable". The fieldnote's own boundary
statement limits its negatives to $n \le 20$ parents and witness search up to
weight 6-8, and records that a new mechanism could reopen them. It is cited
here as evidence about the *use* of the move, not about the transition's
soundness.

One recorded case is a **collision with a gate, not a defect**: every pair of
board codes shares the `a1`/`b1` identifier namespace, so the `used`-set
disjointness premise of `C-DIRECT-SUM` fails before any state is built, and
even where the namespaces could be arranged the submission gate rejects the
disconnected result. The `used`-set premise is doing exactly what it is
recorded to do.

## `OBL-PRICED-INTERVAL-SOUNDNESS` — Soundness of interval transport

**Taxonomy IDs:** `C-SKIP`, `C-ADD-CHECK`, `C-DELETE-CHECK`, `E-GRAFT`,
`C-DIRECT-SUM`, `C-SEQUENCE`.

**Semantic-contract field:** distance carry, conditional prices, and target
decision.

**Claim shape:** `preservation` — **Evidence status:** `proved` (hand
derivation `spec/OPERATIONAL_SEMANTICS.md` §4.13, 2026-10-21, under the
corrected E-GRAFT rules).

**Classification:** metatheorem.

**Introduced in:** `stdCSS-2`.

**Discharged through:** `stdCSS-3` (explicitly restricted to the core §8.3
consumer transformer slice `C-SKIP`, `C-ADD-CHECK`, `C-DELETE-CHECK`,
`E-GRAFT`, `C-DIRECT-SUM`, `C-SEQUENCE`, with the six Gate 6 cells governed
separately by `OBL-GATE6-CSS-EXTENSIONS` §4.32, the ten `stdCSS-3` constructors
initialized at $[0, +\infty)$ per §2g, and §2h–§2j modifying no distance
interval endpoint; `spec/OPERATIONAL_SEMANTICS.md` §4.13, §4.40, 2026-11-18).

**Ledger status:** added 2026-10-19 for the priced consumer; consumer rules are
transcribed in [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2b and
`machine/consumer.json`; interval soundness derivation recorded at §4.13 is
**proved** under the corrected E-GRAFT rules (see §4.13). Mechanization:
`lean/CodeCalculus/PricedInterval.lean` (`priced_interval_soundness`,
2026-10-26) mechanizes the interval bookkeeping conditional on the distance
laws §4.13 derives and on price truth as premises over an uninterpreted
distance measure, with the `k = 0` hypothesis and the three monotonicity
hypotheses guarded by well-formedness of the input state since 2026-10-29; the `k = 0` hypothesis is discharged for the exact distance
(`exactDist_k0`, `lean/CodeCalculus/ExactPeel.lean`, 2026-11-11). Since
2026-12-03 (`lean/CodeCalculus/PricedExact.lean`) the statement
is instantiated for the exact distance with every distance law proved
(`priced_interval_soundness_exact`). The priced deletion and graft cells are
theorems from a stated price definition (`priced_delete_sound_exact`,
`priced_graft_sound_exact`, with `DeletionPriceTrue` and `GraftExposeTrue`),
so price truth is the only premise left. Witness tightening
(`tightenWitness_sound`, `witness_ge_lower`) and the `certify` and `prune`
verdicts (`ledgerVerdict_certify_sound`, `ledgerVerdict_prune_sound`,
`verdict_after_step_exact`) are in the slice. Strict improvement and the two
`E-PEEL` prices remain outside it, and nothing proves that a supplied price
is true. Since 2026-12-11 the unpriced graft cell carries the non-spliced
lower endpoint less one and the floor $2$ (T1, §4.84), proved sound over the
exact distance by `graftLowerLedger_sound_exact` and, for the priced cell
with the floor and the full lower endpoint raised to the minimum of the
sector lower endpoints, `graftPriced_floor_sound_exact`
(`lean/CodeCalculus/CarryTightenings.lean`); `propagateCmd` keeps the coarser
reset, which `graftLowerLedger_refines` shows it refines.

**Statement.** If each input ledger interval contains the corresponding exact
distance and every supplied conditional price, lower bound, strict-improvement
enumeration, and witness validity premise is true, then every interval emitted
by the consumer contains the resulting code's exact distance. Consequently,
`certify` is justified by its lower endpoint and `prune` is justified by its
upper endpoint. A `re-measure` result makes no distance claim.

**Scope note.** This obligation covers only the core
transformers of `JUDGMENT_LAYER.md` §8.3 (`C-SKIP`, `C-ADD-CHECK`,
`C-DELETE-CHECK`, `E-GRAFT`, `C-DIRECT-SUM`, `C-SEQUENCE`). The six Gate 6
cells' interval rules (`JUDGMENT_LAYER.md` §2b/§2f) are outside this slice;
their sound admission is tracked by `OBL-GATE6-CSS-EXTENSIONS`, and
`OPERATIONAL_SEMANTICS.md` §4.13 states the boundary explicitly. No bullet
is added here, and the obligation's `proved` status is unaffected.

*Instance reading (2026-10-28).* Restates this obligation as an instance of
the abstract-interpretation schema (transformers §8.3, soundness/monotonicity
§8.4, composition §8.5, reduced product §8.8, and the `unavailable`-is-not-top
distinction §8.10); the per-primitive soundness bullets of §4.13 are the
instances. See `JUDGMENT_LAYER.md` §8.6. No status change.

**Hypotheses.** `C-ADD-CHECK` uses only carried lower bounds and currently valid
witnesses unless the strict-improvement hypothesis gives an exact old distance
and an exhaustive minimum-weight-class enumeration. Unpriced deletion uses the
proved non-increase upper bound and resets its lower endpoint. Priced deletion
uses true full-distance $w_{\rm del},w_{\rm exp}$ inputs. `E-GRAFT` uses its
coverage guard and true exposure minimum. Direct sum uses the corresponding
minimum law. Every supplied witness is valid in the state where it is used.

**Dependencies.** `OBL-JUDGMENT-SOUNDNESS`; `OBL-JUDGMENT-TRANSPORT`;
`OBL-GRAFT-TRANSITION-SOUNDNESS`; hand derivations at
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4; conditional source
results in [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.19.

**Known edge cases and counterexamples.** In the pinned graft replay, an upper
witness of weight 2 coexists with a post-hoc exact distance of 2: the
transported upper bound is *exact* on that instance, and the spliced sector is
unchanged at 3, as the source's sector-wise relation predicts. The randomized
challenge refuter finds no lighter logical in 2860 trials, which is consistent
with that and is still not a lower-bound certificate. The ledger's lower
endpoint in the committed replay snapshot is 0; since 2026-12-11 the graft
cell emits 2 there (T1, §4.84), and the snapshot is re-pinned only by a
separate pull request.

Two further cases were found by review on 2026-10-20 and are recorded here
because they are the shapes this obligation must exclude. First, a
full-distance price that moves a **sector** endpoint without a sector
justification: the consumer once raised the `d_X` and `d_Z` lower endpoints
from a full-distance deletion price, which licenses `d' = min(d, w_del, w_exp)`
on the full distance and nothing about the sectors. (Sector endpoints are now
moved only under the admitted sector-split deletion price, where
$w_{\mathrm{del}}$ is the deleted sector's and $w_{\mathrm{exp}}$ the
opposite sector's minimum.) Second, a price that moves the wrong **sector**:
the graft exposure price is indexed to the non-spliced sector, so it licenses
that sector's interval and the full distance's; the spliced sector carries its
lower endpoint only and drops its upper endpoint unless a child-valid witness
supplies one. Both are fixed in the consumer and covered by regression tests;
both are recorded here because the obligation is stated over the transport
rules, not over the current implementation.

**Empirical cases from the challenge fieldnote of 2026-10-19:**

Over board parents with $n \le 20$ and $d \ge 4$, the fieldnote reports 15
gate-passing, board-advancing codes, **all** via `C-DELETE-CHECK` (single and
two-step chains), and none of them advancing on $d$ alone. It also reports
that `C-ADD-CHECK` strict transport found 0 strict improvements out of 736
valid additions for $n \le 10$, and that `E-GRAFT` produced no survivors for
$n \le 8$. Its boundary statement limits these negatives to $n \le 20$
parents and witness search up to weight 6-8. These are cited as evidence
about where the moves *pay*, not about the transport rules. The consumer's
own measurement, on the pinned challenge commit, is in
`machine/experiments/pinned_challenge_replay.py`:
the deletion chain prunes target 4 with zero exact-distance remeasurements in
the consumer path, and the graft's transported upper bound is exact on its
instance.

**A note on the measuring instrument.** The evidence used against this
obligation includes a post-hoc exact-distance oracle in
`machine/experiments/pinned_challenge_replay.py`, and that oracle was wrong twice before 2026-10-20: it
returned the first logical in integer order rather than the minimum-weight
one, and it enumerated bit positions rather than the state's qubit labels.
The second error reported a grafted child's distance as 1 where it is 2, and
the "loose witness" reading it produced was an artifact. An obligation
measured by an instrument is only as good as the instrument; the oracle now
has regression tests of its own.

## `OBL-PRICED-INPUT-SEMANTICS` — Meaning and trust boundary of price inputs

**Extended 2026-11-10, not discharged.** The exposure price now
also binds to `E-PEEL` for the opposite sector, where §4.28 derives the
graft's relation at $m=1$, and the typed inputs gain the avoidance minimum
$w_{\mathrm{avoid},\tau}(q)$ for the peel's selected sector
([`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2c). Both are consumer inputs
whose shape the consumer checks and whose truth it does not.

**Taxonomy IDs:** `C-DELETE-CHECK`, `C-ADD-CHECK`, `E-GRAFT`.

**Semantic-contract field:** consumer-supplied judgment hypotheses and their
evidence references.

**Claim shape:** `definition` — **Evidence status:** `proved` (typed meanings recorded
in `spec/JUDGMENT_LAYER.md` §2c, 2026-10-20).

**Classification:** framework obligation.

**Introduced in:** `stdCSS-2`.

**Ledger status:** proved (typed meanings recorded in `spec/JUDGMENT_LAYER.md`
§2c, 2026-10-20); JSON input fields are defined as judgment hypotheses, and
the consumer records sources without validating their truth. **Extended
2026-10-23:** the two further `C-ADD-CHECK` inputs (sector-aware
gauging prices; direct-sum extinction) now have typed meanings in §2c and a
computed structural side, so the typed-meaning record matches the consumer's
optional-input set. **Extended 2026-11-22:** conditional constructor distance
cells (`JUDGMENT_LAYER.md` §2g.1; `machine/consumer.json`
`conditional_constructor_cell`) for `L-HGP`, `L-NESTED-CSS`, `A-CONCAT`,
`A-PRODUCT`, and `A-DOUBLE` carry explicit `source` strings and (where
required) display/twisted certificates; the consumer validates input shape and
consistency against validated lifted witnesses, never the truth of supplied
factor lower bounds.

**Extended 2026-11-25:** `split_block_intervals` (`JUDGMENT_LAYER.md`
§2c, §2f; `OPERATIONAL_SEMANTICS.md` §4.48; `machine/consumer.json`) supplies
restriction-display intervals $[L_A, U_A]$ and $[L_B, U_B]$ with a nonempty
evidence reference for `E-SPLIT`; the consumer validates shape and structural
consistency (including no infinite lower endpoint when $k' > 0$ and no
contradiction with carried/witness upper endpoints), never the truth of the
supplied block bounds.

**Extended 2026-12-13:** the `homotopy_transport` reference bounds
(`JUDGMENT_LAYER.md` §2c, §2p; `OPERATIONAL_SEMANTICS.md` §4.99;
`machine/consumer.json`) supply, per sector, a sourced reference lower
bound $\ell_{A,\sigma}\le d_\sigma(A)$ for a reference state $A$, together
with Lemma 1/Lemma 2 map data whose premise and weights the consumer
recomputes. The consumer validates shape, dimensions, the premise, and
structural consistency (including no infinite reference bound and no
certificate at all when $k_B=0$, no zero weight with $k_B>0$, and no
transported bound above a carried upper endpoint), never the truth of
$\ell_{A,\sigma}$.

**Statement.** Give each supplied lower bound, exact deletion/exposure price,
and minimum-weight-class enumeration a typed meaning that states what fact it
asserts and which state/transition it refers to. The consumer must not treat a
nonempty source string as validation of that fact.

**Hypotheses.** Inputs remain judgment inputs and are not added to state identity.
The external evidence may be trusted by a deployment, but the calculus
soundness statement must expose that trust as an explicit premise.

**Dependencies.** `OBL-JUDGMENT-SOUNDNESS`; the judgment schema in
[`CLAIMS.md`](CLAIMS.md); future evidence or certificate interface decisions.

**Known edge cases and counterexamples.** The qLDPC challenge supplies logical
witnesses that validate as upper bounds; its randomized `distance_not_refuted`
result is not a lower-bound certificate. The current prototype records exact
price evidence references without checking the underlying computation.

The challenge fieldnote of 2026-10-19 (imported reference),
sharpens the second half of this. On the parents it tried — negatives bounded
to $n \le 20$ parents and witness search up to weight 6-8 — no support killed
every minimum-weight logical class, so the conditional cell "is effectively a
specification of a move that does not occur in this region". A hypothesis
that no tested parent satisfies is not a hypothesis the consumer can check
for truth -- it is a hypothesis the consumer can only take on trust, which is
precisely the trust boundary this obligation is about. The fieldnote's own
conclusion is that a searcher wanting $d+1$ should not expect this cell to
deliver it cheaply.

The one region where the condition is cheap **by construction** is distance
1: there the hypothesis reduces to a single commuting check that kills every
weight-1 logical, which is Proposition 18.3's condition instantiated at
$d = 1$, not a survey result. A yield statistic claimed for that region
("4 of 12 survivors") circulated in the 2026-10-20 review with no recorded
run behind it and is **withdrawn as unrecorded** (the decision log, 2026-10-20); the
recorded count is the fieldnote's $0$-of-$736$ above.

---

## `OBL-LOCALITY-TRANSPORT` — Transport of the interaction radius under the kernel primitives

**Taxonomy IDs:** `C-SKIP`, `C-DIRECT-SUM`, `C-DELETE-CHECK`, `C-ADD-CHECK`,
`C-SEQUENCE`, `E-GRAFT`; since 2026-11-10 also `E-PEEL`, `E-PUNCTURE`,
`E-LOCAL-HADAMARD` ($T=Q$; a split subset since 2026-11-26), `P-REBASE`,
`E-EXTEND`, and `E-GLUE`; since 2026-11-25 also `E-SPLIT` (§4.48:
$\lambda' = \lambda$, $r' \le r$, honesty preserved).

**Claim shape:** `equality` and `upper-bound` — **Evidence status:**
`proved`.

**Classification:** `lemma`.

**Ledger status:** minted 2026-10-22 as a
stub, so that an internal layout-parameter planning note could name
it; `scripts/lint_docs.sh` check 3 requires every `OBL-*` token to be defined
here. **Statement fixed 2026-10-22** with the wiring that admits the
interaction radius to the property inventory, and the dated hand derivation
placed at [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.21. The
evidence status moves `not-applicable` → `proved` because a derivation is now
in this repository (`AGENTS.md`, *Claim-status discipline*: `proved` is the
evidence status, `established` its proposal-side tag). **No promotion occurs
here**: `promoted` is a review disposition requiring independent review and
maintainer confirmation (`AUTHORITY.md` §B1–§B2), and the claim is
`proved` and not yet `promoted`, the normal state. **Extended 2026-11-10** to the transitions admitted after `E-GRAFT`: clauses 4 and 5
below, derived in the dated addendum to
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.21, with the cells
in [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5 and their transcription in
`machine/semantics.json` (`layout_cells`). Still `proved`, still not
`promoted`.

**Intended mechanization status:** Lean theorem in the property-transport slice. **Lean counterpart:** `lean/CodeCalculus/Locality.lean` proves the
kernel rows (`radius_skip`, `radius_delete`, `radius_add`, `radius_directSum`,
`radius_kernel`), the `E-GRAFT` bound (`radius_graft_le`, with
`radius_graft_le_two_mul` for a metric layout and `relaxedTriangle_sqDist` for
squared Euclidean distance), and honesty under restriction (`honest_sublist`,
`honest_graft`). `lean/CodeCalculus/Gate6Locality.lean` proves the clause 4
and 5 cells (`radius_hadamardSplit_le`, `radius_peel_le`, `radius_puncture_le`,
`radius_split_le`, `radius_rebase`, `radius_extend`, `radius_glue`,
`radius_relabel`). The layout is a parameter beside the state. The sentence
rows `instDeleteR` and `instAddR` read the radius through the supplied measure;
`judgment_soundness_withLayout` covers them for every layout. The graft,
direct-sum and Gate 6 cells are Lean theorems about evaluation, not rows of
`Derives`.

**Statement.** Let $\lambda$ be a layout covering every qubit of a state's
namespace, and let $r(C,\lambda)=\max\{\mathrm{diam}_\lambda(s):s\in\mathit{rows}\}$
be the interaction radius, with $r=0$ for an empty display. Then:

1. *(exact values)* `C-SKIP` gives $r'=r$; `C-DELETE-CHECK` gives
 $r'=\max\{\mathrm{diam}_\lambda(s):s\in\mathit{rows}'\}$; `C-ADD-CHECK`
 gives $r'=\max(r,\mathrm{diam}_\lambda(r_{\rm new}))$; `C-DIRECT-SUM` gives
 $r=\max(r_A,r_B)$; `E-GRAFT` gives
 $r'=\max\{\mathrm{diam}_{\lambda'}(s):s\in\mathit{rows}'\}$ with
 $\lambda'=\lambda\vert_{Q'}$.
2. *(directions)* `C-DELETE-CHECK` gives $r'\le r$; `C-ADD-CHECK` gives
 $r'\ge r$; `E-GRAFT` gives $r'\le 2r$.
3. *(honesty)* A layout that is honest — at most $\rho$ qubits per site and
 distinct sites at least $1$ apart — stays honest under `C-SKIP`,
 `C-DELETE-CHECK`, `C-ADD-CHECK` and `E-GRAFT`. It is not automatically
 preserved by `C-DIRECT-SUM`.
4. *(extension transitions, 2026-11-10)* With $\lambda'=\lambda\vert_{Q'}$ for
 the child namespace $Q'$: `E-PEEL` and `E-PUNCTURE` give
 $r'=\max\{\mathrm{diam}_{\lambda'}(s):s\in\mathit{rows}'\}\le r$;
 `E-LOCAL-HADAMARD` gives $r'=r$ at $T=Q$, and at a split subset gives
 $r'\le r$, because every output support is a subset of a parent support
 (§4.21); `P-REBASE` gives the exact
 recomputation $r'=\max\{\mathrm{diam}_\lambda(s):s\in\mathit{rows}'\}$ with
 no direction (both $r'>r$ and $r'<r$ occur); `E-EXTEND` with a supplied
 layout $\lambda'$ on $Q\cup\Delta$ agreeing with $\lambda$ on $Q$ gives
 $r'=\max(r,\max\{\mathrm{diam}_{\lambda'}(s):s\in\mathit{rows}'_{\rm new}\})\ge r$,
 and with $\Delta=\emptyset$ the `C-ADD-CHECK` value once per added row;
 `E-GLUE` gives $r=\max(r_A,r_B,\max\{\mathrm{diam}(s):s\ \text{a seam row}\})$
 in the merged layout, so $r\ge\max(r_A,r_B)$.
5. *(honesty, extension transitions)* An honest layout stays honest under
 `E-PEEL`, `E-PUNCTURE`, `E-LOCAL-HADAMARD`, `P-REBASE`, and `E-EXTEND` with
 $\Delta=\emptyset$. The merged layout of `E-GLUE` and the supplied layout of
 `E-EXTEND` with $\Delta\neq\emptyset$ are not automatically honest.

**Hypotheses.** The state is well-formed (I1–I5). The layout covers every
qubit of the state's namespace, and its coordinates are read at the state's
qubit labels. For the direct-sum and glue cells, the merged layout is honest;
for `E-EXTEND` with new qubits, the supplied layout agrees with the parent's
on $Q$ and is honest. No hypothesis about distances, weights, prices, or
witnesses is needed, and none is admitted: the radius is exactly computable.

**Conclusion.** The radius is a derived property of the display relative to a
ledger parameter, carried exactly under every primitive, with the directions
above. The locality class is **not** part of this obligation: it is a
consumer-side verdict computed from the transported radius against
consumer-supplied caps, and it follows from clause 2 rather than from a cell
of its own.

**Dependencies.** `OBL-JUDGMENT-TRANSPORT` for the schema-composition
condition under `C-SEQUENCE`; `OBL-WELL-FORMEDNESS-PRESERVATION` for the
transitions' state updates; the disposition recorded in the decision log.

**Known edge cases and counterexamples.**

- **The naive graft monotonicity is false.** Across the board entries with
 $n \le 14$ carrying a 2D layout, at the pinned commit 9d30c66a, 823 grafts
 are applicable and 198 of them *increase* the radius, with the largest
 observed ratio $r'/r = 1.6125$
 (`machine/experiments/layout_graft_survey.json`, reproduced 2026-11-10). A
 claim that the graft preserves the interaction radius is therefore refuted
 by example, in the same shape as the refuted graft distance non-increase
 claim ([`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.13,
 2026-10-20). What is derivable is the weaker bound $r' \le 2r$, from the
 triangle inequality on the graft's adjacent products.
- **The direct sum is the wrong place to look for a layout law.** Its Tanner
 graph is disconnected, so the direct-sum cell certifies a disconnected code
 ([`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2), and the challenge's
 connectivity gate rejects such an entry outright. A layout law for the direct
 sum is of academic interest only, and its honesty conditions are not
 preserved automatically by a disjoint union of two layouts.
- **The unsourced-transcription hazard.** Before this obligation, the adapter
 copied the parent's layout verbatim whenever the qubit namespace was
 unchanged, and no artifact in `spec/` stated that rule. It produced an
 export the challenge's own verifier rejected, because the copied
 `interaction_radius` claim is a function of the check set. The rule is now
 stated in `spec/JUDGMENT_LAYER.md` §2d and the transcription follows it.
- **The radius is not a distance.** No lower bound, interval, price, witness,
 or minimum-weight enumeration enters any rule, because none is needed. The
 radius is exactly computable from the display and the layout, and it is not
 an opacity question of the kind `spec/VOCABULARY.md` records for $d_X$ and
 $d_Z$.
- **Randomized evidence (2026-11-10).**
 `machine/experiments/layout_conformance_harness.py` transits every
 transition of clauses 1 to 5 on random small states and layouts, checks each
 cell's direction, formula, and honesty claim in exact arithmetic, compares
 the consumer's own layout transport with the cells, and fails unless it has
 observed a rebase in each direction, a graft that increases the radius, a
 dishonest blockwise merge of two honest layouts, and a dishonest supplied
 extension layout. The check is evidence about the cells and discharges
 nothing.

## `OBL-TANNER-CONNECTIVITY-TRANSPORT` — Transport of the Tanner components under the kernel primitives

**Taxonomy IDs:** `C-SKIP`, `C-DIRECT-SUM`, `C-DELETE-CHECK`, `C-ADD-CHECK`,
`C-SEQUENCE`, `E-GRAFT`.

**Claim shape:** `equality` and `direction` — **Evidence status:** `proved`.

**Classification:** `lemma`.

**Ledger status:** minted 2026-10-23; the
dated hand derivation is at
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.22.
`proved`, not yet `promoted` — the normal state (`AUTHORITY.md` §B1–§B2).

**Intended mechanization status:** Lean theorem in the property-transport slice. **Lean counterpart:** `lean/CodeCalculus/Tanner.lean` defines the
component count $\kappa$ (`components`, shown to count the classes of the
connection relation by `components_eq_conn`) and proves `components_skip`,
`components_add_le` ($\kappa'\le\kappa$), `components_delete_ge`
($\kappa\le\kappa'$ on a well-formed parent), `components_directSum`
(the exact count $\kappa=\kappa_A+\kappa_B$ on well-formed factors with
disjoint namespaces and disjoint `used` sets) and
`components_directSum_ge_two` ($\kappa\ge 2$ for nonempty well-formed
factors). Outside the kernel, `lean/CodeCalculus/TannerMoves.lean` proves
`components_relabel` (`P-RELABEL` keeps $\kappa$, §4.56) and
`components_split_ge_two` ($\kappa'\ge 2$ after `E-SPLIT` with both parts
nonempty, §4.48; §4.86). `lean/CodeCalculus/Locality.lean` states the same rows on the
connection relation (`conn_add`, `conn_add_new`, `conn_of_delete`,
`directSum_not_conn`). The sentence rows `instDeleteKappa` and `instAddKappa`
are covered by `judgment_soundness`.

**Statement.** For a presented state, let $\Gamma(C)$ be the combined X+Z
Tanner graph of the **displayed** rows and $\kappa(C)$ its number of connected
components. Then $\kappa$ carries under every primitive:

1. *(exact values)* `C-SKIP` gives $\kappa'=\kappa$; `C-DELETE-CHECK` and
 `E-GRAFT` give the recomputed component count of the child; `C-ADD-CHECK`
 gives $\kappa'\le\kappa$; `C-DIRECT-SUM` gives $\kappa'\ge 2$ whenever both
 factors are nonempty, because the disjointness premises leave the two
 factors' graphs with no joining edge.
2. *(the gate)* The direct sum certifies a disconnected code; a disconnected
 graph fails the qLDPC verifier's `tanner_connected` hard gate outright,
 which is why a direct sum is unusable against the board's connectivity
 gate.

**Hypotheses.** The state is well-formed (I1–I5). No hypothesis about
distances, weights, prices, or witnesses is needed, and none is admitted: the
component count is exactly computable by finite traversal.

**Conclusion.** Connectivity is a derived, display-relative property (like
$w$); it is not part of $\equiv$. The strictly stronger stabilizer-group
predicate of the same gate is computed by the consumer but is not carried as a
spec cell.

**Dependencies.** `OBL-WELL-FORMEDNESS-PRESERVATION` for the transitions'
state updates; the disposition recorded in the decision log.

**Known edge cases and counterexamples.** The deletion witness in
`machine/test_priced_calculus.py` `ConnectivityCarryTests` (a redundant
spanning check whose removal separates all four qubits) shows the Tanner
graph reporting one component where the stabilizer-group predicate already
sees four: the redundant spanning row hides four separate blocks behind a
single connected graph, and deleting it exposes them in both predicates.
The group predicate needs no cross-sector reduction on this all-X display; it
was already split.

## `OBL-PUNCTURE-HOLE-PRICE` — The `E-PUNCTURE` hole-price conditional cell

**Taxonomy IDs:** `E-PUNCTURE`.

**Semantic-contract field:** admission rule item 5
(`logical-parameter-honest`) for the puncture under supplied minima.

**Claim shape:** `equality` under a hypothesis.

**Classification:** conditional judgment cell. It is sound relative to the
supplied values being the avoidance minimum and the hole price of the
puncture, which the consumer does not check.

**Evidence status:** `proved` (hand derivation
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.29, *Hole-price
cell*, 2026-11-28) for the relation and the bookkeeping. The supplied minima
are inputs and are never `proved` by this entry.

**Introduced in:** `stdCSS-3`, patch-level inventory admitted under
[`VERSIONING.md`](VERSIONING.md) §4.2 (2026-11-28; §5.3a).

**Intended mechanization status:** mechanized conditionally. The Lean Gate 6
transformers (`gate6_interval_soundness`) cover the unpriced `E-PUNCTURE`
reset. The cell's interval bookkeeping is mechanized conditional on the
cell's relation, in the shape of `gate6_interval_soundness`
(`puncture_hole_price_sound`, `puncture_hole_price_interval_soundness`,
`lean/CodeCalculus/PunctureHolePrice.lean`): the relation
$d_\sigma(C') = \min(w_{\mathrm{avoid},\sigma}, w_{\mathrm{hole},\sigma})$
with $w_{\mathrm{avoid},\sigma} \ge d_\sigma(C)$, and the truth of each
supplied minimum, are the premise `HoleRelation`, taken for the one puncture
step being transported; neither is proved there. The exact-distance instance
is `puncture_hole_price_interval_soundness_exact`. Since 2026-12-11 a sector
with one minimum supplied and a carried lower endpoint of at least $2$ has its
upper endpoint capped at the parent's $U_\sigma$ (T2, `OPERATIONAL_SEMANTICS.md`
§4.63 Lemma 11 and §4.84); the capped cell is `punctureCapLedger`, sound
conditional on the same premise in each priced sector
(`punctureCapLedger_sound_exact`, `lean/CodeCalculus/CarryTightenings.lean`).
Executable consumer: `machine/intervals.py` (`puncture_price`
hypothesis on the `E-PUNCTURE` transport), tested in
`machine/test_puncture_hole_price.py`.

**Statement.** Let `E-PUNCTURE` at $q$ take a parent $C$ to a child $C'$, and
let $C_q$ be $C$ with every displayed row through $q$ deleted. For a sector
$\sigma$, let $w_{\mathrm{avoid},\sigma}(q)$ be the least weight of a
$\sigma$-logical of $C$ avoiding $q$, and $w_{\mathrm{hole},\sigma}(q)$ the
least weight of a $\sigma$-logical of $C_q$ avoiding $q$ that is not a
$\sigma$-logical of $C$, each $+\infty$ when no such operator exists. Then
$d_\sigma(C') = \min(w_{\mathrm{avoid},\sigma}(q),
w_{\mathrm{hole},\sigma}(q))$. Consequently, for a parent ledger with sector
lower endpoint $L_\sigma \le d_\sigma(C)$: with both minima supplied the
child interval is that point; with the hole price alone it is
$[\min(L_\sigma, w_{\mathrm{hole},\sigma}),\ w_{\mathrm{hole},\sigma}]$;
with the avoidance minimum alone it is $[0,\ w_{\mathrm{avoid},\sigma}]$.

**Explicit non-claims.** The cell derives no price. It reads no layout and no
patch geometry. It does not accept the D2 lower bound, and the four-term
expression of [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2f is not an input to
it. The full hole-punch price stays `unavailable`.

**Lean counterpart.** Conditional on the hypothesis, in the shape of
`gate6_interval_soundness` (2026-12-10): `punctureHoleLedger`
transcribes the four cases of the statement, and
`puncture_hole_price_interval_soundness` proves it sound, with the `k = 0`
collapse, from `HoleRelation` in each sector for the given step (a price is
per-step data, as `HypTrue` is). `puncture_hole_price_interval_soundness_exact`
instantiates it at `exactDist`, leaving `HoleRelation` as the only premise.
Lean collapses a `k = 0` child to the infinity ledger where the consumer
refuses a finite minimum; Lean is the more permissive of the two. The
relation itself stays the hand derivation of §4.29.

## `OBL-HOMOTOPY-TRANSPORT` — The homotopy-transport certificate cell

**Taxonomy IDs:** none. The cell is a judgment-layer certificate on a
ledger, not an operation: it moves no state, has no term and no `Eval`
step, and mints no taxonomy identifier (`spec/JUDGMENT_LAYER.md` §2p;
`spec/TAXONOMY.md` §3.8).

**Semantic-contract field:** admission rule item 5
(`logical-parameter-honest`) for a sector lower bound transported from a
reference state under a checked homotopy premise.

**Claim shape:** `lower-bound` under a hypothesis.

**Classification:** conditional judgment cell (certificate). It is sound
relative to the supplied reference bounds $\ell_{A,\sigma}\le d_\sigma(A)$,
which the consumer does not check. Unlike the other priced cells, the
premise and both weights are recomputed by the consumer from the supplied
matrices, not trusted.

**Evidence status:** `proved` (hand derivation
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.99, 2026-12-13)
for the relation and the bookkeeping. The supplied reference bounds are
inputs and are never `proved` by this entry; the inventory claim in
[`CLAIMS.md`](CLAIMS.md) therefore reads `conditional`.

**Introduced in:** `stdCSS-3`, patch-level inventory admitted under
[`VERSIONING.md`](VERSIONING.md) §4.2 (2026-12-13; §5.3a), by maintainer
decision (recorded in the decision log).

**Intended mechanization status:** none yet. No Lean statement is added by
this admission, and the cell lies outside the fragments of the restricted
metatheorems (it is not a command or an expression constructor, so the
`Eval`-quantifying soundness and transport forms do not cover it;
`VERSIONING.md` §5.3a, item 6). The relation stands on the hand derivation
of §4.99, as the puncture hole-price cell stood on §4.29 at admission.
Executable consumer: `machine/intervals.py`
(`DistanceLedger.homotopy_transport`), tested in
`machine/test_homotopy_transport.py`, including the reviewer
counterexample on which the $\mathrm{cw}(f_1)$ $X$-sector rule fails.
`machine/experiments/homotopy_distance_transport.py` is prior evidence and
is unchanged by this admission.

**Statement.** Let $A$ (reference) and $B$ (target) be CSS states. Lemma 1
(§4.99): if $L\colon B_1\to A_1$ sends every nontrivial $\tau$-logical of
$B$ to a nontrivial $\tau$-logical of $A$ and $\mathrm{cw}(L)=w\ge1$, then
$d_\tau(B)\ge\lceil d_\tau(A)/w\rceil$. Lemma 2 (§4.99): degree-1 homotopy
data $f_1,f_0,g_1,g_2,h_0,h_1$ satisfying
$\partial^A_1f_1=f_0\partial^B_1$, $g_1\partial^A_2=\partial^B_2g_2$ and
$g_1f_1+I=h_0\partial^B_1+\partial^B_2h_1$ over $\mathbb{F}_2$ give
$d_Z(B)\ge\lceil d_Z(A)/\mathrm{cw}(f_1)\rceil$ and
$d_X(B)\ge\lceil d_X(A)/\mathrm{rw}(g_1)\rceil$. Consequently, for a target
ledger with sector lower endpoints $L_\sigma\le d_\sigma(B)$, a supplied
sector's lower endpoint becomes
$\max(L_\sigma,\lceil\ell_{A,\sigma}/w_\sigma\rceil)$ with
$\ell_{A,\sigma}\le d_\sigma(A)$ sourced and $w_\sigma$ computed by the
consumer; the full lower endpoint closes by $\min(d_X,d_Z)$; upper
endpoints never move.

**Explicit non-claims.** The cell computes no distance and searches for no
map: a supplied certificate is checked, never produced. It is not a
`propagate` hypothesis and has no planner integration in this admission.
It does not transport upper endpoints, check weights, layout, or family
closure, and it asserts nothing about decoders (the prompting paper's
decoder and threshold results stay out of scope, as the
homotopy distance-transport design note records in its §1). The $X$-sector rule with factor $\mathrm{cw}(f_1)$ is `false`
(counterexample, §4.99) and is not a cell of this obligation.

**Lean counterpart.** None.

## `OBL-EXTEND-DISTANCE-LOSS` — The `E-EXTEND` distance-loss conditional cell

**Taxonomy IDs:** `E-EXTEND`.

**Semantic-contract field:** admission rule item 5
(`logical-parameter-honest`) for the namespace-growing instance under a
supplied loss.

**Claim shape:** `monotonicity` (lower-bound transport) under a hypothesis.

**Classification:** conditional judgment cell. It is sound relative to the
supplied hypothesis $d'_\tau \ge d_\tau - \ell_\tau$, which the consumer
does not check.

**Evidence status:** `proved` (hand derivation
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.30, *Distance-loss
cell*, 2026-11-26) for the bookkeeping: under the hypothesis and the ledger
invariant $L_\tau \le d_\tau$, the child lower endpoint
$\max(0, L_\tau - \ell_\tau)$ is a sound bound. The hypothesis itself is an
input and is never `proved` by this entry.

**Introduced in:** `stdCSS-3`, patch-level inventory admitted under
[`VERSIONING.md`](VERSIONING.md) §4.2 (2026-11-26; §5.3).

**Intended mechanization status:** mechanized conditionally on the
hypothesis since 2026-11-28 (`extend_loss_transformer_sound`,
`lean/CodeCalculus/ExtendDistanceLoss.lean`; *Lean counterpart* below). The
Lean Gate 6 transformers (`gate6_interval_soundness`) cover the unpriced
`E-EXTEND` cell only. Executable consumer: `machine/intervals.py`
(`extend_distance_loss` hypothesis on the `E-EXTEND` transport), tested in
`machine/test_extend_distance_loss.py`.

**Statement.** Let `E-EXTEND` add $\Delta \ne \varnothing$ to a parent
whose ledger carries sector lower endpoints $L_X, L_Z$ with
$L_\tau \le d_\tau$. If the supplied losses satisfy
$d'_\tau \ge d_\tau - \ell_\tau$, then $d'_\tau \ge \max(0, L_\tau -
\ell_\tau)$ for each priced sector, and
$d' \ge \min(\underline{d}'_X, \underline{d}'_Z)$, where an unpriced
sector's $\underline{d}'$ is $0$.

**Lean counterpart (2026-11-28).**
`extend_loss_transformer_sound` (`lean/CodeCalculus/ExtendDistanceLoss.lean`),
in the shape of the per-cell theorems of `Gate6Soundness.lean`: the
transformer `extendLossLedger` is sound under the supplied relation
$d'_\tau \ge d_\tau - \ell_\tau$ for each priced sector. The relation is a
hypothesis of the theorem and is not proved. Where the consumer refuses a
loss for a sector whose parent lower endpoint is $+\infty$, the Lean
transformer returns the reset endpoint $0$. The theorem is not folded into
`gate6_interval_soundness`, whose `E-EXTEND` case stays the unpriced one.

## `OBL-GATE6-CSS-EXTENSIONS` — Sound admission of the CSS-level Gate 6 extensions

**Taxonomy IDs:** `E-GLUE`, `E-PUNCTURE`, `E-PEEL`, `E-EXTEND`,
`E-LOCAL-HADAMARD`, `P-REBASE`, and `E-SPLIT` (admitted 2026-11-25, §4.48).

**Semantic-contract field:** per-operation contract rows in
[`CLAIMS.md`](CLAIMS.md) (*Initial contract index*): `transition-defined` for
all six (`E-GLUE` has no unary grammar production; evaluator transition admitted
2026-10-27, §4.31, and contract-index row moved to `transition-defined`
2026-11-11; `P-REBASE` §4.26, `E-PEEL` §4.28, `E-PUNCTURE` §4.29,
`E-EXTEND` §4.30, `E-LOCAL-HADAMARD` §4.27); the contract index is unchanged by
the §4.32 discharge itself, which does not advance a ladder rung.

**Claim shape:** `definition` / `equality` / `monotonicity` (per move) —
**Evidence status:** `proved` (hand derivation
`spec/OPERATIONAL_SEMANTICS.md` §4.32, 2026-10-28): each of the six admitted
Gate 6 cells has a typed transition (§4.26–§4.31), applicability conditions,
exactly stated state/context update, and a sound, monotone interval
transformer under its stated hypotheses. The cells remain conditional on
their hypotheses; discharge is not promotion.

**Intended mechanization status:** machine-checked (Lean 4,
`lean/CodeCalculus/Gate6Soundness.lean`, 2026-11-10): the §4.32
transformers of the six cells are sound (`gate6_interval_soundness` for the
five unary moves, `glue_transformer_sound` for `E-GLUE`) and monotone
(`propagateGate6_monotone`, `glueLedger_monotone`), conditional on the
§4.26 to §4.30 distance relations as hypotheses, in the shape of
`priced_interval_soundness`; the §4.26 and §4.27 relations are discharged
for the exact sector distance (`exactDistance_rebaseState`,
`exactDistance_swapState`), the §4.30 relation on an unchanged namespace,
and the §4.28 relations in `lean/CodeCalculus/ExactPeel.lean`
(`exactDist_peel_relations`, 2026-11-11), together with the
`k = 0` reading `hk0` (`exactDist_k0`). The combined theorem is
instantiated at the exact distance as `gate6_interval_soundness_exact`
(`lean/CodeCalculus/Gate6Exact.lean`, 2026-11-11). Since
2026-11-11 it has no hypothesis about a distance: the §4.13
graft relations are `exactDist_graft_relations` (`ExactGraft.lean`) and the
$\Delta = \varnothing$ extension law is `exactDist_extend_nil`, through the
invariance of the exact distance under a reordering of the namespace
(`ExactPermute.lean`). The same module proves `glueLedger` sound on the
constructor `StateExpr.glue` (`glue_state_transformer_sound`,
`glue_expr_sound`, `glue_expr_sound_exact`); the direct-sum law for the
exact distance is `exactDist_directSumState` (`ExactDirectSum.lean`), on
well-formed factors with disjoint namespaces, so `glue_expr_sound_exact`
keeps only the factors' well-formedness (`glueLedger` sets every upper
endpoint to $+\infty$; the seam certificate is an admission premise and
sets no endpoint, §2e), and the glued state's
well-formedness stays a premise of `EvalExpr.glue`. The measure-generic
statements `directSum_sound` and `glue_transformer_sound` keep an
unconditional direct-sum hypothesis that the exact distance does not
satisfy; their exact-distance counterparts take the law at the two
factors. For the closed term these are `glue_transformer_sound_at`,
`glue_transformer_sound_exact`, and `glue_term_sound_exact`,
which have no hypothesis about a distance. Upper endpoints come only from
witnesses validated in the child (`glue_expr_tighten_sound_exact`,
`glue_witness_closes_z_of_admissibleA/B`, `GlueExtraction.lean`). In `Gate6Soundness.lean`
`E-GLUE` is read as the closed term
`⟨glueCommand seams, directSum (base A) (base B)⟩` of the existing
language; no constructor is added. Mechanization progress, not a status
upgrade.

**Classification:** framework admission obligation (Gate 6).

**Ledger status:** admitted as conditional cells by scope decision
2026-10-23 (decision log); restricted transition definitions landed for all six
(§4.26–§4.31); soundness discharged by hand derivation
`spec/OPERATIONAL_SEMANTICS.md` §4.32. The cells remain
conditional on their hypotheses.

**Statement.** For each admitted CSS-level extension (`E-GLUE`, `E-PUNCTURE`,
`E-PEEL`, `E-EXTEND`, `E-LOCAL-HADAMARD`, `P-REBASE`): state its typed
transition, applicability conditions, exact state/context update, and the
conditional cell under which it carries; then discharge its soundness
obligation. Sound admission is discharged under the stated hypotheses (§4.32); the
moves remain conditional cells, and their property claims keep the evidence
status of their hypotheses.

**Hypotheses.** The core state model $C=(Q,X,Z,\mathsf{pres},\mathsf{used})$
and the taxonomy-to-syntax contract (`spec/CLAIMS.md`).

**Dependencies.** Gate 6 scope decision (recorded 2026-10-23); the non-CSS
extended-state layer is excluded.

**Known edge cases and counterexamples.** Recorded in
`OPERATIONAL_SEMANTICS.md` §4.28–§4.29 (coordinate restriction can raise a
distance: peel/puncture refutations) and §4.30 ($\Delta\neq\varnothing$
carries nothing).

**Discharge ledger (per move, per claim shape).** The following records, for
each move and each claim shape, the section that discharges it under the
2026-10-28 derivation (§4.32). A blank is not a gap: `monotonicity`
rows marked *refusal* record that no monotone carry is derivable
(§4.28–§4.30); `equality` rows marked *conditional* record a cell hypothesis
rather than a theorem. This ledger is the discharge record for
`OBL-GATE6-CSS-EXTENSIONS` (evidence status `proved`); the Gate 0
ratification reading that the soundness obligation remained
open is superseded by this entry and by the dated maintainer discharge
recorded in the decision log.

| Move | definition | equality | monotonicity |
| --- | --- | --- | --- |
| `P-REBASE` | §4.26 (typed transition, GL-ness) | §4.26 (span/`n`/`k`/distance identity) | §4.32 (identity transformer); `JUDGMENT_LAYER.md` §2b row |
| `E-LOCAL-HADAMARD` ($T=Q$) | §4.27(a) | §4.27(a) (sector distance exchange, $d'=d$) | §4.32 (swap transformer); `JUDGMENT_LAYER.md` §2b |
| `E-LOCAL-HADAMARD` (split subset, 2026-11-26) | §2 card, §4.27(b) (splitting guard, canonical update, canonical mint) | §4.27(b) ($n'=n$, $k'=k$, $d'=d$; $T$-split sector distances) | §4.32 (carry-full, floor-sector transformer; Lean mechanizes the coarser floor at `L.full.lower`); `JUDGMENT_LAYER.md` §2b |
| `E-PEEL` | §4.28 (applicability, injectivity) | §4.28 (`n'`, `k'` exact); the two sector distances exact as $d_\tau'=w_{\mathrm{avoid},\tau}(q)$ and $d_\sigma'=\min(d_\sigma,w_{\mathrm{expose},\sigma}(q))$ (2026-11-10), conditional on the consumer-supplied minima as the §2a price cells; when $e_q\in S_\tau$ both are equalities with no supplied input (§4.61, 2026-12-03; mechanized as `exactDist_peel_unit`, row `instPeelUnit`, §4.86) | §4.32 (selected-sector lower carries, opposite-sector lower carries less one and upper carries, full distance the minima of the sector endpoints); `JUDGMENT_LAYER.md` §2b admitted carries and §2a price cells; mechanized `peelLedger`, `peel_transformer_sound` |
| `E-PUNCTURE` | §4.29 (applicability, structural effects) | §4.29 (`n'`, `k'` exact); the reduction to deletions followed by a free-qubit removal recorded 2026-11-10, whose price is the hole price; the conditional cell taking it as a supplied input is `OBL-PUNCTURE-HOLE-PRICE` (2026-11-28) and is not covered by this row | §4.32 (reset transformer; no unconditional carry, both directions refuted); since 2026-12-11 the sector upper endpoint carries when the carried lower endpoint is at least $2$ (§4.63 Lemma 11, §4.84; Lean `punctureCapLedger_sound_exact`); `JUDGMENT_LAYER.md` §2b |
| `E-EXTEND` | §4.30 (applicability, canonical mint) | §4.30 (`n'`, `k'` exact) | §4.32 (carry/reset under the stated hypotheses); `JUDGMENT_LAYER.md` §2b row |
| `E-GLUE` | §4.31 (applicability, state update) | conditional — $d_Z(Q)=\min(d_A,d_B)$ holds iff `AdmissibleSeam` (a minimum-weight factor $Z$ representative survives; Theorem 4 / claim 7.4 for the family-level reading, for which the seam certificate is recorded evidence, not a guarantee); the consumer checks it per instance by validating that representative in the child and takes no endpoint from the certificate; lower endpoints sound without it (§4.31) | §4.32 (lower endpoints sound without certificate; every upper endpoint, Z included, from witnesses valid in the child, with no hypothesis); `JUDGMENT_LAYER.md` §2b/§2e |
| `E-SPLIT` | §4.48 (separating deletion `split(Q_A; R)`, derived over `C-DELETE-CHECK`; two-state projection refused) | §4.48 (`n'=n`, `k'=k+\|R\|` exact; $d_\sigma(C') = \min(d_\sigma(C'\vert_A), d_\sigma(C'\vert_B)) = \min(d_\sigma(C), w_{\mathrm{del},\sigma}, w_{\mathrm{exp},\sigma})$ exact); priced block-interval cell conditional on `split_block_intervals` | §4.48 (unpriced: upper endpoints carry, lower endpoints reset to $0$, exact unpriced `unavailable`; priced: $[\min(L_A, L_B), \min(U_A, U_B, U_\sigma)]$, sound and monotone); mechanized in `SplitCommand.lean`, `Gate6Soundness.lean`, `Gate6Exact.lean` |

The `definition` column discharges the typed-transition and applicability
obligation; the `equality` column discharges the exact state/context update;
the `monotonicity` column discharges the interval-carry (soundness)
obligation, where derivable. Rows marked *refusal* or *conditional* are the
honest refusals recorded in §4.28–§4.31 and are not gaps.

**Seam-vs-seam note.** §4.31's applicability now carries the
missing seam-vs-seam premise (pairwise I1/I2 among the seam checks) in
addition to the seam-vs-factor commutation premise; see
`OPERATIONAL_SEMANTICS.md` §4.31. `E-GLUE`'s equality
$d_Z(Q)=\min(d_A,d_B)$ is recorded above as a hypothesis of the conditional
cell, not as a theorem of §4.31 or a carved-out obligation.

---

## `OBL-GLUE-RE-EXPOSURE`: no re-exposed class under `E-GLUE`; the glued sector distance from factor class data

**Taxonomy IDs:** `E-GLUE`.

**Semantic-contract field:** §5–§7 of `E-GLUE`'s contract record
([`CLAIMS.md`](CLAIMS.md), promoted to `contract-stated` 2026-11-18).
The entry records a derived fact about the admitted transition, not a new cell.

**Claim shape:** `direction` (the per-sector lower bound without a
re-exposure term) and `equality` (the class-pair formula). **Evidence
status:** `proved` (hand derivation
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.33, 2026-11-11).

**Classification:** `lemma`.

**Ledger status:** minted 2026-11-11 on the discharge of the
candidate (re-exposure hardness in constrained splits); `proved`, not
`promoted` (`AUTHORITY.md` §B1–§B2).

**Introduced-in:** `stdCSS-2` line, dated note 2026-11-11; proof-only, patch
level ([`VERSIONING.md`](VERSIONING.md) §4.1).

**Intended mechanization status:** mechanized on representatives across
`lean/CodeCalculus/ExactGlue.lean` (`glue_claim1`, `glue_exactDistance_ge_min`),
`ExactGluePairs.lean` (`glue_normalizer_iff`, `glue_stabilizer_iff`,
`glueW_subset_glueK`, `glue_class_eq_iff`, `glue_logical_iff`),
`ExactGlueDistance.lean` (`glue_exactDistance?_eq_some_iff`,
`glue_exactDistance?_eq_none_iff`), `ExactGlueSurvival.lean` (`survivesA_iff`,
`survivesB_iff`, `glue_exactDistance_eq_min_of_survivesA/B`,
`glue_survivor_of_min_logical`), and `GlueExtraction.lean` (`wRe?_eq_none`,
`glue_exactDistance?_ge_min`, `glue_theorem4_lower_bound`, `phiSeam_congr`,
`phiSeam_linear`, `glue_exactDistance?_ge_add_of_no_pure_survivor`,
`glue_universal_min_equality_false`). Only the
categorical quotient-group packaging and complexity remark (iv) remain hand
derivations.

**Statement.** For the admitted `E-GLUE` transition (§4.31), factors $C_A$
and $C_B$ on disjoint qubit sets, glued state $C$, and either sector
$\sigma$:

1. every $\sigma$-logical of $C$ restricts to a $\sigma$-logical of at least
 one factor, so the re-exposure minimum $w_{\mathrm{re},\sigma}$ (the least
 weight of a glued $\sigma$-logical that is a stabilizer on both factors)
 is $+\infty$, and $d_\sigma(C) \ge \min(d_\sigma(C_A), d_\sigma(C_B))$
 carries no re-exposure term;
2. the glued $\sigma$-logical classes are the pairs of factor classes that
 commute with the opposite-sector seam checks, modulo the class pairs of
 the same-sector seam checks, and $d_\sigma(C)$ is the least
 $\mu_A(\alpha) + \mu_B(\beta)$ over the surviving pairs, where $\mu_A$ and
 $\mu_B$ are the factors' least class weights;
3. $d_\sigma(C) = \min(d_\sigma(C_A), d_\sigma(C_B))$ iff a pure pair of that
 weight survives.

**Hypotheses.** Both factors well-formed (I1–I5) with disjoint qubit and
used sets; the seam checks admissible in the sense of §4.31 (commutation
with the factor rows and the seam checks of the opposite sector, independence
from the same-sector span). No price, witness, or certificate is assumed.

**Conclusion.** On the admitted scope the question, the
polynomiality of $w_{\mathrm{re}}$ on monotone seams, is moot: the quantity
is $+\infty$ on every admitted glue. The NP-hardness of $w_{\mathrm{re}}$
(Proposition 5.2, *composition-distance*) concerns shared-interface splits,
which the calculus does not admit; it stays recorded in
`DERIVED_RELATIONS.md` §3 against that setting. The seam
certificate's equality remains a cell hypothesis; statement 3 is what it
asserts.

**Dependencies.** §4.31 (applicability and state update of `E-GLUE`);
`OBL-WELL-FORMEDNESS-PRESERVATION` for the glued state. The direct-sum and
addition-monotonicity facts behind §4.31's lower-endpoint repair are not
used; statement 1 is self-contained.

**Known edge cases and counterexamples.** With no seam check the glued
state is the direct sum and the formula reduces to
$\min(d_\sigma(C_A), d_\sigma(C_B))$. An $X$ seam check on all four qubits
of two one-row two-qubit factors (`machine/test_glue_class_pairs.py`) kills
both weight-one $Z$ classes and gives $d_Z(C) = 2 = d_Z(C_A) + d_Z(C_B)$,
above both factors; the equality of the `JUDGMENT_LAYER.md` §2e cell fails
for this seam, which is not a planar seam, so a certificate asserting it
there would be a false hypothesis that the consumer, by design, does not
detect. Shared-interface splits (pieces overlapping on qubits) are outside
the statement; there re-exposed classes exist and the hardness boundary
applies.

---

## `OBL-PP-SCALE` — Output well-formedness and orthogonality of the `PP-SCALE` constructor

**Taxonomy IDs:** `PP-SCALE` (specialization of `L-PAIR-PARTITION`, `TAXONOMY.md` §3.8).

**Semantic-contract field:** admission rule item 4 (`state-sound`); priced-hypothesis
boundary (`OBL-PRICED-INPUT-SEMANTICS`) for supplied distance intervals.

**Claim shape:** `preservation` and `equality` (parameter bookkeeping) — **Evidence status:** `proved` for the output well-formedness that follows from premise (vi) (pairwise even overlap of the generated natural rows) and `wf_constructedStateFrom`; the claim that the PP conditions at $P_0$ give orthogonality at every $P \ge 2$ is `proposed (classical)` (cited from Kasai 2026 §2.1, not derived here; the SNF argument in §4.47 steps 1–2 is P-dependent and not shown). Conditional interval cell `conditional`; family-level ceiling `conjectural`.

**Classification:** theorem (constructor well-formedness instance).

**Introduced in:** `stdCSS-3` / `v0.3.1` (2026-11-22).

**Intended mechanization status:** Hand derivation at `OPERATIONAL_SEMANTICS.md`
§4.47; Lean production `StateExpr.ppScale`, transition rule `EvalExpr.ppScale`,
state update `ppScaleState`, well-formedness theorem `evalExpr_ppScale_wf`, and
qubit-count theorem `evalExpr_ppScale_n` in `lean/CodeCalculus/` (`Term.lean`,
`Constructors.lean`, `ConstructorWellFormedness.lean`, `Eval.lean`,
`ConstructorAssembly.lean`, `ConstructorInstances.lean`, no `sorry`); Python
consumer evaluation `pp_scale_code` in `machine/constructors.py` with tests in
`machine/test_constructors.py`.

**Statement.** For every well-formed PP-presented CSS state $C_0$ and target
lift size $P \ge 2$ satisfying the applicability premises (i)–(vi) of the
`PP-SCALE` card (`OPERATIONAL_SEMANTICS.md` §2), the constructed state
$C' = \mathrm{pp\_scale}(C_0; P)$ is a well-formed CSS state on
$n' = L \cdot P$ qubits with $H_X' (H_Z')^T = 0 \pmod 2$; row identifiers are
canonically minted starting from $\mathsf{used}_0$ (disjoint from
$\mathsf{used}_0$, with $\mathsf{used}'$ the union);
$k' = L \cdot P - \mathrm{rank}(H_X') - \mathrm{rank}(H_Z') > 0$; $w' = L$
carries (each natural row has one 1 in each of the $L$ block columns); and $d, d_X, d_Z$ are `unavailable` automatically
unless a supplied interval $[d_{\mathrm{lo}}, d_{\mathrm{hi}}]$ is recorded as a priced hypothesis, in
which case the ledger carries the conditional cell (`JUDGMENT_LAYER.md` §2g, §2l).

**Hypotheses.** $C_0$ well-formed and PP-presented; original and target slopes
units; PP conditions (2) at $P_0$ and $P$; SNF reproduction check passes at
$P_0$; $P \ge 2$; $k' > 0$; generated natural rows have pairwise even overlap.

**Conclusion.** $C'$ satisfies I1–I5 and ambient containment on
$\{0, \dots, L \cdot P - 1\}$; the parameter effects above hold; no automatic
distance rule is attached beyond the supplied interval.

**Dependencies.** `OBL-WELL-FORMEDNESS-PRESERVATION` (§4.34 retained-display
theorem, §4.46 pair-partition relative-affine orthogonality);
`OBL-PRICED-INPUT-SEMANTICS`. Automatic $d, d_X, d_Z$ are `unavailable` unless
a supplied interval $[d_{\mathrm{lo}}, d_{\mathrm{hi}}]$ is recorded as a
priced hypothesis.

**Known edge cases and counterexamples.** $k' \le 0$: no derivation (partial
big-step). Failed SNF reproduction check at $P_0$ or non-commuting blocks: no
derivation. Non-unit slope or $P < 2$: malformed or no derivation per card.

## `OBL-NONABELIAN-GROUP-INPUTS` — Nonabelian group inputs for `L-LIFTED`, `L-GROUP-ALGEBRA`, and `L-BALANCED`

**Taxonomy IDs:** `L-LIFTED`, `L-GROUP-ALGEBRA`, `L-BALANCED`.

**Semantic-contract field:** admission rule item 4 (`state-sound`) and item 5
(`logical-parameter-honest`) for finite nonabelian group inputs.

**Claim shape:** `preservation` (output well-formedness on every well-typed
finite group input, abelian or nonabelian) and `equality` ($n$ and $k$ closed
forms / rank bookkeeping).

**Classification:** definition and theorem (constructor well-formedness and
conservative extension of the abelian cyclic-order fragment).

**Evidence status:** `proved` (hand derivation
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.44, 2026-11-22).

**Introduced in:** `stdCSS-3` / `v0.3.1` (2026-11-22, axis 2).

**Intended mechanization status:** machine-checked in Lean 4
(`lean/CodeCalculus/ConstructorOverlap.lean` and
`lean/CodeCalculus/BalancedOverlap.lean`, no `sorry`, no `native_decide`):
general nonabelian left/right regular representation orthogonality
`cayleyTwoblock_naturalOrthogonal` and `cayleyLift_naturalOrthogonal` via the
involution-bijection lemma `filter_length_bijection`, output well-formedness
`wf_cayleyTwoblockState` and `wf_cayleyLiftState`, nonabelian balanced-product
right/left action orbit orthogonality and well-formedness
`cayleyBalanced_naturalOrthogonal` and `wf_cayleyBalancedState`, and
kernel-checked nonabelian $S_3$ (order 6) instances `s3_twoblock_wf` and
`s3_balanced_wf`. The definitions are in `lean/CodeCalculus/CayleyGroups.lean`.
The Lean term grammar carries the multiplication-table presentation as the
productions `liftTable`, `twoblockTable`, and `balancedTable`
(`lean/CodeCalculus/Term.lean`, `Eval.lean`; typing checks in
`CayleyTables.lean`), every evaluation of which is well-formed
(`evalExpr_liftTable_wf`, `evalExpr_twoblockTable_wf`,
`evalExpr_balancedTable_wf`), with $n$ and no $k$ row. Their states equal the
consumer's on three $S_3$ instances (`twoblock_s3`, `lift_s3`, `balanced_s3`
in `ConstructorInstances.lean`), which is evidence about the transcription on
those instances only. The permutation-generator presentation has no Lean
production: a group given by generators is the table `gensTable d gens`, with
no theorem that this is the table of the generated group, and the actions of
`balancedTable` are given per group element only. No Lean theorem relates a
table production on the table of an abelian group to the cyclic-order
production. Executable consumer
implementation in
`machine/constructors.py` (`_group_spec`, `_left_lift_rows`,
`_right_lift_rows`, `lifted_product`, `two_block_code`, `balanced_product`)
verified in `machine/test_constructors.py`.

**Statement.** Let $G$ be a finite group of order $\ell \ge 1$, presented either
as a finite abelian group by cyclic orders $(o_1, \ldots, o_r)$, by an explicit
$\ell \times \ell$ multiplication table satisfying closure, associativity,
unique identity, and two-sided inverses, or by permutation generators in $S_d$
generating $G$ in lexicographic order. Define the antipode involution
$x^* = \{g^{-1} : g \in x\}$ on $\mathbb{F}_2[G]$ and the left and right regular
representations $L(x)[h, k] = 1 \iff h k^{-1} \in x$ and
$R(y)[h, k] = 1 \iff k^{-1} h \in y$.

1. For every $x, y \in \mathbb{F}_2[G]$, $L(x)^T = L(x^*)$, $R(y)^T = R(y^*)$,
   and $L(x) R(y) = R(y) L(x)$ over $\mathbb{F}_2$ because for every
   $h, h' \in G$ the bijection $\phi_{h, h'}(k) = h k^{-1} h'$ with two-sided
   inverse $\psi_{h, h'}(k') = h' (k')^{-1} h$ maps the left-block overlap
   $\{k \in G : h k^{-1} \in x \wedge k^{-1} h' \in y\}$ bijectively onto the
   right-block overlap $\{k' \in G : k' (h')^{-1} \in x \wedge h^{-1} k' \in y\}$.
2. Consequently, every evaluation of `L-LIFTED` (`lift_G(A, B)` with left-action
   blocks $L(A[a, i])$, $L(A[a, i]^*)$ and right-action blocks $R(B[b, j]^*)$,
   $R(B[b, j])$) and `L-GROUP-ALGEBRA` (`twoblock_G(a, b)` with
   $H_X = [L(a) \mid R(b)]$ and $H_Z = [R(b^*) \mid L(a^*)] = \text{lift}_G((a), (b^*))$)
   produces pairwise-orthogonal natural $X$- and $Z$-rows and a well-formed CSS
   state satisfying I1–I5, with
   $k = 2\ell - \mathrm{rank}[L(a) \mid R(b)] - \mathrm{rank}[L(b) \mid R(a)]$
   for `L-GROUP-ALGEBRA` (reducing to $2(\ell - \mathrm{rank}[L(a) \mid L(b)])$
   when $G$ is abelian).
3. When $G$ is abelian, $R(y) = L(y)$ entry for entry, so `L-LIFTED` and
   `L-GROUP-ALGEBRA` coincide identically with their §4.34 definitions on cyclic
   orders.
4. For `L-BALANCED` (`balanced_G(H_1, \alpha_1; H_2, \alpha_2)`), when $\alpha_1$
   is a right action of $G$ on $H_1$ ($\alpha_1(g h) = \alpha_1(h) \circ \alpha_1(g)$)
   and $\alpha_2$ is a left action of $G$ on $H_2$
   ($\alpha_2(g h) = \alpha_2(g) \circ \alpha_2(h)$) under which $H_1$ and $H_2$
   are equivariant, the diagonal map
   $\Phi_g(x, y) = (\alpha_1(g)(x), \alpha_2(g)^{-1}(y))$ is a right action of
   $G$ ($\Phi_h \circ \Phi_g = \Phi_{g h}$) that commutes with the hypergraph-product
   differentials $\partial_2^P$ and $\partial_1^P$, so the orbit quotients satisfy
   $\bar\partial_1 \bar\partial_2 = 0$ over $\mathbb{F}_2$ and the output state is
   well-formed.

**Hypotheses.** Well-typed finite group presentation (cyclic orders, valid
Cayley table, or permutation generators); for `L-BALANCED`, valid right/left
group homomorphisms and matrix equivariance.

**Conclusion.** Output states satisfy I1–I5, ambient containment, and exact $n$
and $k$ counts on every finite group input; abelian cyclic-order inputs are
preserved without change.

**Dependencies.** [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.34,
§4.35, §4.44; `OBL-WELL-FORMEDNESS-PRESERVATION`.

**Known edge cases and counterexamples.** In a nonabelian group $G$, replacing
$R(b)$ by $L(b)$ in $[L(a) \mid R(b)]$ breaks orthogonality whenever
$a b \neq b a$ in $\mathbb{F}_2[G]$ (for example in $S_3$ with $a = \{(1\,2)\}$
and $b = \{(1\,2\,3)\}$, $L(a) L(b) \neq L(b) L(a)$ whereas
$L(a) R(b) = R(b) L(a)$ holds identically). Moreover, the abelian closed form
$k = 2(|G| - \mathrm{rank}[L(a) \mid R(b)])$ is **false** over general
nonabelian groups: over $D_4$ (order 8) with $a = \{1, 3, 5, 7\}$ and
$b = \{2, 3, 5, 6\}$, $\mathrm{rank}[L(a) \mid R(b)] = 4$ while
$\mathrm{rank}[R(b^*) \mid L(a^*)] = \mathrm{rank}[L(b) \mid R(a)] = 3$,
giving odd $k = 16 - 4 - 3 = 9 \neq 8$. A multiplication table violating
associativity or inverse uniqueness, or permutations in `L-BALANCED` violating
the homomorphism law $\alpha_1(g h) = \alpha_1(h) \circ \alpha_1(g)$ or
$\alpha_2(g h) = \alpha_2(g) \circ \alpha_2(h)$, is rejected at input validation.

---

## `OBL-COSET-LIFT-INPUTS` — Coset inputs for `L-LIFTED`

**Taxonomy IDs:** `L-LIFTED`.

**Semantic-contract field:** admission rule item 4 (`state-sound`) and item 5
(`logical-parameter-honest`) for the optional subgroup argument.

**Claim shape:** `preservation` (output well-formedness on every well-typed
coset input) and `equality` ($n = [G:H]\,(n_A n_B + m_A m_B)$; $k$ by rank
bookkeeping; row-for-row equality with the regular lift when $H$ is trivial).

**Classification:** definition and theorem (constructor well-formedness and
conservative extension of the regular lift).

**Evidence status:** `proved` (hand derivation
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.49, 2026-11-26).

**Introduced in:** `stdCSS-3`, patch-level inventory admitted under
[`VERSIONING.md`](VERSIONING.md) §4.2 (2026-11-26; §5.3).

**Intended mechanization status:** mechanized for items 1, 2 and 3, in
`lean/CodeCalculus/CosetGroups.lean` (definitions) and
`lean/CodeCalculus/CosetLift.lean` (theorems). The production is
`StateExpr.liftCoset` (group by multiplication table, $H$ by generators) with
the rule `EvalExpr.liftCoset`. Its typing check is `tableSubgroupTyped`
(generators in $G$; the closure contains $e$ and is closed under the product
and the inverse) and `tableNormalizerTyped` (every term $n$ of $B$ has
$n^{-1} h n \in H$ and $n h n^{-1} \in H$ for every $h \in H$), from which
`subgroupPred_of_typed` and `normalizes_of_tableTyped` derive the premises.
Item 1 is stated entrywise over the coset representatives, with
`cosetLeftEntry` and `cosetRightEntry` the entries of $L_H(x)$ and $R_H(y)$
and `cosetMatMul` the product over $\mathbb{F}_2$:
`cosetLeft_transpose` ($L_H(x)^T = L_H(x^*)$, every subgroup),
`cosetRight_transpose` ($R_H(y)^T = R_H(y^*)$, $y$ over $N_G(H)$) and
`cosetLeftRight_commute` ($L_H(x) R_H(y) = R_H(y) L_H(x)$, $y$ over
$N_G(H)$). The form §4.49 uses, that for $n \in N_G(H)$ the two blocks an
$X$-row and a $Z$-row share count the same pairs of terms, is
`coset_pair_iff` and `dotPar_coset_inv_inv`. Item 2 is `cosetLift_naturalOrthogonal`, `wf_cosetLiftState`,
`evalExpr_liftCoset_wf` and `evalExpr_liftCoset_n`, with $k$ by rank
bookkeeping in `evalExpr_liftCoset_k`. Item 3 is `cosetLiftState_trivial`
over a finite group and `tableCosetLiftState_nil` for the production: with no
generators, `tableCosetLiftState t [] A B = tableLiftState t A B` for every
typed table and every pair of matrices. The $H = G$ half of the §4.49
*Conservativity* paragraph (`hgp` of the parity-reduced matrices) is not
part of the statement and is not mechanized. The agreement of the Lean typing
checks with the consumer's (generator-only normalizer check) is not
mechanized; `test_lean_typing_checks_accept_what_construct_accepts` tests it
on every subgroup of $S_3$ and $D_4$. Executable consumer implementation in
`machine/constructors.py` (`_coset_spec`, `_left_coset_rows`,
`_right_coset_rows`, `lifted_product`), tested in
`machine/test_constructors.py` (`CosetLiftTests`).

**Statement.** Let $G$ be a finite group presented as in
`OBL-NONABELIAN-GROUP-INPUTS`, let $H \le G$ be generated by a supplied list,
and let $A \in \mathbb{F}_2[G]^{m_A \times n_A}$ and
$B \in \mathbb{F}_2[N_G(H)]^{m_B \times n_B}$. With $L_H(x)$ and $R_H(y)$ the
sums of the permutation matrices of the left action $cH \mapsto gcH$ and the
right action $cH \mapsto cnH$ on $G/H$:

1. $L_H(x)^T = L_H(x^*)$, $R_H(y)^T = R_H(y^*)$, and
   $L_H(x) R_H(y) = R_H(y) L_H(x)$ over $\mathbb{F}_2$.
2. Consequently every evaluation of `lift_G(A, B)` with the subgroup argument
   is a well-formed state with $n = [G:H]\,(n_A n_B + m_A m_B)$.
3. With $H = \{e\}$ the evaluation equals the regular `lift_G(A, B)` row for
   row.

**Lean counterpart.** `StateExpr.liftCoset` and `EvalExpr.liftCoset`, with
the typing checks `tableSubgroupTyped` and `tableNormalizerTyped`;
`cosetLeft_transpose`, `cosetRight_transpose`, `cosetLeftRight_commute`,
`coset_pair_iff`, `dotPar_coset_inv_inv`, `cosetLift_naturalOrthogonal`,
`wf_cosetLiftState`, `evalExpr_liftCoset_wf`, `evalExpr_liftCoset_n` and
`evalExpr_liftCoset_k`, `cosetLiftState_trivial` and
`tableCosetLiftState_nil` (`CosetLift.lean`). The instance over $S_3$ with
$H = \langle s \rangle$ ($n = 9$) is the consumer's state
(`coset_s3_state`, generated from `construct`) and evaluates
(`coset_s3_eval`); a term of $B$ outside the normalizer fails the typing check
(`coset_s3_outside_normalizer_refused`).

## `OBL-BRUHAT-MONOMIAL-BOOTSTRAP` — Output well-formedness and parameters of `L-BRUHAT`, `L-MONOMIAL`, `L-BOOTSTRAP`

**Taxonomy IDs:** `L-BRUHAT`, `L-MONOMIAL`, `L-BOOTSTRAP`.

**Semantic-contract field:** admission rule item 4 (`state-sound`) and item 5
(`logical-parameter-honest`).

**Claim shape:** `preservation` (output well-formedness on every evaluation)
and `equality` ($n$ for all three, and $k = |\Gamma|$ for `L-MONOMIAL`).

**Classification:** definition and theorem (constructor well-formedness and
structural parameters).

**Evidence status:** `proved` (hand derivations
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.50–§4.52,
2026-11-27). The `L-BRUHAT` derivation rests on three classical facts about
Coxeter groups that it cites and does not re-prove (§4.50, *Classical facts
cited*).

**Introduced in:** `stdCSS-3`, patch-level inventory admitted under
[`VERSIONING.md`](VERSIONING.md) §4.2 (2026-11-27; §5.3a).

**Intended mechanization status:** partly mechanized; the part not
mechanized is the `L-BRUHAT` boundary recorded under *Boundary* below. The
Lean productions
`StateExpr.bruhat`, `StateExpr.monomial`, `StateExpr.bootstrap`, their
`EvalExpr` rules and denotation cases, `evalExpr_*_wf` and `evalExpr_*_n`
(`ConstructorAssembly.lean`), and kernel-checked instances
(`ConstructorInstances.lean`) cover single-valuedness, well-formedness from the
commutation premise, and $n$. The commutation premise is derived for
`L-MONOMIAL` for every input (`monomial_naturalCommute`,
`evalExpr_monomial_of_typed`, `wf_monomialState`) and for `L-BOOTSTRAP` from
the typing and the bootstrap equation (`bootstrap_naturalCommute`,
`evalExpr_bootstrap_of_equation`, `wf_bootState`). The closed form
$k = |\Gamma|$ is `monomialState_k` and `evalExpr_monomial_k_closed`, and the
`ExtDerives` row `instMonomialK` reads it (`MonomialCode.lean`,
`BootstrapCode.lean`, `ExpandedSoundness.lean`; §4.71). For `L-BRUHAT` the
commutation premise is derived for every typed input whose Coxeter matrix
admits a finite certificate (`bruhat_naturalCommute_of_cert`,
`wf_bruhatState_of_cert`, `evalExpr_bruhat_of_cert`). The certificate is a
decidable check on the matrix and a finite orbit list, and it reads neither the
words nor $p$ (`BruhatCode.lean`, §4.79). A local
certificate, checked one orbit element and one generator at a time, derives
it as well (`bruhat_naturalCommute_of_localCert`,
`wf_bruhatState_of_localCert`, `evalExpr_bruhat_of_localCert`); the kernel
checks it for every finite crystallographic Coxeter matrix of rank at most
three, in every labelling of its nodes, and for $A_4$
(`bruhat_naturalCommute_localCertified`; `BruhatLocal.lean`, §4.88). A
third certificate reads the covers of each element from those of its parent
in the descent, through a recursion proved in Lean to give the covers the
rule reads (`fast_cover_step`, `fast_cov`), and derives it as well
(`bruhat_naturalCommute_of_fastCert`, `wf_bruhatState_of_fastCert`,
`evalExpr_bruhat_of_fastCert`; `BruhatFast.lean`); the kernel checks it for
$D_4$, $B_4$, $C_4$, $F_4$ and $A_5$, one labelling each
(`bruhat_naturalCommute_fastCertified`; `BruhatFastClass.lean`, §4.96). The
union of the two classes is `bruhatCertifiedMatrices`
(`bruhat_naturalCommute_certified`). The commutation premise is transported,
with no further certificate evaluation, to every relabelling of a certified
matrix that keeps the orientation of the edges of label $4$ and $6$
(`localFacts_relabel`, `bruhat_naturalCommute_relabelCertified`,
`wf_bruhatState_relabelCertified`, `evalExpr_bruhat_relabelCertified`;
`BruhatRelabel.lean`, §4.100). This covers every labelling of every certified
type (`relabelCertified_A4`, `relabelCertified_D4`, `relabelCertified_B4`,
`relabelCertified_C4`, `relabelCertified_F4`, `relabelCertified_A5`). The general
implication from thinness to commutation for `L-BRUHAT` is not mechanized; see
*Boundary* below. Executable consumer implementation in
`machine/constructors.py` (`bruhat_code`, `monomial_code`, `bootstrap_code`),
tested in `machine/test_gate7_constructors.py`.

**Statement.**

1. *`L-BRUHAT`.* For a crystallographic Coxeter matrix $M$, reduced words
   $w_1, \dots, w_r$ and $p \ge 1$, the natural rows of
   `bruhat(M; w₁, …, w_r; p)` have pairwise even cross-sector overlap, so the
   evaluation is a well-formed state, with $n = |D_p|$.
2. *`L-MONOMIAL`.* For downsets with
   $\varnothing \in \Gamma \subseteq \Delta \subseteq \Delta^\perp$, the evaluation
   of `monomial(m; Δ; Γ)` is a well-formed state with no dropped row,
   $n = 2^m - |\Gamma|$ and $k = |\Gamma|$.
3. *`L-BOOTSTRAP`.* When every solution satisfies the bootstrap equation, the
   natural rows of `bootstrap(H₁, …, H_p; q, w; sols)` have pairwise even
   cross-sector overlap, so the evaluation is a well-formed state, with
   $n = \dim C_q$.

No distance claim is made. A distance enters only through sourced bounds and
validated witnesses (`OBL-PRICED-INPUT-SEMANTICS`). The closed-form distance
of the `L-MONOMIAL` source is such an input, never a cell.

**Boundary (maintainer decision 2026-12-13).** The `L-BRUHAT` commutation
implication outside the certified classes of §4.88 and §4.96 and their
relabellings (§4.100) is an accepted, documented boundary of v1.0.0, not an
*Owed* clause (recorded in the decision log).
It covers the finite types of rank four or more that are certified in no
labelling (every type other than $A_4$, $D_4$, $B_4$, $C_4$, $F_4$ and $A_5$,
among them $D_5$, $B_5$, $C_5$, $A_6$, every type of rank six or more, and the
reducible types of rank four or more), and every infinite type, among them
every affine type. For those inputs the implication is hand-derived only
(§4.50), with the machine tests. An infinite type has an infinite orbit and
admits no finite certificate (§4.79). A proof for every matrix needs (F1)–(F3)
of §4.50, the sign dichotomy of real roots and the descent criterion with the
exchange condition, lifting property and thinness that follow, which needs a
theory of Coxeter groups over the geometric representation that this
development does not have (§4.71). A finite type is certifiable one type at a
time by the certificate of §4.96, at a kernel cost linear in the order of the
group times the width of its layers, and the transport of §4.100 then covers
its other labellings. Mechanizing the boundary is tracked separately, outside
v1.0.0. The `L-MONOMIAL` and `L-BOOTSTRAP`
implications and $k = |\Gamma|$ are discharged by `monomial_naturalCommute`,
`bootstrap_naturalCommute` and `monomialState_k`.

## `OBL-CONDITIONAL-CONSTRUCTOR-CELLS` — Conditional distance cells and factor-to-child witness lifting for admitted constructors

**Taxonomy IDs:** `L-HGP`, `L-NESTED-CSS`, `A-CONCAT`, `A-PRODUCT`, `A-DOUBLE`,
`L-MAPPING-CONE` (added 2026-12-11, maintainer decision).

**Semantic-contract field:** admission rule item 6 (`sector-distance-honest`)
and item 7 (`full-distance-honest`) at constructor roots (`JUDGMENT_LAYER.md`
§2g and §2g.1).

**Claim shape:** `lower-bound` (conditional on externally supplied factor or
classical lower bounds, with `status: "conditional"` and named `source`) and
`upper-bound` (earned by deterministic factor-to-child witness lifting
validated on the constructed state).

**Classification:** conditional judgment-cell specification and witness-lifting
soundness theorem.

**Evidence status:** `conditional` for the lower-bound cells (the constructor
computes no distance and the consumer validates input shape and consistency with
witnesses, not the truth of supplied classical or factor lower bounds; classical
proofs cited from Tillich–Zémor 2014, Steane 1996, Grassl–Beth 1999,
Bravyi–Hastings 2014 / Audoux–Couvreur 2019, and §4.45); `proved` for the
validity of the lifted witnesses on the constructed state (§4.45) and for interval
soundness under the cell hypotheses (`lean/CodeCalculus/PricedInterval.lean`).

**Introduced in:** `stdCSS-3` / `v0.3.1` (2026-11-22, axis 3).

**Intended mechanization status:** machine-checked in Lean 4
(`lean/CodeCalculus/PricedInterval.lean`, no `sorry`, no `native_decide`):
`constructedLedger`, `hgpConditionalLedger`, `nestedConditionalLedger`,
`concatConditionalLedger` (with `concatEffOut` for general `k_in ≥ 1` and
outer block-distance bounds), `productDirectConditionalLedger`,
`productConditionalLedger`, `doubleConditionalLedger`, and their soundness
theorems `constructedLedger_sound`, `hgpConditionalLedger_sound`,
`nestedConditionalLedger_sound`, `concatConditionalLedger_sound`,
`productDirectConditionalLedger_sound`, `productConditionalLedger_sound`, and
`doubleConditionalLedger_sound`; the `L-MAPPING-CONE` cell of §4.41 has the
same shape in `lean/CodeCalculus/ConeDistanceCell.lean`
(`coneConditionalLedger_sound`, `coneConditionalLedger_injective_sound`;
§4.86), with $\min(D_B, D_A)\le d_Z$ as its hypothesis;
it is the Lean evidence for the `L-MAPPING-CONE` cell's shape only: the
relation $\min(D_B, D_A)\le d_Z$ (and the equality $d_Z = \min(D_B, D_A)$)
is hand-derived in §4.41 and is not mechanized; executable consumer implementation in
`machine/intervals.py` (`DistanceLedger.for_constructed`) and
`machine/constructors.py` (`lift_hgp_witnesses`, `lift_nested_witnesses`,
`lift_concat_witnesses`, `lift_product_witnesses`, `lift_double_witnesses`),
tested in `machine/test_constructors.py`.

**Statement.** At a constructed root (`JUDGMENT_LAYER.md` §2g.1 and
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.45):

1. **Conditional lower-bound cells:** When a constructor cell is supplied with
   positively signed input bounds and a non-empty `source`:
   - `L-HGP`: from classical distances $(d_1, d_1^T, d_2, d_2^T)$ of
     $(\ker H_1, \ker H_1^T, \ker H_2, \ker H_2^T)$ (with $+\infty$ for a trivial
     kernel), $d_X \ge \min(d_2, d_1^T)$, $d_Z \ge \min(d_1, d_2^T)$, and
     $d \ge \min(d_1, d_2, d_1^T, d_2^T)$ when $k > 0$.
   - `L-NESTED-CSS`: from classical distances $(d(\ker H_Z), d(\ker H_X))$ (or
     coset distances $(d^\perp_Z, d^\perp_X)$), $d_X \ge d(\ker H_Z)$ and
     $d_Z \ge d(\ker H_X)$.
   - `A-CONCAT`: from outer and inner sector lower bounds
     $(\ell_{O,X}, \ell_{O,Z})$, $(\ell_{I,X}, \ell_{I,Z})$, inner logical
     count $k_{\mathrm{in}}$, and optional outer block-distance bounds
     $(\ell_{\mathrm{block},X}, \ell_{\mathrm{block},Z})$,
     $d_\sigma \ge \max(\lceil \ell_{O,\sigma}/k_{\mathrm{in}}\rceil, \ell_{\mathrm{block},\sigma}) \cdot \ell_{I,\sigma}$
     (equaling $\ell_{O,\sigma} \cdot \ell_{I,\sigma}$ when $k_{\mathrm{in}} = 1$)
     and $d \ge \min(d_X, d_Z)$.
   - `A-PRODUCT`: under an explicit display-specific homological-product
     certificate (`display_certificate`) for the chosen displays of $A$ and $B$,
     accepts either direct sourced Audoux–Couvreur lower bounds
     $d_X \ge \ell_X, d_Z \ge \ell_Z$ (`d_X`, `d_Z`), or multiplicative
     display-certified factor bounds
     $d_X \ge \underline d_{A,X}\underline d_{B,X}$ and
     $d_Z \ge \underline d_{A,Z}\underline d_{B,Z}$ when the display certificate
     licenses multiplicative scaling (multiplicative scaling is not automatic
     from factor distances alone).
   - `A-DOUBLE`: for the empty wiring $w = \varnothing$, from parent sector lower
     bounds $(\underline d_{C,X}, \underline d_{C,Z})$,
     $d_X \ge \underline d_{C,X}$, $d_Z \ge \underline d_{C,Z}$ when $s$ is
     absent and $d_X \ge \min(\underline d_{C,X}, \underline d_{C,Z})$,
     $d_Z \ge \min(\underline d_{C,X}, \underline d_{C,Z})$ when
     $s = \text{conjugate}$; for a non-empty wiring $w \neq \varnothing$, only an
     explicit twisted-double certificate is accepted.
2. **Factor-to-child witness lifting:** Each of the five constructors admits a
   deterministic witness-lifting procedure (§4.45) that maps nontrivial kernel vectors
   or validated factor witnesses to candidate logical supports on the constructed
   state. Every lifted candidate that passes `validate_witness` on the constructed
   state is a genuine logical operator of the child code and tightens the upper
   endpoint of its sector (and full) distance interval.
3. **Refusal on contradiction:** If any supplied or derived conditional lower
   endpoint exceeds the weight of a validated witness in the same sector (or full
   distance), `DistanceLedger.for_constructed` raises `NoDerivation`.

**Hypotheses.** The constructed state $C$ is well-formed (`OBL-WELL-FORMEDNESS-PRESERVATION`);
any conditional lower-bound cell carries positive integer bounds and a non-empty
`source` string; any lifted or supplied witness passes `validate_witness(C, \sigma, S)`.

**Conclusion.** Whenever the conditional cell hypotheses hold for the input
factors/matrices and the validated witnesses belong to the constructed state, the
resulting ledger satisfies `LedgerSound` ($d_X(C) \in [\underline d_X, \overline d_X]$,
$d_Z(C) \in [\underline d_Z, \overline d_Z]$, $d(C) \in [\underline d, \overline d]$).

**Dependencies.** [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.34,
§4.35, §4.36, §4.45; [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2g, §2g.1;
`OBL-WELL-FORMEDNESS-PRESERVATION`.

**Known edge cases and counterexamples.** For `A-CONCAT` with $k_{\mathrm{in}} > 1$,
multiple qubits of a single outer logical operator can reside in the same inner
block, so the naive product $d_{O,\sigma} \cdot d_{I,\sigma}$ is false in
general (for example, concatenating `[[4, 2, 2]]` with `[[4, 2, 2]]` using
$k_{\mathrm{in}} = 2$ and blocks `[(0, 1), (2, 3)]` gives $d_X = d_Z = 2 = \lceil 2/2\rceil \cdot 2 < 2 \cdot 2$,
and an over-claimed bound of $4$ is caught and refused by the lifted weight-2
witness). For `A-PRODUCT`, the output state
depends on the chosen displays of $A$ and $B$ up to an invertible linear map on
the outer blocks $Q_A^Z \times Q_B^X$ and $Q_A^X \times Q_B^Z$ (§4.35), so a
product distance bound is a display-specific conditional hypothesis and does not
transfer across display changes (`P-REBASE`). For `A-DOUBLE` with a non-empty
wiring $w \neq \varnothing$, sheet-0 and sheet-1 incidences are coupled and can
annihilate or reduce logical weights, so the empty-wiring inheritance rule does
not apply without an explicit twisted-double certificate.


---

## `OBL-ELEMENTARY-COMPLETENESS` — Scoped non-circular generation and variable-namespace transition completeness over the elementary fragment

**Taxonomy IDs:** `L-EMPTY`, `C-DELETE-CHECK`, `C-ADD-CHECK`, `E-PUNCTURE`,
`E-EXTEND`, `C-SEQUENCE`.

**Semantic-contract field:** Gate 7 completeness decision (`GATES.md` §10;
`TAXONOMY.md`, *Completeness feasibility decision (Gate 7)*).

**Claim shape:** `reachability` (code-level generation and transition
completeness over the elementary move fragment, up to canonical identifier
allocation).

**Evidence status at `stdCSS-3` / `v0.3.2`:** `open` (scoped feasibility
argument recorded 2026-11-25; full dated hand derivation and Lean
mechanization were then owed).

**Classification:** metatheorem (Gate 7 completeness obligation; axis-4 shape
obligation under [`VERSIONING.md`](VERSIONING.md) §4.1).

**Introduced in:** `stdCSS-3` / `v0.3.2` (opened 2026-11-25 by maintainer
decision, MathysRennela; folded into `stdCSS-3` / `v0.3.2` by
maintainer decision 2026-11-26; evidence status at that release was `open`,
with no `discharged-through` value).

**Current outcome:** `false` (`CLAIMS.md`, *Outcome vocabulary*). Clause 1
fails for the empty code because the generating fragment contains no `C-SKIP`;
the mechanized counterexample is `empty_needs_skip` in
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.59. `false` is the
claim outcome, not an evidence status. The `open` evidence status above is the
historical status at `stdCSS-3` / `v0.3.2`.

**Refutation mechanization:** Lean 4 theorem `empty_needs_skip` in
`lean/CodeCalculus/Reachability.lean`; no proof of the false statement is
claimed.

**Statement.** Fix the elementary fragment consisting of the nullary seed
`L-EMPTY` and the elementary commands `C-DELETE-CHECK`, `C-ADD-CHECK`,
`E-PUNCTURE`, `E-EXTEND` (restricted to single bare-qubit additions
$|\Delta| = 1, \vec u = \varnothing$), and `C-SEQUENCE`.

1. *(Elementary generation completeness)* For every well-formed presented CSS
   state $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$ with
   $\dim X + \dim Z \le 70{,}000$, there exists a finite command $m$ in
   `{E-EXTEND (|Δ|=1, u⃗=∅), C-ADD-CHECK, C-SEQUENCE}` such that
   $\mathrm{EvalTerm}(m \triangleright \mathrm{empty}, C')$ holds for a
   well-formed state $C'$ with $Q' = Q$, $X' = X$, and $Z' = Z$ (code-level
   equality on $Q$, with $\mathsf{used}'$ canonically minted from $\varnothing$
   of cardinality $\dim X + \dim Z$).
2. *(Variable-namespace elementary transition completeness)* For any two
   well-formed presented CSS states $C_1$ on $Q_1$ and $C_2$ on $Q_2$
   satisfying the H-4 capacity bound
   $|\mathsf{used}(C_1)| + \dim X_2 + \dim Z_2 \le 70{,}000$, there exists a
   finite command $m$ in
   `{C-DELETE-CHECK, C-ADD-CHECK, E-PUNCTURE, E-EXTEND (|Δ|=1, u⃗=∅), C-SEQUENCE}`
   such that $\mathrm{Eval}(m, C_1, C')$ holds for a well-formed state $C'$
   with $Q' = Q_2$, $X' = X_2$, and $Z' = Z_2$ (extending
   `OBL-FIXED-NAMESPACE-REACHABILITY` across distinct finite namespaces).

**Hypotheses.** Input and target states are well-formed (I1–I5) over finite
qubit namespaces $Q, Q_1, Q_2 \subset \mathbb{N}$ and satisfy the H-4 capacity
bounds above.

**Intended conclusion and explicit non-claims (the statement is refuted).**
If true, the statement would establish code-level generation and transition
reachability of all finite standard CSS codes (within H-4 capacity) using
strictly elementary single-qubit and single-check moves. It does **not** claim:

- judgment completeness, distance inferability, or distance-preserving paths
  (`design/SCOPE.md` §2 and `spec/GATES.md` §11 remain binding; the check-free
  bridge collapses distance to 1 along intermediate states);
- presentation-exact (`≡`) reachability (obstructed by monotone `used`);
- family-internal transition completeness for named structured families
  (`L-HGP`, `L-LIFTED`, `L-BALANCED`) or bounded-weight LDPC codes: in
  [`TAXONOMY.md`](TAXONOMY.md) (*Family-closure matrix*), derivations
  (H1)–(H5) show that `L-HGP` and `L-LIFTED` are not closed under
  `C-ADD-CHECK`, `E-EXTEND` (H1), `C-DELETE-CHECK` (H2), `E-PUNCTURE` (H3),
  `E-PEEL` (H4), and `E-GLUE` (H5), while for `L-BALANCED` only `E-PUNCTURE`
  (H3) and `E-PEEL` (H4) are decided (`not closed`) and `C-DELETE-CHECK`,
  `C-ADD-CHECK`, `E-EXTEND`, and `E-GLUE` remain `open` (B); the matrix
  includes no bounded-weight LDPC family. Non-closure under a move does not
  refute the existence of a family-internal path; it shows only that the
  elementary bridge of the sketch leaves these families, so this obligation
  makes no family-internal or bounded-weight claim;
- circular one-shot generation via matrix-taking constructors (`L-NESTED-CSS`,
  `L-TANNER`, `L-TILE`, `L-MAPPING-CONE`).

**Dependencies.** `OBL-WELL-FORMEDNESS-PRESERVATION` (§4.7, §4.29, §4.30,
§4.43); `OBL-FIXED-NAMESPACE-REACHABILITY` (§4.17).

**Known edge cases and counterexamples.** Capacity exhaustion past 70,000
identifiers blocks the addition phase (H-4); `n = 0` (`L-EMPTY`) is reached
from any check-free state by `E-PUNCTURE` (§4.29, `TAXONOMY.md` derivation
(U1)). The empty code is the counterexample to clause 1: a command in the
generating fragment without `C-SKIP` cannot leave `empty` with the same display
(§4.59, `empty_needs_skip`).

---

## `OBL-ELEMENTARY-CODE-REACHABILITY` — Code-level generation and variable-namespace reachability over the elementary fragment

**Taxonomy IDs:** `L-EMPTY`, `C-SKIP`, `C-DELETE-CHECK`, `C-ADD-CHECK`,
`E-PUNCTURE`, `E-EXTEND`, `C-SEQUENCE`.

**Semantic-contract field:** Gate 7 completeness decision (`GATES.md` §10;
`TAXONOMY.md`, *Completeness feasibility decision (Gate 7)*).

**Claim shape:** `reachability` (code-level generation and transition
completeness over the elementary move fragment, up to canonical identifier
allocation).

**Evidence status:** `proved` (hand derivation
`spec/OPERATIONAL_SEMANTICS.md` §4.59, 2026-11-28; both clauses
mechanized in `lean/CodeCalculus/Reachability.lean`). Until 2026-11-28 the
status was `open`, on the feasibility argument of 2026-11-25.

**Classification:** metatheorem (Gate 7 code-level reachability; new axis-4
shape under [`VERSIONING.md`](VERSIONING.md) §4.1).

**Introduced in:** `stdCSS-3` (unreleased; selected for `v0.3.3` by
maintainer decision, 2026-11-30; release date unset).

**Ledger status:** proved (hand derivation §4.59, 2026-11-28), on the
statement below. No `discharged-through` value is assigned: that value is a
release decision and is not made by the derivation. The obligation makes no
claim about judgment inferability or distance preservation.

**Mechanization status:** Lean 4, over `EvalExpr` / `Eval`
(`lean/CodeCalculus/Reachability.lean`, no `sorry`, no axiom beyond `propext`
and `Quot.sound`): `elementary_generation_complete` (clause 1),
`elementary_transition_complete` (clause 2), `constructor_reachable`,
`used_subset_of_eval`, `exact_reachability_fails`, and `empty_needs_skip`.
The Lean namespace is a list, so agreement of namespaces is stated as equality
of member sets, and agreement of displays as equality of the sector and
support of each row in display order (`SameDisplay`).

**Statement.** Fix the elementary fragment consisting of the nullary seed
`L-EMPTY` and the elementary commands `C-SKIP`, `C-DELETE-CHECK`,
`C-ADD-CHECK`, `E-PUNCTURE`, `E-EXTEND` (restricted to single bare-qubit
additions $|\Delta| = 1, \vec u = \varnothing$), and `C-SEQUENCE`.

1. *(Elementary generation completeness)* For every well-formed presented CSS
   state $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$ with
   $\dim X + \dim Z \le 70{,}000$, there exists a finite command $m$ in
   `{C-SKIP, E-EXTEND (|Δ|=1, u⃗=∅), C-ADD-CHECK, C-SEQUENCE}` such that
   $\mathrm{EvalTerm}(m \triangleright \mathrm{empty}, C')$ holds for a
   well-formed state $C'$ with $Q' = Q$ and the displayed rows of $C'$ equal,
   in sector and support and in display order, to those of $C$. Hence
   $X' = X$ and $Z' = Z$, and $\mathsf{used}'$ is canonically minted from
   $\varnothing$, of cardinality $\dim X + \dim Z$.
2. *(Variable-namespace elementary transition completeness)* For any two
   well-formed presented CSS states $C_1$ on $Q_1$ and $C_2$ on $Q_2$
   satisfying the H-4 capacity bound
   $|\mathsf{used}(C_1)| + \dim X_2 + \dim Z_2 \le 70{,}000$, there exists a
   finite command $m$ in
   `{C-SKIP, C-DELETE-CHECK, C-ADD-CHECK, E-PUNCTURE, E-EXTEND (|Δ|=1, u⃗=∅), C-SEQUENCE}`
   such that $\mathrm{Eval}(m, C_1, C')$ holds for a well-formed state $C'$
   with $Q' = Q_2$ and the displayed rows of $C'$ equal, in sector and support
   and in display order, to those of $C_2$ (extending
   `OBL-FIXED-NAMESPACE-REACHABILITY` across distinct finite namespaces).

**Statement identity.** This is a new obligation, distinct from the
`stdCSS-3` / `v0.3.2` `OBL-ELEMENTARY-COMPLETENESS` statement, which remains
unchanged and is false at the empty code because its fragment omits `C-SKIP`
(§4.59; `empty_needs_skip`). The corrected theorem here also uses agreement on
display rather than exact equality of the row spaces and namespace.

**Hypotheses.** Input and target states are well-formed (I1–I5) over finite
qubit namespaces $Q, Q_1, Q_2 \subset \mathbb{N}$ and satisfy the H-4 capacity
bounds above.

**Conclusion and explicit non-claims.** Establishes code-level generation and
transition reachability of all finite standard CSS codes (within H-4 capacity)
using strictly elementary single-qubit and single-check moves, and with it
that the output of every admitted constructor is generated from `L-EMPTY` by
elementary moves up to display (§4.59, Corollary 1). Explicitly does **not**
claim:

- judgment completeness, distance inferability, or distance-preserving paths
  (`design/SCOPE.md` §2 and `spec/GATES.md` §11 remain binding; the check-free
  bridge collapses distance to at most 1 along intermediate states). §4.59
  records where judgment completeness fails and where it holds, and
  reachability through constrained states is the separate
  `OBL-CONSTRAINED-REACHABILITY` (§4.77);
- presentation-exact (`≡`) reachability. It is `false`: `used` is monotone
  along every evaluation, so a state `≡` to $C_2$ is reachable from $C_1$ only
  if $\mathsf{used}(C_1) \subseteq \mathsf{used}(C_2)$ (§4.59, Propositions 1
  and 2; `exact_reachability_fails`). The pairs that are `≡`-reachable by the
  elementary fragment are characterized in §4.59, Theorem 4
  (`exact_reach_iff`, 2026-12-02). That theorem is a separate
  result and is not a clause of this obligation;
- family-internal transition completeness for named structured families
  (`L-HGP`, `L-LIFTED`, `L-BALANCED`) or bounded-weight LDPC codes: in
  [`TAXONOMY.md`](TAXONOMY.md) (*Family-closure matrix*), derivations
  (H1)–(H5) show that `L-HGP` and `L-LIFTED` are not closed under
  `C-ADD-CHECK`, `E-EXTEND` (H1), `C-DELETE-CHECK` (H2), `E-PUNCTURE` (H3),
  `E-PEEL` (H4), and `E-GLUE` (H5), while for `L-BALANCED` only `E-PUNCTURE`
  (H3) and `E-PEEL` (H4) are decided (`not closed`) and `C-DELETE-CHECK`,
  `C-ADD-CHECK`, `E-EXTEND`, and `E-GLUE` remain `open` (B); the matrix
  includes no bounded-weight LDPC family. Non-closure under a move does not
  refute the existence of a family-internal path; it shows only that the
  elementary bridge leaves these families, so this obligation
  makes no family-internal or bounded-weight claim. The family-internal
  statements are written out in [`TAXONOMY.md`](TAXONOMY.md)
  (*Family-internal transition completeness*), where that for `L-HGP` is
  `false` (§4.59, Proposition 6, 2026-11-29), that for `L-LIFTED` is `false`
  (§4.59, Corollary 2, 2026-12-02), and that for `L-BALANCED` is `open`,
  with restricted statements for the members on at most five qubits
  (`OPERATIONAL_SEMANTICS.md` §4.80 and §4.97);
- circular one-shot generation via matrix-taking constructors (`L-NESTED-CSS`,
  `L-TANNER`, `L-TILE`, `L-MAPPING-CONE`, `L-SHEAF`, `L-CLIFFORD-IMAGE`).

**Dependencies.** `OBL-WELL-FORMEDNESS-PRESERVATION` (§4.7, §4.29, §4.30,
§4.43); `OBL-FIXED-NAMESPACE-REACHABILITY` (§4.17).

**Known edge cases and counterexamples.** Capacity exhaustion past 70,000
identifiers blocks the addition phase (H-4); the bound of clause 2 is
necessary when $C_1$ is check-free (§4.59). `n = 0` (`L-EMPTY`) is reached
from any check-free state by `E-PUNCTURE` (§4.29, `TAXONOMY.md` derivation
(U1)), and from `empty` only by `C-SKIP`.

## `OBL-CONSTRAINED-REACHABILITY` — Reachability through states that satisfy a property constraint

**Taxonomy IDs:** `C-SKIP`, `C-DELETE-CHECK`, `C-ADD-CHECK`, `E-PUNCTURE`,
`E-EXTEND`, `C-SEQUENCE`.

**Semantic-contract field:** none; a metatheorem about paths of the
operational semantics.

**Claim shape:** `reachability` under a path invariant.

**Evidence status:** `open`. The structural clauses are `proved` and the
distance clause is `open` (below). Hand derivations
`spec/OPERATIONAL_SEMANTICS.md` §4.77, §4.81, and §4.90, 2026-12-11.

**Classification:** metatheorem.

**Introduced in:** `stdCSS-3` / `v0.4.0` (definition and scope decided by the
maintainer on 2026-12-15, as drafted on 2026-12-11; folded as an additive
metatheorem, [`VERSIONING.md`](VERSIONING.md) §5.3e; recorded in the decision
log).

**Ledger status:** no `discharged-through` value.

**Mechanization status:** Lean 4
(`lean/CodeCalculus/ConstrainedReachability.lean`, no `sorry`, no axiom
beyond `propext` and `Quot.sound`): `along_forward`, `along_backward`,
`kernel_valley_reach`, `kernel_k_ge_reach`, `kernel_w_le_reach`,
`elementary_w_le_reach`, `along_kernel_k_frozen`, `along_add_then_delete`,
`lowWeight_persists`, the one-qubit counterexamples
`k_le_zero_counterexample` and `distance_counterexample`, and the five-qubit
counterexample `distance_counterexample_five`. In
`lean/CodeCalculus/ConstrainedDetour.lean` (§4.81): the valley and peak
criteria `along_valley_iff`, `along_peak_iff`,
`along_delete_then_add_dist`, `along_add_then_delete_dist`; the same-sector
one-row reordering `add_delete_applicable_iff_same` and the one-row detour
characterization `detour_one_row`; the replays `swap_witness` and
`exchange_blocked`; and the radius bounds `kernel_r_le_reach`,
`elementary_r_le_reach`. In `lean/CodeCalculus/ConstrainedExchange.lean`
(§4.90): the path half of Lemma 6, `along_raise` and `along_raise_dist`, with
the display invariance `distAtLeast_of_display`; §4.81, Lemma 5, at every
threshold, `valley_dist_same` and `valley_dist_opp`; §4.81, Proposition 5,
under the capacity bound, `one_valley_iff`; Proposition 6,
`exchange_valley_iff`; and Example 7, `four_phase_witness`,
`four_phase_no_valley`, `four_phase_no_peak`. Theorem 4, Propositions 1 to 4
(Proposition 2 beyond one row), the existence half of Lemma 6, Theorem 10,
and Corollary 2 are hand-derived only.

**Statement.** For a fragment $\mathcal{F}$ and a state predicate $\varphi$,
$C_1 \leadsto^{\mathcal{F}}_\varphi C_2$ holds when some command of
$\mathcal{F}$ evaluates $C_1$ to a well-formed state that agrees on display
with $C_2$, every visited state satisfying $\varphi$ (§4.77.1). Throughout,
the H-4 capacity bounds of §4.77 hold, and kernel pairs share a namespace.

1. *(Structural, kernel fragment; `proved`.)* $\leadsto_{k \ge k_0}$ and
   $\leadsto_{w \le w_0}$ hold exactly when both endpoints satisfy the bound
   (Theorem 1). Under $k = k_0$ throughout, a path does not move (Theorem 3).
   For $K \ge k_0 + 1$, $\leadsto_{k_0 \le k \le K}$ holds exactly when both
   endpoints lie in the band (Theorem 4, hand-derived only).
2. *(Structural, elementary fragment; `proved`.)* $\leadsto_{w \le w_0}$ and
   $\leadsto_{k \ge k_0}$ hold exactly when both endpoints satisfy the bound
   (Theorem 2; Proposition 1, hand-derived only).
3. *(Distance, kernel fragment; `open`; restated over paths with any number
   of phases by maintainer decision of 2026-12-11, signed off 2026-12-12: an
   exact characterization is given by §4.90, Theorem 10, resting on two
   hand-only steps; what stays `open` is a test on the endpoints alone and the
   exact complexity class.)* An add-then-delete path between
   states of distance at least $t$ keeps distance at least $t$ (Theorem 5);
   when such a path exists is characterized (Propositions 2 and 3). Low-weight
   stabilizers persist along paths with $d_\sigma \ge t$ (Theorem 6), which
   separates reachable pairs (Example 2). The problem is decidable in
   polynomial space (Proposition 4) and coNP-hard on a classical citation
   (`proposed (classical)`). Along a two-phase path, $d \ge t$ is decided at
   the valley or at the endpoints (§4.81, Theorem 7); a one-row detour is
   characterized in both sectors (Theorem 8); whether a two-phase path under
   $d \ge t$ exists is decided (Propositions 3 and 5). Over paths with any
   number of phases, $\leadsto_{d \ge t}$ is characterized by single
   exchanges at $k = 0$, each through a valley with $k = 1$ and $d \ge t$
   (§4.90, Theorem 10 and Corollary 2, hand-derived only), and two-phase paths
   do not suffice (§4.90, Example 7). Open: a test on the endpoints alone, and
   the exact complexity class.
4. *(Layout radius, kernel and elementary fragments; `proved`; scope addition
   signed off by the maintainer 2026-12-11, effective when the pull request carrying it merges.)* For a fixed layout $\delta$, $\leadsto_{r_\delta \le r_0}$
   holds exactly when both endpoints satisfy the bound (§4.81, Theorem 9).

**Explicit non-claims.** The band constraints and the distance constraints on
the elementary fragment, distance constraints read through transported
intervals, and the consumer view of the planner are not covered. The layout
constraint $r \le r_0$ is covered by clause 4 only for a layout fixed along
the whole path. A failed search is never read as non-reachability:
every negative result above is a theorem over all commands of the fragment, or
a complete enumeration of a finite graph that over-approximates it.

**Dependencies.** `OBL-WELL-FORMEDNESS-PRESERVATION` (§4.7);
`OBL-FIXED-NAMESPACE-REACHABILITY` (§4.17);
`OBL-ELEMENTARY-CODE-REACHABILITY` (§4.59); `OBL-CROSS-SECTOR-PERMUTATION`
(§4.10); `OBL-ORDER-INDEPENDENT-DELETION` (§4.15).

**Known edge cases and counterexamples.** On one qubit, $X_0$ reaches $Z_0$
on the kernel fragment, but not under $k \le 0$ and not under $d \ge 2$
(Examples 1 and 2). On five qubits, two states with $k = 2$ and $d = 2$ are
reachable but not under $d \ge 2$ (Example 2). On the $[[4,1,2]]$ display of
§4.77, Example 4, a same-sector basis exchange cannot be reordered, and its
valley has $d_X = 1$ (§4.81, Example 6). On five qubits, two states with
$k = 2$ and $d = 2$ and the same row spaces (so the same code; the target is a display) are joined under $d \ge 2$ by an
add–delete–add–delete path and by no two-phase path (§4.90, Example 7).

---

## `OBL-STDSTAB-1-CONTRACT` — What line `stdStab-1` owes before its cross-sort commands go above `state-sound`

**Taxonomy IDs:** `X-SYMPLECTIC-DOUBLE`, `X-SYMPLECTIC-HALVE`, `C-SEQUENCE`
(read across sorts).

**Semantic-contract field:** the instance contract
([`VERSIONING.md`](VERSIONING.md) §4.2) for the two cross-sort commands of
line `stdStab-1` ([`VERSIONING.md`](VERSIONING.md) §4.3).

**Evidence status:** `proved` (maintainer decision of 2026-12-13,
recorded in the decision log; takes effect when the pull request carrying it is merged), under the
restriction of item 7: the bridge holds in the finite operator model of
`spec/OPERATIONAL_SEMANTICS.md` §4.93, over every ring of its scalars with
$1 \neq 0$, and its $\mathbb{C}$ instance and §4.101.1 (4) (c) are by hand.
No item is `open`. Output well-formedness of both commands is `proved`
(hand derivation §4.83 (1), (9); Lean `xeval_sdouble_wf`,
`xeval_shalve_wf`), which placed them at `state-sound`; with this obligation
met they move to `contract-proved` ([`CLAIMS.md`](CLAIMS.md), maintainer
decision of 2026-12-13). Items 2–6 and 8 have evidence
(2026-12-11, §4.92); item 1 has evidence and is admitted (2026-12-11);
the lower doubling bound of item 6 is mechanized since 2026-12-12 (§4.94 (6));
item 7 has evidence since 2026-12-13 (§4.101.1), in the finite operator model
of §4.93 with the $\mathbb{C}$ instance a hand step (see *Item status*
below). The re-discharge audit for the two commands is §4.101.2.

**Statement.** Before either command is promoted above `state-sound`:

1. the four stabilizer-sort kernel commands (skip, add, delete, direct sum),
   with their cards, update-ownership rows and output well-formedness;
2. E2 ($\mathrm{J2}(\iota C) \iff \mathrm{I2}(C)$) and E4
   ($d(\iota C) = \min(d_X(C), d_Z(C))$) of the embedding relation in Lean
   (both are derived by hand, `spec/OPERATIONAL_SEMANTICS.md` §4.83 (7), (10));
3. `OBL-SEQUENCE-ASSOCIATIVITY` over terms that change sort;
4. for each metatheorem restricted to a named fragment, a statement that the
   two cross-sort commands lie outside it ([`VERSIONING.md`](VERSIONING.md)
   §4.2 item 6);
5. interval soundness of the cross-sort rules of
   [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2o, by hand (the §4.13 argument)
   and in Lean;
6. the weight cells ($w \le w' \le 2w$, $w' \le w_X$) in Lean (derived by hand,
   §4.83 (11));
7. the bridge from the phase model of `StabilizerSigns.lean` to Pauli
   matrices (first raised for the gate-realization rows; derived in
   §4.101.1);
8. `machine/symplectic_calculus.py` as a derived transcription of the
   admitted cards: doubled and halved qubits labelled by card position, the
   halving data read as an ordered list of pairs, $Q$ kept in written order
   (the direct sum concatenating $Q_1 \mathbin{+\!\!+} Q_2$), and interval
   rules that agree with [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2o.

**Item status (2026-12-11, `spec/OPERATIONAL_SEMANTICS.md` §4.92; item 7
2026-12-13, §4.101.1).**

| Item | Status | Evidence |
| --- | --- | --- |
| 1. stabilizer-sort kernel | cards, update-ownership rows and output well-formedness `proved`; admitted by the maintainer decision of 2026-12-11 | §2 (*Stabilizer-sort kernel rules*), §4.92 (1)–(5); [`STATE_MODEL.md`](STATE_MODEL.md) §7.5; Lean, `StabilizerKernel.lean` |
| 2. E2 and E4 in Lean | `proved` | §4.92 (6), (7); Lean, `j2_embedCSS_iff`, `embedCSS_pauliDist` (`StabilizerEmbedding.lean`) |
| 3. sequencing across sorts | `proved` | §4.92 (8); Lean, `xeval_xseq_assoc`, `xeval_typed`, `xtyped_xseq_assoc` |
| 4. fragment exclusion | stated for every restricted metatheorem (*Line `stdStab-1` commands and the restricted metatheorems*, above) | §4.92 (9); Lean, `cssOnly_crossFree` and the `not_cssOnly_*`, `xeval_*_not_*` theorems |
| 5. interval soundness | `proved`, now mechanized | §4.92 (10), (11); Lean, `sdouble_interval_sound`, `doubleT_sound`, `shalve_interval_sound` (`SymplecticIntervals.lean`) |
| 6. weight cells | `proved` in Lean: $w \le w' \le 2w$ and $w' \le w_X$ | §4.92 (12), §4.94 (6); Lean, `symplecticDouble_maxWeight_le`, `symplecticDouble_maxWeight_ge`, `halveBy_maxWeight_le` |
| 7. Pauli-model bridge | evidence in the finite operator model of §4.93, over every ring of its scalars with $1 \neq 0$: the phase model maps isomorphically onto the Pauli group acting on states, and the sign facts of §4.83 (8) read on operators; no phase map $\zeta$ and no exact-order hypothesis enter; the $\mathbb{C}$ instance is the hand step of §4.93, Proposition 1, and §4.101.1 (4) (c) is by hand. `proved` under that restriction (maintainer decision of 2026-12-13); the kernel's restriction 1 (c) is not lifted | §4.101.1; Lean, `toPauli_pmul`, `act_pmul`, `eq_of_act_eq`, `pmul_comm_iff_act`, `StabState.signedGroup_act_ne_neg`, `signs_conjugate_act` (`StabilizerPauliBridge.lean`) |
| 8. derived transcription | done: `machine/symplectic_calculus.py` labels doubled and halved qubits by card position, reads ordered halving data, and keeps $Q$ in written order | `machine/test_symplectic_calculus.py` |

**Hypotheses:** the cards of `spec/OPERATIONAL_SEMANTICS.md` §2
(*Cross-sort rules*, *Stabilizer-sort kernel rules*).

**Classification:** a bundle of lemmas (items 2, 5, 6, 7), definitions
(item 1), metatheorem restrictions (items 3, 4) and a transcription (item 8).

**Introduced in:** `stdStab-1` (maintainer decision of 2026-12-11, recorded
in the decision log).

**Ledger status:** no `discharged-through` value.

**Mechanization status:** partial. Lean (`StabilizerSort.lean`,
`StabilizerSigns.lean`, `SymplecticHalving.lean`, `StabilizerKernel.lean`,
`StabilizerEmbedding.lean`, `SymplecticIntervals.lean`,
`StabilizerPauliBridge.lean`; no `sorry`, no axiom)
proves conservativity over the CSS fragment, E1–E6, both commands' output
well-formedness, $n$, $k$ and distance cells (the halving for arbitrary
halving data), interval soundness of both interval rules, the weight cells
$w' \le 2w$ and $w' \le w_X$, the stabilizer-sort kernel's output
well-formedness, $n$ and $k$, sequencing across sorts, fragment exclusion,
and the sign facts that license the signless sort; since 2026-12-12 also
$w \le w'$ under doubling and the stabilizer-sort kernel's distance and weight
cells (`StabilizerCells.lean`, §4.94); since 2026-12-13 the Pauli-model
bridge in the finite operator model (`StabilizerPauliBridge.lean`, §4.101.1).
Not mechanized: the $\mathbb{C}$ instance of that model (§4.93,
Proposition 1), step (4) (c) of §4.101.1, the partial-inverse laws of the
cross-sort commands and the composition of intervals across sorts
(§4.101.2 items 2, 3).

## v0.2 candidates dispositioned 2026-11-10

The candidates below were accepted by the maintainer on 2026-11-10 (see
`the decision log`, 2026-11-10). Each is an **open** obligation until its dated
derivation, citation, or implementation lands; none is discharged by this
disposition. Machine-side items create no calculus obligation and are tracked
in `machine/` and `the issue tracker` only.

| Candidate | Status | Tracking |
| --- | --- | --- |
| Re-exposure hardness in constrained splits (`E-GLUE`) | landed 2026-11-11: no re-exposed class under the admitted transition, so the quantity is $+\infty$ there; glued sector distance derived from factor class pairs; hardness boundary kept against shared-interface splits, not admitted | `OPERATIONAL_SEMANTICS.md` §4.33; `OBL-GLUE-RE-EXPOSURE`; `machine/experiments/glue_class_pairs.py` |
| Consumer-side planner search budget | landed 2026-11-11: `bounded_support_search` in `machine/planner.py`, per-child budget and weight ceiling recorded, witnesses enter through the ledger's transport, no lower endpoint raised | `machine/planner.py`, `machine/test_support_search.py`; no calculus obligation |
| Sector-targeted deletion/peel search | landed 2026-11-18 | `machine/planner.py` (`bounded_sector_search`): interval bounds only, refusal and success cases tested; no calculus obligation |
| Multi-objective candidate ranking | landed 2026-11-18 | `machine/planner.py` (`pareto_rank`, `pareto_front`, `pareto_dominates`, `domination_prune`, `plan(ranking="pareto")`): Pareto over verdict, d, k, n, w, connectivity; filtered/annotated; tests in `machine/test_pareto_ranking.py`; no calculus obligation |
| Heuristic-result status (machine-side) | landed 2026-11-11: `heuristic_outcome` records on the strict-improvement enumeration fallback and the bounded sector search | `machine/priced_calculus.py`; `machine/planner.py`; `machine/test_heuristic_outcome.py` |
| Distance-increasing constructor admission (`L-*`, `A-CONCAT`, `A-PRODUCT`, `A-DOUBLE`) | landed 2026-11-11: `L-HGP`, `L-LIFTED`, `L-GROUP-ALGEBRA`, `A-CONCAT` admitted as `transition-defined` expression constructors, their well-formedness instances of `OBL-WELL-FORMEDNESS-PRESERVATION` proved (§4.34), no distance rule; `L-BALANCED`, `L-TANNER`, `L-TILE`, `A-PRODUCT`, `A-DOUBLE` admitted the same way by with typed inputs realized as finite objects and their instances proved (§4.35), three of them with a commutation premise | `TERM_LANGUAGE.md` §1, §2; `OPERATIONAL_SEMANTICS.md` §2 cards, §4.34, §4.35; `JUDGMENT_LAYER.md` §2g; typed signatures (`CONSTRUCTOR_SIGNATURES.md`); axis-2 change staged on the `stdCSS-3` candidate (`VERSIONING.md` §5.1) |
| Puncturing/peeling distance prices (`E-PUNCTURE`/`E-PEEL`) | landed 2026-11-10: peel cells derived and admitted, puncture reduction recorded and refusal kept | `JUDGMENT_LAYER.md` §2a (two `E-PEEL` price cells), §2b, §2c (avoidance minimum), §2f; `OPERATIONAL_SEMANTICS.md` §4.28, §4.29; puncture's priced cell stays blocked on the D2 lower bound |
| Gluing promotion (`E-GLUE`) | landed to rung 5 (`contract-stated`, 2026-11-18): both future-$\Pi$ fields defined in full (`STATE_MODEL.md` §1a); CSS-level algebra of §4.31/§4.33 mechanized (`ExactGlue*.lean`, `LogicalWitness.lean`, `WitnessFields.lean`, `AdmissibleSeamFamily.lean`, `GlueExtraction.lean`) with the irreducible geometric move-word $\to$ `AdmissibleSeam` substrate gap explicitly recorded; binary-only expression constructor decided (`TERM_LANGUAGE.md` §1–§2, no unary command production); move stays a conditional cell (Gate 6 ratified 2026-11-19) | `CLAIMS.md` `E-GLUE` contract record (`contract-stated`, rung 5); `TERM_LANGUAGE.md` §1–§2 (`glue(e₁, e₂; seams)`); `OPERATIONAL_SEMANTICS.md` §4.31, §4.33; `lean/CodeCalculus/GlueExtraction.lean`; `ADMISSIBLE_SEAM_FAMILY.md` §4, §7 |
| Sector-swap exploitation (`E-LOCAL-HADAMARD`, `T=Q`) | landed 2026-11-11: consumer support (`sector_swap_exploitation`, planner `sector_swap`), full-distance invariance recorded; no derived cell needed, conjugation identity in `DERIVED_RELATIONS.md` §2b. Optional earned-bound guards added 2026-11-19: `min_sector_gap` on `other.lower - target.upper` and `require_exact_full_distance` on the carried full interval; refusal carries a `guard` field; defaults preserve the interval-driven behaviour | `machine/priced_calculus.py` (entrypoints), `machine/planner.py`, `machine/test_sector_swap.py`; no calculus obligation |
| Layout-transfer judgment cells | landed 2026-11-10 | `JUDGMENT_LAYER.md` §2d.5 (one cell per transition); `machine/semantics.json` `layout_cells`; `machine/experiments/layout_conformance_harness.py`; `OBL-LOCALITY-TRANSPORT` clauses 4 and 5 |
| Weight-3 exposure investigation | landed 2026-11-10: NP-hardness from column weight 3 on, by a column-splitting reduction from the general case; the provider's refusal is by design | `DERIVED_RELATIONS.md` §3a; `machine/priced_calculus.py` (`citation_status` of the refusal); `machine/experiments/weight3_split_reduction.py` |
| Small-`n` exact-distance oracle | landed 2026-11-11 | `machine/oracle.py`; replay re-exports; agreement test; oracle-only with `n` ceiling |
| Cheap-first strict-improvement check | landed 2026-11-11; hardened 2026-11-11 | cheap witness path + optional bounded enumeration fallback with its own reason (`all_killed_by_enumeration`); admissibility of the added check enforced; randomized tests on well-formed states |
| Tower sweep (`k_in > 1`) | landed 2026-11-11: level-data provider derived in `DERIVED_RELATIONS.md` §2a for arbitrary `k_in`; sweep at `n_in = 4`, `k_in` in 1, 2, 3 | `tower_level_data`, `tower_deletion_prices`, `tower_cost_table_size`; `machine/experiments/tower_sweep.py`; `machine/test_tower_sweep.py` |
| Complexity-ladder documentation/benchmark | landed 2026-11-19: complexity-ladder table (cheap/bounded/hard bands) plus `E-PEEL` and bounded-search rows in `DERIVED_RELATIONS.md` section "Complexity ladder"; direct-sum benchmark recorded by an internal benchmark harness (refreshed 2026-11-19); abstraction benchmarks for newly admitted providers remain owed | `DERIVED_RELATIONS.md` section "Complexity ladder" and an internal benchmark harness (not shipped) |
| Monomial-quotient specialization of `A-QUOTIENT` | admitted as specialization record; specialization row and conditional cell landed; CSS-preserving instance admitted as the production `quotient(e; α)` 2026-11-27 (§4.58) | `TAXONOMY.md` §2.15 specialization row; transfer-theorem conditional slot (`JUDGMENT_LAYER.md` §2i, existence recorded with no usable automatic bound); CSS-preserving applicability constraints checked consumer-side (`machine/quotient_specialization.py`, `machine/consumer.json`); duality-quotient instance routing recorded |
| Dressed-quotient constructor (`X-DRESSED-QUOTIENT`) | admitted to roadmap (extended-state layer) | refused for `v0.3.0` (2026-11-18); split off the `stdStab-1` work and tracked separately (2026-12-11): its output is a state of neither sort of line `stdStab-1`, so admission needs a third sort |

No item above is discharged by this disposition; each requires its own dated
artifact before its `discharged-through` advances.
