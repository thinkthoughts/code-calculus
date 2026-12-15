# CSS-Code Operation Taxonomy

## Purpose

This note inventories operations and constructors in the CSS-code calculus. It distinguishes four origins; some origins have more detailed sublayers:

1. **Supporting presentation operations** act on how a code is displayed. They are often prerequisites for a deformation, but do not necessarily produce a new code up to equivalence.
2. **CSS-code transformations** take one or more already-formed CSS-code states as input and produce another CSS-code state.
3. **Lower-level constructors** form a CSS code from ingredients below the CSS-code level, such as classical codes, matrices, group algebras, graphs, or cellulations. These are part of the long-term taxonomy but are not assumed to belong to the first calculus slice.
4. **Extended-state operations** require a state model beyond ordinary CSS stabilizer codes, such as gauge generators, stabilizer centers, or subsystem logical sectors.

The taxonomy is normative about vocabulary and distinctions, but not every listed operation is currently a formal calculus rule. A named operation becomes a calculus rule only after its state type, applicability conditions, state update, CSS-preservation proof, property judgments, and semantic contract have been specified. The contract schema and evidence-status rules are maintained in [`CLAIMS.md`](CLAIMS.md).

`A-*` is a sublayer label rather than a fifth origin: an algebraic operation is code-level when its inputs are already CSS states, and lower-level when its inputs are matrices, complexes, algebras, graphs, or other ingredients below the CSS-code level.

The taxonomy deliberately does not classify circuits, measurement procedures, decoding procedures, or layout-only changes. A code that a syndrome-extraction circuit defines enters through its check matrices, and §3.9 records why the extraction itself stays out.

## Stable operation identifiers

The following identifiers are stable cross-references for the proposal, work plan, proof ledger, and future mechanization. An identifier classifies an operation; it does not by itself admit that operation into the calculus.

| ID | Operation | Layer |
| --- | --- | --- |
| `P-RELABEL` | Qubit relabeling | Supporting presentation; admitted 2026-11-27 (maintainer decision) as the command `relabel(σ)`, `transition-defined` (`TERM_LANGUAGE.md` §1–§2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.56); `OBL-PRESENTATION-CONJUGATION` discharged on its stated scope as a law about commands |
| `P-REBASE` | Generator rebasing and row replacement | Supporting presentation |
| `C-SKIP` | Identity / `skip` | Core CSS calculus |
| `C-DIRECT-SUM` | Direct sum | Core CSS calculus |
| `C-DELETE-CHECK` | Stabilizer/check deletion | Core CSS calculus |
| `C-ADD-CHECK` | Stabilizer/check addition | Core CSS calculus |
| `C-SEQUENCE` | Sequential composition | Core CSS calculus |
| `E-PEEL` | Qubit/check peeling | Conditional CSS extension admitted 2026-10-23; transition defined 2026-10-23; soundness discharged (§4.32), conditional on hypotheses |
| `E-GRAFT` | Row-space grafting | In-scope conditional CSS extension; transition soundness proved under the coverage guard (§4.12); interval soundness proved (§4.13) |
| `E-PUNCTURE` | Puncturing | Conditional CSS extension admitted 2026-10-23; transition defined 2026-10-23; soundness discharged (§4.32), conditional on hypotheses; distance prices blocked |
| `E-EXTEND` | Qubit/check extension | Conditional CSS extension admitted 2026-10-23; transition defined 2026-10-23 (row-added form); soundness discharged (§4.32), conditional on hypotheses |
| `E-GLUE` | Interface gluing / merge | Conditional CSS extension admitted 2026-10-23; binary-only expression constructor `glue(e₁, e₂; seams)` (`TERM_LANGUAGE.md` §1–§2, decided 2026-11-18; no unary command production); evaluator transition (§4.31) and interval soundness (§4.32) discharged; future-$\Pi$ fields defined (`STATE_MODEL.md` §1a); CSS-level algebra of §4.31/§4.33 mechanized (`GlueExtraction.lean`) with geometric move-word gap recorded; `contract-stated` (rung 5, 2026-11-18) |
| `E-SPLIT` | Split (separating deletion) | Conditional CSS extension admitted 2026-11-25 (maintainer decision): separating deletion command `split(Q_A; R)` over a cut $(Q_A, R)$ (`TERM_LANGUAGE.md` §1–§2; `OPERATIONAL_SEMANTICS.md` §2, §4.48), derived over `C-DELETE-CHECK`, `transition-defined`, meeting `VERSIONING.md` §4.2; two-state projection refused |
| `E-LOCAL-HADAMARD` | Local Hadamard (per-qubit sector swap) | Conditional CSS extension admitted 2026-10-23; transition defined 2026-10-23 for the $T=Q$ instance and 2026-11-26 for the split-subset instance under the row-space splitting guard (§4.27); soundness discharged (§4.32), conditional on hypotheses |
| `C-COLUMN-CNOT` | CSS-preserving column CNOT/SWAP transformation | Conditional CSS extension admitted 2026-11-18: state transformer by `U in GL(Q, 2)` with `H_X -> H_X U^{-1}`, `H_Z -> H_Z U^T`; `n' = n`, `k' = k`; `w`, `r` recomputed; distance window `[ceil(d_sigma / rho_sigma^-), rho_sigma d_sigma]` with four sector norms (§4.42); Hamming weight non-invariant; no zero-price generic CNOT layer |
| `E-DECOUPLE` | Translation-invariant decoupling (certificate-checked SUM/SWAP circuit on a finite torus) | Conditional CSS extension admitted 2026-11-27 (maintainer decision): command `decouple(L; q; A; γ; T_X, T_Z)` (`TERM_LANGUAGE.md` §1–§2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.57), derived over `E-EXTEND` and `C-COLUMN-CNOT` under a span certificate, `transition-defined`; exact $n$ and $k$ cells and a computed distance window (`JUDGMENT_LAYER.md` §2m) |
| `A-PRODUCT` | Algebraic product of code-level objects | Later algebraic constructor; the CSS tensor product admitted 2026-11-11 as a typed expression constructor, `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.35) |
| `A-CONCAT` | Concatenation | Later algebraic constructor; admitted 2026-11-11 as a typed expression constructor, `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.34); the tower price provider is separate |
| `A-QUOTIENT` | Quotient and subspace transformation | Later algebraic constructor; the CSS-preserving free-group quotient `quotient(e; α)` admitted 2026-11-27 (§4.58) and the self-zipping coequalizer `coequalize(e; f, g)` admitted 2026-12-03 (§4.62) at `transition-defined`; the general record is scoped and closed as an umbrella over these concrete CSS instances (plus `A-PULLBACK`/`A-PUSHOUT` and deferred `X-DRESSED-QUOTIENT`), and sector-swapping/mixing routing + §2i transfer-theorem slot stay as scoped |
| `A-DOUBLE` | Duplication ("double it") construction | Later algebraic constructor; the two-sheet cover under a wiring map admitted 2026-11-11 as a typed expression constructor, `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.35) |
| `A-PULLBACK` | Pullback / fiber product along interface maps | Later algebraic constructor; admitted 2026-11-19 as a typed expression constructor (`pullback(e₁, e₂, e_I; φ₁, φ₂)`), `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.43) |
| `A-PUSHOUT` | Pushout / amalgamated sum along a shared subcode | Later algebraic constructor; admitted 2026-11-19 as a typed expression constructor (`pushout(e₁, e₂, e_S; ψ₁, ψ₂)`), `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.43) |
| `L-EMPTY` | Empty code (nullary base constructor) | Lower-level base constructor; admitted 2026-11-19 as a nullary expression constructor (`empty`), `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.43) |
| `L-FREE` | Free code (qubit-set base constructor) | Lower-level base constructor; admitted 2026-11-19 as a typed expression constructor (`free(Q)`), `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.43) |
| `L-NESTED-CSS` | CSS code from nested classical codes | Lower-level constructor; admitted 2026-11-13 for codes given by parity-check matrices as a typed expression constructor, `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.36) |
| `L-MAPPING-CONE` | Mapping cone of a chain map between two-term complexes | Lower-level constructor; admitted 2026-11-18 for codes given by four binary matrices satisfying the chain-map premise as a typed expression constructor, `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.41) |
| `L-HGP` | Hypergraph product | Lower-level constructor; admitted 2026-11-11 as a typed expression constructor, `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.34) |
| `L-LIFTED` | Lifted product | Lower-level constructor; admitted 2026-11-11 as a typed expression constructor, `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.34; generalized to finite abelian and nonabelian groups 2026-11-22, §4.44) |
| `L-BALANCED` | Balanced product | Lower-level constructor; admitted 2026-11-11 as a typed expression constructor, `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.35; generalized to finite abelian and nonabelian groups 2026-11-22, §4.44) |
| `L-GROUP-ALGEBRA` | Group-algebra and two-block constructions | Lower-level constructor; the two-block code over a finite group (abelian or nonabelian, with explicit left/right regular representations) admitted 2026-11-11 as a typed expression constructor, `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.34; generalized 2026-11-22, §4.44) |
| `L-TANNER` | Local code on a graph / quantum Tanner construction | Lower-level constructor; admitted 2026-11-11 as a typed expression constructor, `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.35) |
| `L-TILE` | Tile or cellulation construction | Lower-level constructor; admitted 2026-11-11 as a typed expression constructor, `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.35) |
| `L-PAIR-PARTITION` | Pair-partition relative-permutation construction (CPM-PP / APM-PP) | Lower-level constructor; admitted 2026-11-22 as a typed expression constructor (`pair_partition(p; B_X, B_Z)`), `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.46) |
| `PP-SCALE` | Explicit extension (size scaling) of a pair-partition code (Kasai 2026) | Lower-level specialization constructor; promoted 2026-11-22 to a typed expression constructor (`pp_scale(e; P)`), `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.47) |
| `L-BRUHAT` | CSS codes from the Bruhat order of a Coxeter group | Lower-level constructor; admitted 2026-11-27 as a typed expression constructor (`bruhat(M; w₁, …, w_r; p)`) for crystallographic Coxeter groups and down-closed unions of lower intervals, `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.50); prior art Brádler, arXiv 2603.16036 (2026); see §3.8a record |
| `L-MONOMIAL` | Divisible decreasing monomial codes (monomial/Reed-Muller codes punctured at a downward-closed set on the Boolean hypercube) | Lower-level constructor; admitted 2026-11-27 as a typed expression constructor (`monomial(m; Δ; Γ)`), `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.51); the closed-form distance is not a cell; prior art Wills, arXiv 2608.24000 (2026); see §3.8a record |
| `L-BOOTSTRAP` | Quantum bootstrap product (codes from the bootstrap equation / fork complexes) | Lower-level constructor; admitted 2026-11-27 as a typed expression constructor (`bootstrap(H₁, …, H_p; q, w; sols)`), `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.52); generalizes HGP and fracton codes; prior art Li, arXiv 2601.22363 (2026); see §3.8a record |
| `L-SHEAF` | Sheaf / cohomological code construction | Lower-level constructor; admitted 2026-11-27 as a typed expression constructor (`sheaf(X, F; i)`), `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.54) |
| `L-CLIFFORD-IMAGE` | Clifford-image construction (stabilizer code to its CSS image) | Lower-level constructor; admitted 2026-11-27 as a typed expression constructor (`clifford(n; b; U; S)`, option 2), `transition-defined` (`OPERATIONAL_SEMANTICS.md` §2 card, §4.55) |
| `L-BOUNDARY-GAUGE` | Boundary-gauge planarization of a periodic two-block code | Lower-level constructor (candidate, `taxonomy-only`, 2026-12-03; prior art Liang–Yang–Iosue–Chen, arXiv:2410.11942v1; not admitted); see §3.8a record |
| `L-PHANTOM-OUTER` | Variable-copying degree reduction (phantom outer code) | Lower-level constructor (candidate, `taxonomy-only`, 2026-12-03; prior art Mao–Sun–Zhang, arXiv:2609.16542v1; not admitted); see §3.8a record |
| `L-LAYER-CODE` | Layer codes (stabilizer-CSS constructor) | Lower-level constructor (candidate, `taxonomy-only`, 2026-12-03; prior art Williamson–Baspin, arXiv:2309.16503v1, and Yuan, arXiv:2612.02151v1; distinct from subsystem `X-WEIGHT-REDUCTION`; not admitted); see §3.8a record |
| `L-ROUTING-CODE` | Routing-rule (swap-schedule) codes | Lower-level constructor (candidate, `taxonomy-only`, 2026-12-03; prior art Zhang et al., arXiv:2606.25330v1; not admitted); see §3.8a record |
| `X-EAQLRC` | Entanglement-assisted locally recoverable codes (CSS-like construction without the dual-containing condition) | Extended state model (deferred; prior art Li, Ling, Lu, Luo & Zhu, arXiv 2607.27091 (2026)); the extended rows are CSS on $Q\sqcup B$, but the noiseless register $B$ and the distance and locality counted on $Q$ only have no field or property in the calculus; see §4.9 (2026-11-26) |
| `X-GAUGE-FIX` | Gauge fixing | Extended state model |
| `X-GAUGING` | Gauging / logical measurement by gauging | Extended state model (deferred) |
| `X-LOCAL-CLIFFORD` | Local/block-Clifford conjugation | Extended state model (deferred) |
| `X-SUBSYSTEM` | Subsystem-code deformation | Extended state model |
| `X-SYMPLECTIC-DOUBLE` | Symplectic doubling (general stabilizer → CSS) | Extended state model; admitted on line `stdStab-1` (2026-12-11); `contract-proved` (2026-12-13); see §4.3 record |
| `X-SYMPLECTIC-HALVE` | Symplectic halving (CSS → general stabilizer) | Extended state model; admitted on line `stdStab-1` (2026-12-11); `contract-proved` (2026-12-13); see §4.3 record |
| `X-DRESSED-QUOTIENT` | Dressed quotient (parent Pauli code + higher-form/cup-polynomial background + trivializing cover → commuting-projector code) | Extended state model (candidate; prior art Hsin, arXiv 2611.09538v1); a state of neither sort of `stdStab-1`, tracked separately |
| `X-WEIGHT-REDUCTION` | Weight reduction to subsystem codes | Extended state model (candidate; §4.6) |

---

## Operation records

Each operation should eventually be documented using the following fields.

| Field | Meaning |
| --- | --- |
| **Status** | MVP candidate, admitted conditional extension, candidate extension, later constructor, or deferred state model |
| **Input** | The typed objects consumed by the operation |
| **Output** | The typed CSS-code state produced |
| **Operation** | The mathematical state transformation |
| **Conditions** | Well-formedness, independence, support, interface, or orthogonality requirements |
| **Parameter effects** | Sound consequences for $n$, $k$, distances, row spaces, supports, or interfaces |
| **Primitive / derived** | Whether the operation is a primitive command or a composition of other operations |
| **Formalization status** | Specified in planning documents, candidate, or not yet specified |
| **Semantic contract** | Status and link to the operation's semantic contract in [`CLAIMS.md`](CLAIMS.md) |
| **Partial inverse** | An inverse-direction operation, when one exists under additional data |

A parameter effect is not a theorem merely because it is observed in an example. It enters the calculus only with stated hypotheses and a derivation.

## Semantic contract reference

[`CLAIMS.md`](CLAIMS.md) defines the proof-oriented contract required for operations admitted to the calculus. It records, per claim:

- exact effects on $n$, $k$, and stabilizer ranks;
- sector-specific and full-distance effects;
- newly admitted, removed, and transported logical classes;
- required support, interface, and context data;
- claim shape and evidence status, using the controlled vocabularies in [`CLAIMS.md`](CLAIMS.md);
- complexity of applicability checks, construction, validation, and exact-distance computation;
- metric-preservation status by sector and for the full distance;
- partial inverses and information loss;
- provenance required for sequencing, audit, and inversion.

The taxonomy can list an operation as `taxonomy-only` or `contract-draft` without claiming that its effects are proved. An operation is not an admitted transition until its transition is defined and output well-formedness is proved. A contract may still mark individual property effects as `open` or `unavailable`; unknown effects must never be omitted.

---

# 1. Supporting presentation operations

These operations change the displayed presentation or the names of objects. They are included because support-sensitive deformations may depend on the chosen presentation.

## 1.1 Qubit relabeling

| Field | Description |
| --- | --- |
| **Status** | Core infrastructure |
| **Input** | A presented CSS code and a finite bijection on its qubit set |
| **Output** | An isomorphic presented CSS code |
| **Operation** | Transport every stabilizer support along the bijection; logical witnesses, interfaces, and certificates are not carried (not-yet-defined future-$\Pi$ data) |
| **Conditions** | The transport must be applied consistently to all presentation and context data |
| **Parameter effects** | $n$, $k$, sector distances, and stabilizer dimensions are preserved |
| **Primitive / derived** | Supporting primitive |
| **Formalization status** | Command production `relabel(σ)` admitted 2026-11-27 (maintainer decision; `TERM_LANGUAGE.md` §1–§2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.56), `transition-defined`. Until then it was required by presentation equivalence and not in the grammar. Mechanized: `Command.relabel`, `wf_relabelState`, `relabel_delete_comm`, `relabel_add_comm`, `relabel_relabel_comm`, `relabel_split_comm`, `relabel_compose_comm`, `relabel_inverse_skip` (`lean/CodeCalculus/Relabel.lean`), `relabel_graft_comm` (`lean/CodeCalculus/RelabelGraft.lean`) |
| **Partial inverse** | The inverse relabeling |

Qubit relabeling should be an explicit congruence of the calculus, not an accidental property of matrix layout. Since 2026-11-27 it is an explicit command, and the congruence is the conjugation law of `OBL-PRESENTATION-CONJUGATION`. On its stated scope, $m;\ \mathrm{relabel}_{\sigma_m}$ and $\mathrm{relabel}_\sigma;\ \sigma m$ have the same evaluations, with $\sigma_m$ the restriction of $\sigma$ to the namespace of $m$'s child (`OPERATIONAL_SEMANTICS.md` §4.56). The restriction matters for `E-GRAFT`, which removes a qubit.

**Flagged dependency.** The transport claim above now carries stabilizer supports only; logical witnesses, interfaces, and certificates are not-yet-defined future-$\Pi$ data and are not transported. The dependency is thereby narrowed rather than resolved, and remains a prerequisite for `OBL-PRESENTATION-CONJUGATION`. The design-level type sketch for the logical-witness field was written in a
superseded internal inventory of context fields; no successor exists in `spec/` (future-$\Pi$
data is not MVP state data per [`STATE_MODEL.md`](STATE_MODEL.md) §1).

*(That type sketch is a design proposal, not a normative definition.)*

## 1.2 Generator rebasing

| Field | Description |
| --- | --- |
| **Status** | Core infrastructure |
| **Input** | A CSS code and a new independent basis for one or both stabilizer row spaces |
| **Output** | The same semantic CSS code with a new presentation |
| **Operation** | Replace the displayed generators by another basis spanning the same $X$- or $Z$-row space |
| **Conditions** | The new rows must have the same type, be independent, and span the original row space |
| **Parameter effects** | The semantic code, $n$, $k$, and distances are unchanged; support-sensitive predicates may change truth value |
| **Primitive / derived** | Supporting primitive |
| **Formalization status** | Transition defined 2026-10-23: the command $\mathrm{rebase}_{\tau;M}$ is in the grammar ([`TERM_LANGUAGE.md`](TERM_LANGUAGE.md) §2) and its typed transition, applicability ($M \in \mathrm{GL}$), update, and derivations are in [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2 and §4.26, under the 2026-10-23 Gate 6 admission (`JUDGMENT_LAYER.md` §2f); `OBL-REBASE-GENERATION` discharged at §4.26. Its sound admission is discharged (`OBL-GATE6-CSS-EXTENSIONS`, §4.32) |
| **Partial inverse** | Any other basis change |

Rebasing is not the same as deleting a stabilizer. It changes the displayed presentation but not the stabilizer subgroup.

## 1.3 Generator replacement by a row-space element

A generator replacement is a useful special case of rebasing. For example, a displayed generator $r$ may be replaced by $r+s$ when $s$ is a suitable sum of generators of the same type.

The replacement must preserve independence and the generated row space. It is the supporting operation that can expose a low-weight stabilizer for a later qubit/check deformation.

## 1.4 Presentation equivalence

For the MVP, presentation equivalence identifies states related by permitted qubit relabelings, with generator identifiers and displayed rows transported along the bijection. Generator rebasing is not an MVP command and is not a quotient: it was deferred from the MVP until support-sensitive applicability and transport were formalized, and was admitted as the command `rebase(τ; M)` on 2026-10-23 (§1.2), still without a quotient. The calculus retains a concrete presentation whenever a rule refers to a specific displayed generator or support pattern.

---

# 2. Core CSS-code transformations

These operations take already-formed CSS-code states as input. The kernel
contains `C-SKIP`, `C-DIRECT-SUM`, `C-DELETE-CHECK`, `C-ADD-CHECK`, and
`C-SEQUENCE`; `E-GRAFT` is admitted as a conditional construction transition.
The remaining entries are candidate extensions or later constructors.

## 2.1–2.5 The five MVP primitives — **specified elsewhere**

**Moved 2026-10-11.** These five operations are in the kernel, and their
identity, input, conditions and effects are stated **once**, in
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2, with the syntax in
[`TERM_LANGUAGE.md`](TERM_LANGUAGE.md) §2.

| § | Operation | Taxonomy ID | Specified in |
| --- | --- | --- | --- |
| 2.1 | Identity / skip | `C-SKIP` | [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2 |
| 2.2 | Direct sum | `C-DIRECT-SUM` | [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2 |
| 2.3 | Stabilizer/check deletion | `C-DELETE-CHECK` | [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2 |
| 2.4 | Stabilizer/check addition | `C-ADD-CHECK` | [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2 |
| 2.5 | Sequential composition | `C-SEQUENCE` | [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2 |

Their admission rung is recorded in
 §1, not here: the ladder is about
*when a thing enters the calculus*, and this file is about *what operations
exist*.

**What this file keeps for them:** the stable operation identifiers (§ above), the
taxonomy-to-calculus contract, and the extension boundary. What it no longer keeps
is a second copy of their rules — which existed, and which is what the lint
cannot catch.

---


## 2.6 Qubit/check peeling

Also called restricted $r=1$ grafting in some deformation contexts.

| Field | Description |
| --- | --- |
| **Status** | Admitted conditional extension |
| **Input** | A CSS code, a qubit $q$, and one displayed stabilizer $r$ of a selected type |
| **Output** | A code with $q$ and $r$ removed, with the remaining stabilizer supports restricted to the remaining qubits |
| **Operation** | Remove one physical qubit together with a unique touching check |
| **Conditions** | $q$ must occur in exactly one displayed generator of the selected type; the resulting restricted checks must remain CSS-orthogonal (the admitted transition at `OPERATIONAL_SEMANTICS.md` §4.28 reads the displayed rows only and updates no interface or support-ownership context field) |
| **Parameter effects** | Usually $n'=n-1$ and $k'=k$ when exactly one independent check is removed; distances have no general monotonicity rule, except that when $e_q$ lies in the span of the displayed rows of the selected type, $d_X$, $d_Z$, and $d$ are preserved exactly ([`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.61) |
| **Primitive / derived** | Candidate primitive or derived operation, depending on the chosen state model |
| **Formalization status** | Transition defined 2026-10-23 (`TERM_LANGUAGE.md` §2; `OPERATIONAL_SEMANTICS.md` §2, §4.28), under the 2026-10-23 Gate 6 admission (`JUDGMENT_LAYER.md` §2f). Applicability is the unique-touch premise (the consumer carries a redundant zero-check guard; §4.28 shows it never binds on a well-formed parent); $n'=n-1$ and $k'=k$ are proved exactly (§4.28). Sound admission discharged (`OBL-GATE6-CSS-EXTENSIONS`, §4.32) |
| **Partial inverse** | Qubit/check extension, with the removed qubit, check, and support data supplied |

The unique-touch condition is what prevents the deleted column from changing commutation relations among surviving checks of the relevant type. “Grafting” should not be used without specifying the direction: this operation is the reduction/peeling direction, while its inverse adds structure.

**Disentangling peel (2026-12-03).** When the unit vector $e_q$
lies in the span of the displayed rows of the selected type, which a rank test
on the display decides, qubit $q$ is in a product state with the code. The
peel then preserves $k$, both sector distances, and the full distance, and the
ledger carries every interval unchanged
([`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.61,
[`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2a). When $q$ is in several rows of
the selected type, `P-REBASE` first makes $e_q$ a displayed row and removes
$q$ from the others, and the composite carries the same way with no row
gaining weight. This is the $|S|=1$ case of the challenge's row-space
disentangling move (`../qldpc-challenge` `notes/944-105-4.md`). The record
stays under `E-PEEL`, with no new ID and no derived command: the premise reads
the display, the update is the peel's, and the composite is two admitted
commands. For $|S|=2$ the move adds a `C-COLUMN-CNOT` fan-out, which keeps
every row's weight from rising but does not preserve the distance (§4.61,
Proposition 1). Neither end of the challenge's $[[957,105,4]]\to[[944,105,4]]$
reduction has a qubit with $e_q$ in a row space, so that reduction is not
priced by this cell.

## 2.7 Row-space grafting

| Field | Description |
| --- | --- |
| **Status** | Admitted conditional transition |
| **Input** | A presented CSS state, qubit $q$, sector $\tau$, and an ordering of every displayed $\tau$-row touching $q$ |
| **Output** | A CSS state on $Q\setminus\{q\}$; adjacent products in the selected chain replace its touching rows, and opposite-sector checks are shortened at $q$ |
| **Applicability** | The selected list is exact and nonempty; resulting checks commute and remain independent; $k'=k$; every remaining qubit is touched by both check types |
| **Distance effect** | Conditional, sector-wise: $d'_\sigma=\min(d_\sigma,w_{\mathrm{expose},\sigma})$ for the non-spliced sector $\bar\tau$; the spliced sector carries its lower endpoint and drops its upper endpoint to $+\infty$ unless a witness valid in the child supplies one. The scalar form $d'=\min(d,w_{\mathrm{expose},\bar\tau})$ is **not** valid for this transition, so no relation $d'\le d$ follows. Without a supplied exposure minimum there is no positive lower bound. See [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.13, 2026-10-21. |
| **Primitive / derived** | Primitive transition over a presented state; no implicit rebasing operation |
| **Formalization status** | Syntax and transition defined in [`TERM_LANGUAGE.md`](TERM_LANGUAGE.md) §2 and [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2. Transition soundness proved under the coverage guard (§4.12), interval soundness proved (§4.13), judgment soundness proved (§4.11); the ladder rung stays `transition-defined`, because discharge is not promotion. |
| **Partial inverse** | Requires the removed qubit, touching rows, and inverse presentation information; generally non-unique |

The card's requirement that the grafted qubit lie in an opposite-sector row
([`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2) makes the graft
inapplicable whenever $e_q$ lies in the span of the selected rows, since then
no opposite-sector row contains $q$. That case is the disentangling peel of §2.6, priced exactly
([`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.61).

The coverage condition is an empirical modeling guard, not a theorem for all
CSS families. The exposure minimum is external judgment input and is not
computed by the transition. The source's graft result is retained at
; the repository does not promote that draft source
to `established` evidence.

Cross-check: the qLDPC challenge's shortening entries are instances of this
transition, not an unnamed move the calculus is missing. `../qldpc-challenge`
`a worked example` constructs a code by "remove parent qubit 0, shorten the
X-check row space, and puncture the Z checks" — the §2.7 transition exactly,
and `a worked example` performs a two-row pivot on qubit 548 using the XOR of
two Z rows, a graft with a chain of length two (read at challenge commit
`d5a2a7406f92841ae1129c7db228c4d6eac35892`).

## 2.8 Puncturing

| Field | Description |
| --- | --- |
| **Status** | Admitted conditional extension |
| **Input** | A CSS code, a qubit $q$, and an induced stabilizer-update rule |
| **Output** | A CSS code on $Q \setminus \{q\}$ |
| **Operation** | Remove a physical coordinate and update the stabilizer description accordingly |
| **Conditions** | Raw column restriction is valid only under an explicit compatibility condition, or the operation must include the additional check modifications/measurement semantics that restore CSS orthogonality |
| **Parameter effects** | $n'=n-1$; the change in $k$ and both distances is not fixed by $n$ alone |
| **Primitive / derived** | Candidate primitive |
| **Formalization status** | Transition defined 2026-10-23 (`TERM_LANGUAGE.md` §2; `OPERATIONAL_SEMANTICS.md` §2, §4.29), under the 2026-10-23 Gate 6 admission (`JUDGMENT_LAYER.md` §2f): the admitted induced stabilizer update is the **check-puncturing form** (the qubit and every displayed row touching it are removed). No unpriced distance rule is admitted. One conditional cell takes the supplied minima of the §4.29 reduction for a single puncture (`JUDGMENT_LAYER.md` §2a; `OPERATIONAL_SEMANTICS.md` §4.29, *Hole-price cell*, 2026-11-28); the consumer checks their shape, not their truth. The geometric hole-punch price stays blocked on the D2 lower-bound question, and no cell reads a patch geometry. The full price reads `unavailable`, and the partial facts about rectangular holes are recorded as records, not cells (`JUDGMENT_LAYER.md` §2f, hole-punch records). Sound admission discharged (`OBL-GATE6-CSS-EXTENSIONS`, §4.32) |
| **Partial inverse** | Extension by a qubit and compatible stabilizer data; generally many-to-one in the reverse direction |

Raw column deletion is not automatically a valid CSS transformation. If an $X$ row and a $Z$ row both touch $q$, deleting the coordinate can change their overlap parity. A puncturing rule therefore needs either a support predicate or an induced stabilizer update.

## 2.9 Qubit/check extension

| Field | Description |
| --- | --- |
| **Status** | Admitted conditional extension |
| **Input** | A CSS code, a new qubit, and new or modified stabilizer data |
| **Output** | A larger CSS code |
| **Operation** | Add a qubit together with checks or support modifications satisfying CSS orthogonality |
| **Conditions** | The new rows must be independent as claimed, commute with existing opposite-type rows, and preserve all state invariants |
| **Parameter effects** | Depends on whether checks are added, removed, or recombined; no generic $k$ or distance formula |
| **Primitive / derived** | Candidate primitive |
| **Formalization status** | Transition defined 2026-10-23 as the **row-added extension** (`TERM_LANGUAGE.md` §2; `OPERATIONAL_SEMANTICS.md` §2, §4.30), under the 2026-10-23 Gate 6 admission (`JUDGMENT_LAYER.md` §2f): the move adds a qubit set $\Delta$ disjoint from $Q$ and an ordered list of well-typed, canonically-minted check rows over $Q\cup\Delta$. Sound admission discharged (`OBL-GATE6-CSS-EXTENSIONS`, §4.32) |
| **Partial inverse** | Peeling, only with retained support and provenance data |

This is an extension family, not a single universally valid operation. The exact qubit placement and check update must be part of its type.

**Specialization note (2026-11-26, prior art Reddy & Kashyap, arXiv 2608.19094).**
The *appending construction* for logical diagonal gates — take an `[[n',k']]` CSS
code $Q'$ and a target logical $Z$-rotation, extend $Q'$ by appending $n''$
physical qubits to obtain an `[[n,k]]` CSS code with $n=n'+n''$, $k=k'$, realizing
the target gate by a transversal physical $Z$-rotation on the appended qubits, with
controllable distance loss — is a **specialization of `E-EXTEND`** (row-added
extension) with a specific choice of added rows and a gate-realization hypothesis.
The state update (add a qubit set $\Delta$ disjoint from $Q$ and an ordered list
of well-typed, canonically-minted check rows over $Q\cup\Delta$) is exactly
`E-EXTEND`; the logical-gate content is outside the object language (§1 circuit
exclusion, `design/SCOPE.md` §4) and stays a hypothesis. No new taxonomy ID is
minted. The distance-loss control enters as the `E-EXTEND` distance-loss conditional cell (`JUDGMENT_LAYER.md` §2a; `OPERATIONAL_SEMANTICS.md` §4.30, *Distance-loss cell*): a supplied, sourced loss $\ell_\tau$ gives the lower endpoint $\max(0, L_\tau-\ell_\tau)$, and the consumer checks its shape, not its truth.

**Specialization note — ancilla-mediated single-check weight splitting (2026-12-03; provenance: `../qldpc-challenge` `fieldnotes/2026-09-08-check-deletion-campaign-retrospective.md`, 2026-12-02 audit).**
Splitting one heavy $\tau$-check into two lighter $\tau$-checks sharing a fresh ancilla qubit — with opposite-sector ($\bar\tau$) fixups for odd overlaps — is a **specialization of `E-EXTEND` + `C-ADD-CHECK`** (composed with `C-DELETE-CHECK` on the replaced rows; no new taxonomy ID is minted and no new planner-reachable derived command is added, as `E-EXTEND` and `C-DELETE-CHECK` are already planner move families and $\Delta\neq\varnothing$ carries no unpriced distance lower bound).
- *Typed hypotheses.* Given a well-formed CSS state $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$, a sector $\tau \in \{X, Z\}$ with opposite sector $\bar\tau$, a displayed $\tau$-check $r$ with support $S = S_1 \sqcup S_2$ ($S_1, S_2 \neq \varnothing$), and a fresh ancilla qubit $a \notin Q$ ($\Delta = \{a\}$): let $F_{\mathrm{odd}}$ be the set of displayed $\bar\tau$-checks whose support has odd overlap with $S_1$ (equivalently with $S_2$, since $r$ commutes with every $\bar\tau$-check). Delete $r$ and every $u \in F_{\mathrm{odd}}$ via `C-DELETE-CHECK`, then apply `E-EXTEND` with $\Delta = \{a\}$ (or `E-EXTEND` followed by `C-ADD-CHECK` on $Q \cup \{a\}$) to add the two split $\tau$-checks $r_1 = S_1 \cup \{a\}$, $r_2 = S_2 \cup \{a\}$ and, for each $u \in F_{\mathrm{odd}}$, the extended $\bar\tau$-check $u' = u \cup \{a\}$. Commutation and independence hold by construction: $r_1, r_2$ are independent of surviving $\tau$-checks and each other ($r_1 \oplus r_2 = r$, and only $r_1, r_2$ touch $a$ in sector $\tau$), the extended rows $\{u \cup \{a\} : u \in F_{\mathrm{odd}}\}$ restrict to the deleted independent $\bar\tau$-checks on $Q$, and every added pair overlaps evenly at $a$ ($|u \cap S_i| + 1 \equiv 0 \pmod 2$).
- *Parameter effects & evidence status.* $n' = n + 1$ and $k' = k$ (`proved` by the `C-DELETE-CHECK` + `E-EXTEND` rank arithmetic in `OPERATIONAL_SEMANTICS.md` §4.30: $\mathrm{rank}_\tau' = \mathrm{rank}_\tau - 1 + 2 = \mathrm{rank}_\tau + 1$ and $\mathrm{rank}_{\bar\tau}' = \mathrm{rank}_{\bar\tau}$). The split $\tau$-check of weight $|S|$ is replaced by two checks of weights $|S_1|+1$ and $|S_2|+1$, while opposite-sector max weight may rise by $1$ when $F_{\mathrm{odd}} \neq \varnothing$. No unconditional distance bound is licensed (`E-EXTEND` with $\Delta \neq \varnothing$ resets lower endpoints to $0$ unless a sourced distance loss $\ell_\sigma$ is supplied via `JUDGMENT_LAYER.md` §2a). Challenge provenance (`empirical` evidence): *"one weight-9 Z-check hand-split (shared ancilla, odd-overlap X-fixup), verified exact at n = 61 — commutation holds, k preserved at 12, max X weight rose 9→10."*

## 2.10 Interface gluing / merge

| Field | Description |
| --- | --- |
| **Status** | Admitted conditional extension |
| **Input** | Two or more CSS codes plus typed boundary/interface data |
| **Output** | A CSS code on an identified or connected qubit set |
| **Operation** | Identify boundary qubits, add seam checks, remove redundant checks, or otherwise combine stabilizer data across an interface |
| **Conditions** | The interface maps, qubit identifications, retained checks, and cross-interface commutation conditions must be explicit; the interface must also state its logical-dimension bookkeeping — for a parity-measurement seam, $k' = k_1 + k_2 - t$ where $t$ is the number of independent cross-interface constraints (the "logical space is preserved" condition of unequal-distance merges, arXiv:2609.26784 §II.4), with $t$ read from the stabilizer data as the drop in logical dimension attributable to the new seam checks (qubit identification and added seam qubits are accounted for in $n'$ and the check spaces, not in $t$); the merged value is always $k' = n' - \dim X' - \dim Z'$. An interface that does not state its $t$ is inapplicable |
| **Parameter effects** | $n$, $k$, and distances depend on the interface; direct-sum formulas do not apply in general. Seam distance: the scalar relation $d=\min(d_A,d_B)$ is not admitted; settled as `false` as a universal (§4.33 counterexample), holding only instance-wise when a minimum-weight factor class survives the seam. The lower bound $d_\sigma(C)\ge\min(d_\sigma(C_A),d_\sigma(C_B))$ is proved (§4.31, §4.33 Claim 1). Evidence status `false` for the universal candidate claim |
| **Primitive / derived** | Candidate derived operation |
| **Formalization status** | Listed as a later geometric construction |
| **Partial inverse** | `E-SPLIT` (separating deletion with cut $(Q_A, R_{\mathrm{seam}})$ where $R_{\mathrm{seam}}$ is the set of minted seam identifiers, §2.11, `OPERATIONAL_SEMANTICS.md` §4.48): restores the qubits and displayed rows of $C_A \oplus C_B$ in order, with $\mathsf{used}$ grown by $R_{\mathrm{seam}}$ (batch form of the add-then-delete law, §4.9) |

**Review finding (second red-team pass, 2026-09-26) — dispositioned
2026-09-26.** The **Conditions**
row requires every interface to state $t$ and imposes $k' = k_1 + k_2 - t$,
but the operation also identifies qubits and adds seam qubits, and both change
$k'$ without any constraint being measured: two unchecked single qubits have
$k_1 = k_2 = 1$, identifying them gives $k' = 1$ with no measured constraint,
and adding one unchecked seam qubit instead gives $k' = 3$. Read as an
admissibility hypothesis the equation rejects both merges, which is acceptable —
but $t$ must then be defined from the stabilizer data (for example as the drop
in logical dimension attributable to the new seam checks) or the condition
cannot be checked.

**Disposition.** $t$ is read from the
stabilizer data as the drop in logical dimension attributable to the new seam
checks; qubit identification and added seam qubits are accounted for in $n'$
and the check spaces, not in $t$. The **Conditions** row now says so and also
records that $k'$ is always $k' = n' - \dim X' - \dim Z'$. See that review.

Gluing is not the same as placing two codes near each other. It is a code composition only when the resulting stabilizer structure contains an explicitly defined interface operation.

**Gate 6 prerequisite (met, 2026-11-12; defined in full
2026-11-13, [`STATE_MODEL.md`](STATE_MODEL.md) §1a).** Both
future-$\Pi$ prerequisites were first defined as type sketches in
[`STATE_MODEL.md`](STATE_MODEL.md) §1: the logical-witness field
is a set of logical representatives $(S,\sigma,\varepsilon)$ with survival
transport under `E-GLUE`, and the boundary/edge-label field is a
set of boundary supports $(S,\sigma,i)$ indexed by logical operator, with
transport under `E-GLUE` the restriction of logical-witness survival to
boundary supports. Both remain future-$\Pi$ data, not MVP state data, and
neither is minted or read by equality. Merge and split correctness is stated
about logical operators (which representatives survive the seam, which are
created or destroyed) and about boundary segments (which labels are carried,
refined, or exchanged), and the survival transport is the content Theorem 4 /
claim 7.4 of *composition-distance* records. Both prerequisites are thereby
met, subject to the equality cell being discharged and to the
Lean mechanization of the extracted derivation. The scalar
relation $d=\min(d_A,d_B)$ is still not admitted, and the candidate
seam-distance claim is settled as `false` (refuted by the §4.33 counterexample).

**2026-10-27 update.** `E-GLUE` gains an admitted evaluator transition (§4.31): two disjoint factor states are combined and seam checks are minted canonically, consuming the §2e seam certificate. The logical-witness prerequisite (`not-yet-defined`) remains unmet, so no distance relation beyond the §2e conditional cell is admitted and the §2f obstruction row stands.

**2026-11-11 update.** The logical-witness field is defined as a
future-$\Pi$ type sketch in [`STATE_MODEL.md`](STATE_MODEL.md) §1, with
survival transport under `E-GLUE`. The §2e equality cell is discharged by
extraction of Theorem 4 / claim 7.4 of *composition-distance* (recorded in
`OPERATIONAL_SEMANTICS.md` §4.31, 2026-11-11). The first Gate 6 prerequisite
is thereby met; the second (boundary/edge labels) remains `not-yet-defined`,
so the move's distance relation stays the §2e/§2f conditional cell and the
scalar relation $d=\min(d_A,d_B)$ is still not admitted.

**2026-11-12 update.** The boundary/edge-label field is defined
as a future-$\Pi$ type sketch in [`STATE_MODEL.md`](STATE_MODEL.md) §1, with
transport under `E-GLUE` the restriction of logical-witness survival to
boundary supports. Both Gate 6 prerequisites are thereby met. The scalar
relation $d=\min(d_A,d_B)$ remains unadmitted and the candidate seam-distance
claim is settled as `false` (refuted by the §4.33 counterexample).

**2026-11-18 update.** By dated maintainer decision
(MathysRennela): (1) `E-GLUE` remains **binary-only**, recorded in
`TERM_LANGUAGE.md` §1–§2 as the expression constructor
$e ::= \mathrm{glue}(e_1, e_2; \vec u)$ with no unary command production;
(2) the CSS-level algebra of the extracted §4.31/§4.33 derivation is
mechanized in `lean/CodeCalculus/GlueExtraction.lean` (building on
`ExactGlue*.lean`, `LogicalWitness.lean`, `WitnessFields.lean`,
`AdmissibleSeamFamily.lean`, and `Gate6Exact.lean`), with the irreducible
geometric move-word $\to$ `AdmissibleSeam` gap recorded as a substrate
boundary; and (3) `E-GLUE` advances to `contract-stated` (rung 5 in
`CLAIMS.md`), remaining a Gate 6 conditional cell.

### Seamless regime: shared qubits, no added seam check

The **Operation** row above describes the family. The admitted transition
(`OPERATIONAL_SEMANTICS.md` §4.31) is narrower: its factors have disjoint
namespaces, it identifies no qubit, and it never alters a factor row. A
gluing that identifies shared data qubits and adds no seam check (the
union-layout fusion of two surface-code patches) is therefore not an instance
of it, and is not proposed as a specialization record. The reasons follow.

- *Zero seam checks inside the admitted transition.* With
  $\vec u = [\,]$ the §4.31 state update has the factor rows in order on
  $Q_A \cup Q_B$ and $\mathsf{used} = \mathsf{used}_A \cup \mathsf{used}_B$,
  which is the `C-DIRECT-SUM` update. The $t$ bookkeeping degenerates
  cleanly: $t = 0$, $n' = n_A + n_B$, $k' = k_A + k_B$, and each sector
  distance is the minimum of the factor distances (*Direct-sum parameters and
  distances*, `OPERATIONAL_SEMANTICS.md` §4). No shared qubit appears, so
  $s = 0$.
- *Identification alone is `A-PUSHOUT`.* Identifying qubits and keeping every
  factor row is the amalgamated sum of §2.18 along the free code on the
  shared qubits. For two planar patches sharing a smooth boundary row it is
  refused: a factor's star at a seam vertex meets the other factor's face at
  that vertex in one qubit.
- *Union-layout fusion deforms factor rows.* The union layout replaces the
  two factors' stars at each seam vertex by one joint star, the star of the
  vertex in the union cellulation. Its output is the cellulation code of the
  union region, the kind of object `L-TILE` (§3.7) constructs. For two stacked
  planar patches it is also reached from $C_A \oplus C_B$ by an elementary
  word with no new production: puncture the second factor's copy of each shared qubit, delete
  the first factor's seam stars, then add the punctured faces on the
  surviving copies and the joint stars.
- *The §4.31 lower bound does not survive identification.* Identification is
  not an added check, so the argument giving
  $d_\sigma \ge \min(d_\sigma(C_A), d_\sigma(C_B))$ on every admitted glue
  does not apply.

**Regime split.** For a fusion with $s$ shared qubits,
$n' = n_A + n_B - s$, and $k'$ is read from the display by rank, as on every
state. The logical deficit $\delta = k_A + k_B - k'$ decides the regime:
$\delta = 0$ is logical-preserving, $\delta > 0$ logical-consuming, and
$\delta < 0$ logical-creating. Since $k'$ is exact, the split is decided on
the output display and needs no rule. Neither value of $t$ nor the absence
of seam checks decides it. Two width-3, height-1 planar patches
($[[8,1,2]]$ each, $d_X = 2$, $d_Z = 3$) fused along their shared 3-qubit
smooth row give the $[[13,1,3]]$ patch, so $\delta = 1$ and $d$ exceeds the
factor minimum. The reading of the zero-seam regime as logical-preserving,
with $k = \sum k_i$ and $d = \min_i d_i$, fails on this instance in both
parameters. No distance law for fusions with $s > 0$ is admitted, and its
evidence status is `open`. The scalar relation $d = \min(d_A, d_B)$ is not
admitted in any regime.

**Geometric certificates.** The union-layout fusion theorem
($k_Z = \beta_1(Q) + c_R(Q) - 1$ and $d_Z = \min(\mathrm{height}(Q),
d_{\mathrm{loop}}(Q))$ for standard-schedule fusion of clean patches), the
two failure modes (notch enclosure and rough-row exposure), and the span
dichotomy for thinned seam schedules are not transported into a cell. Each
reads data of a cellulation: an edge complex with qubits on edges, $Z$-rows
on faces, and $X$-rows on vertex stars; a rough or smooth label on each
boundary side; the region $Q$ with its first Betti number $\beta_1(Q)$ and
its count $c_R(Q)$ of rough boundary components; its height; and its
shortest noncontractible loop weight $d_{\mathrm{loop}}(Q)$. The state model
$C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$ carries none of these. The one
admitted operation whose input is a cellulation is `L-TILE`, so a
conditional cell on `L-TILE` is the only place the theorem could enter, with
the cellulation data as typed input and $d_{\mathrm{loop}}$ and the height as
supplied hypotheses. No such cell is admitted. The theorem and the failure
modes have no derivation or published citation in this repository, so they
are not `established`. Their evidence status here is `conjectural`, and the
disk case $k_Z = 1$ agrees with the instance above. A failure mode that
exhibits a light logical needs no new rule: the logical is a witness, and
witnesses already give upper endpoints when they revalidate in the child.

**Inversion by `E-SPLIT`.** With $R = \varnothing$, `E-SPLIT` (§2.11) applies
only to a state already separated at the cut, where it deletes nothing. On
the seamless glue $C_A \oplus C_B$ that is the partial inverse of §2.10 with
$R_{\mathrm{seam}} = \varnothing$. On a union-layout fusion it is
inapplicable: on the $[[13,1,3]]$ instance, the cut at the first factor's
qubits is crossed by the three faces along the seam and the two joint
stars. No split inverts a fusion with $s > 0$, since `E-SPLIT` keeps
$n' = n$ and $n_A + n_B = n' + s$.

The checks above are `machine/experiments/seamless_glue_checks.py`, with
`machine/test_seamless_glue_checks.py`. They are evidence on the inputs they
enumerate.

## 2.11 Split

| Field | Description |
| --- | --- |
| **Status** | Admitted conditional extension (2026-11-25, maintainer decision; separating deletion admitted, two-state projection refused) |
| **Input** | A presented CSS state $C$ and a cut $(Q_A, R)$: a qubit block $Q_A \subseteq Q$ and an explicit finite set $R$ of displayed generator identifiers |
| **Output** | A single presented CSS state $C'$ on the same qubit namespace $Q' = Q$, separated at $Q_A$ (the "code with exposed interfaces" reading; the two-state projection reading is refused — see below) |
| **Operation** | Delete every displayed row whose identifier lies in $R$, retaining all other displayed rows in order; retire the identifiers in $R$ in $\mathsf{used}$ (nothing minted) |
| **Conditions** | (1) $Q_A \subseteq Q$; (2) every identifier in $R$ is displayed in $C$ (`DisplayedGenerator(r, pres)`); (3) every displayed row of $C$ that crosses $(Q_A, Q \setminus Q_A)$ (its support meets both $Q_A$ and $Q \setminus Q_A$) has its identifier in $R$. $R$ may include additional non-crossing displayed rows (e.g. intra-factor `E-GLUE` seam checks). Duplicate qubit labels in $Q_A$ or duplicate identifiers in $R$ are malformed; failure of (1)–(3) is inapplicable (`no_derivation`) |
| **Parameter effects** | $n' = n$; $k' = k + t = k(C'\vert_A) + k(C'\vert_B)$ with $t = |R|$; $w' \le w$; $r' \le r$ with layout unchanged and honesty preserved; $\kappa'$ recomputed ($\kappa' \ge 2$ whenever both $Q_A$ and $Q \setminus Q_A$ are nonempty); $C'$ separated at $Q_A$. Distances: non-increase $d_\sigma(C') \le d_\sigma(C)$ and $d(C') \le d(C)$ (`proved`); exact unpriced distances `unavailable`; exact block-minimum identity $d_\sigma(C') = \min(d_\sigma(C'\vert_A), d_\sigma(C'\vert_B))$ and price decomposition $d_\sigma(C') = \min(d_\sigma(C), w_{\mathrm{del},\sigma}, w_{\mathrm{exp},\sigma})$ (`proved`, §4.48), giving the conditional priced cell on supplied restriction-display intervals (`JUDGMENT_LAYER.md` §2a, §2f). Minimum deletions over all displays of sector $\sigma$ is the row-space cut rank $c_\sigma = \operatorname{rank}(S_\sigma\vert_A) + \operatorname{rank}(S_\sigma\vert_B) - \operatorname{rank}(S_\sigma)$, attained after `P-REBASE` |
| **Primitive / derived** | Derived command over `C-DELETE-CHECK` and `C-SEQUENCE` (`OBL-DERIVED-TERM-FACTORIZATION`), with admitted command production $\mathrm{split}_{Q_A; R}$ (`TERM_LANGUAGE.md` §1–§2) |
| **Formalization status** | Transition defined 2026-11-25 (`TERM_LANGUAGE.md` §1–§2; `OPERATIONAL_SEMANTICS.md` §2, §4.48; `JUDGMENT_LAYER.md` §2a–§2c, §2d.5, §2f, §4; `CLAIMS.md` `transition-defined`), meeting `VERSIONING.md` §4.2 at patch level on `stdCSS-3`; mechanized in `lean/CodeCalculus/SplitCommand.lean` (plus `Term.lean`, `Eval.lean`, `Soundness.lean`, `ExpandedSoundness.lean`, `Gate6Soundness.lean`, `Gate6Exact.lean`) |
| **Partial inverse** | `E-GLUE` on a glued state (deleting the minted seam identifiers $R_{\mathrm{seam}}$ restores the qubits and rows of $C_A \oplus C_B$ with $\mathsf{used}$ grown by $R_{\mathrm{seam}}$), and in the other direction re-adding the deleted supports by `C-ADD-CHECK` restores both row spaces with fresh canonical identifiers and grown `used` (§4.48, batch form of §4.9) |

**Projection refused (2026-11-25, maintainer decision).** The
alternative reading of the output — returning the two restriction displays
$C'|_A$ and $C'|_B$ as separate states — is refused: `Eval` returns one state
(returning two states would be a production of a new form, a shape change
under `VERSIONING.md` §4.1 that is never folded), no
kernel rule removes qubits while preserving block distance, and `used` has no
canonical partition because retired identifiers have no row and therefore belong
to neither block. Restriction displays are used only as the mathematical
objects whose distances the conditional priced cell takes as hypotheses.

**Prior art (2026-11-09).** Wang et al., *Decoupling 2D translation-invariant
topological CSS codes*, arXiv 2608.09915 (2026), proves that every 2D
translation-invariant topological CSS code admits a local-unitary decoupling
into toric codes and product states after passing to the maximal
anyon-preserving superlattice, and gives an efficient algorithm for the
decoupling map. This is the inverse direction of gluing/merge (§2.10) and a
sibling of `C-DIRECT-SUM`: it decomposes a code rather than combining two
disjoint ones, and its precondition (anyon-preserving superlattice) is a
typed condition that an `E-SPLIT`-style operation would have to carry. It is
evidence that decomposition is algorithmically available for the topological
subclass; it does not discharge any obligation or promote this candidate
record.

## 2.12 Local Hadamard (per-qubit sector swap)

| Field | Description |
| --- | --- |
| **Status** | Admitted conditional extension |
| **Input** | A presented CSS code and a qubit $q$ (or a subset of qubits) |
| **Output** | A CSS code on the same qubit namespace with the two sector row spaces conjugated at $q$ |
| **Operation** | Apply the Hadamard at $q$: swap column $q$ of the $X$- and $Z$-type support data, exchanging the two sectors' contributions at that qubit |
| **Conditions** | Both sector row spaces split along $q$ — for every row $v$ of $X$, $v|q \in X$, and for every row $w$ of $Z$, $w|q \in Z$. Then the column swap is applied row-wise (each row's entry at $q$ moves to the other sector) and the image is again a well-formed CSS presentation with unchanged ranks. Without the split the image need not be CSS; the former "none beyond a valid input" condition is withdrawn — see the qualification below |
| **Parameter effects** | $n' = n$, $k' = k$, $d' = d$. The full-qubit instance (global $X \leftrightarrow Z$ sector duality) exchanges the sector distances exactly, $d_X' = d_Z$ and $d_Z' = d_X$. A split subset $T$ exchanges them only on the factor code $C_T$: $d_X' = \min(d_Z(C_T), d_X(C_{Q\setminus T}))$ and $d_Z' = \min(d_X(C_T), d_Z(C_{Q\setminus T}))$, so each sector distance is at least $d$ (`OPERATIONAL_SEMANTICS.md` §4.27) |
| **Primitive / derived** | Candidate primitive |
| **Formalization status** | The **$T=Q$ instance — the global sector duality** — has a typed transition (`TERM_LANGUAGE.md` §2; `OPERATIONAL_SEMANTICS.md` §2, §4.27), admitted 2026-10-23 as a conditional cell under the Gate 6 decision (`JUDGMENT_LAYER.md` §2f). The **split-subset instance** $\varnothing\subsetneq T\subsetneq Q$ has a typed transition under the decidable splitting guard above, read along $T$. A mixed row is re-presented by a deterministic canonical update that uses the canonical mint (`OPERATIONAL_SEMANTICS.md` §2 `E-LOCAL-HADAMARD` card, §4.27(b)). Sound admission discharged (`OBL-GATE6-CSS-EXTENSIONS`, §4.32) |
| **Partial inverse** | Itself, with the same $T$. The $T=Q$ instance is involutive on labeled states. A split subset restores both row spaces, and restores the labeled state when the display has no mixed row (§4.27(b)) |

**Review finding (second red-team pass, 2026-09-26) — dispositioned
2026-09-26.** The **Conditions**
row's "none beyond a valid input" claim did not survive either reading of the
operation.
*Physical reading:* Hadamarding a subset of qubits can leave the standard-CSS
presentation — witness $Q=\{1,2\}$ with X-row `12` and Z-row `12`, whose image
generates no pure-X or pure-Z element. *Matrix reading:* pairing the $i$-th X
row with the $i$-th Z row depends on row order, which the makes
semantically absent, and breaks orthogonality when the two row lists are not
aligned. The report derives the splitting criterion — the image is standard CSS
exactly when both row spaces split along the conjugated subset — and
cross-checks it by exhaustive enumeration on 3 and 4 qubits (evidence, never
confirmation). The **Parameter effects** row's global instance is correct.

**Disposition.** The first repair is
adopted: the **Conditions** row now requires both row spaces to split along the
conjugated qubits, and the column swap is read row-wise — each row's entry at
$q$ moves to the other sector — not by pairing X rows with Z rows. The
per-qubit move stays in the taxonomy as a conditional CSS-model move, the
global sector swap being the $T=Q$ case. The former unconditional preservation
claim is withdrawn; nothing may cite it. See that review.

Per-qubit conjugation is the only nontrivial single-qubit Clifford effect the phase-insensitive check structure can represent: Paulis act by quotiented phases, and $S$ is not CSS-representable (it maps $\langle X \rangle$ toward $\langle Y \rangle$, which has no pure-sector generator) — hence the name *Hadamard* rather than *local Clifford*. Applying it to every qubit realizes the global $X \leftrightarrow Z$ sector duality. Motivations include rough–smooth boundary changes, twist moves, and the conjugate-copy variants of `A-DOUBLE`. Boundary labels (once defined as proposed in [`STATE_MODEL.md`](STATE_MODEL.md) §1) are where this move's geometric uses would be typed: conjugating along a boundary edge exchanges the sector of the logical representative that edge supports.

## 2.13 Algebraic product of code-level objects

| Field | Description |
| --- | --- |
| **Status** | Later extension |
| **Input** | Typed chain-complex, matrix, or CSS-code objects with a specified product structure |
| **Output** | A CSS code obtained from the product |
| **Operation** | Form a product such as a tensor, homological product, or mapping cone and extract the CSS checks |
| **Conditions** | The input maps, grading, boundary operators, and orthogonality proof must be part of the constructor type |
| **Parameter effects** | Constructor-specific; generic tensor notation is insufficient. **Dispositioned 2026-10-05 (repair (a)):** for the CSS-tensor-product instance these effects are functions of the *retained display's row counts* rather than of ranks, so they are not code invariants; the constructor carries retained-presentation data of `P-REBASE` shape to discharge that dependence. See the disposition below |
| **Primitive / derived** | Usually a lower-level or derived constructor |
| **Formalization status** | Expression production `product(e_A, e_B)` admitted 2026-11-11 for the CSS tensor product of two presented states (`TERM_LANGUAGE.md` §2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.35), `transition-defined`; $k = k_A k_B$ derived; other product structures have no production |
| **Partial inverse** | Generally none; factorization data may provide a restricted decomposition |

A naive tensor product of Hilbert spaces is not by itself a CSS-code operation. The calculus needs the relevant chain-complex or matrix construction.

**Qualification (prior-art sweep, 2026-09-30; **`proposed`, dispositioned
2026-10-05** — repair (a) adopted).** Source: PRIOR_ART.md §1/§6 (arXiv
2609.37231v1, read 2026-09-30), probed as the later-layer probe `W20` in a superseded internal
worked-examples note. This refines a placeholder. It
withdraws no prior claim, mints no operation identifier, and adds no operation:
the record's status stays *Later extension*.

*(Later-layer probes, `W20` among them, are not recorded in
`machine/fixtures/mvp_fixtures.json`; the citation is historical, not a
normative dependency.)*

- **What the instance shows.** The construction is the Audoux–Couvreur CSS tensor
 product — two length-two chain complexes, the total complex truncated to its
 central three terms — so it instantiates this record rather than adjoining to it,
 and it is emphatically not `C-DIRECT-SUM` (the output qubit set overlaps both
 inputs, so the namespace-disjointness premise of proposal §7.1 and the
 used-set premise of I3 are both unavailable, and $k$ multiplies where
 `C-DIRECT-SUM` adds).
- **Why "Constructor-specific" is now too weak.** It hides that the parameter
 effects are functions not of the code alone but of a **retained display** the
 constructor returns — data of `P-REBASE` shape that is not part of the input
 state. Any future judgment transport over this constructor inherits that
 dependence (`OBL-JUDGMENT-TRANSPORT`).
 The
 earlier form of this bullet argued the effects are *"presentation-count"-
 dependent*, on the ground that *"two presentations of one code therefore give
 two different output sizes under the same constructor."* **That is false under
 reading (A).** $m_X$ is pinned to $\dim X$ and $m_Z$ to $\dim Z$ for every
 well-formed state — I1's span clause is definitional (see
 [`STATE_MODEL.md`](STATE_MODEL.md) §3, corrected
 2026-10-10) — so two well-formed presentations of one code have **identical**
 row counts and therefore identical output size. There is no such choice for the
 effects to depend on. What does vary is the constructor's **retention
 decision** — which rows it carries forward — and that is extra data, not a
 presentation of the input. The dependence survives, restated as a dependence on
 retained-presentation data, which is precisely why the disposition below has
 the constructor carry it. The earlier argument is superseded, not deleted, per
 `AGENTS.md`.
- **The well-formedness clash.** The instance deliberately retains *dependent*
 displayed rows. Its own count formulas give, for one flagged-amplifier step,
 $n' = 90$, $k' = 8$, and $m_X' + m_Z' = 108$ retained check rows, whence
 $\mathrm{rank} H_X + \mathrm{rank} H_Z = 90 - 8 = 82$ and 26 dependent
 displayed rows. Since I1 requires displayed rows to span $X$ and $Z$, and I2
 requires displayed independence (citation corrected 2026-10-10 — it read
 "I2/I5", citing two invariants that do not state spanning), the constructor's
 raw output is not a member of the MVP
 well-formedness class (`OBL-WELL-FORMEDNESS-PRESERVATION`).
 **Qualification (red-team a review finding, 2026-10-10 — DISPOSITIONED as *live repair
 work*, D-3 closed, : reading (A)).** The
 citation "I2/I5 require ... to span the row spaces" repeats the T-2 defect:
 **I2 states displayed independence, I5 is a provenance invariant, and neither
 states spanning** — spanning sits in I1's clause. Under reading (A), where
 I1's span clause is definitional, **the argument below is now false, not merely
 mis-cited**: "Two presentations of one code therefore give two different output
 sizes under the same constructor" cannot hold, because $m_X$ is pinned to
 $\dim X$ for every well-formed state, so two well-formed presentations of one
 code have identical row counts and identical output size. **The conclusion
 survives** — 26 dependent displayed rows violate I2 on its own terms, and the
 constructor's raw output is still outside the well-formedness class — but the
 *rationale* must be rewritten to rest on that rather than on presentation
 counts. **This is the recorded-disposition-was-at-risk case materialising: D-2
 needs rework.** Action owed, ranked below D-1, in an internal red-team note of
 2026-10-10.
 **Actioned 2026-10-10 — this finding is now worked, not pending.** The
 rationale above has been rewritten and the citation corrected, both in this
 record. **Scope of what changed, stated so it is not read as a re-disposition:**
 the **disposition** (repair (a),
 re-decision; what was defective was its *argument*, now resting on the I2
 violation and on retained-presentation data rather than on presentation counts.
 D-2's queue row stands; no claim status, obligation, or fixture moves.
- **Disposition).** Adopt **repair (a)**: the
 constructor must return an **independent display**, and therefore carries
 retained-presentation data of `P-REBASE` shape. **Repair (b)** — extending
 well-formedness to admit redundant displays — was considered and **rejected**,
 because it would redefine I2/I5 and change the meaning of `pres` for every
 state, and `spec/VOCABULARY.md` treats a new state model as a new line.

 Consequences, recorded so they are not rediscovered:

 - **I2/I5 and the `C-ADD-CHECK` independence premise are unchanged.** Every existing
 fixture and every `OBL-*` statement stays valid.
 - **The `P-REBASE` data shape is admitted as constructor input**, not as an
 `P-REBASE` remains neither command nor quotient in the MVP
 ([`TERM_LANGUAGE.md`](TERM_LANGUAGE.md) §2, qualified 2026-10-05).
 - **The presentation-count dependence is not repaired — it is made explicit and
 carried.** The counts $m_X,m_Z$ were always functions of the chosen display,
 because the constructor counts displayed rows; (a) does not change that, it
 makes the constructor's dependence on its input presentation part of its
 signature. Any judgment transport over this constructor inherits it
 (`OBL-JUDGMENT-TRANSPORT`).
 - **The repair is not an admission.** Choosing it discharges no obligation.
 The CSS tensor product instance is admitted as `A-PRODUCT`, with output
 well-formedness proved
 ([`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.35). Gate 7
 ([`GATES.md`](GATES.md) §10, ratified 2026-11-26) keeps typed inputs as
 production arguments.
- **Claim status.** The distance-gain statement for this constructor is
 `proposed`, not `established`: no derivation for it exists in this repository,
 and agreement between prior art and a candidate rule is evidence that may
 falsify the rule, never confirmation (README, *Status*). The row-count
 arithmetic above is an arithmetic consequence of the source's two published
 count formulas, so it is checkable evidence about well-formedness — not a
 derivation of either repair.
- **Circuit layer.** Extraction schedules, gate orders, flag placement,
 fault-response certificates, and circuit distance have no field in
 $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$; those judgments are `not yet
 defined` here, not `unavailable`.
- **Admission status.** The CSS tensor product instance of this record has the
 production `product(e_A, e_B)` under the stable identifier `A-PRODUCT`
 (`OPERATIONAL_SEMANTICS.md` §2 card, §4.35), `transition-defined`; the
 related families `L-HGP` (canonical HGP amplifiers) and `A-DOUBLE`
 (duplication) are `transition-defined` too ([`CLAIMS.md`](CLAIMS.md),
 *Initial contract index*). Product structures other than the CSS tensor
 product have no production.
- **Exit-row effect.** None. Because no syntax production is affected, the syntax
 admitted by and its exit are unchanged.

## 2.14 Concatenation

| Field | Description |
| --- | --- |
| **Status** | Later extension |
| **Input** | An outer code and an inner code, or typed classical components for each CSS sector |
| **Output** | A CSS code with encoded blocks replacing outer coordinates |
| **Operation** | Substitute an inner encoded block for each outer coordinate and define the induced stabilizers |
| **Conditions** | Encoding maps, block interfaces, CSS compatibility, and independence claims must be explicit |
| **Parameter effects** | Constructor-specific; block lengths and logical dimensions usually multiply, while distance bounds require hypotheses |
| **Primitive / derived** | Lower-level constructor or derived composition |
| **Formalization status** | Expression production `concat(e_O, e_I; blocks)` admitted 2026-11-11 for CSS factors (`TERM_LANGUAGE.md` §2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.34), `transition-defined`; non-CSS inner inputs excluded |
| **Partial inverse** | Generally none |

**Refused input extension — non-CSS / symplectic inner inputs (decided
2026-11-25).** By dated maintainer decision (MathysRennela,
2026-11-25), finite symplectic inner-matrix inputs for `A-CONCAT` are
**refused**, and the **Input** row above reads onto `stdCSS` CSS states only.
Three qLDPC board entries concatenate a CSS outer with a non-CSS stabilizer
inner (`codes/512-54-24.json`, `codes/576-42-24.json`, `codes/672-28-30.json`,
added 2026-10-14; read at challenge commit `6e1e41be3`). Neither the inner
input nor the composite is representable in
$C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$: each of the three composites is
a non-CSS stabilizer code (`code_type: "stabilizer"`) whose stabilizer group is
not generated by its X-type and Z-type elements (corrected 2026-11-24;
recorded in a development note). Any CSS-composite guard refuses all three entries, and a CSS
composite forces a CSS group on every block, so without outer stabilizers
confined to a block the inner code is already CSS. Those instances sit below
the CSS layer and require a non-CSS stabilizer state sort, which the 2026-11-18
decision on issue #545 refused. This scope qualification stays inline so the
**Input** row is read onto CSS states only.

**Check-weight effect.** The **Parameter effects** row names block
lengths, logical dimensions, and distance hypotheses but not check weight.
Under the standard block lift — the inner checks on every block plus each outer
check lifted through chosen inner logical representatives — the lifted pieces
of one outer check occupy disjoint inner blocks, so the child's maximum check
weight is the larger of the inner check weight and (heaviest outer check
weight) × (heaviest chosen representative's weight). This is a description of
that lift, not a derived bound and not a price: the check-weight effect is
priced nowhere — the only `A-CONCAT` row in the carry table is the
tower-factorization **price provider**
([`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2a), which supplies
deletion/exposure prices from tower level data and says nothing about check
weight — and the constructor itself is admitted at `transition-defined` without
a check-weight rule ([`CLAIMS.md`](CLAIMS.md),
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.34). The
effect is not academic on the qLDPC board, whose cell index is locality class ×
check weight:
the three 2026-10-25 board entries (`codes/196-100-4.json`,
`codes/324-196-4.json`, `codes/400-256-4.json`) choose a sparse outer code for
exactly this product — `196-100-4` lifts weight-8 outer checks through
weight-3 representatives to max check weight 24, under the verifier's 32 cap.
For a weight-3 outer code such as `L-PHANTOM-OUTER` (§3.8a;
arXiv:2609.16542v1) concatenated with an `[[m, 1, D]]` inner CSS code having
logical $Z$-representative weight $\delta_Z$, this lift gives
$w \le \max\{w_{\mathrm{in}}, 3\delta_Z\}$ (since the phantom outer code has
$V_X = 0$, only the $Z$-check lift $3\delta_Z$ arises; for $D \ge 3$,
$\delta_Z \ge D \ge 3$ forces $w \ge 9$).

## 2.15 Quotient and subspace transformation

| Field | Description |
| --- | --- |
| **Status** | Later extension; CSS-preserving monomial-quotient `quotient(e; α)` admitted 2026-11-27 and self-zipping coequalizer `coequalize(e; f, g)` admitted 2026-12-03; general umbrella record scoped & closed |
| **Input** | Typed stabilizer spaces, subspaces, quotient maps, or chain-complex data |
| **Output** | A CSS code represented by the resulting quotient or subspace structure |
| **Operation** | Restrict, quotient, identify, or extend stabilizer data under a specified linear map |
| **Conditions** | The map must preserve or explicitly account for CSS orthogonality, qubit support, and independence |
| **Parameter effects** | Depends on ranks and kernels; no generic distance rule (general case or `coequalize(e; f, g)`). Candidate 1-complex bound for the self-zipping (co-equalizer) instance: $d(Q)\ge \min(d(A),\Delta(f,g))$, where $\Delta$ is the homological separation metric (min weight of a chain with nonzero zipped boundary). Applies to twist-defect / folding constructions (Bombin 2010; planar-to-toric folding) at the 1-complex level; kept as a candidate with no conditional cell admitted until a §4 derivation from consumer-checked inputs lands. 2-complex case abandoned (same 2-cell re-exposure obstruction as other identifying compositions). |
| **Primitive / derived** | Algebraic constructor |
| **Formalization status** | Two expression productions admitted at `transition-defined`: `quotient(e; α)` (2026-11-27: free permutation action of a finite group on the namespace with both row spaces $G$-invariant; `OPERATIONAL_SEMANTICS.md` §2 card, §4.58) and `coequalize(e; f, g)` (2026-12-03: self-zipping coequalizer given by pairs $(q_1, q_2) \in Q \times Q$ whose projected rows commute; `OPERATIONAL_SEMANTICS.md` §2 card, §4.62). General record scoped & closed as an umbrella over these concrete CSS instances (plus `A-PULLBACK`/`A-PUSHOUT` and deferred `X-DRESSED-QUOTIENT`) |
| **Partial inverse** | Only with retained kernel, quotient, and embedding data |

“Take a subspace” is not a sufficient operation description. The map and the induced CSS structure must be typed.

**Candidate specialization (recorded 2026-11-09, prior art Hsin arXiv 2611.09538v1).**
The *monomial quotient* — a parent Pauli stabilizer code folded by a free
monomial-Clifford action (qudit permutation + single-qudit Clifford) with orbit
representatives — is a specialization of this record, not a new primitive: same
state update (restrict/identify stabilizer data under a specified map). It earns
a record of its own under §3.8 via a distinct parameter theorem (transfer
theorem: logical qudits, logical operators and distance bounds from the parent,
with a Tate cohomology group counting the new logicals) and a precisely typed
quotient mechanism (free action; consistency condition that a nontrivial
Clifford on a fixed point is inconsistent; representatives up to local Clifford
equivalence). CSS-preserving instance only (permutation actions, or
sector-preserving single-qudit Cliffords); the duality-quotient instance, in
which letters change (the paper's five-qubit example), is the sector-swap case
of `E-LOCAL-HADAMARD` (§2.12) and, when it leaves the CSS model, the
extended-state layer. The dressed-quotient variant (higher-form / cup-polynomial
backgrounds producing commuting-projector codes) is the separate candidate
`X-DRESSED-QUOTIENT` (§4.5), not a specialization of this record. Placement
and admission criteria: `ROADMAP.md` (*Candidate specialization recorded
from prior art*, 2026-11-09) and `PRIOR_ART.md`. Neither is an MVP
transformation.

**Disposition (2026-11-10).** The monomial-quotient
specialization above was admitted as a specialization record under this
operation (§2.15), CSS-preserving instance only, with the transfer theorem as
its conditional price/property cell. Admission of the specialization record
still required `A-QUOTIENT` itself to be admitted; the disposition did not by
itself add a grammar production or advance a ladder rung. *(Superseded
2026-11-27: the CSS-preserving instance is the admitted production
`quotient(e; α)` at `transition-defined`.)*

**Specialization row (v0.3.0).** Under §3.8 the monomial quotient
is a specialization of this record, not a new primitive and not a new state
update: it shares `A-QUOTIENT`'s restrict/identify update (and single-code
set-level coequalizers / self-zipping also fold here per the 2026-11-18
disposition). Its row:

| Field | Monomial-quotient specialization |
| --- | --- |
| Input | A CSS parent code $C$ (general Pauli stabilizer parents belong to the deferred extended-state layer §4) plus a free monomial-Clifford action $(G, \{c_g\})$: a finite group $G$ acting freely on the qubits/qudits by permutations composed with single-qudit Cliffords, with chosen orbit representatives |
| State update | $\pi(S)$: identify stabilizer data under the group-equivariant quotient map $\pi$ sending each qudit $q = h r$ to representative $r$ conjugated by $c_h^{-1}$ (quotient, not the deck-invariant subspace) — the same restrict/identify update as `A-QUOTIENT` and the balanced product |
| CSS-preserving instance | Pure qudit-permutation actions ($c_g = I$), or monomial-Clifford actions whose single-qudit Cliffords $c_g$ are **sector-preserving** (each $c_g$ maps pure-$X$ operators to pure-$X$ operators and pure-$Z$ operators to pure-$Z$ operators; on qubits, modulo phase this requires trivial sector exchange, i.e. $\{I, X, Y, Z\}$). **Applicability constraint:** any instance in which some $c_g$ swaps $X \leftrightarrow Z$ (Hadamard-type) or mixes $X$ and $Z$ (e.g. phase-type $X \mapsto Y$) is **not** CSS-preserving and is outside this specialization (checked by `machine/quotient_specialization.py`, the applicability check of the admitted production `quotient(e; α)` since 2026-11-27, and transcribed in `machine/consumer.json`) |
| Duality-quotient instance routing | Sector-swapping Cliffords (Hadamard-type, e.g. the paper's five-qubit example) and sector-mixing Cliffords are **not** instances of this CSS-preserving row: a global CSS sector swap routes to `E-LOCAL-HADAMARD` (§2.12, $T = Q$), and any quotient leaving the ordinary-CSS model routes to the general-stabilizer layer (§4, cf. `X-LOCAL-CLIFFORD` §4.4 / `X-SYMPLECTIC-HALVE` §4.3), which admits no quotient: line `stdStab-1` has only the two symplectic moves |
| Consistency condition | The action must be free: a nontrivial Clifford on a fixed point is inconsistent, and non-free actions violate quotient consistency |
| Local Clifford equivalence | A different choice of orbit representatives changes $\pi$ by single-qudit Cliffords; the quotient is defined up to local Clifford equivalence (sector-preserving local equivalence within this specialization) |
| Parameter theorem (conditional cell) | Transfer theorem (arXiv 2611.09538v1 §3.3): logical qudits, logical operators descending from the parent with new logicals counted by Tate cohomology, and conditional distance bounds from the parent's bounds. Recorded as a conditional cell in `JUDGMENT_LAYER.md` §2i |
| Distance | No generic distance rule; supplied bounds and validated witnesses only, subject to the priced-hypothesis boundary (`JUDGMENT_LAYER.md` §2b, §2c, §2i) |

**Specialization record: divisor-period quotient of a quasi-cyclic lift.** A lift of period $P$ may be quotiented to period $p$ when $p \mid P$: the kernel subgroup $p\mathbb{Z}_P \cong \mathbb{Z}_{P/p}$ acts freely by cyclic translation on every block, and shift reduction $\mathbb{Z}_P \to \mathbb{Z}_p$ is the resulting quotient map. This is an instance of the admitted free-permutation-action production `quotient(e; α)` with that translation action and the existing invariance premises of this section; it adds no production or state update. The card's projection $\pi_*$ builds each projected check over $\mathbb{F}_2$ as a symmetric difference, so entries that collide cancel in pairs. This records the constructor-side condition and assembly convention observed in the [2026-12-01 capped-quotient fieldnote](https://github.com/unitaryfoundation/qldpc-challenge/blob/680e219a78e16274f91d0232f56a21ed75be787d/fieldnotes/2026-12-01-qldpc-p32-distance-cap-truncated-quotients.md); the fieldnote's finite cases are empirical evidence, not a proof of an additional cell. No distance bound is added: the admitted quotient keeps the existing distance treatment in `JUDGMENT_LAYER.md` §2i.

## 2.16 Duplication ("double it") construction

| Field | Description |
| --- | --- |
| **Status** | Later extension |
| **Input** | A CSS code plus typed duplication data: a wiring/identification map on two copies of the qubit namespace, and for conjugate-copy variants a sector-duality choice |
| **Output** | A CSS code on $2n$ qubits |
| **Operation** | Form two copies of the namespace and impose the specified wiring on their stabilizer row spaces, yielding a code whose qubit count is twice the input's |
| **Conditions** | The wiring data must be explicit and typed; the resulting rows must be independent and $X \perp Z$. The duplication data is part of the constructor type, not implicit layout |
| **Parameter effects** | $n' = 2n$; $k$ and both distances are constructor-specific — no generic distance rule |
| **Primitive / derived** | Candidate primitive; whether it factors through `A-CONCAT` (with a fixed two-qubit inner code), through a cover/lift constructor, or requires `E-LOCAL-HADAMARD` for conjugate-copy variants is an open question, to be settled by the §3.8 criteria |
| **Formalization status** | Expression production `double(e; wiring[, conjugate])` admitted 2026-11-11 (`TERM_LANGUAGE.md` §2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.35), `transition-defined`: the two-sheet cover of the displayed incidences, with a commutation premise; the factorization question in the row above stays open |
| **Partial inverse** | Generally none; a projection recovering one copy requires retained wiring data |

A family name alone is not an operation (§3.8), so this record deliberately states the *shape* — a unary code-to-code constructor with $n' = 2n$ — and leaves the mechanism open. Parametric family-level doubling frameworks exist in the prior art (QECLean's BB doubling framework, cover-transfer and deck-homotopy; PRIOR_ART.md §5) and must be represented as parameterizations or factorizations of this record rather than as unrelated primitives.

Toward the open factorization question: the qLDPC challenge kit's
`research/kit/doubling.py` implements the **free-$\mathbb{Z}_2$ BB cover**, a
base BB code on $\mathbb{Z}_l \times \mathbb{Z}_m$ lifted to
$\mathbb{Z}_{2l} \times \mathbb{Z}_m$ at the same polynomial supports (read
at challenge commit `d5a2a7406f92841ae1129c7db228c4d6eac35892`). The cover is
`L-GROUP-ALGEBRA` evaluated on the larger group, and for a base with $k \ge 1$
it is not an evaluation of this record: the base's natural rows are then
dependent, and the cover carries lifts of rows that the double of the display
omits (`OPERATIONAL_SEMANTICS.md` §4.35, §4.60). Its parameter conditions are
therefore recorded under `L-GROUP-ALGEBRA` (§3.8a, *Specialization note:
group covers*), and stated here because they bear on the `n' = 2n` shape:

- *$k$-preservation.* $k(\text{cover}) \ge k(\text{base})$, with equality
  exactly when $1 + x^l$ lies in the ideal $(A, B)$ of
  $\mathbb{F}_2[x, y] / (x^{2l} - 1, y^m - 1)$; evidence status `proved`
  (hand derivation, `OPERATIONAL_SEMANTICS.md` §4.60, Proposition 1). The
  condition is not automatic: the $[[108, 8, 10]]$ base on
  $\mathbb{Z}_9 \times \mathbb{Z}_6$ has a cover with $k = 12$, reproduced in
  `machine/experiments/group_cover_k.py`.
- *$d$-doubling template.* The qec-lab template that the kit ports states
  $d(\text{cover}) = 2\,d(\text{base})$ under $k$-preservation together with
  floor conditions on the base, and describes them only informally ("the
  polynomials must mix the two directions enough that the minimal logicals
  genuinely use the doubled direction"). This repository has no typed
  statement of those conditions, so the template is `not yet defined`. The
  challenge's screen (`fieldnotes/2026-09-24-bb-doubling-screen.md`) is
  evidence that $k$-preservation alone does not give it: 472 of 1,375
  $k$-preserving random covers reached a witnessed ratio of at least $1.8$,
  and the cover of the $[[144, 12, 12]]$ base kept $k = 12$ with a witnessed
  $d \le 12$. Those distance readings are the challenge's, not reproduced
  here.

The odd-cover ladder is the same mechanism with an odd kernel. Its covers keep
$k$ exactly when no new common zero appears (§4.60, Proposition 2, for odd
grids), as for the $[[90, 8, 10]]$ base at $s = 3$; they do not keep $k$ in
general.

## 2.17 Pullback / fiber product

| Field | Description |
| --- | --- |
| **Status** | Admitted typed expression constructor (`transition-defined`, 2026-11-19) |
| **Input** | Three well-formed CSS codes $C_1, C_2, I$ and two CSS code morphisms $\phi_1 : Q_1 \to Q_I$, $\phi_2 : Q_2 \to Q_I$ |
| **Output** | A CSS code on the fiber product $Q_1 \times_{Q_I} Q_2$ |
| **Operation** | Form the fiber-product qubit set $Q_1 \times_{Q_I} Q_2$, pull back the displayed rows of $C_1$ and $C_2$ along the projections $\pi_1, \pi_2$, and retain an independent display with canonically minted identifiers |
| **Conditions** | $\phi_1$ and $\phi_2$ are CSS code morphisms into $I$ (pushforwards of displayed rows lie in the corresponding sector span of $I$), and the pulled-back $X$ and $Z$ natural rows have pairwise even overlap |
| **Parameter effects** | $n = |Q_1 \times_{Q_I} Q_2|$, $k$ by rank bookkeeping over the retained display; no automatic distance cell (the naive bound $d(A \times_C B) \ge \min(d_A, d_B)$ is `false`) |
| **Primitive / derived** | Algebraic code-level constructor (includes set-level equalizers) |
| **Formalization status** | Expression production `pullback(e₁, e₂, e_I; φ₁, φ₂)` admitted 2026-11-19 (`TERM_LANGUAGE.md` §1–§2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.43), `transition-defined` |
| **Partial inverse** | Generally none |

## 2.18 Pushout / amalgamated sum

| Field | Description |
| --- | --- |
| **Status** | Admitted typed expression constructor (`transition-defined`, 2026-11-19) |
| **Input** | Three well-formed CSS codes $C_1, C_2, S$ and two CSS code morphisms $\psi_1 : Q_S \to Q_1$, $\psi_2 : Q_S \to Q_2$ |
| **Output** | A CSS code on the amalgamated qubit set $Q_1 \sqcup_{Q_S} Q_2$ |
| **Operation** | Quotient $Q_1 \sqcup Q_2$ by $\psi_1(s) \sim \psi_2(s)$ for $s \in Q_S$, push forward the displayed rows of $C_1$ and $C_2$ modulo 2, and retain an independent display with canonically minted identifiers |
| **Conditions** | $\psi_1$ and $\psi_2$ are CSS code morphisms from $S$, and the pushed-forward $X$ and $Z$ natural rows have pairwise even overlap |
| **Parameter effects** | $n = |Q_1 \sqcup_{Q_S} Q_2|$, $k$ by rank bookkeeping over the retained display; no automatic distance cell (general pushouts with $S \neq 0$ can drop distance) |
| **Primitive / derived** | Algebraic code-level constructor (includes two-code set-level coequalizers) |
| **Formalization status** | Expression production `pushout(e₁, e₂, e_S; ψ₁, ψ₂)` admitted 2026-11-19 (`TERM_LANGUAGE.md` §1–§2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.43), `transition-defined` |
| **Partial inverse** | Generally none |

## 2.19 Translation-invariant decoupling (`E-DECOUPLE`)

| Field | Description |
| --- | --- |
| **Status** | Admitted conditional extension (2026-11-27, maintainer decision) |
| **Input** | A presented CSS state $C$ read on a finite torus: periods $L$, $q$ sites per cell (with $|Q| = q\,|G|$), ancilla sectors $A$, a circuit $\gamma$ of translation-invariant SUM and SWAP gates, and target matrices $T_X$, $T_Z$ over $\mathbb{F}_2[G]$ |
| **Output** | A presented CSS state on $Q \cup \Delta$ whose row spaces are those of the target display |
| **Operation** | Extend by one single-qubit ancilla row per ancilla site and cell, then apply the column map $U_\gamma$ of the circuit; accept only when the image spans the target display in each sector |
| **Conditions** | Typed torus input (malformed otherwise); $|Q| = q\,|G|$, the factorization's premises, and the span certificate (inapplicable otherwise) |
| **Parameter effects** | $n' = n + |A|\,|G|$, $k' = k$ (exact); $d_\sigma$ in the window $[\lceil d_\sigma/\rho_\sigma^-\rceil, \rho_\sigma d_\sigma]$ with norms computed from $U_\gamma$; $w$, Tanner components recomputed; $r$ under a layout supplied on $Q \cup \Delta$ |
| **Primitive / derived** | Derived command over `E-EXTEND`, `C-COLUMN-CNOT`, and `C-SEQUENCE`, with a certificate premise |
| **Formalization status** | Command production `decouple(L; q; A; γ; T_X, T_Z)` admitted 2026-11-27 (`TERM_LANGUAGE.md` §1–§2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.57; `JUDGMENT_LAYER.md` §2m), `transition-defined`. Mechanized: `Command.decouple`, `eval_decouple_n`, `eval_decouple_k` (`lean/CodeCalculus/ExpandedSoundness.lean`) |
| **Partial inverse** | The reversed circuit undoes the column map, and `E-PUNCTURE` of the ancillas after it undoes the extension; neither is packaged as a production |

Source: He, Wang, Song, Gu, *Toric codes all the way down*, arXiv 2610.40592,
read through [`DECOUPLING_CONSTRUCTOR.md`](../design/DECOUPLING_CONSTRUCTOR.md).
The record admits the certificate-checked relation that note recommends, not a
constructor that runs the source's algorithm. The source's criterion, that
translations act trivially and the gluing vanishes, is its account of *when* a
certificate exists. It is not an input, and nothing here checks it.

---

# 3. Lower-level CSS constructors

These operations do not primarily transform an existing CSS code. They form one from lower-level ingredients. They are therefore a later layer of the calculus, even when they are called products or compositions in the literature.

## 3.1 CSS code from nested classical codes

| Field | Description |
| --- | --- |
| **Status** | Later constructor |
| **Input** | Classical linear spaces or parity-check matrices satisfying the relevant nesting/orthogonality relation |
| **Output** | A CSS code $(X,Z)$ |
| **Operation** | Set one stabilizer space from one classical component and the other from a compatible orthogonal component |
| **Conditions** | The resulting $X$ and $Z$ spaces must be orthogonal and the chosen presentation must be defined |
| **Parameter effects** | $n$ and $k$ follow from the classical dimensions; distances require separate classical-code hypotheses |
| **Primitive / derived** | Lower-level constructor |
| **Formalization status** | Expression production `nested(H_X, H_Z)` admitted 2026-11-13 (`TERM_LANGUAGE.md` §2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.36), `transition-defined`, for two parity-check matrices with the nesting as an applicability premise; an instance of the `L-TANNER` production (§4.36) |
| **Partial inverse** | Recovering the classical ingredients is non-unique |

Self-orthogonal Steane-, Hamming-, or Reed–Muller-derived CSS codes belong here. They are not necessarily compositions of two independently supplied quantum codes.

## 3.2 Hypergraph product

| Field | Description |
| --- | --- |
| **Status** | Later constructor |
| **Input** | Two typed classical codes or parity-check complexes |
| **Output** | A CSS code from their homological product |
| **Operation** | Combine the two input complexes into product X- and Z-check maps |
| **Conditions** | Matrix dimensions, tensor-factor ordering, and the product differential must be explicit |
| **Parameter effects** | For $H_i \in \mathbb{F}_2^{m_i \times n_i}$ in the standard parity-check convention, the usual qubit count is $n_1n_2+m_1m_2$; other conventions must state their object ordering |
| **Primitive / derived** | Lower-level constructor |
| **Formalization status** | Expression production `hgp(H₁, H₂)` admitted 2026-11-11 (`TERM_LANGUAGE.md` §2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.34), `transition-defined`; $n = n_1 n_2 + m_1 m_2$ and $k = k_1 k_2 + k_1^{T} k_2^{T}$ derived |
| **Partial inverse** | Generally none |

HGP is a genuine construction, but it should not be conflated with an operation that combines two already-formed CSS states unless the calculus defines that typed interface.

## 3.3 Lifted product

| Field | Description |
| --- | --- |
| **Status** | Later constructor |
| **Input** | Base matrices or chain maps over a specified group algebra or lift algebra |
| **Output** | A CSS code whose block maps are lifted from the base data |
| **Operation** | Replace scalar entries by algebra elements or permutation-like blocks and apply a typed product construction |
| **Conditions** | The coefficient algebra, involution/transpose convention, lift action, and orthogonality proof must be specified |
| **Parameter effects** | Depend on base dimensions and lift size; degree and rank bounds require constructor-specific hypotheses |
| **Primitive / derived** | Lower-level constructor |
| **Formalization status** | Expression production `lift_G(A, B)` admitted 2026-11-11 for finite abelian groups (`TERM_LANGUAGE.md` §2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.34) and generalized 2026-11-22 to finite nonabelian groups via explicit multiplication-table or permutation-generator presentations with commuting left/right regular representations $L(x), R(y)$ and antipode involution $g \mapsto g^{-1}$ (§4.44), `transition-defined`; optional subgroup argument for the coset lift (non-normal $H \le G$, $B$ over $\mathbb{F}_2[N_G(H)]$) admitted 2026-11-26 (§4.49) |
| **Partial inverse** | Generally none |

Normal-subgroup lifts are specializations of this layer, not automatically a new primitive.

## 3.4 Balanced product

| Field | Description |
| --- | --- |
| **Status** | Later constructor |
| **Input** | Typed complexes or lifted factors with a shared group action |
| **Output** | A quotient/product CSS code |
| **Operation** | Form a product and quotient redundant copies using the specified shared action |
| **Conditions** | The group action, quotient relation, and induced check maps must be explicit |
| **Parameter effects** | Typically differs from an unconstrained lifted product because the quotient changes qubit and check counts |
| **Primitive / derived** | Lower-level constructor |
| **Formalization status** | Expression production `balanced_G(H₁, α₁; H₂, α₂)` admitted 2026-11-11 for finite abelian groups acting by permutations (`TERM_LANGUAGE.md` §2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.35) and generalized 2026-11-22 to finite nonabelian groups with explicit right action $\alpha_1$ on $H_1$ and left action $\alpha_2$ on $H_2$ (§4.44), `transition-defined` |
| **Partial inverse** | Generally none |

## 3.5 Group-algebra and two-block constructions

| Field | Description |
| --- | --- |
| **Status** | Later constructor |
| **Input** | Algebra elements and a specified regular or coset representation |
| **Output** | A two-block CSS code |
| **Operation** | Build paired X/Z block matrices from left/right multiplication, with the required algebra involution |
| **Conditions** | The exact representation convention must prove $H_XH_Z^T=0$; nonabelian transpose/inversion conventions cannot remain implicit |
| **Parameter effects** | Block length, check degree, and rank depend on the algebra and representation |
| **Primitive / derived** | Lower-level constructor |
| **Formalization status** | Expression production `twoblock_G(a, b)` admitted 2026-11-11 for finite abelian groups (`TERM_LANGUAGE.md` §2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.34) and generalized 2026-11-22 to finite nonabelian groups with $H_X = [L(a) \mid R(b)]$, $H_Z = [R(b^*) \mid L(a^*)]$, and $k = 2|G| - \mathrm{rank}[L(a) \mid R(b)] - \mathrm{rank}[L(b) \mid R(a)]$ (reducing to $2(|G| - \mathrm{rank}[L(a) \mid L(b)])$ when $G$ is abelian; §4.44), `transition-defined` |
| **Partial inverse** | Generally none |

Generalized bicycle, bivariate bicycle, multivariate bicycle, quadricycle, and related group-action families should normally be recorded as specializations or parameterizations of this constructor rather than unrelated primitives. See also §3.8a (*Presentation note: ring-unit multiplication of two-block check polynomials*) for replacing $(a, b)$ by $(u\cdot a, w\cdot b)$ with units $u, w \in \mathbb{F}_2[G]^\times$ over abelian $G$: when $w = u^{-1}$ this agrees with `C-COLUMN-CNOT` for $U = \mathrm{diag}(L(u)^{-1}, L(u))$, whereas for $u w \neq 1$ it is a constructor-input presentation move not realized by that diagonal $U$.

## 3.6 Local code on a graph / quantum Tanner construction

| Field | Description |
| --- | --- |
| **Status** | Later constructor |
| **Input** | Local classical or CSS codes and a typed graph or group action |
| **Output** | A global CSS code assembled from local constraints |
| **Operation** | Place local code data on graph vertices, edges, or bipartition classes and combine the induced checks |
| **Conditions** | Incidence maps, local-to-global embeddings, and cross-partition commutation must be explicit |
| **Parameter effects** | Depend on graph size, local dimensions, expansion, and boundary conventions |
| **Primitive / derived** | Lower-level constructor |
| **Formalization status** | Expression production `tanner(n; Λ_X, Λ_Z; ι_X, ι_Z)` admitted 2026-11-11 (`TERM_LANGUAGE.md` §2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.35), `transition-defined`, with cross-partition commutation as an applicability premise; one local code per vertex class |
| **Partial inverse** | Generally none |

A Tanner construction is a code constructor even when it is described informally as composing local codes.

## 3.7 Tile or cellulation construction

| Field | Description |
| --- | --- |
| **Status** | Later constructor |
| **Input** | A set of typed local tiles, boundary rules, and a cellulation or assembly pattern |
| **Output** | A global CSS code on the assembled qubits and checks |
| **Operation** | Identify tile boundaries and combine local stabilizer patterns into global checks |
| **Conditions** | Boundary identifications, retained/removed checks, and interface orthogonality must be specified |
| **Parameter effects** | Depend on tile count, boundary type, identifications, and local rank relations |
| **Primitive / derived** | Lower-level geometric constructor |
| **Formalization status** | Expression production `tile(tiles; placements; boundary rules)` admitted 2026-11-11 (`TERM_LANGUAGE.md` §2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.35), `transition-defined`, with interface orthogonality as an applicability premise |
| **Partial inverse** | Splitting the assembly, only with tile and boundary provenance |

“Packing” is not enough to make this a code construction. The tile assembly must change or define the global stabilizer code.

## 3.7a Empty code (nullary base constructor)

| Field | Description |
| --- | --- |
| **Status** | Admitted nullary base constructor (`transition-defined`, 2026-11-19) |
| **Input** | None (`()`) |
| **Output** | The empty CSS code ($Q = \varnothing$, empty display, empty `used`) |
| **Operation** | Construct the trivial 0-qubit CSS state |
| **Conditions** | None (vacuously well-formed) |
| **Parameter effects** | $n = 0$, $k = 0$, $w = 0$, $\kappa = 0$, $r = 0$; semantic $d_X = d_Z = d = +\infty$ (ledger starts at $[0, +\infty)$ per `JUDGMENT_LAYER.md` §2g) |
| **Primitive / derived** | Nullary base expression constructor |
| **Formalization status** | Expression production `empty` admitted 2026-11-19 (`TERM_LANGUAGE.md` §1–§2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.43), `transition-defined` |
| **Partial inverse** | Not applicable |

## 3.7b Free code (qubit-set base constructor)

| Field | Description |
| --- | --- |
| **Status** | Admitted base constructor (`transition-defined`, 2026-11-19) |
| **Input** | A finite set $Q \subset \mathbb{N}$ of distinct nonnegative qubit labels |
| **Output** | The CSS code on $Q$ with an empty display and empty `used` |
| **Operation** | Construct the check-free CSS state on $Q$ (`free(∅) ≡ empty`) |
| **Conditions** | $Q$ is a finite set of distinct nonnegative integers |
| **Parameter effects** | $n = |Q|$, $k = |Q|$, $w = 0$, $\kappa = |Q|$, $r = 0$; semantic $d_X = d_Z = d = 1$ for $Q \neq \varnothing$ and $+\infty$ for $Q = \varnothing$ (ledger starts at $[0, +\infty)$ per `JUDGMENT_LAYER.md` §2g) |
| **Primitive / derived** | Base expression constructor (unary in `QubitSet`, 0-ary in input `CSSCode`s) |
| **Formalization status** | Expression production `free(Q)` admitted 2026-11-19 (`TERM_LANGUAGE.md` §1–§2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.43), `transition-defined` |
| **Partial inverse** | Not applicable |

## 3.7c Pair-partition relative-permutation constructor (`L-PAIR-PARTITION`)

| Field | Description |
| --- | --- |
| **Status** | Admitted lower-level constructor (`transition-defined`, 2026-11-22) |
| **Input** | Lift size $p \ge 1$ and paired block matrices $B_X \in (\mathbb{Z}_p^\times \times \mathbb{Z}_p)^{J_X \times L}$ and $B_Z \in (\mathbb{Z}_p^\times \times \mathbb{Z}_p)^{J_Z \times L}$ ($L \ge 2$ even) of relative permutation / affine maps over $\mathbb{Z}_p$ (CPM-PP with unit slope $a = 1$, or APM-PP with general unit slopes $\gcd(a, p) = 1$) |
| **Output** | A CSS code state on $n = L \cdot p$ qubits ($p$ lift qubits per block column) |
| **Operation** | Assemble the $X$ and $Z$ block parity-check matrices from the $p \times p$ affine permutation blocks $A(a, b)$ ($v \equiv a u + b \pmod p$) and retain an independent display with canonically minted identifiers |
| **Conditions** | Even block-column count $L \ge 2$, unit slopes $\gcd(a, p) = 1$, and for each block-row pair $(r, s)$ a pair partition of $\{0, \dots, L - 1\}$ into $L/2$ column pairs with matching relative affine maps $A(a^X_{r, c}, b^X_{r, c})\, A(a^Z_{s, c}, b^Z_{s, c})^T$ so that $H_X H_Z^T = 0$ over $\mathbb{F}_2$ (Okada–Kasai, arXiv:2607.14091v4 Thm 4) |
| **Parameter effects** | $n = L \cdot p$ exact, $k = L \cdot p - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z)$ by rank bookkeeping over the retained display; distance hypotheses remain conditional (for CPM-PP, the structural factorial ceiling $d \le (J+1)!$ of Thm 3 is an external bound a consumer may cite, while APM-PP escapes that ceiling; ledger starts at $[0, +\infty)$ per `JUDGMENT_LAYER.md` §2g) |
| **Primitive / derived** | Lower-level expression constructor |
| **Formalization status** | Expression production `pair_partition(p; B_X, B_Z)` admitted 2026-11-22 (`TERM_LANGUAGE.md` §1–§2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.46), `transition-defined`, mechanized in `machine/constructors.py` and `lean/CodeCalculus/` (`Term.lean`, `Constructors.lean`, `Eval.lean`, `ConstructorAssembly.lean`, `ConstructorInstances.lean`) |
| **Partial inverse** | None in general |

## 3.7d Sheaf / cohomological code constructor (`L-SHEAF`)

| Field | Description |
| --- | --- |
| **Status** | Admitted lower-level constructor (`transition-defined`, 2026-11-27) |
| **Input** | A finite cell complex $X$ given by its cells (each with a dimension) and its codimension-1 face relations $\sigma < \tau$; a cellular sheaf $F$ of $\mathbb{F}_2$-vector spaces on it, given by stalks $F(c) = \mathbb{F}_2^{s_c}$ and restriction maps $F_{\sigma \to \tau}$; a cohomological degree $i \ge 0$ |
| **Output** | A CSS code state on $n = \dim C^i(X; F)$ qubits |
| **Operation** | Assemble the coboundaries $\delta^{i-1}$ and $\delta^i$ of the cochain complex $C^d = \bigoplus_{\dim c = d} F(c)$ and take $H_X = (\delta^{i-1})^T$, $H_Z = \delta^i$ (the toric convention for the constant sheaf on a surface in degree 1); retain an independent display with canonically minted identifiers |
| **Conditions** | Restriction maps of shape $s_\tau \times s_\sigma$ between cells one dimension apart; the cochain condition $\delta^i \delta^{i-1} = 0$ over $\mathbb{F}_2$, which is $H_X H_Z^T = 0$, checked on the input (functoriality on a regular cell complex implies it, but is not assumed) |
| **Parameter effects** | $n = \dim C^i$ exact; $k = \dim H^i(X; F)$ by rank bookkeeping over the retained display; no automatic distance cell (ledger starts at $[0, +\infty)$ per `JUDGMENT_LAYER.md` §2g; systolic or expansion bounds enter only as supplied priced hypotheses) |
| **Primitive / derived** | Lower-level expression constructor. Every evaluation agrees row for row with `L-NESTED-CSS` on the two coboundary matrices when both are nonempty; the constructor adds the input type and the reading $k = \dim H^i$ |
| **Formalization status** | Expression production `sheaf(X, F; i)` admitted 2026-11-27 (`TERM_LANGUAGE.md` §1–§2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.54), `transition-defined`, mechanized in `machine/constructors.py` (`sheaf_code`) and `lean/CodeCalculus/` (`Term.lean`, `Constructors.lean`, `Eval.lean`, `ConstructorAssembly.lean`, `ExpandedSoundness.lean`, `ConstructorInstances.lean`) |
| **Partial inverse** | None in general |

---

## 3.7e Clifford-image constructor (`L-CLIFFORD-IMAGE`)

| Field | Description |
| --- | --- |
| **Status** | Admitted lower-level constructor (`transition-defined`, 2026-11-27, option 2) |
| **Input** | A stabilizer code on $n$ qubits given by Pauli generators $S$ with signs omitted; a block size $b \ge 1$ with $b \mid n$; and $n/b$ declared symplectic $2b \times 2b$ binary block Cliffords $U$ acting on the block coordinates $(x_{\mathrm{blk}}, z_{\mathrm{blk}})$ |
| **Output** | A CSS code state on $n$ qubits: the $X$-parts of the image generators $US$ as $H_X$, their $Z$-parts as $H_Z$ |
| **Operation** | Conjugate each generator blockwise, $g' = Ug$; take the natural rows $x(g')$ and $z(g')$; retain an independent display with canonically minted identifiers |
| **Conditions** | Typed blocks (symplectic, $b \mid n$); the image splits into pure-$X$ and pure-$Z$ stabilizers, each pure part $(x(g'), 0)$ and $(0, z(g'))$ lying in the span of the image generators, so that the image group is CSS; the natural rows commute, which is the commutation of the image (checked on the input and the output) |
| **Parameter effects** | $n$ preserved; $k = n - \mathrm{rank}\,S$ by Clifford invariance (`OPERATIONAL_SEMANTICS.md` §4.55). No Pauli-distance formula is attached. For $b = 1$ the Pauli distance is preserved, since single-qubit Cliffords preserve Pauli weight; for $b > 1$ the bounds of §4.4 hold conditionally on the Clifford type. Neither is computed |
| **Primitive / derived** | Lower-level expression constructor of the CSS model. The input type is a stabilizer code and the output a CSS code; every output is the `L-NESTED-CSS` state of its two natural check matrices. This is the CSS-image direction the Clifford-image provenance records (§4.4); it is not a transport of states, so `X-LOCAL-CLIFFORD` stays deferred |
| **Formalization status** | Expression production `clifford(n; b; U; S)` admitted 2026-11-27 (`TERM_LANGUAGE.md` §1–§2; `OPERATIONAL_SEMANTICS.md` §2 card, §4.55), `transition-defined`; mechanized in `machine/constructors.py` (`clifford_image_code`) and `lean/CodeCalculus/` (`Term.lean`, `Constructors.lean`, `Eval.lean`, `ConstructorAssembly.lean`, `ConstructorInstances.lean`) |
| **Partial inverse** | None in general |

---

## 3.8 Named specializations and new families

Pair-partition CPM, GALA, Cornucopia, and related named constructions should initially be represented as specializations of more general typed constructors when possible.

**Note.** arXiv 2607.14091v4 §VII supports this reading from within
the family itself: its APM-PP extension (Thm 4) pairs equal *relative affine
maps* where the CPM construction pairs equal differences, so the general
typed constructor is `L-PAIR-PARTITION` ("pair-partition over relative
permutation maps," §3.7c, admitted 2026-11-22), with CPM-PP and APM-PP as
specializations sharing one CSS-orthogonality proof shape. See PRIOR_ART.md §1
(Okada–Kasai v4 specifics).

A named family deserves its own operation only when it has at least one of the following:

- a distinct input type;
- a distinct state update;
- a distinct CSS-orthogonality proof;
- a distinct parameter theorem;
- a genuinely different quotient, action, or boundary mechanism.

A family name, repository tag, or paper citation alone is not an operation. In
particular, a logical gate on a code (such as a commuting Pauli-rotation family
checked for codespace preservation, [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md)
§2h) leaves $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$ unchanged
and has no state update, so **no operation identifier is minted for a logical
gate**; its codespace-preservation, frame-reading, and weight-floor judgments belong to the
judgment layer. Likewise, the *family-level* transport statement under the
one-shot hollowed-tensor level map ([`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2j) — the tower-level threshold and amplification claim — is a
conditional rule over QLDPC code families rather than a single-state operation on
$C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$, so **no taxonomy operation
identifier is minted** for that family-level rule. (The single-code map
$\bar\Gamma(C)$ itself is constructor-candidate material and is not evaluated
by any calculus term in this release; identifier allocation for it is left for
later work.)

---

**Specialization record (rung 3, transition-defined) — `PP-SCALE` (explicit extension of a pair-partition code).** Source: Kasai, *Increasing Quantum LDPC Code Distance through Explicit Extensions*, arXiv submit/8406448 (2026-11-21), read 2026-11-22. This is a specialization of the general *pair equal relative permutation maps* constructor (PRIOR_ART.md §1, Okada–Kasai v4 Thm 4), not a new primitive; it earns a record under §3.8 on four of the five criteria:

- **Distinct input type.** A PP-presented CSS code `C₀` (equivalently a typed PP-parameter bundle `B = (M, Q, (e_j), λ, θ, conventions)` output by the extraction meta-procedure) plus a target size `P ≥ 2`. The bundle is constructor-side data, not part of `C = (Q, X, Z, pres, used)`.
- **Distinct state update.** Construction of a *new* CSS state on `L·P` qubits: `Q'` a fresh namespace `{0, ..., L·P - 1}`, `X'/Z'` the rows assembled from `A(a,b)` blocks per (1) with slopes `a_q(P) = ∏_j r_j(P)^{Q_{qj}} (mod P)` (`r_j^{e_j}=1`) and shifts `b(P) = G(P) θ (mod P)` (`G = V C` from the SNF of the shift congruence matrix), `pres'` the generated display with identifiers canonically minted starting from `used₀`, `used'` the union of `used₀` with the newly minted ids. No mutation of `C₀`.
- **Distinct CSS-orthogonality proof.** The PP conditions (2) at `P`, together with SNF invertibility over the integers, imply `H_X H_Z^T = 0` for every `P ≥ 2` (paper §2.1). This is a different proof shape from the direct-sum or graft orthogonality arguments.
- **Distinct parameter theorem.** The Smith-normal-form parametrization of slopes and shifts with fixed coordinates `θ`, `λ`, `e_j`, and the reproduction check at `P₀` (paper §2.1, (3)–(5), Algorithms 1–2). The construction is total given a valid bundle: no candidate screening by distance.

**Conditions (applicability premises).** (i) `C₀` is PP-presented and all original slopes are units; (ii) the PP conditions (2) hold at `P₀`; (iii) the SNF reproduction check passes ((3) and (5) reproduce the original arrays); (iv) `P ≥ 2`; (v) positive dimension `k = L·P − rank H_X − rank H_Z > 0`, checked separately (the paper states this is not automatic); (vi) generated rows independent as claimed. Absence of a derivation for (v) is part of the semantics (partial big-step), not a failure.

**Parameter effects.** `n' = L·P`; `k' = L·P − rank_X' − rank_Z'` (rank bookkeeping over the retained display); `w' = L` (carries — each natural row has one 1 in each of the $L$ block columns, so row weight is the block-column count $L$); `d_X'`, `d_Z'`, `d'` have no generic formula and are `unavailable` automatically unless supplied as priced hypotheses; `r'` and Tanner connectivity are recomputed from the generated presentation. No automatic distance cell.

**Judgment cells (per evaluation, scoped).** `w` carries; `n`, `k`, `r`, Tanner connectivity do not carry (recomputed); `d_X`/`d_Z`/`d` are `unavailable` automatically and become `conditional` when a supplied interval `[d_lo, d_hi]` is recorded as a priced hypothesis (consumer checks input shape, not truth, per the priced-hypothesis boundary; upper endpoints enter as `upper-bound` claims only).

**Family-level structural bound (separate, no operation ID).** The paper's conjecture of a finite, size-independent structural upper bound `B` with improvement toward it as `P` grows is a *conditional family-level rule* over PP-scale families with fixed parameters, analogous to `JUDGMENT_LAYER.md` §2j. Under §3.8, **no taxonomy operation identifier is minted** for it. If admitted, it is recorded as a conditional rule with `B` as a trusted (conjectural) input, scoped as an upper ceiling, with monotonicity explicitly not assumed. Family closure and amplified lower bounds remain `unavailable` (`design/SCOPE.md` §4).

**Formalization status.** Transition-defined (rung 3, 2026-11-22): grammar production `pp_scale(e; P)` added to `TERM_LANGUAGE.md` §1–§2; transition card at `OPERATIONAL_SEMANTICS.md` §2; dated hand derivation at `OPERATIONAL_SEMANTICS.md` §4.47 (Kasai §2.1 orthogonality argument in calculus notation, with the `k > 0` premise, canonical minting, and fresh-namespace update explicit); obligation entry `OBL-PP-SCALE` recorded in `OBLIGATIONS.md`; mechanized in `machine/constructors.py` and `lean/CodeCalculus/` (`Term.lean`, `Constructors.lean`, `Eval.lean`, `ConstructorAssembly.lean`, `ConstructorInstances.lean`).

**Partial inverse.** None in general. Recovering `P₀` or the original code from a generated code is not unique (permutation equivalence; the paper notes normalization choices define different families).

**Price-provider boundary.** The extraction meta-procedure (Algorithm 1) is admitted only as a source of constructor parameters, analogous to `A-CONCAT` tower factorization admitted only as a price provider (`design/SCOPE.md`). It is not a term production and not a state transformation; exposing it as a term would require an extended state carrying pair partitions and SNF data, which is not in `C`.

---

## 3.8a Constructor records added 2026-11-26

These records name families identified by the 2026-11-26 internet scan that satisfy §3.8's distinct-input / distinct-state-update / distinct-parameter-theorem criteria. All three are admitted as `transition-defined` expression constructors (2026-11-27), each as a patch-level instance of the existing constructor form under the instance contract of [`VERSIONING.md`](VERSIONING.md) §4.2 (§5.3a), with a card, a dated hand derivation (`OPERATIONAL_SEMANTICS.md` §4.50–§4.52), a Lean production, and the obligation `OBL-BRUHAT-MONOMIAL-BOOTSTRAP`. Each admitted input domain is narrower than the source family, and each record says how. Typed-signature sketches for these records, for the §2.9 appending note and for `X-EAQLRC` (§4.9) are kept in a development note that is not shipped with this specification.

### Record: `L-BRUHAT` (CSS codes from the Bruhat order of a Coxeter group)

| Field | Description |
| --- | --- |
| **Status** | Lower-level constructor; `transition-defined` (admitted 2026-11-27) |
| **Input** | A Coxeter group (finite or infinite, reducible or not) given by its presentation, plus a collection of Bruhat intervals whose union is closed under going down in the Bruhat order (so convex, which the orthogonality argument needs; an arbitrary union of intervals is not orthogonal in general) and has nonzero homology in the selected degree, a degree selection, and the chain-complex extraction data derived from the Bruhat face poset. A single interval does not suffice: in its middle degrees it encodes no logical qubits (recorded in a development note on the Gate 7 candidates) |
| **Output** | A CSS code on the qubits and checks of the extracted chain complex |
| **Operation** | Interpret the Bruhat order as the face poset of a regular CW complex; take the chain complex of a Bruhat interval; extract two- or three-term (length-three) complexes readable as $X$/$Z$ check maps of a CSS code |
| **Conditions** | The Coxeter presentation, the Bruhat interval, and the chain-complex extraction (boundary maps) must be typed; the resulting $X$ and $Z$ spaces must be orthogonal |
| **Parameter effects** | Constructor-specific; examples include controlled stabilizer weights (e.g. $[[6006,924,\{\le 14,\le 7\}]]$, $[[22880,3432,\{\le 8,\le 16\}]]$) and irregular-weight codes (e.g. $[[571,199,\{5,5\}]]$). The source's weight-reduction method for rare heavy stabilizers acts on a finished code and is **not** part of this constructor. No generic distance formula |
| **Primitive / derived** | Lower-level constructor (not a transformation of an existing CSS state) |
| **Formalization status** | Record added 2026-11-26 from prior art (Brádler, arXiv 2603.16036 (2026)). Admitted 2026-11-27 as `bruhat(M; w₁, …, w_r; p)` (`TERM_LANGUAGE.md` §1; `OPERATIONAL_SEMANTICS.md` §2 card, §4.50; `OBL-BRUHAT-MONOMIAL-BOOTSTRAP`). The admitted domain is narrower than the family: crystallographic Coxeter matrices (labels $2, 3, 4, 6, \infty$), a down-closed union of lower intervals given by reduced words of its generators, and three consecutive ranks. Non-crystallographic labels, other convex selections, and the source's folding and splicing constructions are `not yet defined` |
| **Partial inverse** | None stated |

**Why it is a constructor of its own rather than an alias.** Under §3.8 the family has a distinct input type (Coxeter group + Bruhat interval, not a classical code, matrix, graph, or cellulation), a distinct orthogonality proof (Bruhat face-poset incidence), and a distinct parameter theorem (weight control via interval structure). It is not a specialization of `L-NESTED-CSS`, `L-MAPPING-CONE`, `L-TILE`, or `L-HGP`: the incidence structure is poset-interval, not a user-supplied chain map or cellulation.

### Record: `L-MONOMIAL` (divisible decreasing monomial codes)

| Field | Description |
| --- | --- |
| **Status** | Lower-level constructor; `transition-defined` (admitted 2026-11-27) |
| **Input** | A monomial/Reed-Muller-type code on the Boolean hypercube plus a downward-closed puncturing set (and, for the randomized instance, a protected set of points) |
| **Output** | A CSS code whose logical qubits are created by the puncturing |
| **Operation** | Form a divisible decreasing monomial code and puncture it at a downward-closed set on the Boolean hypercube, with a closed-form distance for the punctured code |
| **Conditions** | The monomial family, the divisibility conditions, and the downward-closed puncturing set must be typed; the resulting $X$/$Z$ spaces must be orthogonal |
| **Parameter effects** | Constructor-specific; includes a closed-form expression for the distance of the punctured code (a parameter theorem). Transversal (strong) $T$-gate property is a logical-gate property and stays outside the object language (§1 circuit exclusion) |
| **Primitive / derived** | Lower-level constructor |
| **Formalization status** | Record added 2026-11-26 from prior art (Wills, arXiv 2608.24000 (2026)). Admitted 2026-11-27 as `monomial(m; Δ; Γ)`, the code $\mathcal Q(\Delta, \Gamma)$ with $\varnothing \in \Gamma \subseteq \Delta \subseteq \Delta^\perp$ (`TERM_LANGUAGE.md` §1; `OPERATIONAL_SEMANTICS.md` §2 card, §4.51; `OBL-BRUHAT-MONOMIAL-BOOTSTRAP`). $n$ and $k = |\Gamma|$ are exact cells. The closed-form distance is **not** a cell: it enters only as a sourced lower bound. The protected-point instance is a choice of $\Gamma$, so it needs no further input. Divisibility, which the source needs for the transversal $T$ gate, is not a premise |
| **Partial inverse** | None stated |

**Why it is a constructor of its own rather than an alias.** Under §3.8 the family has a distinct input type (monomial family + downward-closed puncturing set, not arbitrary parity-check matrices) and a distinct parameter theorem (the closed-form distance). It is not a specialization of `E-PUNCTURE`, which is a state transformation on an existing code, not a from-scratch constructor, nor of `L-NESTED-CSS`.

### Record: `L-BOOTSTRAP` (quantum bootstrap product)

| Field | Description |
| --- | --- |
| **Status** | Lower-level constructor; `transition-defined` (admitted 2026-11-27) |
| **Input** | Input codes together with a solution of the "bootstrap equation" consistency condition on multiple components |
| **Output** | A CSS code whose chain complex is a "fork complex" (chain groups and boundary maps with multiple components) |
| **Operation** | Solve the bootstrap consistency condition to obtain a chain complex that is not a simple tensor product of the inputs' complexes |
| **Conditions** | The bootstrap equation must be satisfied; the resulting fork complex must define a valid CSS code ($X \perp Z$) |
| **Parameter effects** | Constructor-specific; can surpass HGP rate upper bounds and produce self-correcting codes from constant-energy-barrier inputs. No generic distance formula |
| **Primitive / derived** | Lower-level constructor |
| **Formalization status** | Record added 2026-11-26 from prior art (Li, arXiv 2601.22363 (2026)). Admitted 2026-11-27 as `bootstrap(H₁, …, H_p; q, w; sols)`: $p$ classical parity-check matrices, $p > q > w$, and supplied solutions $(I_l, P_l)$ of the bootstrap equation, which is an applicability premise (`TERM_LANGUAGE.md` §1; `OPERATIONAL_SEMANTICS.md` §2 card, §4.52; `OBL-BRUHAT-MONOMIAL-BOOTSTRAP`). Solving the bootstrap equation is outside the constructor: the solutions are typed input |
| **Partial inverse** | None stated |

**Why it is a constructor of its own rather than an alias.** Under §3.8 the family has a distinct input type (a consistency equation over multiple components, not two chain complexes with a tensor product) and a distinct output (fork complexes). It generalizes `L-HGP` and fracton (X-cube) codes. It does **not** factor through `A-PRODUCT`: the admitted `product(e_A, e_B)` is the CSS tensor product of two presented states, and a fork complex is in general not a tensor product of its components (recorded in a development note on the Gate 7 candidates).

### Specialization note: coset lifted product (under `L-LIFTED`)

**Recorded 2026-11-26 (prior art Rajpurohit–Lalitha–Garani, arXiv 2610.12782).**
The coset lifted product (CLP) generalizes `L-LIFTED` from normal-subgroup lifts to
non-normal subgroup coset actions: given a finite group $G$, a (possibly non-normal)
subgroup $H \le G$, a protograph $A$ over $\mathbb F_2[G]$ and $B$ over
$\mathbb F_2[N_G(H)]$, it produces a CSS code via left/right coset actions on
$G/H$. For odd-order groups it gives a dimension formula as a sum over irreducible
representations of $G$ of HGP dimensions. Under §3.8 this is a **specialization of
`L-LIFTED`** (non-normal coset action + normalizer + representation-theoretic
dimension formula), not a new primitive and not a new state update: the underlying
lift action is the same typed product, with a generalized group action. The
non-normal case is a distinct input condition and a distinct dimension formula,
which may earn a named record of its own if admitted, but it does not change the
state model. The coset lift is admitted as the optional subgroup argument of
`lift_G(A, B)`, with the normalizer as a typing premise on $B$
(`OPERATIONAL_SEMANTICS.md` §2 `L-LIFTED` card, §4.49;
`OBL-COSET-LIFT-INPUTS`). No taxonomy ID is minted. The dimension formula is
not transcribed, because $k$ is computed exactly.

### Specialization note: fair-density parity-check codes (under `L-HGP`)

**Recorded 2026-11-26 (prior art, arXiv 2609.01181).**
Fair-density parity-check (FDPC) codes used as components in hypergraph products,
with structured sparsification replacing dense checks by lower-weight checks while
retaining a minimum-distance guarantee, are a **specialization of `L-HGP`** with a
new component family (FDPC) and a sparsification step. The sparsification is a
component-level check-weight reduction, not a state transformation on a finished
code, so no new taxonomy ID is minted. The analytical logical-multiplicity data
is a candidate priced-hypothesis source (lower bounds / enumerations) consistent
with the consumer's trusted-input boundary. It is not admitted; admission needs a dated maintainer decision.

### Specialization note: polynomial recipe (under `L-GROUP-ALGEBRA`)

**Recorded 2026-11-27.** The generalized-bicycle recipe that
reuses the polynomial data of a board family, a cyclic group order $P$ and
polynomials $f, g \in \mathbb{F}_2[x]/(x^P - 1)$ given by exponent lists (or
families $(f_m)$, $(g_m)$ with an index choosing the pair), is a
**specialization of `L-GROUP-ALGEBRA`** over $G = \mathbb{Z}_P$: it is the
production $\mathrm{twoblock}_{\mathbb{Z}_P}(f, g)$ with its two elements
written as polynomials, an input presentation and not a new state update. No
taxonomy ID is minted (the candidate name `L-GB-FROM-POLY` is not used). The
card records the presentation (`OPERATIONAL_SEMANTICS.md` §2,
`L-GROUP-ALGEBRA`, *Cyclic-polynomial presentation*): exponents reduce modulo
$P$, repeated terms cancel in pairs, the natural rows have weight
$\mathrm{wt}(f) + \mathrm{wt}(g)$, and $k = 2 \deg \gcd(f, g, x^P - 1)$. A
shift vector $c$ of the source family belongs to its non-CSS stabilizer
recipe and is not an input of the CSS two-block code; the consumer refuses it
rather than ignore it. Distances stay supplied hypotheses, as for every
constructor (the motivating $[[346, 2, 41]]$ instance carries its $d = 41$ from
the board, not from this recipe).

### Disposition notes: Cornucopia, polynomial-minor, GALA, affine-Frobenius QD, Construction I, and AG-embedding

Under §3.8, none of the following families factors through `L-LIFTED` or
`L-GROUP-ALGEBRA`, and none warrants a new taxonomy ID because `L-NESTED-CSS`
(`nested(H_X, H_Z)`) already denotes their explicit binary check matrices with
orthogonality checked directly by the consumer and canonical GF(2) row-reduction
enforcing I2 (recorded in a development note on the Gate 7 candidates):

- **Cornucopia codes (Lu–Li–Deng, arXiv 2608.02773; Lu–Li–Ma–Yan–Wang–Ma–Sun–Deng, arXiv 2610.19073v2):**
  $3 \times 6$ block-convolutional two-block matrices over $S_3 \times \mathbb{Z}_q$
  parameterized by $(q, \rho_A, \rho_B, s_A, s_B)$ with $n = 36q$ and $9q$ checks
  per side (truncated from $6$ to $3$ block-rows, e.g. $[[216, 112, 4]]$ and
  $[[252, 130, 6]]$ with $2$ dependent rows per side). Does not factor through
  `L-LIFTED` (two-block form rather than protograph tensor product) or
  untruncated `L-GROUP-ALGEBRA` (left-only $S_3 \times \mathbb{Z}_q$ actions
  and $3$-of-$6$ row truncation). Denoted by `nested(H_X, H_Z)`.
- **Quantum LDPC codes from polynomial minors (Nourozi–Smarandache–Mitchell, arXiv 2610.19459):**
  $2 \times 3$ / $1 \times 3$ circulant blocks over $R_N = \mathbb{F}_2[x]/(x^N+1)$
  from $(N, t, a, b, c)$, orthogonal by $2 \times 2$-minor syzygies. Does not
  factor through `L-LIFTED` (dense $2 \times 3$ $H_X$ and quadratic $H_Z$,
  whereas `L-LIFTED` with $n_A n_B + m_A m_B = 3$ forces zero blocks). When
  $a, b, c$ share a nontrivial divisor $g \mid x^N + 1$ (e.g. $[[585, 355, 3]]$
  with $390$ raw X-rows of rank $154$ and $195$ raw Z-rows of rank $76$),
  canonical row-reduction in `nested(H_X, H_Z)` enforces I2.
- **GALA codes (Yang–Duckering–Dua, arXiv 2608.07431):**
  Two-block codes over $G = H_k \times C_m$ or $H_k \ltimes C_m^k$ with a
  small non-abelian factor $H_k$ supplying active orthogonality and a large
  abelian factor $C_m$, using left-only group actions and active-row truncation
  ($J < L/2$ block-rows per side). Although `L-GROUP-ALGEBRA` admits
  non-abelian groups, GALA does not factor through it because both lifts act on
  the same side (left-only actions rather than left/right regular
  representations) and active-row truncation retains only a subset of natural
  rows. Denoted extensionally by `nested(H_X, H_Z)`. In the abelian-$H$
  subcase ($H_k = \mathbb{Z}_{L/2}$, where $G = \mathbb{Z}_{L/2} \times C_m$
  is abelian and active orthogonality is vacuous, so the subcase is a
  truncated two-block code that may contain none of the paper's instances),
  the untruncated parent ($J = L/2$) is
  $\mathrm{twoblock}_{\mathbb{Z}_{L/2} \times C_m}(F, G)$ (`L-GROUP-ALGEBRA`),
  and for $J < L/2$ the $X$ and $Z$ row spaces of the first $Jm$ natural rows
  per side match `twoblock` followed by `P-REBASE` and `C-DELETE-CHECK` on the
  inactive $(L/2 - J)m$ rows per sector (though `used` differs from a fresh
  construction).
- **High-rate quasi-dyadic quantum LDPC codes (Baldelli–Miao–Schmalen–Battaglioni–Baldi, arXiv 2609.24201):**
  $w_X \times N$ / $w_Z \times N$ dyadic-lifted matrices over
  $(\mathbb{F}_{2^m}, +) \cong \mathbb{Z}_2^m$ ($N = 2^m$, $n = N^2$, e.g.
  $[[256, 120, \le 10]]$ and $[[256, 150, 8]]$). Does not factor through
  `L-LIFTED` (which is a two-block-factor product with $m_A, m_B \ge 1$).
  Denoted by `nested(H_X, H_Z)` with canonical row-reduction enforcing I2;
  girth $\ge 6$ is outside the property inventory.
- **Construction I circulant/affine-permutation CSS codes (Nourozi–Smarandache–Mitchell, arXiv 2610.19451):**
  $2 \times 6$ quasi-cyclic CSS codes over $\mathbb{F}_2[\mathbb{Z}_N]$
  ($n = 6N$, e.g. $[[246, 84, 6]]$ and $[[768, 258, 6]]$). Does not factor
  through `L-LIFTED` ($m_A n_B = 2, n_A m_B = 2$ forces $n_A n_B + m_A m_B \in \{4, 5\} \neq 6$).
  Denoted by `nested(H_X, H_Z)` with canonical row-reduction dropping the
  $1$-row rank deficiency per side ($2N \to 2N-1$); girth $12$ is outside the
  property inventory.
- **AG codes with binary embedding (Lin–Wu–Cheng, arXiv 2609.35129):**
  AG code over $\mathbb{F}_{1024}$ plus binary embedding with vanishing overlap
  conditions. Denoted by `nested(H_X, H_Z)`; the embedding optimization is an
  external matrix-selection procedure and addressable transversal $T$ stays
  outside the object language (recorded in a development note on the Gate 7
  candidates).

### Specialization note: group covers (under `L-GROUP-ALGEBRA`)

**Recorded 2026-12-03.** A cover of a two-block code is
$\mathrm{twoblock}_{G'}(a', b')$ for a surjection $\varphi : G' \to G$ of
finite abelian groups with kernel $K$ and a lift $(a', b')$ of the base pair
$(a, b)$, usually the same-support lift. It is the production
$\mathrm{twoblock}_{G'}$ on the larger group, not a new state update, so no
taxonomy ID is minted. Two instances appear in the challenge's screens: the
free $\mathbb{Z}_2$ cover $\mathbb{Z}_{2l} \times \mathbb{Z}_m$ and the
$s$-fold cover $\mathbb{Z}_{sl} \times \mathbb{Z}_{sm}$. Neither is an
`A-DOUBLE` evaluation (§2.16). The $s$-fold cover has $n' = s^2 n$ and no
wiring map, and reading it as `A-DOUBLE` over $\mathbb{Z}_s$ would need a
multi-sheet record that does not exist.

| Statement | Hypotheses | Evidence status |
| --- | --- | --- |
| $k' = k + 2 \dim ((a', b') + I_K) / (a', b')$, with $I_K$ the ideal generated by $1 + g$, $g \in K$; so $k' \ge k$, with equality exactly when $1 + g \in (a', b')$ for each $g$ in a generating set of $K$ | any cover, any lift | `proved` (hand derivation, `OPERATIONAL_SEMANTICS.md` §4.60, Proposition 1) |
| free $\mathbb{Z}_2$ cover keeps $k$ exactly when $1 + x^l \in (a', b')$ in $\mathbb{F}_2[x, y] / (x^{2l} - 1, y^m - 1)$ | $G = \mathbb{Z}_l \times \mathbb{Z}_m$ | `proved` (the case $K = \langle x^l \rangle$ of the row above) |
| $k = 2\lvert T \rvert$ and $k' = k + 2 \lvert \Delta Z \rvert$, with $T$ the common zeros of $a, b$ on $\mu_l \times \mu_m$ and $\Delta Z$ the common zeros of $a', b'$ on $\mu_{sl} \times \mu_{sm}$ outside $T$ | $l$, $m$, $s$ odd; same-support lift | `proved` (hand derivation, §4.60, Proposition 2); false as a root count on even grids (§4.60, *Scope*) |
| $d(\text{cover}) = 2\,d(\text{base})$ under $k$-preservation and floor conditions | free $\mathbb{Z}_2$ cover | `open`; the statement is `not yet defined`, since the floor conditions have no typed statement (§2.16) |

No distance cell is attached: the distances of a cover depend on the lift and
stay supplied hypotheses, as for every constructor.

### Presentation note: ring-unit multiplication of two-block check polynomials (under `L-GROUP-ALGEBRA`)

**Recorded 2026-12-03.**
For an abelian two-block code over $R = \mathbb{F}_2[G]$ (in particular $R = \mathbb{F}_2[x,y]/(x^l - 1, y^m - 1)$), §3.5 gives $H_X = [L(a) \mid L(b)]$ and $H_Z = [L(b)^{\mathsf{T}} \mid L(a)^{\mathsf{T}}]$ (since $R(b^*) = L(b)^{\mathsf{T}}$ and $L(a^*) = L(a)^{\mathsf{T}}$ when $G$ is abelian). Replacing the generator pair $(a, b)$ by $(u \cdot a, w \cdot b)$ for ring units $u, w \in R^\times$ acts on the check matrices by commutativity as $H_X' = [L(ua) \mid L(wb)] = H_X \cdot \mathrm{diag}(L(u), L(w))$ and $H_Z' = [L(wb)^{\mathsf{T}} \mid L(ua)^{\mathsf{T}}] = [L(b)^{\mathsf{T}} L(w)^{\mathsf{T}} \mid L(a)^{\mathsf{T}} L(u)^{\mathsf{T}}] = H_Z \cdot \mathrm{diag}(L(w)^{\mathsf{T}}, L(u)^{\mathsf{T}})$.

- **Disposition (§3.8 check: option (iii), presentation/constructor-input move, agreeing with `C-COLUMN-CNOT` when $w = u^{-1}$).** Recorded as a constructor-input presentation transformation on `L-GROUP-ALGEBRA` ($\mathrm{twoblock}_G(a, b) \mapsto \mathrm{twoblock}_G(u a, w b)$ for abelian $G$ and units $u, w \in \mathbb{F}_2[G]^\times$). No new taxonomy ID is minted.
- **Comparison with `C-COLUMN-CNOT` (the $u w = 1$ condition).** `C-COLUMN-CNOT` ([`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.42) pairs the sector actions as $H_X' = H_X U^{-1}$ and $H_Z' = H_Z U^{\mathsf{T}}$ with a single $U \in \mathrm{GL}(Q, 2)$. Reading the unit move as `C-COLUMN-CNOT` with $U$ forced by the $X$-sector matrix action gives $U^{-1} = \mathrm{diag}(L(u), L(w))$, i.e. $U = \mathrm{diag}(L(u)^{-1}, L(w)^{-1})$, and then $U^{\mathsf{T}} = \mathrm{diag}(L(u)^{-\mathsf{T}}, L(w)^{-\mathsf{T}})$ must equal $\mathrm{diag}(L(w)^{\mathsf{T}}, L(u)^{\mathsf{T}})$, which holds if and only if $L(u)^{-1} = L(w)$, i.e. $u w = 1$ in $R$. Thus:
  - When $w = u^{-1}$, the move is **exactly** `C-COLUMN-CNOT` with $U = \mathrm{diag}(L(u)^{-1}, L(u))$.
  - When $u w \neq 1$, the move is not realized by that diagonal $U$ (excluding every `C-COLUMN-CNOT` realization on a given state would additionally require ruling out non-diagonal $U \in \mathrm{GL}(Q, 2)$ that induce the same row spaces); CSS preservation holds because $R$ is commutative ($(ua)(wb) = (wb)(ua) \bmod 2$). A finished-state counterpart on $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$ cannot recover the block split or ring structure without retained presentation data, and would require sector-decoupled column maps $U_X, U_Z \in \mathrm{GL}(Q, 2)$ satisfying the state-dependent premise $H_X U_X U_Z^{\mathsf{T}} H_Z^{\mathsf{T}} = 0$.
- **Parameter effects.** Block length $n = 2|G|$ and logical dimension $k$ are preserved (`proved` by the direct rank argument here: $u, w \in \mathbb{F}_2[G]^\times$ are units, so $\mathrm{diag}(L(u), L(w))$ and $\mathrm{diag}(L(w)^{\mathsf{T}}, L(u)^{\mathsf{T}})$ are invertible, and right-multiplication by an invertible matrix preserves rank in both sectors, keeping $k = n - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z)$ unchanged). Units in $\mathbb{F}_2[G]$ necessarily have odd weight because the augmentation map $\varepsilon : \mathbb{F}_2[G] \to \mathbb{F}_2$ ($\sum_g c_g g \mapsto \sum_g c_g \bmod 2$) is a ring homomorphism, so $\varepsilon(u)\varepsilon(u^{-1}) = \varepsilon(1) = 1$ forces $\varepsilon(u) = 1$. Distance effects are unknown (`unavailable`).

### Candidate record: `L-BOUNDARY-GAUGE` (boundary-gauge planarization of a periodic two-block code)

| Field | Description |
| --- | --- |
| **Status** | Candidate lower-level constructor (`taxonomy-only`, recorded 2026-12-03; not admitted) |
| **Input** | Periodic two-block generator polynomials $(f, g)$ (with normalized supports and joint-negation convention $\bar f, \bar g$), lattice dimensions $(L_x, L_y)$ in the validity domain ($L_x \ge \mathrm{extent}_i + 3$, $L_y \ge \mathrm{extent}_j + 3$), and typed boundary/corner convention (strip width $w$, directional $e/m$ condensation, anticommuting-pair corner exclusion, higher-weight promotion preference) |
| **Output** | An open-boundary planar CSS code on the retained $A/B$ lattice qubits |
| **Operation** | (1) Compute the half-plane boundary gauge group on a strip of width $w$ over $\mathbb{F}_2[t, 1/t]$ as the kernel module over the PID $\mathbb{F}_2[t]$ by unimodular column elimination; (2) assemble bulk rows + in-lattice translates of the four boundary gauge generators + anticommuting-pair corner exclusion; (3) detect corner-local logical operators by finite linear algebra and promote them to stabilizers (preferring higher weight); (4) eliminate weight-1 stabilizers and decoupled qubits |
| **Conditions** | Normalized supports with matching joint-negation convention; $(L_x, L_y)$ within the validity domain; resulting $X \perp Z$ and corner completion |
| **Parameter effects** | $n$ from the resulting cleanup layouts (reproducing the open-boundary planar layouts of arXiv:2504.08887v1); $k$ from bulk/boundary rank arithmetic (`proposed (classical)`, derivation owed); distance conditional on boundary logicals (`unavailable` automatically) |
| **Primitive / derived** | Candidate lower-level constructor |
| **Formalization status** | `taxonomy-only` (recorded 2026-12-03). Prior art: Liang–Yang–Iosue–Chen, arXiv:2410.11942v1 (and the boundary-gauge and corner-promotion construction of arXiv:2504.08887v1). No grammar production, no typed transition, no `OBL-*` obligation |
| **Partial inverse** | None stated |

**Disposition and typing decision (§3.8 check).** Under §3.8 this does not lower to `L-TILE` (which presumes a given cellulation and computes no boundary gauge group) or `E-EXTEND` (which is a row-added transformation on an existing state with no PID kernel or corner-completion algebra), and it has a distinct finite input, boundary/corner mechanism, and $n, k$ parameter arithmetic beyond raw `L-NESTED-CSS` (though its static output matrices $(H_X, H_Z)$ lower to `L-NESTED-CSS`), so `L-BOUNDARY-GAUGE` is minted at `taxonomy-only`. **Typing decision:** the strip width $w$, directional $e/m$ condensation, anticommuting-pair corner exclusion, and higher-weight promotion preference are typed constructor parameters alongside $(f, g, L_x, L_y)$; the PID-kernel elimination over $\mathbb{F}_2[t]$, corner-local logical promotion, and weight-1/decoupled-qubit cleanup are deterministic functions of those inputs rather than free witness inputs.

### Candidate record: `L-PHANTOM-OUTER` (variable-copying degree reduction / phantom outer codes)

| Field | Description |
| --- | --- |
| **Status** | Candidate lower-level constructor (`taxonomy-only`, recorded 2026-12-03; not admitted) |
| **Input** | Dimension parameter $k \ge 2$ (equivalently the classical pair $(S_k, H_k)$ of simplex code and weight-3-basis dual Hamming code on $N = 2^k - 1$ bits, with copy count $R = N - k = 2^k - 1 - k$) |
| **Output** | A CSS code on $M = (2^k - 1)(2^k - 1 - k)$ qubits with $V_X = 0$ and $V_Z = \mathrm{span}(\text{equality checks} + \text{split Hamming checks})$ |
| **Operation** | Replace each of the $N$ coordinates by $R$ copies, tie each $R$-tuple with equality checks, and split the weight-3 Hamming checks across the copies |
| **Conditions** | $k \ge 2$ (so $R \ge 1$) |
| **Parameter effects** | `proposed (classical)` (cited to Mao–Sun–Zhang, arXiv:2609.16542v1, phantom outer code parameter theorem; derivation owed in calculus notation): $n = M = (2^k - 1)(2^k - 1 - k)$, $k_{\mathrm{out}} = k$, $d_X = R \cdot 2^{k-1}$, $d_Z = 1$, $w \le 3$. Because $d_Z = 1$ and $w \le 3$, it is a candidate seeder for `C-ADD-CHECK` $d = 1 \to 2$ conditional cells |
| **Primitive / derived** | Candidate lower-level constructor |
| **Formalization status** | `taxonomy-only` (recorded 2026-12-03). Prior art: Mao–Sun–Zhang, arXiv:2609.16542v1. No grammar production, no typed transition, no `OBL-*` obligation |
| **Partial inverse** | None stated |

**Disposition (§3.8 check).** Under §3.8 this does not lower cleanly to `A-DOUBLE` (not a two-sheet cover: each coordinate is copied $R = 2^k - 1 - k$ times and tied by equality checks) or `A-PRODUCT` (Hamming checks are split across copies, not tensor-producted). At the static-matrix level every instance is an `L-NESTED-CSS` value for every $k \ge 2$ (since `OPERATIONAL_SEMANTICS.md` §4 Derivation (U) represents a sector with no displayed row, here $V_X = 0$, by one zero row), so $V_X = 0$ does not obstruct `L-NESTED-CSS`; rather, `L-PHANTOM-OUTER` is minted at `taxonomy-only` consistently with `L-BOUNDARY-GAUGE` and `L-ROUTING-CODE` because it carries a distinct finite input $(k \ge 2)$ and a dedicated parameter theorem ($n = M$, $k_{\mathrm{out}} = k$, $d_X = R \cdot 2^{k-1}$, $d_Z = 1$, $w \le 3$) beyond raw `L-NESTED-CSS`. Concatenation with an `[[m, 1, D]]` inner CSS code uses `A-CONCAT` (§2.14, *Check-weight effect*), where $w_{\mathrm{out}} = 3$ and $V_X = 0$ give $w \le \max\{w_{\mathrm{in}}, 3\delta_Z\}$ (and for $D \ge 3$, $\delta_Z \ge D \ge 3$ forces $w \ge 9$).

### Candidate record: `L-LAYER-CODE` (layer codes as a stabilizer-CSS constructor)

| Field | Description |
| --- | --- |
| **Status** | Candidate lower-level constructor (`taxonomy-only`, recorded 2026-12-03; not admitted) |
| **Input** | A CSS code of block length $n = L^{D-2}$ indexed on a $(D-2)$-dimensional qubit grid, dimension $D \ge 3$, and layer size $L_s \ge L$ (together with lattice-surgery junction data) |
| **Output** | A $D$-dimensional stabilizer CSS code realizing the input code concatenated with surface-code patches via lattice surgery |
| **Operation** | Suspend surface-code patches of side $L_s$ on the $(D-2)$-dimensional input grid and couple them through $D$-dimensional defect/junction layers |
| **Conditions** | $D \ge 3$, $L_s \ge L = n^{1/(D-2)}$, and explicit lattice-term assembly (neither arXiv:2309.16503v1 nor arXiv:2612.02151v1 provides a general algorithmic matrix extractor) |
| **Parameter effects** | For Yuan's $D \ge 3$ generalization (arXiv:2612.02151v1, layer-code qubit-count and check-weight formulas; extending Williamson–Baspin's $D = 3$ construction, arXiv:2309.16503v1): $N = \sum_x E_x(L_Z) + \sum_z E_z(L_Z) + n[L_X L_Z + (L_X - 1)(L_Z - 1)] \ge n[L_s^2 + (L_s - 1)^2]$ with $E_s \ge 0$, and $w = 3(D-1)$ (`proposed (classical)`). The concatenation distance ceiling $d \le d_{\mathrm{in}} \cdot L_s$ is `proposed (classical)` (sourced family-level upper bound, never a derived calculus effect) |
| **Primitive / derived** | Candidate lower-level constructor (deferred pending explicit lattice-term typing) |
| **Formalization status** | `taxonomy-only` (recorded 2026-12-03). Prior art: Williamson–Baspin, *Layer Codes*, arXiv:2309.16503v1 ($D = 3$); Yuan, arXiv:2612.02133v1 / arXiv:2612.02151v1 ($D \ge 3$ generalization). No grammar production, no typed transition, no `OBL-*` obligation |
| **Partial inverse** | None stated |

**Disposition and boundaries (§3.8 check).**
- **Not `A-CONCAT`:** Although the construction realizes the input code concatenated with surface-code patches by lattice surgery, the $D$-dimensional geometric suspension and defect-junction qubits ($E_x, E_z$) are not abstract block-wise `A-CONCAT`, and no general algorithmic $H_X/H_Z$ extractor is yet typed.
- **Distinct from `X-WEIGHT-REDUCTION` (§4.6):** Both records concern layer codes, but `X-WEIGHT-REDUCTION` (Yuan–Baspin–Williamson, arXiv:2603.04883v1; Hastings, arXiv:2102.10030v1) is a subsystem weight-reduction transformation outputting a *subsystem* code with gauge operators, whereas `L-LAYER-CODE` (arXiv:2309.16503v1) is a stabilizer-CSS constructor. The two readings must not be conflated.
- **Cartesian nesting:** Iterated self-nesting of `L-LAYER-CODE` is expression-level / `C-SEQUENCE`-like composition of the constructor; any family-level contraction/scaling bound is a family-level fact, not a calculus cell.

### Candidate record: `L-ROUTING-CODE` (routing-rule / swap-schedule codes)

| Field | Description |
| --- | --- |
| **Status** | Candidate lower-level constructor (`taxonomy-only`, recorded 2026-12-03; not admitted) |
| **Input** | Even torus dimensions $(\ell, m)$ and conflict-free $T$-step shift-offset schedules $((v_t)_{t=1}^T, (w_t)_{t=1}^T)$ on $\mathbb{Z}_\ell \times \mathbb{Z}_m$ |
| **Output** | A CSS code on $n = \ell m / 2$ data qubits (even-parity sites $i+j$ even), with $X$ syndromes at ($i$ odd, $j$ even) and $Z$ syndromes at ($i$ even, $j$ odd) |
| **Operation** | Deterministically simulate the $T$-step swap schedule from the finite input $(\ell, m; (v_t)_{t=1}^T, (w_t)_{t=1}^T)$: at each step $t$, swap each syndrome with the data qubit at shift offset $v_t$ / $w_t$, and assign each syndrome the stabilizer supported on the data qubits it swapped with over the $T$ steps |
| **Conditions** | $\ell, m$ even; conflict-freedom at every step $t \in \{1, \dots, T\}$ and $X \perp Z$ commutation of the resulting check matrices |
| **Parameter effects** | $n = \ell m / 2$; check weight $w \le T$ (with equality $w = T$ when visits are distinct) (`proposed (classical)`, cited to Zhang et al., arXiv:2606.25330v1; derivation owed); $k$ from matrix rank; distance `unavailable` automatically |
| **Primitive / derived** | Candidate lower-level constructor |
| **Formalization status** | `taxonomy-only` (recorded 2026-12-03). Prior art: Zhang et al., arXiv:2606.25330v1. No grammar production, no typed transition, no `OBL-*` obligation |
| **Partial inverse** | None stated |

**Disposition and boundaries (§3.8 check).**
- **Consistent with `L-BOUNDARY-GAUGE` and `L-PHANTOM-OUTER`:** The schedule $(\ell, m; (v_t)_{t=1}^T, (w_t)_{t=1}^T)$ is a finite input, and the static check matrices $(H_X, H_Z)$ are a deterministic function of it (simulating the swaps is how that function is computed, not a state the calculus carries). Because it has a distinct finite input type and parameter bounds ($n = \ell m / 2$, $w \le T$) beyond raw `L-NESTED-CSS`, `L-ROUTING-CODE` is minted at `taxonomy-only` (while its static extracted matrices lower to `L-NESTED-CSS`, §3.1).
- **Circuit-level boundary:** The source's "mutually parallel non-local couplings" property is a circuit/schedule-layer property outside $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$ (`design/SCOPE.md` §4), so no judgment for that property is admitted in the CSS state model.

---

## 3.9 Codes extracted from syndrome-extraction circuits (out of scope)

No identifier is minted. Extracting a code from a periodic
syndrome-extraction circuit by measurement pullback is not a constructor of
the calculus, and its input type, a circuit, is not a constructor input
type. The codes it produces are inside the object language through
`L-NESTED-CSS`: the extraction runs outside the calculus and supplies the
two check matrices.

| Field | Description |
| --- | --- |
| **Status** | Out of scope (2026-12-03); no grammar production, no transition, no obligation |
| **Input (not typed here)** | One round of a circuit on data qubits $D$ and ancillas $A$: a preparation basis per qubit, a gate list, and the ancillas measured at the end with their bases |
| **Output** | Check matrices $H_X$, $H_Z$ on $D$, one row per deterministic measurement |
| **Operation** | Pull each measured single-qubit Pauli back through the round's gates to the start of the round, drop the factors that stabilize the prepared ancillas, and keep the restriction to $D$ |
| **Where the codes enter** | As `nested(H_X, H_Z)` (§3.1), or as a CSS challenge entry, whose ingestion reads the same two matrices |
| **Parameter effects** | None attached to the circuit. $n = \lvert D \rvert$ and $k$ is read from the ranks of the extracted matrices, as for every `L-NESTED-CSS` state. Distances are supplied hypotheses |

**Why it stays out.**

- The circuit carries no code-level fact beyond the two matrices it yields.
  No parameter theorem ties a circuit datum (gate count, depth, routing) to
  a property this calculus judges. Every output is the `L-NESTED-CSS` state
  of its own matrices, and no judgment would read the circuit.
- What the circuit does carry, namely the schedule, the routing, hook
  errors, and circuit-level distance, are circuit-layer judgments. They have
  no field in $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$ and are `not yet
  defined` (§2.13, *Circuit layer*; [`CLAIMS.md`](CLAIMS.md), realization
  predicates).
- Many circuits extract the same code. The circuit is a record of how a code
  was obtained, which is code lineage, kept by the consumer and not by the
  calculus.
- `E-DECOUPLE` (§2.19) takes a SUM/SWAP circuit as typed data, but there the
  circuit is a certificate relating an input state to an output state, with
  $k' = k$ and a distance window. An extraction has no input state and no
  parameter effect.

**CSS-basis rounds.** The extracted matrices form a CSS code under the
following restriction, which an admission would take as its typed input.
Every qubit is prepared, and every ancilla measured, in the $X$ or $Z$
basis, and the gates are `CX`, `SWAP`, and `CXSWAP` only. A Hadamard that
acts on a qubit before every two-qubit gate on it, or after every two-qubit
gate on it, changes only that qubit's preparation or measurement basis and
is absorbed first. Write $U$ for the round's unitary, $M_a$ for the measured
single-qubit Pauli on ancilla $a$, and $P_a = U^\dagger M_a U$ for its
pullback. Conjugation by `CX` with control $c$ and target $t$ sends $X_c$ to
$X_c X_t$ and $Z_t$ to $Z_c Z_t$ and fixes $X_t$ and $Z_c$, and `SWAP`
permutes qubits, so conjugation by $U$ sends $X$-type operators to $X$-type
operators and $Z$-type to $Z$-type. Each $P_a$ is therefore of the type of
$M_a$. The measurement is deterministic when the component of $P_a$ on every
ancilla is trivial or of that ancilla's preparation type. Otherwise the
outcome is random and the measurement yields no row. The pullbacks of
measurements on distinct ancillas commute, since conjugation preserves
commutation. On each ancilla the components of two deterministic pullbacks
are both trivial or of the preparation type, so they commute qubit by qubit
there. Their restrictions to $D$ therefore commute, which is
$H_X H_Z^{T} = 0$. With a Hadamard between two-qubit gates the argument
fails. The round `CXSWAP` (control $1$, target $0$), then `H` on qubit $0$,
then `CX` (control $0$, target $1$), with data qubit $0$, both qubits
prepared in $X$, and qubit $1$ measured in $Z$, pulls back to $Y$ on the
data. This is a hand argument attached to an out-of-scope record, and no
rule of the calculus depends on it.

**Reference family.** The vine codes (Nixon, McLauchlan, and van Rest,
arXiv:2606.20263) are defined by such rounds. Their published memory
circuits (Zenodo record 10.5281/zenodo.20746752, `Fig_5a`–`Fig_5d` and
`Fig_11`) satisfy the CSS-basis restriction once the Hadamards next to the
resets and the measurements are absorbed. Their first rounds extract
commuting CSS codes with parameters $[[437, 6]]$, $[[538, 6]]$,
$[[557, 6]]$, $[[435, 6]]$, and $[[83, 4]]$, check weights $2$ to $7$ ($3$
to $7$ for `Fig_5b`), and maximum check diameters $6.32$ ($5.66$ for
`Fig_11`). These values agree with the challenge's reconstruction, which
used a different implementation
(`machine/experiments/circuit_pullback_checks.py`, which reads `CXSWAP` as
`CX` followed by `SWAP`). The challenge's distances for these codes are
readings of light logicals, so they are upper bounds, and no lower bound is
recorded.

**What admission would need.** If the maintainer admits extraction later,
the input is the CSS-basis round above with the data designation. Its
premises are determinism of each measurement and no reset inside the round.
Its derivation is the argument above, and its output is the `nested` state
of the extracted matrices with canonically minted identifiers. It needs an
`L-` identifier, a card, a dated derivation in
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4, and a Lean
production, as `L-CLIFFORD-IMAGE` (§3.7e) had.

---

## 3.8b Fieldnote-audit dispositions (2026-12-03)

The 2026-12-02 audit of the qLDPC challenge fieldnotes is recorded here by
calculus disposition. The linked fieldnotes are empirical research records;
they do not establish soundness or upgrade a claim's evidence status.

| Audit finding | Disposition in this calculus | Boundary |
| --- | --- | --- |
| Multiband pitch law | **No cell.** The measured pitch thresholds and proposed $2\lfloor 3d/4\rfloor$ explanation remain family-level research findings. | Pitch and band geometry are not fields of the state or inputs of a calculus judgment. The measurements cover odd $d=3,5,7,9,11$; the geometric explanation is explicitly a hypothesis. See the [measured-law fieldnote](https://github.com/unitaryfoundation/qldpc-challenge/blob/680e219a78e16274f91d0232f56a21ed75be787d/fieldnotes/2026-11-30-pitch-min-law-and-multiband-asymptote.md) and [hypothesis note](https://github.com/unitaryfoundation/qldpc-challenge/blob/680e219a78e16274f91d0232f56a21ed75be787d/fieldnotes/2026-11-30-pitch-min-closed-form-hypothesis.md). |
| `E-GLUE` seam-size threshold | **No cell.** `max_size` is an enumerator parameter, not an `E-GLUE` input or applicability premise. | The reported threshold comes from bounded small-parent searches; it does not define a universal seam-size condition. See the [seam-matching fieldnote](https://github.com/unitaryfoundation/qldpc-challenge/blob/680e219a78e16274f91d0232f56a21ed75be787d/fieldnotes/2026-11-23-code-calculus-v07-eglue-seam-matching.md). |
| `E-GRAFT` layout-radius survey | **No new cell.** The survey does not change the existing radius statement in §2.7 and `OPERATIONAL_SEMANTICS.md` §4.12. | The 135-entry/1,162-graft result (maximum observed ratio 1.6125, with no violations) is empirical calibration; it neither supplies nor upgrades evidence for the existing rule. See the [v0.3.2 feature fieldnote](https://github.com/unitaryfoundation/qldpc-challenge/blob/680e219a78e16274f91d0232f56a21ed75be787d/fieldnotes/2026-11-30-code-calculus-v032-remaining-features.md). |
| Divisor-period quotient of a quasi-cyclic lift | **Specialization record** under `A-QUOTIENT` §2.15; no distance cell. | The input condition $p \mid P$ and symmetric-difference assembly are recorded above. The finite examples do not add a generic distance transfer rule. See the [capped-quotient fieldnote](https://github.com/unitaryfoundation/qldpc-challenge/blob/680e219a78e16274f91d0232f56a21ed75be787d/fieldnotes/2026-12-01-qldpc-p32-distance-cap-truncated-quotients.md). |
| Locality-class-preserving graft shaves | **No cell.** These are selected `E-GRAFT` instances, not a general locality-preservation rule. | The fieldnote reports examples that keep a chosen layout class; `E-GRAFT` recomputes layout properties, and no universal preservation hypothesis or theorem is supplied. See the [sprint fieldnote](https://github.com/unitaryfoundation/qldpc-challenge/blob/680e219a78e16274f91d0232f56a21ed75be787d/fieldnotes/2026-09-19-unitarycon-sprint-1155-wrapup.md). |
| `PP-SCALE` slope-pattern productivity | **No cell.** Search productivity is an empirical ranking observation. | In the reported order-two-root grid, the all-negative-slope bundles were exact duplicates of the unit-slope cases by position reflection; mixed-slope yields and productivity are limited to that grid and do not state a general constructor theorem. See the [v0.3.1 stress fieldnote](https://github.com/unitaryfoundation/qldpc-challenge/blob/680e219a78e16274f91d0232f56a21ed75be787d/fieldnotes/2026-11-23-code-calculus-v031-stress-and-lead-campaign.md). |
| `P-REBASE` / embeddability coupling | **No cell.** The re-presentation results remain an empirical observation. | Five sampled re-presentations of one code do not establish a general direction of change for embedding radius or weight. See the [layout fieldnote](https://github.com/unitaryfoundation/qldpc-challenge/blob/680e219a78e16274f91d0232f56a21ed75be787d/fieldnotes/2026-12-01-first-two-d-local-layouts-he-brun.md). |
| AMC constructor reference | **Resolved as an AMC/MM family; record a distinct lower-level constructor candidate under §3.8. No taxonomy ID, grammar production, or cell is admitted here.** | The primary papers define $D$ commuting elements of a finite abelian group algebra and form a length-$(D+1)$ multiblock/Koszul complex; the level-$j$ CSS code uses adjacent boundary maps. For AMC3 ($D=3$), this meets §3.8's distinct-input and boundary-mechanism criteria. It is not a direct instance of the current two-element `L-GROUP-ALGEBRA` or two-matrix `L-LIFTED` productions; the papers give no translation to those admitted inputs. A future admission needs a typed signature and a retained independent display. Sources: [Lin et al., *Abelian multi-cycle codes for single-shot error correction*, arXiv:2506.16910v3, §§III.1–III.2](https://arxiv.org/abs/2506.16910v3); [Mian, Gwilliam, and Krastanov, *Multivariate Multicycle Codes for Complete Single-Shot Decoding*, arXiv:2601.18879v3](https://arxiv.org/abs/2601.18879v3); the challenge's [36-9-4 note](https://github.com/unitaryfoundation/qldpc-challenge/blob/680e219a78e16274f91d0232f56a21ed75be787d/notes/36-9-4.md) and [54-9-5 note](https://github.com/unitaryfoundation/qldpc-challenge/blob/680e219a78e16274f91d0232f56a21ed75be787d/notes/54-9-5.md) give the AMC3 instances. |

---

No constructor production, judgment cell, or operation identifier is admitted
by these dispositions. The divisor-period row is a typed specialization record
only; the empirical measurements remain observations. AMC is named as a §3.8
lower-level constructor candidate, with its calculus production and admission
deferred.

# 4. Deferred operations requiring an extended state model

These operations may form new codes, but they cannot be faithfully represented by the initial ordinary-CSS state model.

## 4.1 Gauge fixing

Requires a state containing gauge generators, stabilizer centers, gauge qubits, and a distinction between bare and dressed logical operators. It should not be represented as ordinary `addStab` until those objects are part of the state.

**External support.** Huang et al., *Graphical CSS
Code Transformation Using ZX Calculus*, arXiv 2307.02437v2, reduces gauge fixing
(Prop. 5.2) to *"equivalent to adding $L_g^X$ to $\mathcal{S}_{sub}$"* — and can do
so only **after** its Def. 3.1 has already admitted gauge operators into the
state, as Z-spiders carrying a joint density operator $\rho$ (step (e)) with no
input wire. The reduction follows from having built the extended state, not from
the stabilizer-group bookkeeping, so the sentence above is not only a restriction
this repository chose. Evidence; it changes no status here.

## 4.2 Subsystem-code deformation

Requires subsystem-code states and update rules for gauge groups and stabilizer centers. Distance judgments must distinguish bare and dressed logical distance.

**External support.** Def. 3.1 and
Prop. 5.2 of that paper leave the bare/dressed distinction above load-bearing for a
published transformation, not a refinement: its ⟦15,4,3⟧ intermediate and the
extended Steane code carry **the same stabilizer group**
$\langle F^X, F^Z, H^X, H^Z\rangle$ and differ only in the logical/gauge partition
(its Eq. 7, $\mathcal{L}' = \mathcal{L}_g \cup \mathcal{L}$) and in the physical
gauge state — neither of which has a field in $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$.
So the Steane ↔ Reed-Muller switch reduces, in this model, to one of two distinct
three-step `C-ADD-CHECK` sequences, after which the switching step has no
expression. This is evidence for the extended-state layer and for the §2.10 Gate 6
prerequisite — the missing field is the same `not yet defined` logical-witness field
— and it discharges nothing.

## 4.3 Symplectic halving and doubling (CSS ↔ general stabilizer)

A matched pair of code-to-code transformations between ordinary CSS codes and
general stabilizer codes, related through the symplectic form. Doubling maps a
general stabilizer code with symplectic check matrix $H = (A \mid B)$ to the CSS
code with $H_X' = (A \mid B)$, $H_Z' = (B \mid A)$ on $2n$ qubits; halving is its
inverse on a CSS parent that admits a fixed-point-free qubit involution $\pi$
exchanging the two sector row spaces ($\pi(S_X) = S_Z$).

Both the doubling input and the halving output live outside the ordinary-CSS
state model, so neither transition can be a rule of line `stdCSS`. Both are
admitted on line `stdStab-1` (2026-12-11), whose second sort is the signless
stabilizer sort ([`STATE_MODEL.md`](STATE_MODEL.md) §7,
[`VERSIONING.md`](VERSIONING.md) §4.3). On that line the kernel IDs `C-SKIP`,
`C-DELETE-CHECK`, `C-ADD-CHECK` and `C-DIRECT-SUM` are also read on the
stabilizer sort (admitted by the maintainer decision of 2026-12-11, recorded in the decision log;
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2,
*Stabilizer-sort kernel rules*); no new taxonomy ID is minted for them. This is the global,
structured version of the failure mode the disposition identified for
`E-LOCAL-HADAMARD` (§2.12): sector-conjugating moves without a splitting
condition leave the CSS model. The records are therefore deferred to the
extended-state layer, not conditioned into it. The doubling here is distinct
from `A-DOUBLE` (§2.16), which maps a CSS code to a CSS code on $2n$ qubits;
whether the two doubling records factor through one another is an explicit open
question under the §3.8 criteria.

Cross-check: the qLDPC challenge's `[[144,10,16]]` entry in
`a worked example` does not perform a cover — its parent is a published
cover, and the operation applied to it is the abelian mirror construction, an
inversion-based instance of symplectic halving (read at challenge commit
`d5a2a7406f92841ae1129c7db228c4d6eac35892`).

Source: Lee–Okada–Maskara–Kasai–Zhou, arXiv 2609.30069 (§IV, Def. 3; parameter
effects Eq. 20), named 2026-09-29 in the non-CSS extension scoping note.


### Record: `X-SYMPLECTIC-DOUBLE` (symplectic doubling)

| Field | Description |
| --- | --- |
| **Status** | Admitted on line `stdStab-1` (2026-12-11); `contract-proved` (rung 6, maintainer decision of 2026-12-13, through `contract-stated`; restrictions in [`CLAIMS.md`](CLAIMS.md) and [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.101.2) |
| **Input** | A general stabilizer code on $n$ qubits presented by a symplectic check matrix $H = (A \mid B)$ with $AB^{\mathsf T} + BA^{\mathsf T} = 0$ |
| **Output** | A CSS code on $2n$ qubits with $H_X' = (A \mid B)$ and $H_Z' = (B \mid A)$ |
| **Operation** | Duplicate each qubit; split each mixed check into its $X$-half (on one copy) and $Z$-half (on the other) |
| **Conditions** | The input is a commuting stabilizer code ($AB^{\mathsf T} + BA^{\mathsf T} = 0$); the output is CSS by construction |
| **Parameter effects** | $n' = 2n$, $k' = 2k$, $d \le d_X', d_Z' \le 2d$ (`proved`, [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2o) |
| **Primitive / derived** | Primitive cross-sort command (stabilizer → CSS) of line `stdStab-1`, production `sdouble` ([`TERM_LANGUAGE.md`](TERM_LANGUAGE.md) §10) |
| **Formalization status** | Named 2026-09-29; card in [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2 (*Cross-sort rules*), hand derivations §4.83, re-discharge audit §4.101.2, Lean `StabilizerSort.lean` |
| **Partial inverse** | `X-SYMPLECTIC-HALVE`; total on doubled outputs, which always admit the copy-swap involution |

### Record: `X-SYMPLECTIC-HALVE` (symplectic halving)

| Field | Description |
| --- | --- |
| **Status** | Admitted on line `stdStab-1` (2026-12-11); `contract-proved` (rung 6, maintainer decision of 2026-12-13, through `contract-stated`; restrictions in [`CLAIMS.md`](CLAIMS.md) and [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.101.2) |
| **Input** | A CSS code on $2n$ qubits plus typed halving data: a fixed-point-free qubit involution $\pi$ with $\pi(S_X) = S_Z$ (a ZX duality of the parent) |
| **Output** | A general stabilizer code on $n$ qubits with symplectic check matrix $H_{\mathrm{halved}} = (A \mid B)$, where $H_X = (A \mid B)$ and $H_Z = (B \mid A)$ under the pairing induced by $\pi$ |
| **Operation** | Fold each $\pi$-pair of qubits to one qubit; a parent $X$-check's entries on the two members of a pair become the $X$- and $Z$-components of the corresponding folded check |
| **Conditions** | $\pi$ is fixed-point-free and exchanges the sector row spaces; the folded checks commute because parent CSS orthogonality gives $AB^{\mathsf T} + BA^{\mathsf T} = 0$. Existence of such a $\pi$ is a decidable linear-algebra property of the presented CSS state (a candidate future judgment, `not yet defined`), but the output is not representable in the ordinary-CSS model |
| **Parameter effects** | $n' = n_{\mathrm{in}}/2$, $k' = k_{\mathrm{in}}/2$, $\lceil d_{\mathrm{in}}/2 \rceil \le d' \le d_{\mathrm{in}}$, with $d_X = d_Z$ on every halving parent (`proved`, [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2o); encoding rate preserved; supplied check weights never increase (hand only) |
| **Primitive / derived** | Primitive cross-sort command (CSS → stabilizer) of line `stdStab-1`, production `shalve(π)` with $\pi$ an ordered list of pairs ([`TERM_LANGUAGE.md`](TERM_LANGUAGE.md) §10) |
| **Formalization status** | Named 2026-09-29; card in [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2 (*Cross-sort rules*), hand derivations §4.83, re-discharge audit §4.101.2, Lean `StabilizerSort.lean` and `SymplecticHalving.lean` (arbitrary halving data) |
| **Partial inverse** | `X-SYMPLECTIC-DOUBLE` (applicable to every halved output) |

## 4.4 Local/block-Clifford conjugation and normalization

### Record: `X-LOCAL-CLIFFORD`

| Field | Description |
| --- | --- |
| **Status** | Deferred extended-state operation |
| **Input** | A general stabilizer (or CSS) code plus a Clifford conjugation: a qubit permutation optionally composed with single-qubit or block Cliffords |
| **Output** | A code in the same state model as the input, or, for a CSS input, a general stabilizer code when the conjugation does not preserve the pure-sector form |
| **Operation** | Conjugate every stabilizer generator and logical representative by the supplied Clifford; transport the state's presentation along the resulting Pauli map |
| **Conditions** | The supplied Clifford must be typed (support, sector action, and any block structure). For a CSS input to remain CSS, each displayed generator must map to a pure $X$ or pure $Z$ operator; otherwise the result leaves the ordinary-CSS model. Whether this purity condition holds is checkable per presented state — the phase-insensitive model represents at most the per-qubit sector swap here, see §2.12's disposition |
| **Parameter effects** | $n$ and $k$ are preserved by any Clifford conjugation. The Pauli distance is preserved when the Clifford is a qubit permutation or single-qubit Clifford (block size $b=1$); for a block Clifford of block size $b>1$, $\lceil d/b \rceil \le d' \le b\,d$, with the maximum stabilizer weight moving within the same factor. Sector distances $d_X, d_Z$ are not defined for a non-CSS output. (Conditional on the Clifford type; no unconditional distance formula.) |
| **Primitive / derived** | A **presentation operation** of the extended-state / presentation layer (§7: a conjugation that preserves the code up to the chosen equivalence). The `X-` prefix marks this deferral type: the move leaves the ordinary-CSS state model in general, so it joins the extended-state layer rather than the CSS one. The CSS-preserving single-qubit instance (sector swap) is already `E-LOCAL-HADAMARD` |
| **Formalization status** | Named 2026-10-23 from the qLDPC challenge's Clifford-image provenance discipline: the `provenance.clifford_relabel_of` field (with the `clifford_block_size` companion) of the challenge's `schema/code.schema.json`, whose schema text records that such an image has the same $n$, $k$, and code space as its parent, that the verifier tests only the single-qubit case (`is_css_up_to_local_clifford`, in `verify/qldpc_verify.py`; the schema description names it), and that multi-qubit Clifford equivalence is not tested. Read at challenge commit `d5a2a7406f92841ae1129c7db228c4d6eac35892`; transition not specified |
| **Partial inverse** | The inverse Clifford conjugation, with the same typed data |

This record does not make arbitrary local Clifford conjugation a CSS-model
move. The challenge's own schema directs a code that is CSS up to local
Clifford to its CSS image, because the image carries the same information:
which sector-conjugating single-qubit deformations stay inside the model is
the disposition §2.12 already fixes, and this record does not re-derive it.
Block Cliffords and shears that do not preserve purity are deferred with the
rest of the extended-state layer. The record exists so the deferral is
explicit rather than implicit.

**Admitted input-side construction.** The CSS image of a stabilizer
code under declared block Cliffords is admitted as `L-CLIFFORD-IMAGE`
(`OPERATIONAL_SEMANTICS.md` §2 card, §4.55): it reads the stabilizer code and
the Cliffords and emits the CSS image when the image splits into pure-$X$ and
pure-$Z$ stabilizers. It transports no state, and the deferral of general
block-Clifford conjugation in the extended-state layer stands.

**Prior art (2026-11-09).** Wang & Krastanov, *Local Clifford equivalence to
CSS codes: Polynomial-time classification and conversion*, arXiv 2610.28737
(2026), gives a deterministic polynomial-time algorithm that decides whether
an arbitrary stabilizer code is locally Clifford-equivalent to a CSS code and
constructs the required single-qubit Clifford and CSS checks when it is,
preserving parameters and check sparsity for qLDPC codes; for graph states it
gives a bipartite-graph criterion in the local-complementation orbit. This is
the CSS-recovery instance of this record's single-qubit case: it supplies the
missing decision procedure and construction that the record previously left as
"transition not specified", without changing the extended-state-layer status of
general block-Clifford conjugation. It is evidence for the record, not a
discharge of any obligation.

## 4.5 Dressed quotient (extended-state constructor candidate)

### Record: `X-DRESSED-QUOTIENT`

| Field | Description |
| --- | --- |
| **Status** | Candidate extended-state constructor (not admitted; no taxonomy ID promotion, no grammar production) |
| **Input** | A parent Pauli stabilizer code together with a higher-form or cup-polynomial symmetry background (a class in $H^{q+1}(F;A)$ or a cup-polynomial defect) and, when applicable, a finite trivializing cover of the background |
| **Output** | A commuting-projector code (in general not a Pauli stabilizer code) on the quotient, possibly with non-abelian topological order such as $D(D_4)$ |
| **Operation** | The twist is an entangling diagonal circuit (CZ-type for quadratic defects, CCZ-type for cubic and higher); when a finite cover trivializes the background the code is a *dressed quotient* of the parent, with dressed Gauss laws replacing the parent's checks |
| **Conditions** | The parent must be a Pauli stabilizer code (or commuting-projector code for the non-trivializing-cover case); the background class / cup polynomial and the (optional) trivializing cover must be typed; the dressed Gauss laws must define a code (commutation of the dressed checks) |
| **Parameter effects** | Dressings have Clifford level at most one less than the degree of the twist; for cubic twists the code dimension is a count of solutions of quadratic equations in cup products (certifies the code is not a Pauli stabilizer code when the count is not a power of two); on tori and slabs the distance is linear in the size. General parameter formulas are constructor-specific and not yet stated |
| **Primitive / derived** | Constructor (extended-state layer) |
| **Formalization status** | Candidate record added 2026-11-09 from prior art (Hsin, arXiv 2611.09538v1; `PRIOR_ART.md`). No transition, no grammar production, no contract-index row beyond this record. Split off the `stdStab-1` work on 2026-12-11 and tracked separately: its output is a state of neither sort of line `stdStab-1`, so admission needs a third sort |
| **Partial inverse** | None stated; a cover/lift reconstruction would require retained background and cover data |

**Why it is a candidate rather than an alias.** Under [`spec/TAXONOMY.md`](TAXONOMY.md) §3.8 a named family earns its own record with a distinct input type, state update, CSS-orthogonality proof, parameter theorem, or quotient/action/boundary mechanism. The dressed quotient has all five: input type (parent + background class / cup polynomial + trivializing cover), state update (dressed Gauss laws in place of the parent's checks, producing a non-CSS commuting-projector code), orthogonality proof (the dressed Gauss laws), parameter theorem (point count of cup-product solutions; Clifford-level bound), and a quotient mechanism distinct from the monomial quotient (entangling-circuit dressing rather than a monomial-Clifford action). It is not representable in $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$ and therefore cannot be a CSS-level move; it joins the extended-state layer alongside `X-SYMPLECTIC-DOUBLE`/`HALVE` and `X-LOCAL-CLIFFORD`. Its flat/monomial counterpart is the specialization of `A-QUOTIENT` recorded in `ROADMAP.md` (*Candidate specialization recorded from prior art*, 2026-11-09).

## 4.6 Weight reduction to subsystem codes

### Record: `X-WEIGHT-REDUCTION`

| Field | Description |
| --- | --- |
| **Status** | Deferred extended-state operation (candidate; no taxonomy promotion beyond this record) |
| **Input** | A stabilizer code (CSS or general) plus an embedding of its Tanner graph into a target graph |
| **Output** | A subsystem code whose checks are 3-local (weight at most 3), with related parameters |
| **Operation** | Reduce check weights by introducing gauge qubits / gauge operators via layer codes, so that the resulting code is a subsystem code on the embedded graph |
| **Conditions** | The Tanner-graph embedding and the layer-code data must be typed; the result is a subsystem code, so gauge and stabilizer centers must be tracked (extended state) |
| **Parameter effects** | $n$ may grow by the embedding/layer overhead; check weight drops to at most 3; distance and rate are related to the input's but not preserved exactly — constructor-specific hypotheses required |
| **Primitive / derived** | Candidate transformation of the extended-state layer (produces a subsystem code from a stabilizer code) |
| **Formalization status** | Candidate record added 2026-11-09 from prior art (Yuan, Baspin & Williamson, *Quantum Weight Reduction with Layer Codes*, arXiv 2603.04883 (2026); Hastings, arXiv 2102.10030; arXiv 2410.10194). No transition, no grammar production. Requires the subsystem/gauge state model of §4.1/§4.2; Gate 6 admission of the extended-state layer precedes any promotion |
| **Partial inverse** | None stated; recovering the input stabilizer code would require un-gauging the introduced gauge operators |

**Why it is a candidate rather than an alias.** Under `spec/TAXONOMY.md` §3.8 a named operation earns its own record with a distinct input type, state update, orthogonality proof, parameter theorem, or quotient/action/boundary mechanism. Weight reduction has a distinct output type (subsystem code vs. stabilizer code), a distinct state update (gauge operators are introduced), and distinct parameter behaviour (weight drops to 3 at the cost of block-length overhead). It is not representable in $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$ because gauge groups and stabilizer centers have no field there, so it joins the extended-state layer alongside `X-GAUGE-FIX` and `X-SUBSYSTEM`. It is not a CSS-model move and is not an instance of `C-ADD-CHECK`. Keep this subsystem weight-reduction reading distinct from the stabilizer-CSS layer-code constructor candidate `L-LAYER-CODE` (§3.8a; Williamson–Baspin, arXiv:2309.16503v1): both name the same geometric family, but `L-LAYER-CODE` outputs a stabilizer CSS code rather than a subsystem code.

**Specialization note — Hastings weight reduction for stabilizer-CSS cells (2026-12-03; provenance: `../qldpc-challenge` `fieldnotes/2026-09-08-check-deletion-campaign-retrospective.md`, 2026-12-02 audit).**
The challenge corpus uses Hastings-style weight reduction (*"9plus→8 via Hastings weight reduction (copying/gauging/coning — keeps k, usually d, pays constant-factor n)"*) to enter weight-8 stabilizer-CSS board cells.
- *Calculus placement.* While the copying step is expressible via `E-EXTEND` (adding ancilla qubits and rows), the gauging and coning steps belong to the extended-state layer (§4.6 / §4.7). No transition, grammar production, or planner-reachable derived command is admitted (`taxonomy-only`).
- *Open question (CSS output):* Whether a CSS-output instance exists — and under which copying, gauging, and coning choices the resulting code remains a stabilizer CSS code representable in $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$ rather than a subsystem or non-CSS code — is `open` and is not answered by this record.
- *Parameter and evidence boundary.* The challenge usage is cited as `empirical` provenance only. No unconditioned $d$-preservation claim or distance cell is admitted ("usually $d$" is not a judgment cell).

## 4.7 Gauging and logical measurement by gauging

### Record: `X-GAUGING`

| Field | Description |
| --- | --- |
| **Status** | Deferred extended-state operation |
| **Input** | A CSS parent code, typed symmetry data (a Clifford or finite-order symmetry factoring into operations on disjoint matter blocks of bounded size), a connected gauging graph \(G=(V,E)\) on those blocks, and (for Clifford symmetries) completion data: central checks \(\mathsf K_a\), an order on noncommuting pairs, and one completion qubit per conflicting pair |
| **Output** | A gauged stabilizer code on matter, gauge, and completion qubits, whose checks are the completed Gauss operators, flux operators, modified parent stabilizers, central checks, and pinning checks; together with the data needed for ungauging (gauge qubit \(Z\)-basis readout and a vertex correction). The output is not, in general, an ordinary CSS code: modified parent stabilizers and completion factors are mixed/Clifford checks |
| **Operation** | Gauge a symmetry of the parent code: introduce gauge qubits on the edges of \(G\), modify the parent stabilizers along chosen paths, and (for Clifford symmetries) add completion qubits so the raw checks commute. Ungauging measures the gauge qubits and applies a vertex correction to return to the parent code space |
| **Conditions** | The symmetry must preserve the parent code space and factor into block operations of bounded size; the gauging graph must be connected and its paths chosen for the modified parent stabilizers; raw checks must satisfy the commutator relation \(C_i C_j = \mathsf K_{ij} C_j C_i\) with \(\mathsf K_{ij}\in\langle \mathsf K_a\rangle\); completion qubits are pinned in their \(+\) eigenspace on the code space; the resulting full family must be mutually commuting; the output code space and distance must be preserved as stated under the construction hypotheses. The construction also supplies bounded-depth extraction circuits and detection tests for repeated rounds |
| **Parameter effects** | \(n_{\text{gauged}} = n + |E(G)| + c\) with \(c\) completion qubits; \(n_{\text{meas}} = M_{\text{raw}} + c\) measurement ancillas. Each conflict adds one completion qubit and one pinning-check ancilla. Completion preserves the LDPC property with bounded weight and incidence when the raw family has them. The code-space projection satisfies \(d(\widehat P_g)=d(P_g)\) under the construction's hypotheses (conditional; not an automatic calculus judgment). Clifford raw checks can be measured at level three or below after completion; qudit variants give hierarchy bounds in prime dimensions. The construction is also used for logical measurement of the symmetry with circuit fault distance \(\Omega(d)\) in \(O(d)\) rounds under the stated graph and circuit conditions |
| **Primitive / derived** | Candidate extended-state constructor / transformation; not a CSS-model move. It is not a measurement procedure in the calculus's sense, but its code construction is recorded here so the deferral is explicit |
| **Formalization status** | Taxonomy-only. Source: Wang, *Commuting-check gauging for fault-tolerant logical measurements*, arXiv:2611.12236v1 (2026). No grammar production, no typed transition, no obligation, and no claim status beyond this record. Circuit realizations, extraction schedules, gate orders, and fault-response certificates have no field in \(C=(Q,X,Z,\mathsf{pres},\mathsf{used})\) and remain not yet defined here |
| **Partial inverse** | Ungauging returns to the parent code space under the construction's readout and correction data; generally requires retained graph, path, completion, and measurement data |

This record does not make gauging a calculus operation. The parent is CSS, but the gauged output leaves the ordinary-CSS model, so it joins the deferred extended-state layer alongside `X-GAUGE-FIX`. The paper's fault-tolerance and circuit-distance statements are evidence about the construction, not proofs of calculus claims, and they do not enter the judgment layer without a Gate 6 admission decision and supplied hypotheses. Circuit-level content is a non-goal of the first phase and is recorded here only as scope context.

## 4.9 Entanglement-assisted locally recoverable codes (candidate)

### Record: `X-EAQLRC`

| Field | Description |
| --- | --- |
| **Status** | Deferred extended-state constructor candidate (taxonomy-only, rung 1); not admitted; no grammar production |
| **Input** | Two classical codes (without the ordinary dual-containing/self-orthogonality condition) plus pre-shared maximally entangled pairs, plus locality data |
| **Output** | An entanglement-assisted CSS-like code with locality $r$. Its extended check matrices $[H_X \mid F_X]$ and $[H_Z \mid F_Z]$, with $-H_X H_Z^{T} = F_X F_Z^{T}$ and $c = \mathrm{rank}(H_X H_Z^{T})$, are CSS on $Q \sqcup B$ (source, Lemma 3 and Eq. (6)). The restriction to $Q$ alone is in general not orthogonal |
| **Operation** | Relax the dual-containing constraint by assuming noiseless halves of pre-shared entangled pairs; build extended stabilizers with controlled supports; derive a CSS-like construction from two classical codes without the ordinary dual-containing condition |
| **Conditions** | The sufficient support conditions on extended stabilizers must hold. The receiver register $B$ must be typed as noiseless, and $C$ has no field for that |
| **Parameter effects** | Constructor-specific; includes locality upper bounds and a Singleton-like bound for CSS-like EAQLRCs, with optimal families from $\ell$-intersection pairs of MDS codes and block parity-check matrices. Distance and rate depend on the classical inputs and the entanglement resource |
| **Primitive / derived** | Candidate constructor of the extended-state layer |
| **Formalization status** | Taxonomy-only. Candidate record added 2026-11-26 from prior art (Li, Ling, Lu, Luo & Zhu, arXiv 2607.27091 (2026)). No transition, no grammar production, no obligation. The subset-relative distance and locality properties (a shape change under [`VERSIONING.md`](VERSIONING.md) §4.1) and the typed noiseless-register designation that admission would need are **not pursued** by maintainer decision on 2026-12-09 (recorded in the decision log): nothing in the calculus produces such a state, and they have no use for code discovery |
| **Partial inverse** | None stated |

**Why it is a candidate rather than an alias.** Under §3.8 the family has a distinct input type (classical codes + entanglement resource, with the dual-containing condition dropped), a distinct state update (extended stabilizers rather than ordinary CSS checks), and distinct parameter theorems (locality bounds, Singleton-like bound). The extended rows themselves are a CSS state on $Q \sqcup B$. What $C=(Q,X,Z,\mathsf{pres},\mathsf{used})$ cannot carry is the designation of $B$ as noiseless and the distance and locality counted on $Q$ only, so the record is filed with the extended-state layer for data beyond $C$, not for a non-CSS state. It is not an instance of `L-NESTED-CSS` or `C-ADD-CHECK`.

---

# Gate 7 constructor signatures

The fifteen Gate 7 candidate constructors (`A-PRODUCT`, `A-CONCAT`,
`A-DOUBLE`, `A-QUOTIENT`, `L-HGP`, `L-LIFTED`, `L-NESTED-CSS`, `L-TILE`,
`L-TANNER`, `L-BALANCED`, `L-GROUP-ALGEBRA`, `X-SYMPLECTIC-DOUBLE`,
`X-SYMPLECTIC-HALVE`, `X-SUBSYSTEM`, `X-GAUGE-FIX`) are recorded in the taxonomy: each states the typed objects it consumes, the obligations it
incurs, and whether its inputs are constructive or axiomatic. `X-LOCAL-CLIFFORD`
is excluded because it is not constructor-shaped.

The signature record itself admitted no constructor; ten of the fifteen
(`L-HGP`, `L-LIFTED`, `L-GROUP-ALGEBRA`, `A-CONCAT`, `L-BALANCED`, `L-TANNER`,
`L-TILE`, `A-PRODUCT`, `A-DOUBLE`, `L-NESTED-CSS`) were subsequently admitted
at rung 3 (`transition-defined`) in 2026-11-11/13 (
[`CLAIMS.md`](CLAIMS.md)), while the remaining five stay at rung 1
(`taxonomy-only`). Promotion above rung 1 remains maintainer work.

# Gate 7 decision matrices

Recorded 2026-11-24 as inputs to the Gate 7 decision, which was ratified on
2026-11-26 for `stdCSS-3` on these inputs
([`GATES.md`](GATES.md) §10, *Gate 7*). Neither matrix adds a production, a
transition, a judgment cell, or a consumer path.

## Typed-input decision matrix

**Argument kinds.** Each argument of a production is one of three kinds.

- A *lower-level object* is a finite object from outside the state sort: a
  binary matrix, a finite group presentation, a group-algebra element or
  matrix, a group action, local codes with vertex embeddings, tiles with
  placements and boundary rules, a qubit-label set, a lift size with block
  descriptors, a new row support, or an invertible matrix.
- A *state expression* is evaluated to a presented state.
- *Selection data* refers into the value of a state expression: a displayed
  identifier, a qubit of $Q$, a sector, a subset or partition of $Q$, a map
  between two evaluated namespaces, or a wiring keyed by displayed
  identifiers. It is well-typed only relative to that state and is checked
  against it.

**Statuses.** A production is **required** when it takes at least one
lower-level object, which no presented state determines and the term must
therefore supply. It is **derived** when every argument is a state expression
or selection data, so it needs no lower-level object. An argument is
**optional** when the card states a default for it, computed from the other
arguments. The optional status is recorded beside the primary one.

**Decision recorded.** Typed inputs stay arguments of their production or
command. None becomes a field of $C=(Q,X,Z,\mathsf{pres},\mathsf{used})$
([`STATE_MODEL.md`](STATE_MODEL.md) §1). Constructor-side data that a state does
not carry, such as the PP-parameter bundle of `PP-SCALE`, is supplied with the
term and is never read from the state ([`TERM_LANGUAGE.md`](TERM_LANGUAGE.md) §1).
Priced hypotheses are judgment inputs, never production arguments; see
*Conditional cells* below the table.

| ID | Production | Lower-level objects | State expressions and selection data | Status | Why |
| --- | --- | --- | --- | --- | --- |
| `L-HGP` | `hgp(H₁, H₂)` | $H_1$, $H_2$ binary, all dimensions $\ge 1$ | — | required | The output is a function of two classical parity-check matrices. No CSS state is an input. |
| `L-LIFTED` | `lift_G(A, B)`, `lift_{G;H}(A, B)` | $G$ (cyclic orders, multiplication table, or permutation generators); $A$ over $\mathbb{F}_2[G]$; $B$ over $\mathbb{F}_2[G]$, or over $\mathbb{F}_2[N_G(H)]$ with $H$; $H \le G$ by generators | — | required; $H$ optional (default $\{e\}$, the regular lift) | The group and the algebra entries fix the lift. Over the trivial group the term reads as `hgp(A, B)`. |
| `L-GROUP-ALGEBRA` | `twoblock_G(a, b)` | $G$; $a, b \in \mathbb{F}_2[G]$ | — | required | The $1 \times 1$ restriction of the `L-LIFTED` input: `twoblock_G(a, b)` equals `lift_G((a), (b*))` row for row (`OPERATIONAL_SEMANTICS.md` §4.34, §4.44). |
| `L-BALANCED` | `balanced_G(H₁, α₁; H₂, α₂)` | $G$; $H_1$, $H_2$; a right action $\alpha_1$ and a left action $\alpha_2$ | — | required | Equivariance is a typing condition, so an input that fails it is malformed. The actions are part of the input type and are not checked against a state. |
| `L-TANNER` | `tanner(n; Λ_X, Λ_Z; ι_X, ι_Z)` | $n$; local codes $\Lambda_X$, $\Lambda_Z$; vertex embeddings $\iota_X$, $\iota_Z$ | — | required | The incidence structure is the input. Commutation is an applicability premise (no derivation when it fails), and no expansion hypothesis is an input. |
| `L-TILE` | `tile(τ; α; β)` | tiles; placements; identifications and removed checks | — | required | The cellulation is the input. Interface orthogonality is an applicability premise. |
| `L-NESTED-CSS` | `nested(H_X, H_Z)` | $H_X$, $H_Z$, each with at least one row, with equally many columns | — | required | The two classical codes are the input. Nesting is an applicability premise. |
| `L-MAPPING-CONE` | `cone(∂_A, ∂_B, f₁, f₀)` | four binary matrices | — | required | Two two-term complexes and a chain map. The chain-map identity is an applicability premise. |
| `L-PAIR-PARTITION` | `pair_partition(p; B_X, B_Z)` | $p$; block matrices of affine descriptors | — | required | The affine permutation blocks are the input. The pairing condition is an applicability premise. |
| `L-BRUHAT` | `bruhat(M; w₁, …, w_r; p)` | a crystallographic Coxeter matrix $M$; reduced words $w_j$; a degree $p$ | — | required | The Coxeter data fix the Bruhat order and the selection. Orthogonality is derived from thinness, and a word that is not reduced is malformed. |
| `L-MONOMIAL` | `monomial(m; Δ; Γ)` | $m$; generator subsets of $\Delta$ and $\Gamma$ | — | required | The two downsets fix both check matrices. $\varnothing \in \Gamma \subseteq \Delta \subseteq \Delta^\perp$ is a typing condition. |
| `L-BOOTSTRAP` | `bootstrap(H₁, …, H_p; q, w; sols)` | $p \ge 2$ binary matrices; $q$, $w$; solutions $(I_l, P_l)$ | — | required | The classical inputs and the solutions fix the complex. The bootstrap equation is an applicability premise. |
| `L-SHEAF` | `sheaf(X, F; i)` | cells with dimensions and stalk dimensions; face relations with restriction maps; the degree $i$ | — | required | The cell complex and the sheaf are the input. The cochain condition in degree $i$ is an applicability premise. |
| `L-CLIFFORD-IMAGE` | `clifford(n; b; U; S)` | Pauli generators $S$ on $n$ qubits (signs omitted); block size $b \mid n$; $n/b$ symplectic $2b \times 2b$ block Cliffords $U$ | — | required | The stabilizer code and the declared block Cliffords are the input; the output is the CSS image, with the split and commutation premises checked |
| `L-EMPTY` | `empty` | none | none | derived (nullary) | The output is fixed, so nothing is supplied. |
| `L-FREE` | `free(Q)` | a finite label set $Q \subset \mathbb{N}$ | — | required | The qubit namespace is the whole input, and no state precedes it. |
| `PP-SCALE` | `pp_scale(e; P)` | $P$; the PP-parameter bundle or the target block matrices | $e$, a PP-presented state | required | The PP presentation is constructor-side data that $C$ does not carry, so it cannot be read off the value of $e$. |
| `A-CONCAT` | `concat(e_O, e_I; B⃗)` | — | $e_O$, $e_I$; the block list $\vec B$, a partition of $Q_O$; the representatives | derived; representatives optional | Every argument is read from or checked against the two factors. The representatives default to the dual logical bases of the inner level data. Non-CSS inner codes are not inputs (§2.14). |
| `A-PRODUCT` | `product(e_A, e_B)` | — | $e_A$, $e_B$ | derived | The product structure is fixed as the CSS tensor product. The output depends on the two displays (`OPERATIONAL_SEMANTICS.md` §4.35). |
| `A-DOUBLE` | `double_{w,s}(e)` | — | $e$; the wiring $w$, keyed by displayed identifiers; the flag $s$ | derived; $s$ optional | The wiring names subsets of displayed supports. $s$ defaults to absent, and the empty wiring gives the plain two-sheet cover. |
| `A-PULLBACK` | `pullback(e₁, e₂, e_I; φ₁, φ₂)` | — | $e_1$, $e_2$, $e_I$; total qubit maps $\phi_1$, $\phi_2$ | derived | The maps run between the namespaces of the evaluated states. The morphism property is an applicability premise. |
| `A-PUSHOUT` | `pushout(e₁, e₂, e_S; ψ₁, ψ₂)` | — | $e_1$, $e_2$, $e_S$; total qubit maps $\psi_1$, $\psi_2$ | derived | As for `A-PULLBACK`. |
| `C-DIRECT-SUM` | `e₁ ⊕ e₂` | — | $e_1$, $e_2$ | derived | The disjointness of the namespaces and of `used` are premises. |
| `E-GLUE` | `glue(e₁, e₂; u⃗)` | the seam checks $(\tau_i, \mathrm{supp}_i)$ | $e_1$, $e_2$ | required | The seam supports are new rows that neither factor carries. The seam certificate is a judgment input (`JUDGMENT_LAYER.md` §2e), not an argument. |
| `C-SKIP` | `skip` | none | none | derived (nullary) | Nothing to supply. |
| `C-DELETE-CHECK` | `delete_r` | — | $r$, a displayed identifier | derived | The deleted row is selected from the display. |
| `C-ADD-CHECK` | `addStab_r` | the new row $r$ (sector and support in $Q$) | — | required | The added support is new data that the state does not carry. |
| `E-GRAFT` | `graft(q, τ; r⃗)` | — | $q$, $\tau$, the ordered list $\vec r$ | derived | The set of rows in $\vec r$ is fixed by $(q, \tau)$. Their order is selection data. |
| `E-PEEL` | `peel(q, τ; r)` | — | $q$, $\tau$, $r$ | derived | $r$ is the unique displayed $\tau$-row containing $q$. |
| `E-PUNCTURE` | `puncture(q)` | — | $q$ | derived | The punctured qubit is selected from $Q$. |
| `E-EXTEND` | `extend(Δ; u⃗)` | the fresh labels $\Delta$; the added rows $(\tau_i, \mathrm{supp}_i)$ | — | required | The new qubits and supports are not in the state. |
| `E-LOCAL-HADAMARD` | `hadamard(T)` | — | $T \subseteq Q$ | derived | $T$ is selected from $Q$. The row-space splitting guard is an applicability premise, not an argument. |
| `P-REBASE` | `rebase(τ; M)` | $M \in \mathrm{GL}(m, 2)$ | $\tau$ | required | The size $m$ is read off the display, but the entries of $M$ are not. |
| `C-COLUMN-CNOT` | `cnotSwap(U)` | $U \in \mathrm{GL}(Q, 2)$ | — | required | $U$ is the argument of the command and the source of its computed distance window (`JUDGMENT_LAYER.md` §2k). |
| `P-RELABEL` | `relabel(σ)` | the image labels $\sigma(Q)$ | the source labels, exactly $Q$ | required | The new labels are not in the state. The sources are checked against $Q$. |
| `E-DECOUPLE` | `decouple(L; q; A; γ; T_X, T_Z)` | the periods $L$, the site count $q$, the ancilla sectors $A$, the circuit $\gamma$, the target matrices | — | required | The torus reading, the circuit, and the target are not in the state. The torus presentation $|Q| = q\,|G|$ and the span certificate are applicability premises. |
| `A-QUOTIENT` | `quotient(e; α)` / `coequalize(e; f, g)` | — | $e$; the action $\alpha$ (permutation group on $Q$) or identification pairs $(q_1, q_2) \in Q \times Q$ | derived | Every permutation or pair is read against the value's namespace. Freeness and $G$-invariance (for `quotient`), and projected row commutation (for both), are applicability premises. |
| `E-SPLIT` | `split(Q_A; R)` | — | $Q_A \subseteq Q$ (qubit block), $R$ (displayed cut-row identifiers) | derived | Both $Q_A$ and $R$ are selection data checked against the state ($Q_A \subseteq Q$, every $r \in R$ displayed, $R$ covering every crossing row); no lower-level object is supplied. The optional `split_block_intervals` pricing hypothesis is a judgment input (`JUDGMENT_LAYER.md` §2c), not a command argument. |
| `C-SEQUENCE` | `m₁ ; m₂` | — | — | that of its steps | The arguments are those of $m_1$ and $m_2$, so the term is required when either step is. |

**Not admitted on line `stdCSS`.** `X-SYMPLECTIC-DOUBLE`, `X-SYMPLECTIC-HALVE`,
`X-SUBSYSTEM`, and `X-GAUGE-FIX`, the remaining candidates of the signature
record, have no `stdCSS` production. `X-SYMPLECTIC-DOUBLE` and
`X-SYMPLECTIC-HALVE` have cross-sort productions on line `stdStab-1`
(`sdouble`, `shalve(π)`, [`TERM_LANGUAGE.md`](TERM_LANGUAGE.md) §10). Their typed-input status is therefore not yet defined. Their
signatures are recorded in `CONSTRUCTOR_SIGNATURES.md`. `A-QUOTIENT` has a row
above for its admitted CSS-preserving instances (`quotient(e; α)` and `coequalize(e; f, g)`); its general umbrella record is closed. `P-RELABEL` gained its row on 2026-11-27, when it became a command
([`TERM_LANGUAGE.md`](TERM_LANGUAGE.md) §2).

**Conditional cells.** The conditional Gate 6 cells
([`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2f) and the conditional constructor
cells (§2g.1) take hypotheses that the consumer supplies: prices, avoidance
minima, seam certificates, factor witnesses, and sourced lower bounds. These are
judgment inputs, not typed inputs. No production takes one as an argument
([`TERM_LANGUAGE.md`](TERM_LANGUAGE.md) §2). A missing hypothesis leaves the cell
`unavailable` or `not yet defined` rather than making the term malformed, and the
consumer checks the shape of a hypothesis, not its truth.

**Dimension reading.** The `L-HGP` and `L-NESTED-CSS` cards state that their
matrices are nonempty. The `L-LIFTED`, `L-BALANCED`, and `L-MAPPING-CONE` cards
leave this implicit. The transcription rejects an empty matrix or an empty row
(`_binary_matrix` and `_algebra_matrix` in `machine/constructors.py`). The
family-closure matrix below uses that reading and marks each verdict that
depends on it.

## Family-closure matrix

**The question.** Let $F$ be a family and $m$ a transformation. Is $F$ closed
under $m$, that is, is every output of $m$ on a member of $F$ again a member?

**Membership is code-level.** No field of $C$ records a family, so membership
has to be read off the state. At the level of presented states (`≡`) closure
already fails for `C-DELETE-CHECK`. Every constructor in the matrix mints its
identifiers from an empty `used`, so in each output `used` is the set of
displayed identifiers. After $\mathrm{delete}_r$ the retired identifier $r$ stays in
`used` while it is no longer displayed (`OPERATIONAL_SEMANTICS.md` §2,
`C-DELETE-CHECK`). The matrix therefore reads membership on codes. A state $C$
is in $F_c$ when some well-typed input of constructor $c$ that has a derivation
evaluates to a state with as many qubits as $C$ and, under some bijection of
the qubits, the same $X$ and $Z$ row spaces. The display, the identifiers,
`used`, and the qubit labels are ignored. For a binary transformation
(`C-DIRECT-SUM`, `E-GLUE`), closure means that two members on disjoint
namespaces give a member. A relabeled copy of a member is a member.

**The families.**

- *HGP, lifted, balanced, Tanner, tile, nested CSS, and mapping cone* are
  $F_c$ for $c$ = `L-HGP`, `L-LIFTED`, `L-BALANCED`, `L-TANNER`, `L-TILE`,
  `L-NESTED-CSS`, and `L-MAPPING-CONE`.
- *Decoupling* is the class of translation-invariant CSS codes of
  [`DECOUPLING_CONSTRUCTOR.md`](../design/DECOUPLING_CONSTRUCTOR.md). No
  production or state field defines it: $C$ has no lattice and no translation
  action. The command `E-DECOUPLE` (2026-11-27) reads a torus from its
  argument, not from the state, so it defines no family.
- *Gate realization* is, for a fixed gate $U$ on a fixed $Q$
  ([`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2h), the family
  $G_U = \{C \text{ on } Q : \mathsf{preserves}_U(C)\}$. It depends on the labels by
  definition, since $U$ acts on named qubits.

**Verdicts.**

- *closed*: `proved`, with the derivation in this section or the cited one.
- *closed when …*: `proved` under the stated side condition.
- *not closed*: the closure claim is `false`, and the counterexample is
  recorded.
- *open*: no derivation in either direction; evidence `open`.
- *not yet defined*: the family, or the action of $m$ on it, has no definition
  in this state model; `not-applicable`.

The rows are the fourteen admitted transformations other than `C-SEQUENCE`,
including `E-DECOUPLE` (2026-11-27), together with `P-RELABEL`, a command
since 2026-11-27. `A-QUOTIENT` is an expression constructor, like `A-DOUBLE`,
and has no row. Closure under
`C-SEQUENCE` follows from closure under each step, so it has no row of its
own. Every counterexample below is a one-step term.

**What this matrix does not do.** It enters no judgment cell and no consumer
path. Family closure as a carried judgment, family-level completeness, and
amplified distance lower bounds remain `unavailable`, as stated in
[`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2j and §2l and in
[`SCOPE.md`](../design/SCOPE.md) §4. A *closed* verdict says only that the
output code is again a member. It transports no parameter, distance, or
witness.

| Transformation | HGP | lifted | balanced | Tanner | tile | nested CSS | mapping cone | decoupling | gate realization |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `C-SKIP` | closed (L1) | closed (L1) | closed (L1) | closed (L1) | closed (L1) | closed (L1) | closed (L1) | not yet defined | closed (GR1) |
| `P-RELABEL` | closed (L1) | closed (L1) | closed (L1) | closed (L1) | closed (L1) | closed (L1) | closed (L1) | not yet defined | not closed for a fixed $U$ (GR3); closed when $U$ is relabeled with the state |
| `P-REBASE` | closed (L1) | closed (L1) | closed (L1) | closed (L1) | closed (L1) | closed (L1) | closed (L1) | not yet defined | closed (GR1) |
| `C-DELETE-CHECK` | not closed (H2) | not closed (H2) | open (B) | closed (U) | closed (U) | closed (U) | closed (U) | not yet defined | not closed (GR4) |
| `C-ADD-CHECK` | not closed (H1) | not closed (H1) | open (B) | closed (U) | closed (U) | closed (U) | closed (U) | not yet defined | not closed (GR6); closed iff $\Phi_{J(s)}(l) \in \pi\mathbb{Z}$ for every $l \in \Lambda(\mathcal{S}(C'), J(s))$, decided for rational angles (§2h, Corollary 7.1; in particular when every generator commutes with the added row, or when all angles are $\pi/4$ and $V_s \in \mathcal{S}(C')$) |
| `C-DIRECT-SUM` | closed when the summands share a factor matrix (H6); otherwise open | open | open (B) | closed (U) | closed (U) | closed (U) | closed (U) | not yet defined | closed when $U$ is supported on one summand and read as the identity on the other, the one namespace change §2h transports |
| `E-GRAFT` | open | open | open (B) | closed (U) | closed (U) | closed (U) | closed (U) | not yet defined | not yet defined (GR5) |
| `E-PEEL` | not closed (H4) | not closed (H4) | not closed (H4) | not closed at $n = 1$; closed on $n \ge 2$ (U1) | not closed at $n = 1$; closed on $n \ge 2$ (U1) | not closed at $n = 1$; closed on $n \ge 2$ (U1) | not closed at $n = 2$; closed on $n \ge 3$ (U2) | not yet defined | not yet defined (GR5) |
| `E-PUNCTURE` | not closed (H3) | not closed (H3) | not closed (H3) | not closed at $n = 1$; closed on $n \ge 2$ (U1) | not closed at $n = 1$; closed on $n \ge 2$ (U1) | not closed at $n = 1$; closed on $n \ge 2$ (U1) | not closed at $n = 2$; closed on $n \ge 3$ (U2) | not yet defined | not yet defined (GR5) |
| `E-EXTEND` | not closed (H1) | not closed (H1) | open (B) | closed (U) | closed (U) | closed (U) | closed (U) | not yet defined | not yet defined (GR5) |
| `E-LOCAL-HADAMARD` ($T = Q$) | closed (H7) | closed (H8) | open (B) | closed (U) | closed (U) | closed (U) | closed (U) | not yet defined | not closed (GR2) |
| `C-COLUMN-CNOT` | open | open | open (B) | closed (U) | closed (U) | closed (U) | closed (U) | not yet defined | not closed (GR3) |
| `E-GLUE` | not closed (H5) | not closed (H5) | open (B) | closed (U) | closed (U) | closed (U) | closed (U) | not yet defined | not yet defined (GR5) |
| `E-SPLIT` | not closed (H2) | not closed (H2) | open (B) | closed (U) | closed (U) | closed (U) | closed (U) | not yet defined | not closed (GR4) |
| `E-DECOUPLE` | open | open | open (B) | closed (U) | closed (U) | closed (U) | closed (U) | not yet defined | not yet defined (GR5) |

`E-LOCAL-HADAMARD` at $T = \varnothing$ is the identity and falls under (L1). The
split-subset instance has no row here: its family-closure verdicts are
not yet defined. The
mapping-cone column, and the lifted and balanced verdicts that rest on (J1) or
(J2), use the nonempty-matrix reading of the typed-input matrix above. The
instance checks and the counterexamples are replayed in
[`test_family_closure.py`](../machine/test_family_closure.py). That agreement is
evidence that the derivations are transcribed as stated. It is not a proof.

**(L1) Transformations that keep the code.** `C-SKIP` leaves the state
unchanged. `P-REBASE` leaves both row spaces unchanged
(`OPERATIONAL_SEMANTICS.md` §4.26, *Row space*). `P-RELABEL` is a bijection of
the qubits, and membership is invariant under such bijections by definition.
Each therefore maps a member to a member. ∎

**(U) The universal families.** Write $\mathrm{CSS}_{\ge c}$ for the well-formed
CSS states on at least $c$ qubits.

- $F_{\mathrm{nested}} = \mathrm{CSS}_{\ge 1}$. The card requires $n \ge 1$, so
  $F_{\mathrm{nested}} \subseteq \mathrm{CSS}_{\ge 1}$. Conversely, relabel a state
  with $n \ge 1$ onto $\{0, \ldots, n-1\}$ in order. It then has the code of
  $\mathrm{nested}(H_X, H_Z)$, where the rows of $H_X$ and $H_Z$ are its displayed
  rows and a sector with no displayed row is given by one zero row. The premise
  is I1 (`OPERATIONAL_SEMANTICS.md` §4.36, *Relation to `L-TANNER`*, the
  genericity statement).
- $F_{\mathrm{Tanner}} = \mathrm{CSS}_{\ge 1}$. By §4.36,
  $\mathrm{nested}(H_X, H_Z) = \mathrm{tanner}(n; H_X, H_Z; \iota, \iota)$ with
  $\iota$ the identity embedding, so $F_{\mathrm{nested}} \subseteq F_{\mathrm{Tanner}}$.
  The card requires $n \ge 1$.
- $F_{\mathrm{tile}} = \mathrm{CSS}_{\ge 1}$. Take one tile with $t = n$ local
  qubits whose local $X$- and $Z$-row supports are the displayed supports of $C$
  relabeled onto $\{0, \ldots, n-1\}$, one placement on the sites
  $0, \ldots, n-1$, and no identifications or removed checks. The site classes
  are then the sites, the natural rows are the displayed rows, and interface
  orthogonality is I1 of $C$. In the other direction, the card requires $t \ge 1$
  and a nonempty list of placements, so every output has $n \ge 1$.
- $F_{\mathrm{cone}} = \mathrm{CSS}_{\ge 2}$, under the nonempty-matrix reading.
  Every output has $n = a_0 + b_1 \ge 2$. Conversely, take a state with $n \ge 2$
  and check matrices $H_X$ and $H_Z$ (one zero row for an empty sector). Put
  $a_0 = n - 1$ and $b_1 = 1$. Let $\partial_A$ be $H_Z$ without its last column,
  $f_1$ the last column of $H_Z$, $f_0$ the transpose of $H_X$ without its last
  column, and $\partial_B$ the transpose of the last column of $H_X$. By the card,
  the natural $Z$-rows are then the rows of $H_Z$ and the natural $X$-rows are
  the rows of $H_X$. At row $j$ of $H_Z$ and row $r$ of $H_X$, the chain-map
  premise reads
  $\sum_{i < n-1} H_Z[j, i] H_X[r, i] = H_Z[j, n-1] H_X[r, n-1]$. Over
  $\mathbb{F}_2$ this is $H_Z H_X^{T} = 0$, which is I1.
- $F_{\mathrm{sheaf}} = \mathrm{CSS}_{\ge 0}$ for $F_c$ with $c$ = `L-SHEAF`
  (recorded 2026-11-27). Take a state with $n \ge 0$ qubits, relabeled onto
  $\{0, \ldots, n-1\}$, and check matrices $H_X$, $H_Z$ (its displayed rows;
  an empty sector has none). Take one cell of dimension $0$ per row of $H_X$,
  one of dimension $1$ per qubit, and one of dimension $2$ per row of $H_Z$,
  all with stalk $1$, one face relation with map $(1)$ per nonzero entry, and
  degree $1$. By the card, the natural $X$-rows are the columns of
  $\delta^0$, which are the rows of $H_X$, and the natural $Z$-rows are the
  rows of $\delta^1$, which are the rows of $H_Z$; the cochain condition is
  $H_X H_Z^T = 0$, which is I1. No cell is required, so $n = 0$ is reached by
  the empty input.

Every admitted transformation maps a well-formed state to a well-formed state
(`OBL-WELL-FORMEDNESS-PRESERVATION`: `OPERATIONAL_SEMANTICS.md` §4.7 for the
kernel, §4.12 for the graft, §4.26–§4.32 for the Gate 6 commands, §4.42 for
the column CNOT, §4.48 for `E-SPLIT`, and §4.57 for `E-DECOUPLE`). A family $\mathrm{CSS}_{\ge c}$ is therefore closed under $m$
exactly when $m$ never takes a member to fewer than $c$ qubits. The qubit count
is unchanged by delete, add, rebase, the sector exchange, the column CNOT, and `E-SPLIT`.
It grows by $|\Delta|$ under extend and under `E-DECOUPLE` and is $n_A + n_B$ under the direct sum and
the glue. It drops by one under graft, peel, and puncture, so only those three
can leave the family.

- *(U1), $c = 1$.* $\mathrm{puncture}_0$ on $\mathrm{free}(\{0\})$, and
  $\mathrm{peel}_{0, X; r}$ on the one-qubit state whose only row is the $X$-row
  $\{0\}$, both reach the empty state, which has $n = 0$. So these two are not
  closed at $n = 1$ and are closed on members with $n \ge 2$.
- *(U2), $c = 2$.* Puncture any two-qubit member, for example
  $\mathrm{free}(\{0, 1\})$, or apply $\mathrm{peel}_{0, X; r}$ to the state with rows
  $X_0$ and $Z_1$. Both reach $n = 1$. So these two are not closed at $n = 2$ and
  are closed on members with $n \ge 3$.
- *Graft never leaves either family.* The card requires $q$ to lie in a
  $\tau$-row and in an opposite-sector row. On one qubit both rows would be
  $\{q\}$, and their overlap is odd, against I1, so graft has no derivation at
  $n = 1$. On two qubits an $X$-row and a $Z$-row through $q$ overlap evenly only
  if both are $\{0, 1\}$. Then $X = \langle X_0 X_1 \rangle$ and
  $Z = \langle Z_0 Z_1 \rangle$, because each sector lies in the orthogonal
  complement $\{00, 11\}$ of the other. Grafting either sector at $q$ removes its
  only row and leaves the other qubit in no $\tau$-row. The card requires every
  remaining qubit to lie in a check of each sector, so there is no derivation
  here either. ∎

**(H) HGP, lifted, and balanced.** Both invariants below read the input
matrices as nonempty. The `L-HGP` card says so, and for `L-LIFTED` and
`L-BALANCED` this is the transcription's reading.

- *(J1), all three: $n \ge 2$.* For `L-HGP`, $n = n_1 n_2 + m_1 m_2$. For
  `L-LIFTED`, $n = \ell(n_A n_B + m_A m_B)$. For `L-BALANCED`, $n$ counts the
  orbits of the pairs of column indices and the orbits of the pairs of row
  indices, and both sets of pairs are nonempty.
- *(J2), HGP and lifted: $X = 0$ if and only if $Z = 0$.* In `hgp(H₁, H₂)` the
  left parts of the $X$-rows $(a, j)$ meet every entry of $H_1$, because
  $n_2 \ge 1$, and their right parts meet every entry of $H_2$, because
  $m_1 \ge 1$. So every $X$-row is empty if and only if $H_1 = 0$ and $H_2 = 0$.
  The $Z$-rows $(i, b)$ meet the same entries, because $n_1, m_2 \ge 1$. Hence
  $X = 0 \iff H_1 = H_2 = 0 \iff Z = 0$. For `lift_G(A, B)` and
  `lift_{G;H}(A, B)` the argument runs on the block matrices, not on the
  algebra entries. The $X$-rows meet the left blocks through every
  $L_H(A[a,i])$ and the right blocks through every $R_H(B[b,j]^*)$. So
  $X = 0$ if and only if all of these matrices are zero. Likewise $Z = 0$ if
  and only if every $R_H(B[b,j])$ and every $L_H(A[a,i]^*)$ is zero. Since
  $L_H(x^*) = L_H(x)^T$ and $R_H(y^*) = R_H(y)^T$, and a matrix is zero
  exactly when its transpose is, $X = 0 \iff Z = 0$. Here $H = \{e\}$ is the
  regular lift. The entry-level reading $L(x) = 0 \iff x = 0$ holds only for
  the regular lift: with $H = G$, $L_H(g + g') = 0$. For `L-BALANCED`
  over a nontrivial group, (J2) is not derived: the card defines an orbit row by
  parities over the orbit, and these may cancel.

Two members of all three families serve as seeds.
$E_0 = \mathrm{hgp}([0], [0])$ is two qubits with no rows.
$E_1 = \mathrm{hgp}([1], [0])$ has $X = \langle X_0 \rangle$ and
$Z = \langle Z_1 \rangle$: the $X$-row $(0, 0)$ is the left qubit $0$, and the
$Z$-row $(0, 0)$ is the right qubit $1$. Over the trivial group the `L-LIFTED`
and `L-BALANCED` cards evaluate to `hgp` row for row, so the seeds are members
of those families too.

- *(H1)* $\mathrm{addStab}_{r:X} \triangleright E_0$ with $r = \{0\}$, and
  $\mathrm{extend}_{\Delta; (X, \{0\})} \triangleright E_0$ for any fresh $\Delta$,
  give $X \ne 0$ and $Z = 0$. This violates (J2).
- *(H2)* $\mathrm{delete}_r \triangleright E_1$ — and likewise
  $\mathrm{split}_{\{0\}; \{r\}} \triangleright E_1$, whose crossing set is
  empty so $R = \{r\}$ is valid (§4.48) — with $r$ the $Z$-row, gives
  $X \ne 0$ and $Z = 0$. This violates (J2).
- *(H3)* $\mathrm{puncture}_0 \triangleright E_0$ has $n = 1$. This violates (J1).
- *(H4)* $\mathrm{peel}_{0, X; r} \triangleright E_1$, with $r$ the unique $X$-row
  containing $0$, has $n = 1$. This violates (J1).
- *(H5)* Let $E_0'$ be a copy of $E_0$ on $\{2, 3\}$, with no rows and an empty
  `used`. Then $\mathrm{glue}(E_0, E_0'; [(X, \{0\})])$ has $X = \langle X_0 \rangle$
  and $Z = 0$ on four qubits. This violates (J2).
- *(H6) Distributivity of `hgp`.* Write $H \oplus H'$ for the block-diagonal
  matrix. Then $\mathrm{hgp}(H \oplus H', K)$ has the code of
  $\mathrm{hgp}(H, K) \oplus \mathrm{hgp}(H', K)$, and $\mathrm{hgp}(K, H \oplus H')$
  has the code of $\mathrm{hgp}(K, H) \oplus \mathrm{hgp}(K, H')$. *Derivation.*
  The row and column index sets of $H \oplus H'$ are disjoint unions of those of
  $H$ and $H'$, and the entries between the two blocks are $0$. In
  $\mathrm{hgp}(H \oplus H', K)$ every qubit, $(i, j)$ or $(a, b)$, has its first
  index in one block. The $X$-row $(a, j)$ has support
  $\{(i, j) : (H \oplus H')[a, i] = 1\} \cup \{(a, b) : K[b, j] = 1\}$, whose
  first indices all lie in the block of $a$. On that block it is the $X$-row
  $(a, j)$ of $\mathrm{hgp}(H, K)$ or of $\mathrm{hgp}(H', K)$. The $Z$-row
  $(i, b)$ behaves the same way. So the qubits split into two blocks that no row
  crosses, and each block carries one summand. For the second argument, exchange
  the roles of the two indices. ∎ Hence the direct sum of two HGP members that
  share their first or their second factor matrix is an HGP member.
- *(H7) The sector exchange of `hgp`.* Let $C = \mathrm{hgp}(H_1, H_2)$ and
  $C' = \mathrm{hgp}(H_1^{T}, H_2^{T})$. The left qubits of $C'$ are the pairs
  $(a, b)$ and its right qubits are the pairs $(i, j)$. The $X$-row $(i, b)$ of
  $C'$ has support $\{(a, b) : H_1[a, i] = 1\} \cup \{(i, j) : H_2[b, j] = 1\}$.
  This is the support of the $Z$-row $(i, b)$ of $C$ under the bijection that
  sends the left qubit $(i, j)$ of $C$ to the right qubit $(i, j)$ of $C'$, and
  the right qubit $(a, b)$ of $C$ to the left qubit $(a, b)$ of $C'$. In the same
  way the $Z$-row $(a, j)$ of $C'$ is the $X$-row $(a, j)$ of $C$. So
  $\mathrm{hadamard}_Q \triangleright C$ (§4.27) has the code of $C'$, and the
  transposes are nonempty. ∎
- *(H8) The sector exchange of `lift`.* Let $C = \mathrm{lift}_G(A, B)$ and
  $C' = \mathrm{lift}_G(A', B')$, where $A'[i, a] = A[a, i]^*$ and
  $B'[j, b] = B[b, j]^*$. The $X$-row $(i, b, h)$ of $C'$ carries row $h$ of
  $L(A'[i, a]) = L(A[a, i]^*)$ on the qubits $(a, b, \cdot)$ for every $a$, and
  row $h$ of $R(B'[j, b]^*) = R(B[b, j])$ on the qubits $(i, j, \cdot)$ for every
  $j$. Under the bijection of (H7), with the group coordinate fixed, this is the
  $Z$-row $(i, b, h)$ of $C$. Symmetrically, using $(x^*)^* = x$, the $Z$-row
  $(a, j, h)$ of $C'$ is the $X$-row $(a, j, h)$ of $C$. This holds for every
  finite group, abelian or not. ∎
- *Open cells.* The column CNOT keeps $n$ and keeps each sector zero or nonzero.
  A graft output has every remaining qubit in rows of both sectors. The direct
  sum preserves (J1) and (J2). So neither invariant decides the column CNOT, the
  graft, or the general direct sum, and those cells stay open. At $n = 2$ the
  column CNOT is closed for HGP and lifted. A two-qubit member of either family
  is `hgp` of $1 \times 1$ matrices, by (J1) and the nonempty reading. The two-qubit
  CSS codes with both sectors nonzero are, up to relabeling, those of
  $\mathrm{hgp}([1],[0])$ and $\mathrm{hgp}([1],[1])$, and a column operation
  keeps each sector zero or nonzero. This does not decide larger $n$.
- *(B) Balanced.* (H3) and (H4) use only (J1), so they hold. The trivial-group
  members do not decide the other cells, and (J2) is not derived for a
  nontrivial group, so those cells stay open.

**(GR) Gate realization.**

- *(GR1)* $\mathsf{preserves}_U(C)$ depends only on
  $\mathcal{S}(C) = \langle X, Z \rangle$: its carrier is `span` (§2h). `C-SKIP`
  and `P-REBASE` keep $\mathcal{S}(C)$ (§4.26). §2h records a cell for `C-SKIP`
  and none for `P-REBASE`. The `P-REBASE` verdict here is a family-level fact
  read off the carrier, not a judgment cell.
- *(GR2) The sector exchange.* Let $Q = \{0, 1\}$, let $C$ have the single
  $X$-row $\{0, 1\}$, and let $U = \exp(i \frac{\pi}{4} X_0)$. The row commutes
  with $X_0$, so $V = I$ and $\mathsf{preserves}_U(C)$ holds (Lemma 3,
  `OPERATIONAL_SEMANTICS.md` §4.37). $\mathrm{hadamard}_Q$ gives the single
  $Z$-row $\{0, 1\}$, which anticommutes with $X_0$. So $V = i X_0$, which is not
  in $\mathcal{S}(C')$ by Lemma 1 because its phase is $i$, and
  $\mathsf{preserves}_U(C')$ fails.
- *(GR3) The column SWAP.* Let $C$ have the single $X$-row $\{0\}$, and let
  $U = \exp(i \frac{\pi}{4} Z_1)$. Then $\mathsf{preserves}_U(C)$ holds. Let
  $P \in \mathrm{GL}(Q, 2)$ be the permutation matrix that exchanges the columns
  $0$ and $1$ (§2k). Then $\mathrm{cnotSwap}_P$, which is also the relabeling that
  exchanges $0$ and $1$, gives the single $X$-row $\{1\}$. This row anticommutes
  with $Z_1$, so $V = i Z_1 \notin \mathcal{S}$. If instead $U$ is relabeled with
  the state, $\mathsf{preserves}_{P_\pi U P_\pi^\dagger}(\pi \cdot C)$ holds if and
  only if $\mathsf{preserves}_U(C)$ does, because the codespace of $\pi \cdot C$ is
  $P_\pi \mathcal{V}(C)$.
- *(GR4)* The deletion counterexample of §4.37, and for `E-SPLIT` the same
  single-row deletion realized as $\mathrm{split}_{Q; \{r\}}$ (whose crossing
  set is empty, so $R = \{r\}$ is valid and produces the identical child state).
- *(GR5)* `E-GRAFT`, `E-PEEL`, `E-PUNCTURE`, `E-EXTEND`, `E-DECOUPLE`, and `E-GLUE` change the
  namespace while $U$ stays fixed on $Q$. Membership of the output in $G_U$ is
  therefore not defined without a rule that transports $U$, and §2h records no
  cell for `E-GRAFT` or for the Gate 6 transitions.
- *(GR6) The check addition.* Let $Q = \{0\}$, let $C$ have no rows, and let
  $U = \exp(i \theta X_0)$ with $\theta$ not a multiple of $\pi$. The codespace
  of $C$ is the whole space, so $\mathsf{preserves}_U(C)$ holds.
  $\mathrm{addStab}_{r:Z}$ with $r = \{0\}$ has a derivation, and the child's
  codespace is spanned by $|0\rangle$. Since
  $U|0\rangle = \cos\theta\,|0\rangle + i\sin\theta\,|1\rangle$ leaves it,
  $\mathsf{preserves}_U(C')$ fails. At $\theta = \pi/4$ this is Lemma 3 of §4.37:
  $Z_0$ anticommutes with $X_0$, and $V = iX_0 \notin \mathcal{S}(C')$. Membership
  in $G_U$ is defined at every angle, and Corollary 7.1 of §4.37
  (`stdCSS-3` / `v0.3.2`) decides the carry cell from the display alone for every rational
  angle $\theta \in \pi\mathbb{Q}$ (its
  reading in a logical frame is Row C of §2h).

**Decoupling.** Every cell is `not yet defined`. The candidate of
[`DECOUPLING_CONSTRUCTOR.md`](../design/DECOUPLING_CONSTRUCTOR.md) §1 is a
certificate-checked relation between two presented states, not a constructor.
Its translation-invariant input class has no representation in $C$.

## Local/global operation classification

This table is a summary index of what [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2a, §2d.2, §2d.5, §2e–§2n, [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md), and the *Family-closure matrix* above already derive; it introduces no new judgment rules.

Every admitted operation (every entry in §*Stable operation identifiers* with an admitted transition, i.e., not `taxonomy-only`) is classified below as **`local`** or **`global`** in the sense of [`VOCABULARY.md`](VOCABULARY.md) §*Operation origins*.

Each row records:
- **Class**: `local` or `global`.
- **Family effect**: whether it can cross families, read off the *Family-closure matrix* above (for global transformations with a matrix row) or noting that it constructs a fresh state outside the transformation matrix (for `L-*`, `A-*`, `PP-SCALE`).
- **Moves `w`, `r`, `full`, `sector`**: whether the operation can change maximum stabilizer weight $w$, interaction radius $r$ (relative to a layout), the `full` distance interval, or `sector` distance intervals. No lower bound is asserted unless a certified or supplied priced input is explicitly named.
- **Deriving cell**: link to the normative `spec/` section, `machine/` card/module, or `lean/` module that derives the effect.

| Operation | Class | Family effect | Moves `w` | Moves `r` | Moves `full` | Moves `sector` | Deriving cell |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `C-SKIP` | `local` | Closed on every constructor family of the matrix (L1) and $G_U$ (GR1); `not yet defined` on decoupling | No ($w'=w$) | No ($r'=r$) | No ($d'=d$) | No ($d'_\sigma=d_\sigma$) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2, §2d.5 |
| `C-DELETE-CHECK` | `local` | Not closed on `HGP`, `lifted` (H2), $G_U$ (GR4); `open` on `balanced` (B); closed on universal families (U) | Yes ($w'\le w$, recomputed) | Yes ($r'\le r$, recomputed) | Yes (upper carries; lower resets to $0$ unpriced; exact $\min(d, w_{\mathrm{del}}, w_{\mathrm{exp}})$ conditional on supplied `w_del`, `w_exp`) | Yes (upper carries; lower resets to $0$ unpriced; conditional on supplied `w_del`, `w_exp`) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2, §2a, §2d.5; [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.19 |
| `C-ADD-CHECK` | `local` | Not closed on `HGP`, `lifted` (H1), $G_U$ (GR6); `open` on `balanced` (B); closed on universal families (U) | Yes ($w'=\max(w,\mathrm{wt}(r))$) | Yes ($r'=\max(r,\mathrm{diam}_\lambda(r))$ ) | Yes (lower carries; strict improvement $d'\ge d+1$ conditional on exact old $d$ and exhaustive min-weight-class enumeration; extinction conditional on exact $d_A$ and trusted $d_B$) | Yes (lower carries; a supplied $w_\sigma$ pins sector $\sigma$ to $[w_\sigma,w_\sigma]$, conditional) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2, §2a, §2d.5; [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.19 |
| `E-PEEL` | `local` | Not closed on `HGP`, `lifted`, `balanced` (H4) or universal families at boundary $n$ (U1, U2); `not yet defined` on $G_U$ (GR5) | Yes ($w'$ recomputed) | Yes ($r'\le r$, recomputed on $\lambda\vert_{Q\setminus\{q\}}$) | Yes (unpriced $d'\ge\min(d_\tau, d_{\bar\tau}-1)$; exact when supplied `w_avoid,τ(q)` and `w_expose,σ(q)`) | Yes (selected $d'_\tau\ge d_\tau$, exact under supplied `w_avoid,τ(q)`; opposite $d_\sigma-1\le d'_\sigma\le d_\sigma$, exact under supplied `w_expose,σ(q)`) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2a, §2d.5, §2f; [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.28 |
| `E-PUNCTURE` | `local` | Not closed on `HGP`, `lifted`, `balanced` (H3) or universal families at boundary $n$ (U1, U2); `not yet defined` on $G_U$ (GR5) | Yes ($w'$ recomputed) | Yes ($r'\le r$, recomputed on $\lambda\vert_{Q\setminus\{q\}}$) | Yes (unpriced: lower $0$, upper the least $U_\sigma$ with $L_\sigma\ge2$, else $+\infty$; exact value `unavailable`; under supplied hole-price minima, endpoint-by-endpoint minimum of the two sector intervals) | Yes (unpriced: lower $0$, upper $U_\sigma$ when $L_\sigma\ge2$, else $+\infty$; exact value `unavailable`; exact $d'_\sigma=\min(w_{\mathrm{avoid},\sigma}(q), w_{\mathrm{hole},\sigma}(q))$ in sector $\sigma$ conditional on supplied `w_avoid,σ(q)` and `w_hole,σ(q)`) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2a, §2d.5, §2f; [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.29 |
| `E-EXTEND` | `local` | Not closed on `HGP`, `lifted` (H1); `open` on `balanced` (B); closed on universal families (U); `not yet defined` on $G_U$ (GR5) | Yes ($w'$ recomputed) | Yes ($\Delta=\emptyset$: $r'\ge r$; $\Delta\neq\emptyset$: needs supplied honest $\lambda'$ with $r'\ge r$) | Yes ($\Delta=\emptyset$: lower carries; $\Delta\neq\emptyset$: resets to $[0,+\infty)$ unless sourced loss $\ell_\tau$ supplied) | Yes ($\Delta=\emptyset$: lower carries; $\Delta\neq\emptyset$: $\max(0, L_\tau - \ell_\tau)$ conditional on supplied sourced loss $\ell_\tau$) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2a, §2d.5, §2f; [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.30 |
| `C-DIRECT-SUM` | `global` | Cannot cross universal families (U); closed on `HGP` only when summands share a factor matrix (H6), otherwise `open` (may cross `HGP`, `lifted`, `balanced`); closed on $G_U$ when $U$ is supported on one summand | Yes ($w=\max(w_A, w_B)$) | Yes ($r=\max(r_A, r_B)$, conditional on supplied honest merged layout) | Yes ($d=\min(d^A, d^B)$) | Yes ($d_\sigma=\min(d_\sigma^A, d_\sigma^B)$) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2, §2d.5 |
| `C-SEQUENCE` | `global` | Can cross families whenever any step in the sequence can (matrix: closure follows from each step) | Yes (by composition of steps) | Yes (by composition of steps) | Yes (single-polarity chains and interval transport carry by composition) | Yes (single-polarity chains and interval transport carry by composition) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2, §2d.5, §5; [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.11 |
| `P-RELABEL` | `global` | Cannot cross the 7 constructor families (L1); can cross $G_U$ for fixed $U$ (GR3) unless $U$ is relabeled with the state | No ($w'=w$) | No under $\lambda\circ\sigma^{-1}$; recomputed under any other layout | No ($d'=d$) | No ($d'_\sigma=d_\sigma$) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2n; [`Relabel.lean`](../lean/CodeCalculus/Relabel.lean) |
| `P-REBASE` | `global` | Cannot cross the 7 constructor families (L1) or $G_U$ (GR1) | Yes ($w'$ recomputed; can increase or decrease) | Yes ($r'$ recomputed; can increase or decrease) | No ($d'=d$) | No ($d'_\sigma=d_\sigma$) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2f; [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.26 |
| `E-GRAFT` | `global` | Cannot cross universal families (U); `open` on `HGP`, `lifted`, `balanced` (may cross); `not yet defined` on $G_U$ (GR5) | Yes ($w'$ recomputed) | Yes ($r'$ recomputed, $r'\le 2r$ on $\lambda\vert_{Q\setminus\{q\}}$) | Yes (sector-wise only; no scalar monotonicity; lower endpoint at least $2$) | Yes (non-spliced $d'_\sigma=\min(d_\sigma, w_{\mathrm{expose},\sigma})$ conditional on supplied `w_expose,σ` and coverage guard, unpriced $d'_\sigma\ge d_\sigma-1$; spliced lower carries, upper $+\infty$; every lower endpoint at least $2$) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2a, §2d.5; [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.12, §4.13 |
| `E-GLUE` | `global` | Can cross `HGP`, `lifted` (H5); `open` on `balanced` (B); cannot cross universal families (U); `not yet defined` on $G_U$ (GR5) | Yes ($w'$ recomputed) | Yes ($r\ge\max(r_A, r_B)$, conditional on supplied honest merged layout) | Yes (follows sector minima) | Yes ($d_Z \ge \min(d_A, d_B)$ unconditionally by [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.31 / `glue_theorem4_lower_bound`; $d_Z=\min(d_A, d_B)$ conditional on `AdmissibleSeam` / seam certificate) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2e, §2f; [`GlueExtraction.lean`](../lean/CodeCalculus/GlueExtraction.lean) |
| `E-SPLIT` | `global` | Can cross `HGP`, `lifted` (H2), $G_U$ (GR4); `open` on `balanced` (B); cannot cross universal families (U) | Yes ($w'\le w$, recomputed) | Yes ($r'\le r$, recomputed) | Yes (upper carries, lower resets to $0$ unpriced; priced conditional on supplied `split_block_intervals`) | Yes (upper carries, lower resets to $0$ unpriced; $[\min(L_A,L_B),\min(U_A,U_B,U_\sigma)]$ conditional on supplied `split_block_intervals`) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2a, §2d.5, §2f; [`SplitCommand.lean`](../lean/CodeCalculus/SplitCommand.lean) |
| `E-LOCAL-HADAMARD` | `global` | For $T=Q$: cannot cross `HGP` (H7), `lifted` (H8), universal families (U); `open` on `balanced`; can cross $G_U$ (GR2). Split-subset: `not yet defined` | $T=Q$: No ($w'=w$); split-subset: Yes ($w'\le w$) | $T=Q$: No ($r'=r$); split-subset: Yes ($r'\le r$) | No ($d'=d$) | Yes ($T=Q$: swaps $d'_X=d_Z, d'_Z=d_X$; split-subset: $d'_\sigma\ge d$ from split decomposition) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2f; [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.27 |
| `C-COLUMN-CNOT` | `global` | Cannot cross universal families (U); `open` on `HGP`, `lifted`, `balanced` (may cross); can cross $G_U$ (GR3) | Yes ($w'$ recomputed; non-invariant) | Yes ($r'$ recomputed; can increase or decrease) | Yes (computed window from $\rho_\sigma, \rho_\sigma^-$ of $U$) | Yes (computed window $[\lceil L_\sigma/\rho_\sigma^-\rceil, \rho_\sigma U_\sigma]$ from $U$) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2k; [`css_preserving_cnot_swap.py`](../machine/css_preserving_cnot_swap.py) |
| `E-DECOUPLE` | `global` | Cannot cross universal families (U); `open` on `HGP`, `lifted`, `balanced` (may cross); `not yet defined` on $G_U$ (GR5) | Yes ($w'$ recomputed) | Yes (needs supplied honest layout on $Q\cup\Delta$) | Yes (computed window from $U_\gamma$) | Yes (computed window $[\lceil L_\sigma/\rho_\sigma^-\rceil, \rho_\sigma U_\sigma]$ from $U_\gamma$) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2m; [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.57 |
| `A-PRODUCT` | `global` | Combinator on fresh namespace (no matrix row; output is in universal families by $n$) | Yes (recomputed over constructed display) | Yes (recomputed when honest layout supplied) | Yes (starts $[0,+\infty)$; conditional on supplied sourced overlap bounds or validated lifts) | Yes (starts $[0,+\infty)$; conditional on supplied sourced Audoux–Couvreur bounds) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g, §2g.1 |
| `A-CONCAT` | `global` | Combinator on fresh namespace (no matrix row; output is in universal families by $n$) | Yes (recomputed over constructed display) | Yes (recomputed when honest layout supplied) | Yes (starts $[0,+\infty)$; conditional on supplied sourced outer/inner bounds) | Yes (starts $[0,+\infty)$; conditional on supplied sourced outer/inner bounds) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g, §2g.1 |
| `A-QUOTIENT` | `global` | Combinator on fresh namespace (no matrix row; output is in universal families by $n$) | Yes ($w'\le w$, recomputed) | Yes (recomputed when honest layout supplied) | Yes (starts $[0,+\infty)$; conditional on §2i / supplied sourced bound) | Yes (starts $[0,+\infty)$; conditional on §2i / supplied sourced bound) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g, §2i |
| `A-DOUBLE` | `global` | Combinator on fresh namespace (no matrix row; output is in universal families by $n$) | Yes (recomputed over constructed display) | Yes (recomputed when honest layout supplied) | Yes (starts $[0,+\infty)$; conditional on supplied sourced cover bounds) | Yes (starts $[0,+\infty)$; conditional on supplied sourced cover bounds) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g, §2g.1 |
| `A-PULLBACK` | `global` | Combinator on fresh namespace (no matrix row; output is in universal families by $n$) | Yes (recomputed over constructed display) | Yes (recomputed when honest layout supplied) | Yes (starts $[0,+\infty)$; no automatic cell) | Yes (starts $[0,+\infty)$; no automatic cell) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g |
| `A-PUSHOUT` | `global` | Combinator on fresh namespace (no matrix row; output is in universal families by $n$) | Yes (recomputed over constructed display) | Yes (recomputed when honest layout supplied) | Yes (starts $[0,+\infty)$; no automatic cell) | Yes (starts $[0,+\infty)$; no automatic cell) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g |
| `L-EMPTY` | `global` | Nullary constructor (no parent; defines empty state $n=0$) | Sets $w=0$ | Sets $r=0$ when layout supplied | Starts $[0,+\infty)$ (semantic $+\infty$ at $k=0$) | Starts $[0,+\infty)$ (semantic $+\infty$ at $k=0$) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g |
| `L-FREE` | `global` | Base constructor (no parent; output in `F_sheaf`, `F_nested` for $n\ge 1$, etc.) | Sets $w=0$ | Sets $r=0$ when layout supplied | Starts $[0,+\infty)$ (singleton witness tightens upper to $1$) | Starts $[0,+\infty)$ (singleton witness tightens upper to $1$) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g |
| `L-NESTED-CSS` | `global` | Defines universal family $F_{\mathrm{nested}}=\mathrm{CSS}_{\ge 1}$ (does not cross out of it) | Computed over constructed display | Computed when honest layout supplied | Starts $[0,+\infty)$; conditional on supplied sourced kernel bounds | Starts $[0,+\infty)$; conditional on supplied sourced $\ell(\ker H_Z), \ell(\ker H_X)$ | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g, §2g.1 |
| `L-MAPPING-CONE` | `global` | Defines universal family $F_{\mathrm{cone}}=\mathrm{CSS}_{\ge 2}$ (does not cross out of it) | Computed over constructed display | Computed when honest layout supplied | Starts $[0,+\infty)$; conditional on supplied sourced $\ell_A, \ell_B$ | Starts $[0,+\infty)$; conditional on supplied sourced $\ell_A, \ell_B$ | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g |
| `L-HGP` | `global` | Defines family $F_{\mathrm{HGP}}$ (no parent to cross from) | Computed over constructed display | Computed when honest layout supplied | Starts $[0,+\infty)$; conditional on supplied sourced classical factor bounds | Starts $[0,+\infty)$; conditional on supplied sourced Tillich–Zémor factor bounds | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g, §2g.1 |
| `L-LIFTED` | `global` | Defines family $F_{\mathrm{lifted}}$ (no parent to cross from) | Computed over constructed display | Computed when honest layout supplied | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g |
| `L-BALANCED` | `global` | Defines family $F_{\mathrm{balanced}}$ (no parent to cross from) | Computed over constructed display | Computed when honest layout supplied | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g |
| `L-GROUP-ALGEBRA` | `global` | Constructor (no parent; two-block code over $G$, not a matrix family) | Computed over constructed display | Computed when honest layout supplied | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g |
| `L-TANNER` | `global` | Defines universal family $F_{\mathrm{Tanner}}=\mathrm{CSS}_{\ge 1}$ (does not cross out of it) | Computed over constructed display | Computed when honest layout supplied | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g |
| `L-TILE` | `global` | Defines universal family $F_{\mathrm{tile}}=\mathrm{CSS}_{\ge 1}$ (does not cross out of it) | Computed over constructed display | Computed when honest layout supplied | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g |
| `L-PAIR-PARTITION` | `global` | Constructor (no parent; no matrix row) | Computed over constructed display | Computed when honest layout supplied | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g |
| `PP-SCALE` | `global` | Size-scaling constructor for pair-partition codes (no matrix row) | No ($w=L$ carries) | Computed when honest layout supplied | Starts $[0,+\infty)$; conditional on supplied priced interval $[d_{\mathrm{lo}}, d_{\mathrm{hi}}]$ | Starts $[0,+\infty)$; conditional on supplied priced interval $[d_{\mathrm{lo}}, d_{\mathrm{hi}}]$ | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g, §2l |
| `L-BRUHAT` | `global` | Constructor (no parent; no matrix row) | Computed over constructed display | Computed when honest layout supplied | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g |
| `L-MONOMIAL` | `global` | Constructor (no parent; no matrix row) | Computed over constructed display | Computed when honest layout supplied | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g |
| `L-BOOTSTRAP` | `global` | Constructor (no parent; no matrix row) | Computed over constructed display | Computed when honest layout supplied | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g |
| `L-SHEAF` | `global` | Defines universal family $F_{\mathrm{sheaf}}=\mathrm{CSS}_{\ge 0}$ (does not cross out of it) | Computed over constructed display | Computed when honest layout supplied | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g |
| `L-CLIFFORD-IMAGE` | `global` | Constructor from stabilizer code (no matrix row; output in universal families by $n$) | Computed over constructed display | Computed when honest layout supplied | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | Starts $[0,+\infty)$; only from supplied sourced bound or validated witness | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2d.5, §2g |
| `X-SYMPLECTIC-DOUBLE` | `global` | Cross-sort command of line `stdStab-1` (stabilizer → CSS; no matrix row) | Yes ($w \le w' \le 2w$; both in Lean) | No (radius not defined on the stabilizer sort; not carried) | Yes ($[L, 2U]$ from the Pauli-distance interval) | Yes ($[L, 2U]$ on both sector intervals) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2o; [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.83 |
| `X-SYMPLECTIC-HALVE` | `global` | Cross-sort command of line `stdStab-1` (CSS → stabilizer; no matrix row) | Yes ($w' \le w_X$, Lean) | No (radius not defined on the stabilizer sort; not carried) | Yes (meets the three parent intervals, then $[\lceil L/2 \rceil, U]$) | No sector interval on the child (sector distances are not properties of the stabilizer sort) | [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2o; [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.83 |

## Completeness feasibility decision (Gate 7)

**Decision recorded (2026-11-25, maintainer decision, MathysRennela; Option
(a)).** A scoped, non-circular **generation and transition completeness**
theorem over the elementary move fragment is feasible and is opened as the
proof obligation `OBL-ELEMENTARY-COMPLETENESS` in
[`OBLIGATIONS.md`](OBLIGATIONS.md) (evidence status `open`; folded into
`stdCSS-3` / `v0.3.2` by maintainer decision 2026-11-26, originally opened as an
axis-4 shape obligation per [`VERSIONING.md`](VERSIONING.md) §4.1).
This decision is strictly about **code-level reachability**; it leaves the
project's deliberate **judgment incompleteness**
([`SCOPE.md`](../design/SCOPE.md) §2, [`GATES.md`](GATES.md) §11 —
`unavailable` deletion-distance lower bounds and no inferability claim)
completely unchanged.

**Follow-up (2026-11-28/30).** The v0.3.2 statement is retained
unchanged as `OBL-ELEMENTARY-COMPLETENESS` and is false at the empty code
because its fragment omits `C-SKIP`. The hand derivation and Lean proofs apply
to the distinct corrected obligation `OBL-ELEMENTARY-CODE-REACHABILITY`,
which includes `C-SKIP` and agreement on display. That additive result is
selected for `stdCSS-3` / `v0.3.3` under the fold record in
[`VERSIONING.md`](VERSIONING.md) §5.3b. It does not claim judgment completeness
or change any judgment cell.

**Why naive completeness statements are circular or obstructed.**

1. *Circular one-shot constructors.* Derivation **(U)** above shows that
   `L-NESTED-CSS`, `L-TANNER`, `L-TILE`, `L-MAPPING-CONE`, `L-SHEAF`, and
   `L-CLIFFORD-IMAGE` each
   generate $\mathrm{CSS}_{\ge 0}$, $\mathrm{CSS}_{\ge 1}$, or
   $\mathrm{CSS}_{\ge 2}$ in a single constructor call, only because they accept the entire target parity-check matrices
   $(H_X, H_Z)$ as raw lower-level input. That is circular and does not count
   as generation completeness.
2. *Presentation-exact (`≡`) obstruction.* Identifier history `used` is
   monotonically non-decreasing across every command and never reuses a retired
   identifier (`STATE_MODEL.md` I3; `OBL-FIXED-NAMESPACE-REACHABILITY`,
   `OPERATIONAL_SEMANTICS.md` §4.17). Completeness therefore holds only **up to
   code equivalence** (identical qubit set $Q$ and identical stabilizer row
   spaces $X, Z$, with canonical identifier allocation), never at literal `≡`.
   The pairs joined at literal `≡` by the elementary fragment are
   characterized in `OPERATIONAL_SEMANTICS.md` §4.59, Theorem 4 (2026-12-02).
3. *Structured-family non-closure (and scope).* In the family-closure matrix
   above, derivations **(H1)–(H5)** show that `L-HGP` and `L-LIFTED` are
   **not closed** under `C-ADD-CHECK` and `E-EXTEND` (H1), `C-DELETE-CHECK`
   (H2), `E-PUNCTURE` (H3), `E-PEEL` (H4), and `E-GLUE` (H5); for
   `L-BALANCED`, only `E-PUNCTURE` (H3) and `E-PEEL` (H4) are decided
   (`not closed`), while `C-DELETE-CHECK`, `C-ADD-CHECK`, `E-EXTEND`, and
   `E-GLUE` remain `open` (B). Non-closure under a move says only that some
   step leaves the family, not that two members have no path staying inside it;
   what follows from the matrix is that the elementary bridge of the sketch
   below leaves these families, so `OBL-ELEMENTARY-CODE-REACHABILITY` makes no
   family-internal claim. Likewise, the family-closure matrix has no
   bounded-weight LDPC family, and `OBL-ELEMENTARY-CODE-REACHABILITY` makes no
   bounded-weight preservation claim.
4. *Capacity boundary (H-4).* The 70,000-name finite identifier enumeration
   (`STATE_MODEL.md` I3) bounds the total identifiers minted along any finite
   derivation.

**Scoped non-circular feasibility argument.** Fix the elementary fragment
comprising the nullary seed `L-EMPTY` and the elementary commands
`C-DELETE-CHECK`, `C-ADD-CHECK`, `E-PUNCTURE`, `E-EXTEND` (restricted to
single bare-qubit additions $|\Delta| = 1, \vec u = \varnothing$), and
`C-SEQUENCE`. Every step adds or removes at most one qubit or one check vector;
no constructor consumes a whole target check matrix pair.

- *Generation completeness (from `L-EMPTY`):* for any well-formed CSS state
  $C = (Q, X, Z, \mathsf{pres}, \mathsf{used})$ with
  $\dim X + \dim Z \le 70{,}000$, apply $|Q|$ single-qubit empty-addition
  `E-EXTEND` steps to reach the check-free code on $Q$ (zero mints,
  $\mathsf{used} = \varnothing$), then insert a displayed basis of $X$ followed
  by a displayed basis of $Z$ via `C-ADD-CHECK` ($\dim X + \dim Z$ canonical
  mints; commutation holds by I1 and independence by I2 at every step).
- *Variable-namespace transition completeness:* extending
  `OBL-FIXED-NAMESPACE-REACHABILITY` (§4.17) across distinct finite namespaces,
  for any two well-formed CSS states $C_1$ on $Q_1$ and $C_2$ on $Q_2$
  satisfying the H-4 capacity bound
  $|\mathsf{used}(C_1)| + \dim X_2 + \dim Z_2 \le 70{,}000$: (i) delete every
  displayed check of $C_1$ via `C-DELETE-CHECK` (zero mints, reaching the
  check-free code on $Q_1$); (ii) remove each qubit $q \in Q_1 \setminus Q_2$
  via `E-PUNCTURE` (zero mints; on a check-free state I1–I5 hold vacuously down
  to $n = 0$, §4.29); (iii) add each qubit $q \in Q_2 \setminus Q_1$ via
  `E-EXTEND` with $\Delta = \{q\}, \vec u = \varnothing$ (zero mints, §4.30);
  and (iv) insert a displayed basis of $X_2$ and $Z_2$ via `C-ADD-CHECK`
  ($\dim X_2 + \dim Z_2$ mints, all within H-4 capacity).

This feasibility sketch supports the corrected obligation
`OBL-ELEMENTARY-CODE-REACHABILITY`; it does **not** by itself discharge it.
The v0.3.2 obligation `OBL-ELEMENTARY-COMPLETENESS` remains unchanged and is
false because its fragment omits `C-SKIP`, so generation fails at the empty
code. The separately named theorem's hand derivation is
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.59 (2026-11-28),
and its two clauses are mechanized in
`lean/CodeCalculus/Reachability.lean`. Its statement uses `C-SKIP` and display
agreement. The check-free bridge collapses distance to at most 1 along the
intermediate path and implies no distance-preserving path or judgment
completeness.

### Family-internal transition completeness

*Recorded 2026-11-28. None of these statements is an obligation
of [`OBLIGATIONS.md`](OBLIGATIONS.md): minting one is a maintainer decision.*

Let $F$ be a family of the family-closure matrix, read on codes as that
section defines membership, and let $M$ be a set of commands. An *$M$-path
inside $F$* from a member $C_1$ to a member $C_2$ is a sequence of commands of
$M$ whose evaluation from $C_1$ ends at a state with the namespace and row
spaces of $C_2$ and passes only through members of $F$. The family is
*$M$-transition complete* when every two of its members are joined by an
$M$-path inside it.

**Expression constructors that take states (2026-12-02).** The
matrix has no column for `A-CONCAT`, `A-PRODUCT`, or `A-DOUBLE`. For this
section their families are defined by the sentence the matrix uses. For such
a constructor $c$, a state $C$ is in $F_c$ when some well-typed input of $c$
that has a derivation evaluates to a state with as many qubits as $C$ and,
under some bijection of the qubits, the same $X$ and $Z$ row spaces. The
state arguments of $c$ range over the well-formed states, and its other
arguments (the block list and representatives of `A-CONCAT`, the wiring and
sector-duality flag of `A-DOUBLE`) over every well-typed choice. No closure
cell of the matrix is derived for these families.

`OBL-ELEMENTARY-CODE-REACHABILITY` joins any two members by a path of the
elementary fragment, with no condition on the states in between, and that path
passes through check-free states. The matrix decides closure one step at a
time. Neither settles the statements below, since a family that is not closed
under a move may still contain a path that uses it.

| Family | Statement | Status |
| --- | --- | --- |
| HGP (`L-HGP`) | transition complete for the elementary fragment | `false` (2026-11-29): [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.59, Proposition 6. The value of $\mathrm{hgp}([1],[1])$ has no member neighbour, so it is joined to no other member (hand derivation; mechanized as `hgp_not_elementary_transition_complete`, `lean/CodeCalculus/HgpNonReachability.lean`, 2026-12-02, with membership stated in Lean as `HgpMember`). The restricted statements, for members with $k \ge 1$, for members with at least $n_0$ qubits, and for both, are `false` (2026-12-02): §4.59, Corollary 2. A check-free member is joined inside the family to check-free members only (Lemma 3, mechanized for `L-HGP` as `hgpMember_sectorsTogether`, `lean/CodeCalculus/HgpSectorsTogether.lean`, 2026-12-11; Proposition 7, mechanized as `not_joined_of_rowless`, and the two together as `hgp_rowless_not_joined`; Corollary 2 itself is hand-derived) |
| lifted (`L-LIFTED`) | the same | `false` (2026-12-02): §4.59, Corollary 2, by the same argument, which also refutes the restrictions to $k \ge 1$ and to at least $n_0$ qubits (Lemma 3 hand-derived, with the subgroup form of §4.49 included; Proposition 7 mechanized) |
| balanced (`L-BALANCED`) | the same | `open`; `E-PUNCTURE` not closed (H3), the kernel cells `open` (B). Neither refutation of the HGP statement transfers: a balanced member can display one sector only, and the value of $\mathrm{hgp}([1],[1])$ has a balanced neighbour (§4.59, *The balanced family*). The bounded enumeration cited there is evidence, not a proof or a refutation. The restricted statement for the members on at least two qubits with no $Z$-row and an $X$ row space of dimension at most $n-1$ is `proved` under the H-4 capacity bound (2026-12-10): every such state is a member, and they are joined inside that class ([`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.67, Proposition 10 and Corollary 3, hand derivation; the path half mechanized as `xOnly_transition_inside`, `lean/CodeCalculus/XOnlyPaths.lean`, the membership half not). The restricted statement for the members whose $Z$ row space has dimension at most $1$, which include every member on two qubits, is `proved` under the H-4 capacity bound (2026-12-11, §4.75, Corollary 5, hand derivation). Membership on two qubits is decided: the full $X$ code and the three codes with a $Z$-row and no $X$-row are not members (§4.75, Proposition 11). A member with no $X$-row has a $Z$ row space with even overlap with both parts of a partition of its qubits (Proposition 12), so the family is not closed under exchanging the sectors (Corollary 4). No criterion is derived for members with $\dim Z \ge 2$. The statement is reduced to a property of single members (2026-12-11, [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.80, Lemma 5, hand derivation): the members that reach, by deletions through members, a member with $\dim Z \le 1$ are joined to one another inside the family under the H-4 capacity bound, so the family is transition complete if every member does. Every member on at most three qubits does (§4.80, Proposition 14, hand argument over the recorded inputs of §4.75), so any two of them are joined inside the family (§4.80, Corollary 6), `proved` under the H-4 capacity bound; every member on four qubits does as well, for every display (2026-12-11, kernel-checked as `balanced_descent_four_qubits` with the certificates `certs4_realized`, `lean/CodeCalculus/BalancedDescent.lean`, by `decide`, taking Proposition 12 and the count of subspaces of $\mathbb{F}_2^4$ as given; replayed in the consumer by `machine/experiments/balanced_descent_checks.py`), so the pairwise statement for members on at most four qubits is `proved` under the H-4 capacity bound. No member has an $X$ or a $Z$ row space equal to all of $\mathbb{F}_2^Q$ (2026-12-11, [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.89, Proposition 15, hand derivation), so the full $X$ code is not a member on any number of qubits, and with the recorded inputs membership on at most four qubits is decided (§4.89, Corollary 7): a code is a member exactly when its $X$ row space is nonzero and proper, or zero with a $Z$ row space that satisfies the condition of §4.75, Proposition 12. Whether every such code on five or more qubits is a member, which would settle the statement, is not decided. §4.80, Lemma 5, is mechanized for an arbitrary family, with the transition completeness of the subfamily and the dependence of membership on the namespace and displayed rows only as hypotheses (`descent_transition_inside`, `lean/CodeCalculus/DescentReduction.lean`); for $F_{\le 1}$ the first hypothesis is §4.75, Corollary 5, stated in the strong form that hypothesis needs (an endpoint with the same displayed rows as a set, at most $\rho(C_2)$ mints). The reduction needs one deletion per member and display that stays in the family (2026-12-12, [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.97, Lemma 6, mechanized as `descends_of_delete_step` and `transition_inside_of_delete_step`, `DescentReduction.lean`), which sufficiency on $n$ qubits gives for the members on $n$ qubits (Corollary 8). Every member on five qubits descends, for every display, and $246$ of the $248$ codes on five qubits that Propositions 12 and 15 allow are members; two are not decided (§4.97, Proposition 17, a finite check over recorded inputs replayed in the consumer by `machine/experiments/balanced_five_qubit_checks.py`, not kernel-checked), so the pairwise statement for members on at most five qubits is `empirical`, pending a Lean kernel replay of that check (Corollary 9; it stays `proved` under the H-4 capacity bound for members on at most four qubits). A uniform construction over $\mathbb{Z}_2$ reaches members with a $Z$ row space of any dimension on any number of qubits (§4.97, Proposition 16, hand derivation); no construction reaching every allowed code is derived, and sufficiency on five qubits for the two codes and on six or more qubits stays `open` |
| nested CSS (`L-NESTED-CSS`), Tanner (`L-TANNER`), tile (`L-TILE`) | the same | `proved` under the H-4 capacity bound: each family is $\mathrm{CSS}_{\ge 1}$ by derivation (U), and [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.59, Proposition 5, keeps the elementary path inside $\mathrm{CSS}_{\ge c}$ (hand derivation, 2026-11-28; the proposition is mechanized as `elementary_transition_inside_ge`, 2026-12-02, and the identification of the family with $\mathrm{CSS}_{\ge 1}$ is not) |
| mapping cone (`L-MAPPING-CONE`), sheaf (`L-SHEAF`) | the same | `proved` under the H-4 capacity bound, by the same proposition with the threshold derivation (U) gives for the family |
| concatenated (`A-CONCAT`), product (`A-PRODUCT`) | the same | `proved` under the H-4 capacity bound (2026-12-02): with the families as defined above, §4.59, Proposition 8, gives $F_{\text{A-PRODUCT}} = \mathrm{CSS}_{\ge 0}$ and $F_{\text{A-CONCAT}} = \mathrm{CSS}_{\ge 1}$ or $\mathrm{CSS}_{\ge 0}$, and Proposition 5 applies (hand derivation; the identification with $\mathrm{CSS}_{\ge c}$ is not mechanized) |
| doubled (`A-DOUBLE`) | the same | `false` (2026-12-02): §4.59, Proposition 8. Every member has an even number of qubits, so the check-free members on 2 and on 4 qubits are joined by no path inside the family (hand derivation; not mechanized) |

A refutation needs two members with no path inside the family, which is a
statement about every sequence of moves and is not implied by a one-step
counterexample. A proof needs a path whose intermediate states are exhibited
as members. For the families that are a full $\mathrm{CSS}_{\ge c}$ every
well-formed intermediate state with enough qubits is a member, which is why
they are settled. For HGP the statement is refuted by Proposition 6 of
§4.59, a counterexample with no member neighbour, and for HGP on restricted
classes and for lifted codes by Corollary 2, which separates the check-free
members from the members that display rows. For doubled codes it is refuted
by the parity of the number of qubits. For balanced codes neither a proof nor
a refutation of the full statement is recorded; §4.67 proves it for the
proper $X$-only members.

# 5. Operation dependencies

The following dependency structure summarizes the intended calculus growth:

```text
qubit relabeling ───────────────┐
 ├── presentation equivalence
 generator rebasing ────────────┘
 │
 v
 delete_check ───────┐
 add_check ──────────┼── sequential composition ── deformation chains
 direct_sum ─────────┘
 │
 v
 peel / puncture / graft / merge / split
 │
 v
 typed algebraic and geometric constructors
 │
 v
 gauge and subsystem extensions
```

Lower-level constructors form a parallel input branch:

```text
classical codes ───────┐
matrices / algebras ───┼──> lower-level CSS constructors ──> CSS-code state
graphs / cellulations ─┘
```

The two branches should not be silently identified. A lower-level constructor may output a CSS code that is subsequently transformed by the code-level calculus, but its input type and proof obligations are different.

---

# 6. Current status relative to the proposal

| Operation family | Current proposal status |
| --- | --- |
| `skip` | Initial syntax |
| Direct sum | Initial state expression and judgments |
| Check deletion | Initial primitive and proof gate |
| Check addition | Initial primitive and proof gate |
| Sequential composition | Initial syntax and proof obligations |
| Qubit relabeling | Required infrastructure for equivalence |
| Generator rebasing | Admitted as a conditional extension 2026-10-23 (`P-REBASE`); `OBL-REBASE-GENERATION` discharged (§4.26) |
| Qubit/check peeling | Admitted conditional extension 2026-10-23; transition defined (§2.6), soundness discharged (§4.32) |
| Row-space grafting | In-scope conditional extension (`E-GRAFT`); transition soundness proved (§4.12) |
| Puncturing | Admitted conditional extension 2026-10-23; transition defined (§2.8), soundness discharged (§4.32) |
| Qubit/check extension | Admitted conditional extension 2026-10-23; transition defined (§2.9), soundness discharged (§4.32) |
| Merge/glue/split | `E-GLUE` admitted conditional extension 2026-10-23, binary-only expression constructor (`TERM_LANGUAGE.md` §1–§2, 2026-11-18), evaluator transition (§4.31), logical-witness and boundary/edge-label fields defined (`STATE_MODEL.md` §1a), `contract-stated` (rung 5, 2026-11-18); `E-SPLIT` separating deletion admitted 2026-11-25 as a derived command production `split(Q_A; R)` over `C-DELETE-CHECK` (`transition-defined`, §4.48; two-state projection refused) |
| Local Hadamard (per-qubit sector swap) | Conditional extension admitted 2026-10-23; the **$T=Q$ instance has a typed transition** (§2.12: the sector exchange of the whole display). The **split-subset instance has a typed transition** too (2026-11-26): it requires both row spaces to split along $T$, and its canonical update is specified in `OPERATIONAL_SEMANTICS.md` §2 and §4.27(b) |
| Duplication ("double it") | Later algebraic branch; factorization question open (`A-CONCAT` vs. cover/lift vs. duality-assisted) |
| Tensor, homological product, concatenation | Algebraic branch |
| Mapping cone and quotient/subspace operations | Algebraic branch |
| HGP, lifted, balanced, group-algebra, Tanner, tile constructors | Later lower-level constructor layer |
| Gauge fixing and subsystem operations | Deferred state-model extension |
| Local/block-Clifford conjugation | Deferred extended-state presentation operation, named 2026-10-23 (§4.4); anchored on the challenge's `provenance.clifford_relabel_of` schema field; the CSS-preserving instance is the per-qubit sector swap, §2.12; transition not specified |
| Symplectic halving/doubling (CSS ↔ general stabilizer) | Extended-state pair, named 2026-09-29 (§4.3); admitted 2026-12-11 on line `stdStab-1`, at `contract-proved` since 2026-12-13; distinct from `A-DOUBLE`; factorization question open |

The initial calculus does not need to implement every taxonomy entry. Its first success condition is that the distinction between these layers is precise and that each future operation has a well-defined place, input type, and proof obligation.

---

# 7. Vocabulary rules

- Use **composition** for combining code states or structured ingredients into a code, but always state which input level is meant.
- Use **deformation** for a transformation whose primary input is an existing CSS-code state.
- Use **constructor** for an operation that forms a CSS code from lower-level objects.
- Use **presentation operation** for a change that preserves the underlying stabilizer code up to the chosen equivalence.
- Use **derived operation** when a named move factors into already-defined operations.
- Do not treat a family tag, database import, search method, or citation as an operation without a state transformation.
- Do not assert a parameter formula without its hypotheses.
- Do not treat raw qubit-column deletion as a valid CSS puncture without an orthogonality condition or an induced stabilizer update.
