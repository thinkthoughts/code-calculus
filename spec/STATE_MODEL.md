# State Model

**Status:** normative. What a state *is*, and which invariant governs each field.

This document is the authority for **what the state is**. It is unchanged by the
representation decision in [`REPRESENTATION.md`](REPRESENTATION.md), which fixes
how a state is written down rather than what it is.

§1–§5 define the state of line `stdCSS`. On line `stdStab-1` that state is the
**CSS sort**, read unchanged, and I1–I5 are its invariants; the second sort,
the signless stabilizer sort, is §7 ([`VERSIONING.md`](VERSIONING.md) §4.3).
Wherever §1–§5 say "the state", they mean a state of the CSS sort.

---

## 1. The state

$$
C = (Q,\, X,\, Z,\, \mathsf{pres},\, \mathsf{used})
$$

| Field | Meaning |
| --- | --- |
| $Q$ | finite physical-qubit namespace |
| $X$ | $X$-type row space |
| $Z$ | $Z$-type row space |
| $\mathsf{pres}$ | the presentation: displayed generators, their identifiers, sector labels, and the qubit namespace |
| $\mathsf{used}$ | every identifier ever minted on this state — live ∪ retired |

**The row spaces live in $\mathbb{F}_2^Q$.** $X$ and $Z$ are subspaces of
$\mathbb{F}_2^Q$, and every displayed row $r$ has
$\mathrm{supp}(r)\subseteq Q$. This is typing, part of what makes the
state a code on $Q$: without it a row whose support leaves $Q$ satisfies every
invariant I1–I5 while its row space is not a subspace of $\mathbb{F}_2^Q$.

`used` is **semantic**, not provenance. It is read by the canonical mint, by
state equality, and by the direct-sum disjointness premise.

Everything the future $\Pi$ will carry — interfaces, support ownership,
boundaries, metrics, logical witnesses, certificates, constructor inputs,
inversion data — is **not MVP state data**. Consumer-supplied hypotheses for
conditional carry cells (minima, minimum-weight-class enumerations, exposure
minima) are **judgment inputs**, not state fields: they are not part of state
identity, not minted, and not transported by `used`.

**Logical-witness field (future-$\Pi$, defined 2026-11-11).**
The field is a finite set $\mathsf{log}\subseteq \mathcal{P}(Q)\times\{X,Z\}
\times \{\pm 1\}$ of *logical representatives*: each entry is a support
$S\subseteq Q$, a sector $\sigma$, and an eigenvalue $\varepsilon\in\{\pm1\}$,
such that $S$ commutes with every row of the opposite sector and is not in
the same-sector span (i.e. $S$ is a logical of sector $\sigma$ in the sense
of `JUDGMENT_LAYER.md` §2c), with at most one representative per logical
class. It is **not** added to $C=(Q,X,Z,\mathsf{pres},\mathsf{used})$: it
remains future-$\Pi$ data, outside MVP state identity, not minted, and not
read by equality or by any kernel transition. Its role is to carry, under
`E-GLUE`, the survival statement of §4.31: a factor representative
$(S,\sigma,\varepsilon)$ survives the seam iff $S$ commutes with every $X$
seam check (when $\sigma=Z$) or every $Z$ seam check (when $\sigma=X$) and
is not absorbed into the glued same-sector span; surviving representatives
are the glued code's logicals, and the equality
$d_\sigma(Q)=\min(d_\sigma(C_A),d_\sigma(C_B))$ holds for sector $\sigma$
exactly when a representative of weight $\min(d_\sigma(C_A),d_\sigma(C_B))$
survives. The field's transport under `E-GLUE` is therefore survival of
factor representatives across the seam, which is the content Theorem 4 /
claim 7.4 of *composition-distance* records. The field does not enter the
consumer. It is mechanized as a definition outside `CodeState`, with its
`E-GLUE` transport, in `lean/CodeCalculus/LogicalWitness.lean`:
the transported field is the set of factor representatives that survive, it
is sound, and for factor fields that hold a least-weight representative of
every class the equality of sector $\sigma$ holds exactly when the
transported field holds a representative of weight
$\min(d_\sigma(C_A),d_\sigma(C_B))$. The transport does not preserve the
condition of at most one representative per class: two surviving factor
representatives can represent one class of the glued state
(`glueLog_not_onePerClass`), so a transport that keeps the condition must
also discard duplicates. The transport of §1a does, and the definition of
§1a supersedes this paragraph as the definition of the field.

**Boundary/edge-label field (future-$\Pi$, defined 2026-11-12).**
The field is a finite set $\mathsf{bd}\subseteq \mathcal{P}(Q)\times
\{X,Z\}\times \mathbb{N}$ of *boundary supports*: each entry is a support
$S\subseteq Q$ (a boundary segment), a sector $\sigma$, and an index $i$
naming a logical operator of sector $\sigma$ whose support is carried by $S$,
with at most one entry per (segment, sector, operator) and with segments
partitioning the boundary of the patch. A segment may carry labels in both
sectors (the Steane edge supports both $\overline{X}$ and $\overline{Z}$),
and the index is required once a patch has $k>1$. It is **not** added to
$C=(Q,X,Z,\mathsf{pres},\mathsf{used})$: it remains future-$\Pi$ data,
outside MVP state identity, not minted, and not read by equality or by any
kernel transition. Its role is to type the geometric uses of moves such as
`E-LOCAL-HADAMARD` (conjugating along a boundary edge exchanges the sector
component of each label that edge supports) and to gate multi-port merges
through the edge-count conditions of `TAXONOMY.md` §2.10. Under `E-GLUE`,
a factor label $(S,\sigma,i)$ is carried unchanged when $S\subseteq Q_A$
or $S\subseteq Q_B$ (segments contained in a factor); a segment meeting the
seam is refined by the seam checks, and a label crosses the seam only when
the logical representative it names survives it, so boundary transport is
the restriction of the logical-witness survival statement of §4.31 to
boundary supports and the two fields are coupled. `E-LOCAL-HADAMARD` applied
along an edge exchanges the sector component of every label on that edge.
The field does not enter the consumer. The definition of §1a supersedes
this paragraph as the definition of the field. It differs
from the sketch in three places, each stated there: a label stores a
representative, the partition of the boundary is replaced by a condition
on segments, and a factor label is carried under `E-GLUE` only when its
representative survives.

The executable consumer's distance intervals, logical witnesses, target, and
decision (`certify`, `prune`, or `re-measure`) are also **ledger data**, separate
from $C$. They do not alter equality or the calculus state. The consumer checks
that a witness is currently logical; it does not validate a supplied lower
bound, exact price, or exhaustive enumeration claim.

## 1a. The logical-witness and boundary-label fields: definition and transport

Defined 2026-11-13. Both fields are future-$\Pi$ data. They are
not part of $C=(Q,X,Z,\mathsf{pres},\mathsf{used})$, not read by equality,
not minted, and not read by any transition, and the consumer does not carry
them. No judgment rule reads the boundary-label field. The logical-witness
field is read only by the frame-indexed predicates of
[`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2h, Rows C–F (`stdCSS-3` / `v0.3.2`), which
take it as a parameter supplied with the state, as they take the gate,
through the eigenvalue reading below. This section fixes what each field is, when
it is well formed on a state, and how it is transported along every
admitted transition. Admitting either field as state data would change
state identity and is not done here.

**Further future-$\Pi$ fields.** No additional field beyond the
logical-witness field above and the proposed boundary/edge-label field is
admitted as state data. Any further field is sketch refinement only (a
minor, axis-3 change) unless a use and a dated maintainer decision admit it
as state data, which would be a new calculus line (major). This disposition
is recorded at `ROADMAP.md` and in the decision log. A non-normative
per-field register, with where each named field's data lives today, is
kept in a development note and is not
shipped with this specification.

**Notation.** Fix a state $C$ with qubit set $Q$, a sector $\sigma$, and
the other sector $\tau$. A *$\sigma$-vector* is a subset of $Q$ read as a
product of $\sigma$ operators. It is a *$\sigma$-logical* of $C$ when it has
even overlap with every displayed $\tau$-row and lies outside the span of
the displayed $\sigma$-rows ([`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2c).
Two $\sigma$-vectors are in the same *class* of $C$ when their sum lies in
the span of the displayed $\sigma$-rows.

**The logical-witness field.** A *representative* is a triple
$(v,\sigma,\varepsilon)$ of a $\sigma$-vector $v$, a sector $\sigma$, and an
eigenvalue $\varepsilon\in\{\pm1\}$. The field $\mathsf{log}$ is a finite
list of representatives. It is *well formed* on $C$ when

- **(W1)** every entry $(v,\sigma,\varepsilon)$ has $v$ a $\sigma$-logical of
 $C$, and
- **(W2)** no two entries of one sector are in the same class of $C$.

Two further properties are named and are not required. The field is
*complete* in $\sigma$ when every class of $\sigma$-logicals of $C$ has an
entry, and *tight* when every entry has the least weight of its class. The
order of the list is used only to break ties in the transport. The
eigenvalue is carried by the transport and read only through the
eigenvalue reading below.

**Eigenvalue reading.** Write $f$ for the Pauli operator that applies
$\sigma$ on $v$ for an entry $(v,\sigma,\varepsilon)$. A field well formed
on $C$ is *consistent* on $C$ when

- **(F1)** every $X$-entry and every $Z$-entry have even overlap, so the
 operators $f$ of the entries commute pairwise, and
- **(F2)** for each sector $\sigma$, the eigenvalues of every set of
 $\sigma$-entries whose vectors sum into the span of the displayed
 $\sigma$-rows multiply to $+1$.

The *frame group* $\mathcal{S}_{\mathsf{log}}(C)$ is generated by the
stabilizer group of $C$ and the operators $\varepsilon f$ of the entries,
and the *frame sector* is the set of codespace vectors on which every entry
takes its eigenvalue. The sector is nonzero iff the field is consistent,
and then the frame group is a stabilizer group whose membership is decided
by elimination over $\mathbb{F}_2$ with one sign bit per generator
([`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.37, Lemma 8).
For a consistent field the codespace is the orthogonal sum of the sectors
of the fields obtained by replacing the eigenvalues. The reading changes no
transport: a transported field is read at the child, where its consistency
is checked again.

**Transport of the logical-witness field.** A transition to a child state
$C'$ supplies a list of *candidates*, representatives on the qubits of
$C'$, by the table below. The transported field is obtained in two steps.
First, the candidates that are not logicals of $C'$ are discarded. Second,
of the remaining candidates one of least weight is kept for each class of
$C'$, the earliest in the list among those of equal weight. For every list
of candidates:

1. the transported field is well formed on $C'$, and
2. every candidate that is a logical of $C'$ has an entry of its class in
 the transported field, of no larger weight.

So the transport loses no class that a candidate represents and no minimum
weight among the candidates. It does not preserve completeness or
tightness: the child can have a class that no candidate represents, and a
class can have a representative lighter than every candidate. Both
statements are machine-checked for arbitrary candidates
(`transportLog_sound`, `transportLog_onePerClass`, `transportLog_keeps` in
`lean/CodeCalculus/WitnessFields.lean`).

**Candidates per transition.** Where the last column gives no derivation,
nothing is claimed beyond statements 1 and 2.

| Transition | Candidates | What is derived |
| --- | --- | --- |
| `C-SKIP` | the entries of the field | the field is unchanged |
| `C-DELETE-CHECK` | the entries of the field | the field is unchanged, by (a) below; it is not complete afterwards, since the child has one more logical qubit |
| `C-ADD-CHECK`, added row $r$ | the entries of the field | an entry of the sector of $r$ survives when it stays outside the enlarged span, an entry of the other sector when it has even overlap with $r$; two entries whose sum is $r$ modulo the old span merge into the lighter |
| `C-DIRECT-SUM` | the entries of both fields, extended by zero | every entry survives and no two merge, by (b) below |
| `C-SEQUENCE` | by composition | by composition |
| `P-REBASE` | the entries of the field | the field is unchanged: the spans of both sectors are unchanged |
| `E-LOCAL-HADAMARD`, $T=Q$ | the entries of the field with the sector exchanged | every entry survives and no two merge: the two row spans are exchanged with the sectors |
| `E-LOCAL-HADAMARD`, $T=\varnothing$ | the entries of the field | the field is unchanged |
| `E-LOCAL-HADAMARD`, split subset $\varnothing\subsetneq T\subsetneq Q$ | entries supported inside $T$ with the sector exchanged, and entries disjoint from $T$ unchanged | none |
| `E-GLUE` | the entries of both fields, extended by zero | the survival criterion of [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.31; machine-checked as stated below |
| `E-SPLIT` | the entries of the field | the field is unchanged, by $t$-fold iteration of (a) above ($t = |R|$); not complete when $t > 0$, since the child has $t$ more logical qubits (`OPERATIONAL_SEMANTICS.md` §4.48); boundary-label entries likewise survive unchanged |
| `E-EXTEND` | the entries of the field, extended by zero on the added qubits | none |
| `E-PEEL`, `E-PUNCTURE`, `E-GRAFT`, removed qubit $q$ | the entries whose vector does not contain $q$, on the remaining qubits | none; an entry whose vector contains $q$ is not a candidate |
| every typed constructor | none | the field of a constructed state is empty |

(a) *Deletion.* Deleting a displayed row of sector $\rho$ leaves the span
of the other sector unchanged and makes the span of sector $\rho$ smaller.
A $\rho$-logical of the parent still has even overlap with every displayed
row of the other sector and still lies outside the span of the displayed
$\rho$-rows. A logical of the other sector has one constraint fewer to meet
and its span is unchanged. Two vectors whose sum lay outside a span have
their sum outside a smaller span. So every entry survives and the classes
of the entries stay distinct. ∎

(b) *Direct sum.* The direct sum is the `E-GLUE` state with no seam check.
By Claim 2 of [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §4.33
with no seam check, the classes of the sum are the pairs of factor classes,
none is absorbed, and an entry of a factor extended by zero represents the
pair of its class and the zero class. Distinct nonzero pairs are distinct
classes. ∎

The derivations (a) and (b) and the rows for `C-SKIP`, `P-REBASE`, and
`E-LOCAL-HADAMARD` are hand derivations and are not machine-checked. For
`E-GLUE` the instance is `glueField`. For well-formed factor fields it
holds an entry of weight $\min(d_\sigma(C_A),d_\sigma(C_B))$ exactly when
some surviving factor entry has that weight
(`carriesMin_glueField_iff`), so the statements of
`lean/CodeCalculus/LogicalWitness.lean` about the equality
$d_\sigma(C)=\min(d_\sigma(C_A),d_\sigma(C_B))$ hold for this transport.

**The boundary-label field.** A *label* is a triple $(S,\rho,i)$ of a
*segment* $S\subseteq Q$, a representative $\rho=(v,\sigma,\varepsilon)$,
and an index $i\in\mathbb{N}$. The field $\mathsf{bd}$ is a finite list of
labels. It is well formed on $C$ when

- **(B1)** for every label the vector $v$ of its representative is a
 $\sigma$-logical of $C$ and $v\subseteq S$, and
- **(B2)** any two segments are equal or disjoint.

The triple $(S,\sigma,i)$ of the 2026-11-12 sketch is the segment, the
sector of the representative, and the index. The representative is added
because an index alone names no class of $C$, and because the sketch's
condition that the segment carries the operator is the existence of a
representative of its class inside the segment, which the label now
stores. The sketch's condition that the segments partition the boundary of
the patch is not expressible, since a state has no geometry. (B2) replaces
it, and the boundary is read as the union of the segments. A segment may
carry labels of both sectors. The index is a name: no rule relates it to a
position in $\mathsf{log}$, and uniqueness of the label for a given
segment, sector, and index is not required here.

**Transport of the boundary-label field.** A transition supplies candidate
labels as it supplies candidate representatives: the segment and the
vector of the representative are carried by the same map on qubits
(unchanged, extended by zero, or restricted to the remaining qubits, with
a label whose representative contains a removed qubit not a candidate),
and `E-LOCAL-HADAMARD` with $T=Q$ exchanges the sector of every
representative; at a split subset, a representative inside $T$ changes
sector, one disjoint from $T$ keeps it, and one meeting both is not a
candidate. The transported field is the list of candidates that
satisfy (B1) on $C'$. It satisfies (B1) by construction. It satisfies (B2)
for every transition of the table, since each map on qubits sends equal
segments to equal segments and disjoint segments to disjoint segments.

*Coupling.* Every transported label names a class that the logical-witness
field transported from the labels' representatives also holds, with an
entry no heavier than the label's representative
(`transportBd_names_class`). Under `E-GLUE` a factor label is transported
exactly when its representative survives the seam
(`bdLabel_extendA_valid_iff`, `bdLabel_extendB_valid_iff`). The sketch says
a label whose segment lies in one factor is carried unchanged. Factor
namespaces are disjoint, so every factor segment lies in one factor, and
the reading fixed here is that such a label is carried only when its
representative survives.

**What is not defined.** A refinement of a segment by seam checks: no
operation here splits a segment. The edge-count conditions of
[`TAXONOMY.md`](TAXONOMY.md) §2.10 for multi-port merges: they need a
count of segments per port, and no port is defined. Any reading of the
eigenvalue other than the eigenvalue reading above. Any transition that
reads either field, and any rule that reads the boundary-label field. Candidates for a logical
that contains a removed qubit, which would need a choice of equivalent
representative avoiding the qubit.

## 2. Equality

$$
C_1 \equiv C_2 \iff Q_1 = Q_2 \;\wedge\; \text{identical labeled rows} \;\wedge\; \text{identical } \mathsf{used}.
$$

Three consequences that are easy to get wrong:

- **The namespace is part of identity.** Two well-formed states with the same
 labeled rows and the same `used` set on different namespaces are different
 codes: they differ in $n$, in $k$, and in which additions apply. They are
 not equal.
- **`used` is part of identity.** A state reached by a delete/add loop is *not*
 equal to its origin even when the row space is restored, because `used` grew.
- **Row order is not.** Displayed rows form finite **unordered** sets, and $Q$
 is a set. Two states differing only in row order, in the order $Q$ is
 written, or in matrix layout are equal.

## 3. The invariants

- **Derived property $w$.** The max stabilizer weight
 $w=\max\{\mathrm{wt}(r):r\in\mathit{rows}\}$ (0 if the display is empty) is a
 derived property of the display, not a state field: it is not minted, not part
 of identity, and not transported by `used`. It joins the property inventory
 (`spec/CLAIMS.md`) as an exact, carried property under every primitive.

- **Derived property $r$ (interaction radius).** The interaction radius
 $r=\max\{\mathrm{diam}_\lambda(s):s\in\mathit{rows}\}$ (0 if the display is
 empty) is a derived property of the display **relative to a layout**
 $\lambda$: the largest Euclidean diameter of a displayed row's support. Like
 $w$ it is not minted, not part of identity, and not transported by `used`;
 and like $w$ it is an exact, carried property under every primitive. It
 differs from $w$ in one respect: it is a function of the *pair* (state,
 layout), so a state with no layout has no radius. The layout is **ledger
 data** — supplied per code, held beside the state, not part of it — and not a
 $\Pi$ field, so admitting the radius does not change the state model or the
 equality relation.

- **Derived quantity $\kappa$ (Tanner components).** The number of connected
 components of the combined X+Z Tanner graph of the displayed rows is a derived
 property of the display, like $w$: computed, never minted, not part of
 identity, and not transported by `used`. It is carried exactly under every
 primitive. It is display-relative, so it is not part of the equality relation.
 See `spec/VOCABULARY.md`.

- **I1 — `WellFormedCSS`.** With $X=\langle \mathit{rows\_X}\rangle$ and
 $Z=\langle \mathit{rows\_Z}\rangle$: $X\perp Z$. Nontrivial $X\cap Z$ is
 permitted (`spec/VOCABULARY.md`, *Standard CSS state*).

 The span clause is definitional: the row space *is* the span of the display.
 It is not a property of the display that could be checked.

- **I2 — displayed independence.** Each displayed row is not in the span of the
 other displayed rows of its sector; equivalently the deletion precondition
 `Independent(r; pres)` holds for every displayed $r$.

- **I3 — identifier discipline.** `id` is injective on live rows, and an
 identifier of a retired row is **never reused**. Fresh identifiers are minted
 **canonically**: the first element of a fixed enumeration of the identifier
 namespace not in `used`. There is therefore **no fresh-name choice anywhere**,
 and every MVP primitive is deterministic outright.

 The fixed enumeration of the identifier namespace is, in order: seven blocks
 of 10000 identifiers each, named `a`, `b`, `c`, `d`, `e`, `p`, `q`
 (`a1`..`a10000`, then `b1`..`b10000`, and so on through `q1`..`q10000`).
 This enumeration is normative: `machine/priced_calculus.py` and
 `lean/CodeCalculus/State.lean` transcribe it, and any change to its order or
 block size is a release-level change. Because it is finite, minting is
 partial: a command that would mint when every identifier is already in
 `used` is inapplicable (the capacity premise of the minting cards,
 [`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2; H-4, decided
 2026-10-31, carried by `machine/` and, since 2026-11-11, by `lean/`).

- **I4 — sector typing.** Every displayed row carries exactly one sector label,
 matching the row space it spans.

- **I5 — `ValidProvenance`.** Provenance records are append-only and refer only
 to identifiers live or retired at the recorded step.

I1 and I2 are carried by the ranking arguments in
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §3 and by the
well-formedness obligation; I3 by the partial-inverse laws.

## 4. Update ownership

| Command | $Q$ | `rows_X` / `rows_Z` | `id` | `used` |
| --- | --- | --- | --- | --- |
| `C-SKIP` | — | — | — | unchanged |
| `C-DIRECT-SUM` | disjoint union | concatenate | plain union of disjoint id sets | union of summand sets |
| `C-DELETE-CHECK` | unchanged | remove $r$ | retire $r$ | **$r$ stays in `used`** |
| `C-ADD-CHECK` | unchanged | append $r$ | mint canonically | add the mint |
| `E-GRAFT` | remove $q$ | replace selected touching-row chain by adjacent products; shorten opposite-sector rows at $q$ | retire selected rows; mint products canonically | retain retired IDs and add minted IDs |
| `P-REBASE` | unchanged | replace the selected sector's display by $\mathrm{GL}(m,2)$ mixes; opposite sector untouched | retire selected rows; mint mixes canonically | retain retired IDs and add minted IDs |
| `E-LOCAL-HADAMARD` | unchanged | $T=Q$: swap the sector label of every displayed row. Split subset: the canonical update (`OPERATIONAL_SEMANTICS.md` §2), in identifier order: rows inside $T$ change sector, rows disjoint from $T$ stay, and each mixed row is replaced by its kept pieces | $T=Q$: none. Split subset: a mixed row's first kept piece inherits its identifier; a second is minted canonically; a mixed row with no kept piece is retired | $T=Q$: unchanged. Split subset: retain retired IDs and add minted IDs |
| `E-PEEL` | remove $q$ | retire the unique selected row touching $q$; shorten opposite-sector rows at $q$ | retire the selected row | unchanged (retired ID retained) |
| `E-PUNCTURE` | remove $q$ | delete every displayed row touching $q$ in both sectors | retire deleted rows | unchanged (retired IDs retained) |
| `E-EXTEND` | add $\Delta$ | append canonically minted rows over $Q\cup\Delta$; factor rows unchanged | mint one identifier per addition | retain old used and add minted IDs |
| `E-GLUE` | union $Q_A\cup Q_B$ | factor rows followed by one minted row per admissible seam check | mint one identifier per seam check | union of the factors' used sets plus minted IDs |
| `E-SPLIT` | unchanged | remove every displayed row whose identifier lies in $R$, keeping remaining rows in order | retire all identifiers in $R$ (no mint) | unchanged (retired IDs in $R$ retained) |
| `C-COLUMN-CNOT` | unchanged | transform $X$-rows by $U^{-1}$ and $Z$-rows by $U^{\mathsf{T}}$ (§4.42) | retained | unchanged |
| `P-RELABEL` | $\sigma(Q)$ | transport every support along $\sigma$, re-sorted (§4.56) | retained | unchanged |
| `E-DECOUPLE` | add the ancilla labels $\Delta$ | append one canonically minted single-qubit row per ancilla, then transform $X$-rows by $U_\gamma^{-1}$ and $Z$-rows by $U_\gamma^{\mathsf{T}}$ (§4.57) | carried rows retained; mint one identifier per ancilla | retain old used and add minted IDs |
| `L-HGP` | fresh $\{0,\ldots,n-1\}$, $n=n_1n_2+m_1m_2$ | the retained display of the natural product rows (§4.34) | mint canonically from the empty used set, $X$-rows first | the minted IDs |
| `L-LIFTED` | fresh, $n=|G|(n_An_B+m_Am_B)$; for `lift_{G;H}`, $n=[G:H]\,(n_An_B+m_Am_B)$ (`OPERATIONAL_SEMANTICS.md` §4.49) | the retained display of the lifted product rows (of the coset rows for `lift_{G;H}`) | mint canonically from the empty used set | the minted IDs |
| `L-GROUP-ALGEBRA` | fresh, $n=2|G|$ | the retained display of the two-block rows | mint canonically from the empty used set | the minted IDs |
| `A-CONCAT` | fresh, $n=n_{\mathrm{in}}n_{\mathrm{out}}$ | the inner rows on every copy, then the lifted outer rows (nothing dropped) | mint canonically from the empty used set | the minted IDs |
| `A-PRODUCT` | fresh, $n=m_Z^Am_X^B+n_An_B+m_X^Am_Z^B$ | the retained display of the tensor-product rows (§4.35) | mint canonically from the empty used set | the minted IDs |
| `A-DOUBLE` | fresh, $n=2n_C$ | the retained display of the two lifts of each displayed row | mint canonically from the empty used set | the minted IDs |
| `L-BALANCED` | fresh, one label per orbit | the retained display of the descended product rows | mint canonically from the empty used set | the minted IDs |
| `L-TANNER` | fresh, the supplied $n$ | the retained display of the local rows at every vertex | mint canonically from the empty used set | the minted IDs |
| `L-TILE` | fresh, one label per site class | the retained display of the placed tile rows | mint canonically from the empty used set | the minted IDs |
| `L-NESTED-CSS` | fresh, one label per column | the retained display of the rows of the two parity-check matrices (§4.36) | mint canonically from the empty used set, $X$-rows first | the minted IDs |
| `L-MAPPING-CONE` | fresh $0,\ldots,a_0+b_1-1$ | the retained display of the mapping-cone rows (§4.41) | mint canonically from the empty used set | the minted IDs |
| `L-EMPTY` | $\varnothing$ | empty (`rows = []`) | none | $\varnothing$ |
| `L-FREE` | the supplied finite $Q \subset \mathbb{N}$ (sorted) | empty (`rows = []`) | none | $\varnothing$ |
| `A-PULLBACK` | fresh $0,\ldots,n-1$, $n=|Q_1\times_{Q_I} Q_2|$ | the retained display of the pulled-back rows of $C_1$ then $C_2$ (§4.43) | mint canonically from the empty used set | the minted IDs |
| `A-PUSHOUT` | fresh $0,\ldots,n-1$, $n=|Q_1\sqcup_{Q_S} Q_2|$ | the retained display of the pushed-forward rows of $C_1$ then $C_2$ (§4.43) | mint canonically from the empty used set | the minted IDs |
| `L-PAIR-PARTITION` | fresh $0,\ldots,n-1$, $n=L\cdot p$ | the retained display of the paired affine-permutation block rows (§4.46) | mint canonically from the empty used set | the minted IDs |
| `A-QUOTIENT` | fresh $0,\ldots,n-1$, $n=|Q|/|G|$, one label per orbit in order of least label | the retained display of the projected rows in parent display order (§4.58) | mint canonically from the empty used set | the minted IDs |
| `PP-SCALE` | fresh $0,\ldots,n-1$, $n=L\cdot P$ | the retained display of the SNF-scaled affine-permutation block rows (§4.47) | mint canonically from $\mathsf{used}_0$ | $\mathsf{used}_0$ union the minted IDs |
| `L-BRUHAT` | fresh $0,\ldots,n-1$, $n=|D_p|$ | the retained display of the Bruhat cover rows (`OPERATIONAL_SEMANTICS.md` §4.50) | mint canonically from the empty used set | the minted IDs |
| `L-MONOMIAL` | fresh $0,\ldots,n-1$, $n=2^m-|\Gamma|$ | the monomial evaluation rows on the unpunctured points, none dropped (§4.51) | mint canonically from the empty used set | the minted IDs |
| `L-BOOTSTRAP` | fresh $0,\ldots,n-1$, $n=\dim C_q$ | the retained display of the $\partial_1$ rows and the $\partial_2$ columns (§4.52) | mint canonically from the empty used set | the minted IDs |
| `L-SHEAF` | fresh $0,\ldots,n-1$, $n=\dim C^i$ | the retained display of the columns of $\delta^{i-1}$ ($X$) then the rows of $\delta^i$ ($Z$) (§4.54) | mint canonically from the empty used set | the minted IDs |
| `L-CLIFFORD-IMAGE` | fresh $0,\ldots,n-1$, $n$ the parent's qubit count | the retained display of the $X$-parts (X) then the $Z$-parts (Z) of the image generators (§4.55) | mint canonically from the empty used set | the minted IDs |
| `C-SEQUENCE` | composed | composed | composed | union, in order |
| `X-SYMPLECTIC-DOUBLE` (`stdStab-1`, stabilizer → CSS) | fresh $0,\ldots,2n-1$ | the retained display of the natural rows: $X$ rows the parent's Pauli vectors $(x \mid z)$, $Z$ rows their swaps $(z \mid x)$ (§7.5) | parent identifiers retired; mint canonically over the parent's `used` | the parent's `used` and the minted IDs |
| `X-SYMPLECTIC-HALVE` (`stdStab-1`, CSS → stabilizer) | fresh $0,\ldots,n-1$, $n=|Q|/2$, qubit $i$ the $i$-th pair of $\pi$ | one Pauli row per parent $X$ row, in display order; the parent's $Z$ rows have no image (§7.5) | parent identifiers retired; mint canonically over the parent's `used` | the parent's `used` and the minted IDs |

`C-DIRECT-SUM` requires the summands' **qubit namespaces to be disjoint and
their `used` sets to be disjoint**; it unions both. Identifier collision makes
the constructor inapplicable exactly as qubit-namespace collision does.

The per-command cards, with their context-update rows, remain in
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2.

## 5. Provenance is inert

`steps` records one entry per executed command — operation ID, affected
generator identifiers, identifiers minted or retired, and the bijection for
`P-RELABEL`. It is **read by nothing except `ValidProvenance`**: no `Eval`
premise and no judgment reads it.

That was correct for the original aim and remains correct here. A pipeline
records code ancestry itself; the calculus's obligation is only to be correct
about property propagation. Making `steps` load-bearing would be a different
project.

## 6. What this document does not do

It does not define how a state is written down — that is
[`REPRESENTATION.md`](REPRESENTATION.md). It does not define the commands
([`TERM_LANGUAGE.md`](TERM_LANGUAGE.md)) or the transition relation
([`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md)). It admits no
taxonomy-only operation and defines no future $\Pi$ *state* field; admitted
consumer-supplied judgment inputs are specified in
[`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2a.

It does not claim any invariant is *checked*. Under the MVP's assume-spanning
decision ([`REPRESENTATION.md`](REPRESENTATION.md) §5) an evaluator trusts I1's
span clause — definitional, so not checkable — and verifies I1's orthogonality
clause together with I2–I5.

## 7. The stabilizer sort (line `stdStab-1`)

Line `stdStab-1` has two disjoint sorts. The CSS sort is the state of §1–§5.
The **stabilizer sort** is defined here. No state is of both sorts, there is
no implicit coercion between them, and a state of the CSS sort is related to
one of the stabilizer sort only by the embedding relation $\iota$
([`VERSIONING.md`](VERSIONING.md) §4.3) or by a cross-sort command
([`TERM_LANGUAGE.md`](TERM_LANGUAGE.md) §10).

### 7.1 The state

$$
T = (Q,\, S,\, \mathsf{pres},\, \mathsf{used})
$$

| Field | Meaning |
| --- | --- |
| $Q$ | finite physical-qubit namespace |
| $S$ | the stabilizer row space, a subspace of $\mathbb{F}_2^Q \oplus \mathbb{F}_2^Q$ |
| $\mathsf{pres}$ | the presentation: displayed rows $(\mathit{id}, x, z)$, an identifier and a Pauli pair |
| $\mathsf{used}$ | every identifier ever minted on this state, over the same fixed enumeration as the CSS sort (I3) |

A Pauli pair is two supports $x, z \subseteq Q$, read as the Pauli operator up
to phase acting as $X$ on $x \setminus z$, $Z$ on $z \setminus x$ and $Y$ on
$x \cap z$. Its vector is $(x \mid z)$. $S$ is the span of the row vectors
and is definitional, as for I1. The sort is **signless**: a row carries no
sign, and a display of $m$ rows denotes every one of the $2^m$ signed
stabilizer groups with those pairs ([`REPRESENTATION.md`](REPRESENTATION.md)
§4, *Phases*).

For vectors $u = (u_x \mid u_z)$ and $v = (v_x \mid v_z)$ the symplectic form
is $\omega(u, v) = |u_x \cap v_z| + |u_z \cap v_x| \bmod 2$, the parity of
$u \cdot \mathrm{swap}(v)$ with $\mathrm{swap}(v_x \mid v_z) = (v_z \mid
v_x)$. The Pauli weight of $u$ is $|u_x \cup u_z|$.

### 7.2 The invariants

| Id | Statement | CSS counterpart |
| --- | --- | --- |
| J1 | $\omega(r, r') = 0$ for all displayed rows $r, r'$ (isotropy) | I1 |
| J2 | each displayed row vector is outside the span of the other displayed row vectors | I2 |
| J3 | identifier discipline and canonical mint, as I3 | I3 |
| J4 | $Q$ repeat-free; each support sorted, repeat-free and inside $Q$; each row one Pauli pair | I4 (sector typing has no counterpart) |
| J5 | valid provenance, as I5 | I5 |

### 7.3 Equality

$T_1 \equiv T_2$ iff $Q_1 = Q_2$, identical labeled rows and identical
$\mathsf{used}$, read as in §2.

**Determinism note.** Every command of line `stdStab-1` is single-valued on a
fixed presentation. `X-SYMPLECTIC-DOUBLE` (`sdouble`) reads the written order
of $Q$, which $\equiv$ ignores, so $\equiv$ is not a congruence for `sdouble`:
$\equiv$-equal parents can double to CSS states that are not $\equiv$-equal
([`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2, *Cross-sort
rules*). This is a restriction of the same kind as for the display-order-reading
operations of the CSS line, decided by the maintainer on 2026-12-12 in place
of a change to the rule.

### 7.4 Derived properties

$n = |Q|$; $k = n - \dim S$; $w$ the largest Pauli weight of a displayed row
(0 if none); and the **Pauli distance** $d$. A logical is a vector $p$ with
$\omega(p, r) = 0$ for every displayed row $r$ and $p \notin S$; $d$ is the
least Pauli weight of a logical, $+\infty$ when there is none. The sector
distances $d_X$ and $d_Z$ are not properties of this sort: a claim of either
about a stabilizer-sort state is malformed
([`TERM_LANGUAGE.md`](TERM_LANGUAGE.md) §10). $r$, $\kappa$, and the
frame-reading predicates of [`JUDGMENT_LAYER.md`](JUDGMENT_LAYER.md) §2h are not
defined on this sort. The logical-witness field of §1a is defined on the CSS
sort only and is not state data on either sort.

### 7.5 Update ownership on line `stdStab-1`

On both sorts $Q$, $\mathsf{pres}$ and $\mathsf{used}$ are owned by the
commands exactly as in §4: canonical mint over $\mathsf{used}$, no fresh-name
choice, `steps` inert (§5). The two cross-sort rows of the §4 table are the
only commands that produce a stabilizer-sort state from a CSS state or the
reverse; their cards are
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2 (*Cross-sort rules*). Every other row
of §4 is a command of the CSS sort.

The stabilizer-sort kernel rules (admitted by the maintainer decision of 2026-12-11, recorded in the decision log; cards in
[`OPERATIONAL_SEMANTICS.md`](OPERATIONAL_SEMANTICS.md) §2, *Stabilizer-sort
kernel rules*) own the stabilizer-sort fields as follows.

| Rule | `Q` | rows | `used` | retired identifiers |
| --- | --- | --- | --- | --- |
| `C-SKIP` (stabilizer sort) | unchanged | unchanged | unchanged | none |
| `C-DELETE-CHECK` (stabilizer sort) | unchanged | the named row removed | unchanged | the removed row's identifier |
| `C-ADD-CHECK` (stabilizer sort) | unchanged | the Pauli row $(\mathrm{mint}(\mathsf{used}), x, z)$ appended | the minted identifier appended | none |
| `C-DIRECT-SUM` (stabilizer sort) | $Q_1 \mathbin{+\!\!+} Q_2$ (disjoint) | concatenated | concatenated (disjoint) | none |
