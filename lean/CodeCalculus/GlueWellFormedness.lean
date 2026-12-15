import CodeCalculus.GlueExtraction
import CodeCalculus.ExtendWellFormedness
import CodeCalculus.RebaseWellFormedness
import CodeCalculus.Gate6WellFormedness
import CodeCalculus.Relabel
import CodeCalculus.CosetLift

/-!
# Derived output well-formedness for `E-GLUE`

`EvalExpr.glue` took `EncodingWellFormed (glueState s1 s2 seams)` as a
premise until 2026-12-11; it now takes the seam conditions `SeamsAdmissible`
(`Eval.lean`) in its place. This module records why that is the
right replacement (`spec/OPERATIONAL_SEMANTICS.md` §4.76): whether the glued
state's well-formedness follows from the well-formedness of the two factors.

**It does not follow from the factors alone.** The seams are arbitrary
`(Sector × List Nat)` pairs: nothing in the factors constrains them. Even the
seam-against-factor checks of §4.31's first paragraph do not suffice:
`glue_seamVsFactor_insufficient` exhibits well-formed disjoint factors and
two `X` seams, each of which commutes with every factor row and lies outside
the span of the factor rows of its sector, whose glued state is not
well-formed (`s₁ = f + v`, `s₂ = v`, §4.31's own example).

**It follows from the factors and the joint seam conditions of §4.31.**
`SeamsAdmissible s seams` is the order-wise reading §4.31 states: in the
order supplied, each seam has its support in the namespace, sorted and
without repeats, commutes with every row of the opposite sector among the
factor rows and the earlier seams, and is outside the span of the rows of its
own sector among the factor rows and the earlier seams. These are exactly the
premises of `C-ADD-CHECK` against the state built so far.

* `wf_glueState_of_seamsAdmissible` (`WellFormedness.lean`): well-formed
  disjoint factors and admissible seams give a well-formed glued state.
* `seamsAdmissible_of_wf_glueState`: conversely, on well-formed disjoint
  factors, a well-formed glued state forces the seams to be admissible, so the
  conditions are necessary as well as sufficient.
* `wf_glueState_iff_seamsAdmissible`: the two together.
* `evalExpr_glue_of_wf`: the introduction lemma, kept with its earlier
  statement; since the rule now takes `SeamsAdmissible`, it is the rule.

So on well-formed disjoint factors within mint capacity the replacement
admits exactly the evaluations the old premise admitted. For the command
relation, `wf_of_eval_all` (`EvalWellFormedness.lean`) derives every
`Eval` child's well-formedness from the parent's; for state expressions,
`wf_of_evalExpr` (`ExpandedSoundness.lean`) does the same, its `E-GLUE` case
through `wf_glueState_of_seamsAdmissible`.
-/

namespace CodeCalculus

/-! ## 1. The seam conditions of §4.31

`SeamAdmissible` and `SeamsAdmissible` are defined in `Eval.lean`, since
`EvalExpr.glue` takes `SeamsAdmissible` as its premise (2026-12-11). -/

/-- The seam conditions are necessary: on well-formed disjoint factors, a
    well-formed glued state within mint capacity has admissible seams. -/
theorem seamsAdmissible_of_wf_glueState {a b : CodeState}
    {seams : List (Sector × List Nat)}
    (hwfA : EncodingWellFormed a) (hwfB : EncodingWellFormed b)
    (hQ : DisjointList a.Q b.Q) (hU : DisjointList a.used b.used)
    (hwf : EncodingWellFormed (glueState a b seams))
    (hcap : MintsWithinCapacity (a.used ++ b.used) seams.length) :
    SeamsAdmissible (directSumState a b) seams := by
  have hwf' : EncodingWellFormed (addSeamStates (directSumState a b) seams) := by
    rw [addSeamStates_directSum]
    exact hwf
  exact seamsAdmissible_of_eval_glueCommand seams
    (eval_glueCommand_of_wf seams (directSumState a b)
      (directSum_wellFormed a b hwfA hwfB hQ hU) hwf' hcap)

/-- On well-formed disjoint factors within mint capacity, the glued state is
    well formed exactly when the §4.31 seam conditions hold. -/
theorem wf_glueState_iff_seamsAdmissible {a b : CodeState}
    {seams : List (Sector × List Nat)}
    (hwfA : EncodingWellFormed a) (hwfB : EncodingWellFormed b)
    (hQ : DisjointList a.Q b.Q) (hU : DisjointList a.used b.used)
    (hcap : MintsWithinCapacity (a.used ++ b.used) seams.length) :
    EncodingWellFormed (glueState a b seams) ↔ SeamsAdmissible (directSumState a b) seams :=
  ⟨fun hwf => seamsAdmissible_of_wf_glueState hwfA hwfB hQ hU hwf hcap,
   fun hs => wf_glueState_of_seamsAdmissible hwfA hwfB hQ hU hs⟩

/-- Introduction lemma for `EvalExpr.glue` from the §4.31 seam conditions.
    Since 2026-12-11 these conditions are the rule's premise, so the lemma is
    the rule itself; the factor well-formedness hypotheses are kept so the
    statement is unchanged for its callers. -/
theorem evalExpr_glue_of_wf {e1 e2 : StateExpr} {a b : CodeState}
    {seams : List (Sector × List Nat)}
    (h1 : EvalExpr e1 a) (h2 : EvalExpr e2 b)
    (_hwfA : EncodingWellFormed a) (_hwfB : EncodingWellFormed b)
    (hQ : DisjointList a.Q b.Q) (hU : DisjointList a.used b.used)
    (hseams : SeamsAdmissible (directSumState a b) seams)
    (hcap : MintsWithinCapacity (a.used ++ b.used) seams.length) :
    EvalExpr (StateExpr.glue e1 e2 seams) (glueState a b seams) :=
  EvalExpr.glue hQ hU hseams hcap h1 h2

/-! ## 2. The seam-against-factor checks alone do not suffice

§4.31's example: a factor `X` row `f = {0}`, and seams `s₁ = f + v = {0, 1}`
and `s₂ = v = {1}`. Each seam is outside the span of the factor `X` rows and
there is no `Z` row, so every seam-against-factor check holds; but
`f + s₁ + s₂ = 0`, so the glued `X` rows are dependent. -/

/-- Left factor: qubits `0, 1`, one `X` row `{0}` with identifier `0`. -/
def seamGapA : CodeState :=
  { Q := [0, 1], rows := [⟨0, Sector.X, [0]⟩], used := [0] }

/-- Right factor: qubit `2`, no rows, used set `{1}`. -/
def seamGapB : CodeState :=
  { Q := [2], rows := [], used := [1] }

/-- The two `X` seams `{0, 1}` and `{1}`. -/
def seamGapSeams : List (Sector × List Nat) :=
  [(Sector.X, [0, 1]), (Sector.X, [1])]

theorem seamGapA_wellFormed : EncodingWellFormed seamGapA :=
  encodingWellFormed_of_bool (by decide)

theorem seamGapB_wellFormed : EncodingWellFormed seamGapB :=
  encodingWellFormed_of_bool (by decide)

theorem seamGap_disjointQ : DisjointList seamGapA.Q seamGapB.Q := by decide

theorem seamGap_disjointUsed : DisjointList seamGapA.used seamGapB.used := by decide

/-- Each seam, taken alone against the factor rows, passes every
    `C-ADD-CHECK` premise. -/
theorem seamGap_each_seam_admissible_against_factors :
    ∀ x ∈ seamGapSeams, SeamAdmissible (directSumState seamGapA seamGapB) x.1 x.2 := by
  intro x hx
  simp only [seamGapSeams, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · refine ⟨?_, by decide, by decide, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [directSumState, seamGapA, seamGapB, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false]
      omega
    · intro row hrow hsec
      simp only [directSumState, seamGapA, seamGapB, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hrow
      subst hrow
      exact absurd hsec (by decide)
    · intro hin
      obtain ⟨cs, hlen, hcomb⟩ := hin
      have hrows : sectorRows (directSumState seamGapA seamGapB) Sector.X =
          [⟨0, Sector.X, [0]⟩] := by decide
      rw [hrows] at hlen hcomb
      match cs, hlen with
      | [c], _ => cases c <;> exact absurd hcomb (by decide)
  · refine ⟨?_, by decide, by decide, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [directSumState, seamGapA, seamGapB, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false]
      omega
    · intro row hrow hsec
      simp only [directSumState, seamGapA, seamGapB, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hrow
      subst hrow
      exact absurd hsec (by decide)
    · intro hin
      obtain ⟨cs, hlen, hcomb⟩ := hin
      have hrows : sectorRows (directSumState seamGapA seamGapB) Sector.X =
          [⟨0, Sector.X, [0]⟩] := by decide
      rw [hrows] at hlen hcomb
      match cs, hlen with
      | [c], _ => cases c <;> exact absurd hcomb (by decide)

/-- ... yet the glued state is not well formed: the seam-against-factor
    checks do not imply the glued state's well-formedness. -/
theorem seamGap_glueState_not_wellFormed :
    ¬ EncodingWellFormed (glueState seamGapA seamGapB seamGapSeams) :=
  not_encodingWellFormed_of_bool (by decide)

/-- Factor well-formedness and the seam-against-factor checks together do
    not imply the glued state's well-formedness. -/
theorem glue_seamVsFactor_insufficient :
    ∃ a b : CodeState, ∃ seams : List (Sector × List Nat),
      EncodingWellFormed a ∧ EncodingWellFormed b ∧
      DisjointList a.Q b.Q ∧ DisjointList a.used b.used ∧
      (∀ x ∈ seams, SeamAdmissible (directSumState a b) x.1 x.2) ∧
      ¬ EncodingWellFormed (glueState a b seams) :=
  ⟨seamGapA, seamGapB, seamGapSeams, seamGapA_wellFormed, seamGapB_wellFormed,
    seamGap_disjointQ, seamGap_disjointUsed,
    seamGap_each_seam_admissible_against_factors, seamGap_glueState_not_wellFormed⟩

end CodeCalculus
