import CodeCalculus.ExactPeel
import CodeCalculus.ExactGraft
import CodeCalculus.SplitHadamard

namespace CodeCalculus

/-!
# The Gate 6 transformers for the exact distance, and `E-GLUE` as a constructor

`gate6_interval_soundness` (`Gate6Soundness.lean`) proves the §4.32
transformers sound over an uninterpreted distance reading, one hypothesis
per distance relation. This module instantiates it with the exact sector
distance read in `Option Nat` (`exactDist`) and discharges every hypothesis
the development can prove for it:

* the full-distance identity (`exactDist_full`) and the `k = 0` reading
  (`exactDist_k0`, `ExactPeel.lean`);
* the §4.5 and §4.3 laws of deletion and addition (`exactDist_delete`,
  `exactDist_add`), from row-space monotonicity on a fixed namespace
  (`exactDist_le_of_rows_sublist`);
* the §4.26 rebase identity and the §4.27 sector exchange
  (`exactDist_rebaseState`, `exactDist_swapState`);
* the three §4.28 peel relations (`exactDist_peel_relations`).

* the two unpriced §4.13 graft relations (`exactDist_graft_relations`,
  `ExactGraft.lean`);
* the §4.30 addition law of `E-EXTEND` with `Δ = ∅` (`exactDist_extend_nil`):
  the extension appends rows and re-sorts the namespace, and
  the exact distance does not depend on the order of the namespace
  (`exactDist_perm`, `ExactPermute.lean`).

`gate6_interval_soundness_exact` is the result. It has no distance
hypothesis left: its only hypotheses are the priced inputs of `Hyp`.

`E-GLUE` as a constructor. `Gate6Soundness.lean` reads an `E-GLUE`
evaluation as the closed term `⟨glueCommand seams, directSum A B⟩`. The
language also has the constructor `StateExpr.glue` with the rule
`EvalExpr.glue` and the update `glueState`. `glue_state_transformer_sound`
proves `glueLedger` sound on that update for any distance reading that
satisfies the direct-sum law at the two factors and the seam's lower-bound
relation, and `glue_expr_sound` reads it off an `EvalExpr.glue` evaluation.
For the exact distance both are theorems: the seam relation
(`exactDist_glueState_ge`: the glued display contains the direct sum's rows
over the same namespace) and the direct-sum law on well-formed factors with
disjoint namespaces (`exactDist_directSumState`, `ExactDirectSum.lean`).
`glue_expr_sound_exact` therefore keeps one hypothesis, a premise by
decision and not a missing proof: the well-formedness of the two factors.
The rule `EvalExpr.glue` takes the order-wise seam conditions
`SeamsAdmissible` as its premise (`evalExpr_glue_implies_seamsAdmissible`);
the glued state's well-formedness is derived from the factors' and those
conditions (`wf_glueState_of_seamsAdmissible`, §4.76). `glueLedger` sets every upper endpoint
to `+∞` (the seam certificate is an admission premise and sets no endpoint,
`spec/JUDGMENT_LAYER.md` §2e), so no statement here takes a hypothesis
about the glued distance; upper endpoints come from witnesses validated in
the child (`GlueExtraction.lean`).

The direct-sum law is false for the exact distance without disjoint
namespaces and rows supported on their own namespace, so the
measure-generic statements (`directSum_sound`, `glue_transformer_sound`,
`glue_term_sound` of `Gate6Soundness.lean`) keep their unconditional
hypothesis `hdirect`, which no instance for `exactDist` satisfies. The
statements of this module take the law at the two factors instead.

`E-GLUE` as a closed term. `glue_transformer_sound_at` is
`glue_transformer_sound` with the direct-sum law asked at the two factors
only. Its exact-distance instance is `glue_transformer_sound_exact`, read
off the closed term `⟨glueCommand seams, directSum (base A) (base B)⟩` as
`glue_term_sound_exact`: the direct-sum law is `exactDist_directSumState`
on the two well-formed factors with disjoint namespaces, and the addition
law is `exactDist_add`. As for the constructor, no hypothesis about a
distance remains.
-/

/-! ## Row-space monotonicity of `exactDist` on a fixed namespace -/

/-- Fewer displayed rows over the same namespace give no larger exact
    distance, in each sector and in full. -/
theorem exactDist_le_of_rows_sublist {s t : CodeState} (hQ : s.Q = t.Q)
    (hsub : s.rows.Sublist t.rows) :
    leOpt (exactDist s).full (exactDist t).full ∧ leOpt (exactDist s).x (exactDist t).x ∧
      leOpt (exactDist s).z (exactDist t).z := by
  have hsec : ∀ σ, leOpt (exactDistOpt σ s) (exactDistOpt σ t) := by
    intro σ
    apply leOpt_exactDistOpt_of_le (by rw [hQ])
    exact exactDistance_le_of_spanLE t s σ hQ
      (spanLE_of_sublist _ (hsub.filter _)) (spanLE_of_sublist _ (hsub.filter _))
  exact ⟨minOpt_monotone (hsec Sector.X) (hsec Sector.Z), hsec Sector.X, hsec Sector.Z⟩

/-- The §4.5 law for the exact distance: deletion raises no distance. -/
theorem exactDist_delete {r : Nat} {s s' : CodeState} (h : Eval (Command.delete r) s s') :
    leOpt (exactDist s').full (exactDist s).full ∧ leOpt (exactDist s').x (exactDist s).x ∧
      leOpt (exactDist s').z (exactDist s).z := by
  rw [eval_delete_eq h]
  exact exactDist_le_of_rows_sublist rfl List.filter_sublist

/-- The §4.3 law for the exact distance: addition lowers no distance. -/
theorem exactDist_add {sector : Sector} {support : List Nat} {s s' : CodeState}
    (h : Eval (Command.addStab sector support) s s') :
    leOpt (exactDist s).full (exactDist s').full ∧ leOpt (exactDist s).x (exactDist s').x ∧
      leOpt (exactDist s).z (exactDist s').z := by
  rw [eval_add_eq h]
  exact exactDist_le_of_rows_sublist rfl (List.sublist_append_left _ _)

/-! ## `E-EXTEND` with `Δ = ∅` -/

theorem eraseDups_of_nodup : ∀ l : List Nat, l.Nodup → l.eraseDups = l
  | [], _ => rfl
  | a :: as, h => by
      rw [List.nodup_cons] at h
      have hf : as.filter (fun b => !b == a) = as := by
        apply List.filter_eq_self.mpr
        intro b hb
        rw [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro hba
        exact h.1 (by rw [← hba]; exact hb)
      rw [List.eraseDups_cons, hf, eraseDups_of_nodup as h.2]

/-- The §4.30 addition law of `E-EXTEND` with `Δ = ∅` for the exact
    distance: the extension appends rows over a reordering of the
    namespace, so no distance falls. -/
theorem exactDist_extend_nil {adds : List (Sector × List Nat)} {s s' : CodeState}
    (hwf : EncodingWellFormed s) (h : Eval (Command.extend [] adds) s s') :
    leOpt (exactDist s).full (exactDist s').full ∧ leOpt (exactDist s).x (exactDist s').x ∧
      leOpt (exactDist s).z (exactDist s').z := by
  have hs' : s' = extendState s [] adds := by
    cases h with
    | extend _ hs' _ => exact hs'
  subst hs'
  have hperm : (extendState s [] adds).Q.Perm s.Q := by
    show (sortNat ((s.Q ++ []).eraseDups)).Perm s.Q
    rw [List.append_nil, eraseDups_of_nodup s.Q hwf.1]
    exact sortNat_perm s.Q
  have hreorder : exactDist
      ({ Q := (extendState s [] adds).Q, rows := s.rows, used := s.used } : CodeState) =
      exactDist s :=
    exactDist_perm (s := s)
      (t := { Q := (extendState s [] adds).Q, rows := s.rows, used := s.used }) rfl hperm hwf.1
  rw [← hreorder]
  exact exactDist_le_of_rows_sublist rfl (List.sublist_append_left _ _)

/-! ## The combined statement for the exact distance

`gate6_interval_soundness_exact` is in `EvalWellFormedness.lean`, which
supplies the well-formedness preservation of every rule. -/

/-! ## `E-GLUE` as the constructor `StateExpr.glue` -/

/-- `directSum_sound` with the direct-sum law taken at the two states, not
    for every pair. -/
theorem directSum_sound_at (δ : CodeState → ExactDist) (A B : DistanceLedger)
    (sA sB : CodeState)
    (hdirect : δ (directSumState sA sB) =
        ExactDist.mk (minOpt (δ sA).full (δ sB).full)
                    (minOpt (δ sA).x (δ sB).x)
                    (minOpt (δ sA).z (δ sB).z))
    (hA : LedgerSound (δ sA) A) (hB : LedgerSound (δ sB) B) :
    LedgerSound (δ (directSumState sA sB)) (directSumLedger A B) := by
  rcases hA with ⟨hAf, hAx, hAz⟩
  rcases hB with ⟨hBf, hBx, hBz⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [congrArg ExactDist.full hdirect]
    exact ⟨minOpt_monotone hAf.1 hBf.1, minOpt_monotone hAf.2 hBf.2⟩
  · rw [congrArg ExactDist.x hdirect]
    exact ⟨minOpt_monotone hAx.1 hBx.1, minOpt_monotone hAx.2 hBx.2⟩
  · rw [congrArg ExactDist.z hdirect]
    exact ⟨minOpt_monotone hAz.1 hBz.1, minOpt_monotone hAz.2 hBz.2⟩

/-- `glueLedger` is sound on the constructor's update `glueState`, for any
    distance reading that satisfies the direct-sum law at the two factors
    and does not fall from the direct sum to the glued state. -/
theorem glue_state_transformer_sound (δ : CodeState → ExactDist)
    {sA sB : CodeState} {seams : List (Sector × List Nat)}
    (hdirect : δ (directSumState sA sB) =
        ExactDist.mk (minOpt (δ sA).full (δ sB).full)
                    (minOpt (δ sA).x (δ sB).x)
                    (minOpt (δ sA).z (δ sB).z))
    (hseam : leOpt (δ (directSumState sA sB)).full (δ (glueState sA sB seams)).full ∧
      leOpt (δ (directSumState sA sB)).x (δ (glueState sA sB seams)).x ∧
      leOpt (δ (directSumState sA sB)).z (δ (glueState sA sB seams)).z)
    (A B : DistanceLedger) (hA : LedgerSound (δ sA) A) (hB : LedgerSound (δ sB) B) :
    LedgerSound (δ (glueState sA sB seams)) (glueLedger A B) := by
  obtain ⟨hsf, hsx, hsz⟩ := directSum_sound_at δ A B sA sB hdirect hA hB
  obtain ⟨hf, hx, hz⟩ := hseam
  exact ⟨⟨leOpt_trans hsf.1 hf, leOpt_none _⟩, ⟨leOpt_trans hsx.1 hx, leOpt_none _⟩,
    ⟨leOpt_trans hsz.1 hz, leOpt_none _⟩⟩

/-- The same, read off an `EvalExpr.glue` evaluation of two base factors.
    The direct-sum law is asked of well-formed states on disjoint
    namespaces, which is where the rule's premises put the two factors. -/
theorem glue_expr_sound (δ : CodeState → ExactDist)
    (hdirect : ∀ a b, EncodingWellFormed a → EncodingWellFormed b → DisjointList a.Q b.Q →
      δ (directSumState a b) =
        ExactDist.mk (minOpt (δ a).full (δ b).full)
                    (minOpt (δ a).x (δ b).x)
                    (minOpt (δ a).z (δ b).z))
    (hseam : ∀ a b seams,
      leOpt (δ (directSumState a b)).full (δ (glueState a b seams)).full ∧
      leOpt (δ (directSumState a b)).x (δ (glueState a b seams)).x ∧
      leOpt (δ (directSumState a b)).z (δ (glueState a b seams)).z)
    {sA sB s' : CodeState} {seams : List (Sector × List Nat)}
    (hwfA : EncodingWellFormed sA) (hwfB : EncodingWellFormed sB)
    (h : EvalExpr (StateExpr.glue (StateExpr.base sA) (StateExpr.base sB) seams) s')
    (A B : DistanceLedger) (hA : LedgerSound (δ sA) A) (hB : LedgerSound (δ sB) B) :
    LedgerSound (δ s') (glueLedger A B) := by
  cases h with
  | glue hQ hU hwf _hcap h1 h2 =>
      cases h1
      cases h2
      exact glue_state_transformer_sound δ (hdirect sA sB hwfA hwfB hQ) (hseam sA sB seams)
        A B hA hB

/-- For the exact distance the seam relation is a theorem: the glued display
    is the direct sum's display with the seam rows appended, over the same
    namespace. -/
theorem exactDist_glueState_ge (a b : CodeState) (seams : List (Sector × List Nat)) :
    leOpt (exactDist (directSumState a b)).full (exactDist (glueState a b seams)).full ∧
      leOpt (exactDist (directSumState a b)).x (exactDist (glueState a b seams)).x ∧
      leOpt (exactDist (directSumState a b)).z (exactDist (glueState a b seams)).z :=
  exactDist_le_of_rows_sublist rfl (List.sublist_append_left _ _)

/-- `E-GLUE` for the exact distance, from an `EvalExpr.glue` evaluation of
    two well-formed factors: the seam relation and the direct-sum law are
    discharged, and no hypothesis about a distance remains. -/
theorem glue_expr_sound_exact
    {sA sB s' : CodeState} {seams : List (Sector × List Nat)}
    (hwfA : EncodingWellFormed sA) (hwfB : EncodingWellFormed sB)
    (h : EvalExpr (StateExpr.glue (StateExpr.base sA) (StateExpr.base sB) seams) s')
    (A B : DistanceLedger) (hA : LedgerSound (exactDist sA) A)
    (hB : LedgerSound (exactDist sB) B) :
    LedgerSound (exactDist s') (glueLedger A B) :=
  glue_expr_sound exactDist
    (fun _ _ ha hb hQ => exactDist_directSumState (DirectSumCtx.ofWellFormed hQ ha hb))
    exactDist_glueState_ge hwfA hwfB h A B hA hB

/-! ## `E-GLUE` as a closed term, for the exact distance -/

/-- `glue_transformer_sound` with the direct-sum law taken at the two
    factors, not for every pair of states. -/
theorem glue_transformer_sound_at (δ : CodeState → ExactDist)
    {sA sB s' : CodeState} {seams : List (Sector × List Nat)}
    (hdirect : δ (directSumState sA sB) =
        ExactDist.mk (minOpt (δ sA).full (δ sB).full)
                    (minOpt (δ sA).x (δ sB).x)
                    (minOpt (δ sA).z (δ sB).z))
    (hadd : ∀ sector support s s', EncodingWellFormed s →
      Eval (Command.addStab sector support) s s' →
      leOpt (δ s).full (δ s').full ∧ leOpt (δ s).x (δ s').x ∧ leOpt (δ s).z (δ s').z)
    (hwfA : EncodingWellFormed sA) (hwfB : EncodingWellFormed sB)
    (hQ : DisjointList sA.Q sB.Q) (hU : DisjointList sA.used sB.used)
    (h : Eval (glueCommand seams) (directSumState sA sB) s')
    (A B : DistanceLedger) (hA : LedgerSound (δ sA) A) (hB : LedgerSound (δ sB) B) :
    LedgerSound (δ s') (glueLedger A B) := by
  have hwf0 : EncodingWellFormed (directSumState sA sB) :=
    directSum_wellFormed sA sB hwfA hwfB hQ hU
  obtain ⟨hsf, hsx, hsz⟩ := directSum_sound_at δ A B sA sB hdirect hA hB
  obtain ⟨hf, hx, hz⟩ := glue_lower_le δ hadd seams hwf0 h
  exact ⟨⟨leOpt_trans hsf.1 hf, leOpt_none _⟩, ⟨leOpt_trans hsx.1 hx, leOpt_none _⟩,
    ⟨leOpt_trans hsz.1 hz, leOpt_none _⟩⟩

/-- The exact-distance instance of `glue_transformer_sound`: the direct-sum
    law holds at two well-formed factors on disjoint namespaces, and no
    exact distance falls along an addition. No hypothesis about a distance
    remains. -/
theorem glue_transformer_sound_exact
    {sA sB s' : CodeState} {seams : List (Sector × List Nat)}
    (hwfA : EncodingWellFormed sA) (hwfB : EncodingWellFormed sB)
    (hQ : DisjointList sA.Q sB.Q) (hU : DisjointList sA.used sB.used)
    (h : Eval (glueCommand seams) (directSumState sA sB) s')
    (A B : DistanceLedger) (hA : LedgerSound (exactDist sA) A)
    (hB : LedgerSound (exactDist sB) B) :
    LedgerSound (exactDist s') (glueLedger A B) :=
  glue_transformer_sound_at exactDist
    (exactDist_directSumState (DirectSumCtx.ofWellFormed hQ hwfA hwfB))
    (fun _ _ _ _ _ hadd => exactDist_add hadd)
    hwfA hwfB hQ hU h A B hA hB

/-- The same, read off the closed term
    `⟨glueCommand seams, directSum (base A) (base B)⟩`, whose `EvalExpr`
    premises are the disjointness conditions of §4.31. -/
theorem glue_term_sound_exact
    {sA sB s' : CodeState} {seams : List (Sector × List Nat)}
    (hwfA : EncodingWellFormed sA) (hwfB : EncodingWellFormed sB)
    (h : EvalTerm { command := glueCommand seams
                  , expr := StateExpr.directSum (StateExpr.base sA) (StateExpr.base sB) } s')
    (A B : DistanceLedger) (hA : LedgerSound (exactDist sA) A)
    (hB : LedgerSound (exactDist sB) B) :
    LedgerSound (exactDist s') (glueLedger A B) := by
  cases h with
  | eval hexpr heval =>
      cases hexpr with
      | directSum hQ hU h1 h2 =>
          cases h1
          cases h2
          exact glue_transformer_sound_exact hwfA hwfB hQ hU heval A B hA hB

end CodeCalculus
