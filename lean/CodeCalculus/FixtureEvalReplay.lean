import CodeCalculus.Eval
import CodeCalculus.Fixtures
import CodeCalculus.FixtureReplay
import CodeCalculus.WellFormedBool
import CodeCalculus.Soundness
import CodeCalculus.CertificateInstances
import CodeCalculus.EvalWellFormedness

/-!
# Fixture replays under `Eval` and `EvalExpr` (WP6)

`FixtureReplay.lean` decides `wellFormedBool` of the hand-typed fixture
states and nothing else, so a mistyped result state went unnoticed (the W5
and W7 results carried hard-coded identifiers instead of the minted rank;
review findings). This module replays the
transitions themselves against `machine/fixtures/mvp_fixtures.json`:

- every `derivable` single-step or two-step fixture has a positive theorem
  `Eval term initial result` (or `EvalExpr` for the direct-sum pair fixture
  W14), with `result` the transcribed result state when the JSON records one
  and the transition's output otherwise;
- every `no_derivation` fixture has a negative theorem `¬ ∃ t, Eval term
  initial t`, closed on the premise the JSON names as failing (the pair
  fixtures W15 and W21 keep their negative theorems in `FixtureReplay.lean`);
- W25 is recorded as `no_derivation` for a claim about a certificate, and
  its term derives: the term has a positive theorem here, and the
  certificate is replayed below, with the checker of
  `CertificateChecker.lean`;
- every transcribed state's well-formedness verdict is restated as the
  predicate `EncodingWellFormed` (or its negation), through `wellFormedBool_iff`
  and a kernel `decide` of the Boolean test, so this module does not inherit
  the `native_decide` axioms of `FixtureReplay.lean`.

Every proof here is kernel-checked: the decidable premises by `decide`, the
span premises through `inSpanRowsBool_iff` and `independentGeneratorBool_iff`
(`WellFormedBool.lean`), and the state equalities by `decide` on the derived
`DecidableEq CodeState`. No `native_decide`, no `sorry`.

The JSON names rows by example-local identifiers (`a1`, `b1`, `c1`); the
transcription uses their ranks in the pinned enumeration (`a1 = 0`, `a2 = 1`,
`b1 = 10000`, `a3 = 2`). W4's term `delete_{13}` names a non-displayed row by
its support; the replay deletes the non-displayed rank 2, which is the same
failing premise (`DisplayedGenerator`).
-/

namespace CodeCalculus

/-! ## The Boolean verdicts as the predicate -/

theorem fixture_W0_initial_wf : EncodingWellFormed fixture_W0_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W3_initial_wf : EncodingWellFormed fixture_W3_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W3_result_wf : EncodingWellFormed fixture_W3_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W4_initial_wf : EncodingWellFormed fixture_W4_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W5_initial_wf : EncodingWellFormed fixture_W5_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W5_result_wf : EncodingWellFormed fixture_W5_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W6_initial_wf : EncodingWellFormed fixture_W6_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W7_initial_wf : EncodingWellFormed fixture_W7_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W7_result_wf : EncodingWellFormed fixture_W7_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W8_initial_wf : EncodingWellFormed fixture_W8_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W9_initial_wf : EncodingWellFormed fixture_W9_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W9_result_wf : EncodingWellFormed fixture_W9_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W10_initial_wf : EncodingWellFormed fixture_W10_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W11_initial_wf : EncodingWellFormed fixture_W11_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W12_initial_wf : EncodingWellFormed fixture_W12_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W13_initial_wf : EncodingWellFormed fixture_W13_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W14_result_wf : EncodingWellFormed fixture_W14_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W16_initial_wf : EncodingWellFormed fixture_W16_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W16_result_wf : EncodingWellFormed fixture_W16_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W22_initial_wf : EncodingWellFormed fixture_W22_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W23_initial_wf : EncodingWellFormed fixture_W23_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W23_result_wf : EncodingWellFormed fixture_W23_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W14_S_L_wf : EncodingWellFormed fixture_W14_S_L :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W14_S_R_wf : EncodingWellFormed fixture_W14_S_R :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W15_S_R_prime_wf : EncodingWellFormed fixture_W15_S_R_prime :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W21_S_R_double_prime_wf : EncodingWellFormed fixture_W21_S_R_double_prime :=
  encodingWellFormed_of_bool (by decide)

theorem fixture_W25_initial_wf : EncodingWellFormed fixture_W25_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W25_result_wf : EncodingWellFormed fixture_W25_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W26_S_L_wf : EncodingWellFormed fixture_W26_S_L :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W26_S_R_shared_wf : EncodingWellFormed fixture_W26_S_R_shared :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W29_initial_wf : EncodingWellFormed fixture_W29_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W29_result_wf : EncodingWellFormed fixture_W29_result :=
  encodingWellFormed_of_bool (by decide)

theorem fixture_W1_initial_not_wf : ¬ EncodingWellFormed fixture_W1_initial :=
  not_encodingWellFormed_of_bool (by decide)
theorem fixture_W27_initial_not_wf : ¬ EncodingWellFormed fixture_W27_initial :=
  not_encodingWellFormed_of_bool (by decide)
theorem fixture_W28_initial_not_wf : ¬ EncodingWellFormed fixture_W28_initial :=
  not_encodingWellFormed_of_bool (by decide)
theorem fixture_W2_initial_not_wf : ¬ EncodingWellFormed fixture_W2_initial :=
  not_encodingWellFormed_of_bool (by decide)
theorem malformed_dupQ_not_wf : ¬ EncodingWellFormed malformed_dupQ :=
  not_encodingWellFormed_of_bool (by decide)
theorem malformed_badSupport_not_wf : ¬ EncodingWellFormed malformed_badSupport :=
  not_encodingWellFormed_of_bool (by decide)
theorem malformed_dependent_not_wf : ¬ EncodingWellFormed malformed_dependent :=
  not_encodingWellFormed_of_bool (by decide)

/-! ## Helpers: decidability of the list-level premises, and the two span
premises through the bridge -/

/-- `DisplayedGenerator` is a bounded existential over the display. -/
instance (r : Nat) (s : CodeState) : Decidable (DisplayedGenerator r s) :=
  inferInstanceAs (Decidable (∃ row, row ∈ s.rows ∧ row.id = r))

/-- `supportSubset` is a bounded universal over the support. -/
instance (support Q : List Nat) : Decidable (supportSubset support Q) :=
  inferInstanceAs (Decidable (∀ q, q ∈ support → q ∈ Q))

/-- The addition premise `¬ inSpanRows …`, from the Boolean test. -/
theorem not_inSpanRows_of_bool {Q : List Nat} {rows : List Row} {v : List Bool}
    (h : inSpanRowsBool Q rows v = false) : ¬ inSpanRows Q rows v := by
  intro hs
  have := (inSpanRowsBool_iff Q rows v).mpr hs
  rw [h] at this
  exact Bool.false_ne_true this

/-- The addition premise fails: the row is in the span, from the Boolean test. -/
theorem inSpanRows_of_bool {Q : List Nat} {rows : List Row} {v : List Bool}
    (h : inSpanRowsBool Q rows v = true) : inSpanRows Q rows v :=
  (inSpanRowsBool_iff Q rows v).mp h

/-- The deletion premise `IndependentGenerator`, from the Boolean test. -/
theorem independentGenerator_of_bool {r : Nat} {s : CodeState}
    (h : independentGeneratorBool r s = true) : IndependentGenerator r s :=
  (independentGeneratorBool_iff r s).mp h

/-! ## Positive replays -/

/-- W3: `delete_{a1}` on W0 gives A1. -/
theorem fixture_W3_eval :
    Eval (Command.delete 0) fixture_W3_initial fixture_W3_result :=
  Eval.delete (by decide) (independentGenerator_of_bool (by decide)) (by decide)

/-- W5: `addStab` of the Z row `{1}` on A1 mints rank 2 and gives A2. -/
theorem fixture_W5_eval :
    Eval (Command.addStab Sector.Z [1]) fixture_W5_initial fixture_W5_result :=
  Eval.add (by decide) (by decide) (by decide) (by decide)
    (not_inSpanRows_of_bool (by decide)) (by decide) (by decide)

/-- W7, first step: `delete_{a1}` on W0. -/
theorem fixture_W7_step1 :
    Eval (Command.delete 0) fixture_W7_initial (deleteState fixture_W7_initial 0) :=
  Eval.delete (by decide) (independentGenerator_of_bool (by decide)) rfl

/-- W7, second step: `addStab X {1,3}` on the intermediate state mints rank 2. -/
theorem fixture_W7_step2 :
    Eval (Command.addStab Sector.X [1, 3]) (deleteState fixture_W7_initial 0)
      fixture_W7_result :=
  Eval.add (by decide) (by decide) (by decide) (by decide)
    (not_inSpanRows_of_bool (by decide)) (by decide) (by decide)

/-- W7: the row-replacement loop `delete_{a1}; addStab X {1,3}` on W0. -/
theorem fixture_W7_eval :
    Eval (Command.seq (Command.delete 0) (Command.addStab Sector.X [1, 3]))
      fixture_W7_initial fixture_W7_result :=
  Eval.seq fixture_W7_step1 fixture_W7_step2

/-- W9: `delete_{a2}; delete_{a1}` on W0, the second step checked against the
    intermediate state. -/
theorem fixture_W9_eval :
    Eval (Command.seq (Command.delete 1) (Command.delete 0))
      fixture_W9_initial fixture_W9_result :=
  Eval.seq
    (Eval.delete (by decide) (independentGenerator_of_bool (by decide)) rfl)
    (Eval.delete (by decide) (independentGenerator_of_bool (by decide)) (by decide))

/-- W12: `delete_{a1}` on W0 gives A1 (W3's result). -/
theorem fixture_W12_eval :
    Eval (Command.delete 0) fixture_W12_initial fixture_W3_result :=
  Eval.delete (by decide) (independentGenerator_of_bool (by decide)) (by decide)

/-- W16: the mixed-sector deletion set `delete_{a1}; delete_{b1}` on W0. -/
theorem fixture_W16_eval :
    Eval (Command.seq (Command.delete 0) (Command.delete 10000))
      fixture_W16_initial fixture_W16_result :=
  Eval.seq
    (Eval.delete (by decide) (independentGenerator_of_bool (by decide)) rfl)
    (Eval.delete (by decide) (independentGenerator_of_bool (by decide)) (by decide))

/-- W23: the single deletion of the small challenge code. -/
theorem fixture_W23_eval :
    Eval (Command.delete 0) fixture_W23_initial fixture_W23_result :=
  Eval.delete (by decide) (independentGenerator_of_bool (by decide)) (by decide)

/-- W25: the term `delete_{a1}` itself derives, and gives A1. -/
theorem fixture_W25_eval :
    Eval (Command.delete 0) fixture_W25_initial fixture_W25_result :=
  Eval.delete (by decide) (independentGenerator_of_bool (by decide)) (by decide)

/-- The kill certificate for `3 ≤ d_X` on W0, the parent state of W25: the
    three vectors of weight one have odd overlap with the `Z`-row, and the
    three of weight two are in the span of the `X`-rows. -/
def fixture_W25_certificate : SectorCertificate := {
  sector := Sector.X,
  bound := 3,
  kills := [
    { support := [], reason := KillReason.inSpan [false, false] },
    { support := [1], reason := KillReason.oddOverlap [1, 2, 3] },
    { support := [2], reason := KillReason.oddOverlap [1, 2, 3] },
    { support := [3], reason := KillReason.oddOverlap [1, 2, 3] },
    { support := [1, 2], reason := KillReason.inSpan [true, false] },
    { support := [2, 3], reason := KillReason.inSpan [false, true] },
    { support := [1, 3], reason := KillReason.inSpan [true, true] }
  ]
}

/-- The checker accepts the certificate on the parent. -/
theorem fixture_W25_certificate_accepted :
    checkCertificate fixture_W25_initial fixture_W25_certificate = true := by
  decide

/-- The certified bound holds on the parent. -/
theorem fixture_W25_parent_lower_bound :
    ExtNat.finite 3 ≤ exactDistanceExt Sector.X fixture_W25_initial :=
  certificate_lower_bound_ext fixture_W25_initial fixture_W25_certificate (by decide)

/-- The checker rejects the same certificate on the child `delete_{a1}`
    gives: the vector of `{1, 2}` is no longer in the span of the `X`-rows. -/
theorem fixture_W25_certificate_rejected_on_child :
    checkCertificate fixture_W25_result fixture_W25_certificate = false := by
  decide

/-- The inherited claim is false of the child: its exact `X`-distance is
    `2`, below the bound `3` of the certificate. -/
theorem fixture_W25_child_distance :
    exactDistance? Sector.X fixture_W25_result = some 2 := by
  show exactDistance? Sector.X fixture_W3_result = some 2
  rw [← CertificateInstances.w3_result_eq_fixture_W3_result]
  exact CertificateInstances.w3_result_X_exact

/-- W29: the deletion sequence `delete_{a1}; delete_{a2}` on W0. -/
theorem fixture_W29_eval :
    Eval (Command.seq (Command.delete 0) (Command.delete 1))
      fixture_W29_initial fixture_W29_result :=
  Eval.seq
    (Eval.delete (by decide) (independentGenerator_of_bool (by decide)) rfl)
    (Eval.delete (by decide) (independentGenerator_of_bool (by decide)) (by decide))

/-- W14: the direct sum of the two summands is the transcribed result. -/
theorem fixture_W14_result_eq :
    directSumState fixture_W14_S_L fixture_W14_S_R = fixture_W14_result := by
  decide

theorem fixture_W14_evalExpr :
    EvalExpr (StateExpr.directSum (StateExpr.base fixture_W14_S_L)
      (StateExpr.base fixture_W14_S_R)) fixture_W14_result :=
  fixture_W14_result_eq ▸
    EvalExpr.directSum (by decide) (by decide) (EvalExpr.base _) (EvalExpr.base _)

/-! ## Negative replays -/

/-- W4: the row named is not displayed (`DisplayedGenerator` fails). -/
theorem fixture_W4_no_eval : ¬ ∃ t, Eval (Command.delete 2) fixture_W4_initial t := by
  rintro ⟨t, h⟩
  cases h with
  | delete hdisp _ _ => exact absurd hdisp (by decide)

/-- W6: the X row `{2,3}` is already displayed, so same-sector independence
    fails. -/
theorem fixture_W6_no_eval :
    ¬ ∃ t, Eval (Command.addStab Sector.X [2, 3]) fixture_W6_initial t := by
  rintro ⟨t, h⟩
  cases h with
  | add _ _ _ _ hspan _ => exact hspan (inSpanRows_of_bool (by decide))

/-- W6's variant: the X row `{1}` anticommutes with the Z row `{1,2,3}`. -/
theorem fixture_W6_variant_no_eval :
    ¬ ∃ t, Eval (Command.addStab Sector.X [1]) fixture_W0_initial t := by
  rintro ⟨t, h⟩
  cases h with
  | add _ _ _ hcomm _ _ => exact absurd hcomm (by decide)

/-- W8: the order `addStab Z {1}; delete_{a1}` fails at its first step, since
    `{1}` anticommutes with the X row `{1,2}` (the other order is W5's path
    after W3's). -/
theorem fixture_W8_no_eval :
    ¬ ∃ t, Eval (Command.seq (Command.addStab Sector.Z [1]) (Command.delete 0))
      fixture_W8_initial t := by
  rintro ⟨t, h⟩
  cases h with
  | seq h1 _ =>
      cases h1 with
      | add _ _ _ hcomm _ _ => exact absurd hcomm (by decide)

/-- W8's other order is derivable: `delete_{a1}; addStab Z {1}` reaches A2. -/
theorem fixture_W8_other_order_eval :
    Eval (Command.seq (Command.delete 0) (Command.addStab Sector.Z [1]))
      fixture_W8_initial fixture_W5_result :=
  Eval.seq
    (Eval.delete (by decide) (independentGenerator_of_bool (by decide)) rfl)
    (Eval.add (by decide) (by decide) (by decide) (by decide)
      (not_inSpanRows_of_bool (by decide)) (by decide) (by decide))

/-- W10: `delete_{a1}; delete_{a1}` fails at the second step, against the
    intermediate state. -/
theorem fixture_W10_no_eval :
    ¬ ∃ t, Eval (Command.seq (Command.delete 0) (Command.delete 0)) fixture_W10_initial t := by
  rintro ⟨t, h⟩
  cases h with
  | seq h1 h2 =>
      cases h1 with
      | delete _ _ heq1 =>
          subst heq1
          cases h2 with
          | delete hdisp _ _ => exact absurd hdisp (by decide)

/-- W22: the support `{8}` leaves `Q = {1,2,3}`. -/
theorem fixture_W22_no_eval :
    ¬ ∃ t, Eval (Command.addStab Sector.X [8]) fixture_W22_initial t := by
  rintro ⟨t, h⟩
  cases h with
  | add hsub _ _ _ _ _ => exact absurd hsub (by decide)

/-! ## The two-step chains as `Chain`s, for the derivation layer -/

/-- W7's evaluation chain. -/
theorem fixture_W7_chain :
    Chain [fixture_W7_initial, deleteState fixture_W7_initial 0, fixture_W7_result] :=
  Chain.cons fixture_W7_step1 (Chain.cons fixture_W7_step2 (Chain.single _))

/-! ## Two-step `k` compositions by `TRANSITIVITY` alone

The `k` cells of deletion and addition are stated in an exact additive form
and in a truncated form (`Soundness.lean`, module note). `TRANSITIVITY`
composes two instantiation rows only through a shared middle term, so the
delete-then-add loop of W7 composes through `k_1 ∸ 1` and the add-then-delete
chain below through `k_1 + 1`. Both compositions are true of their chains by
`judgment_soundness_of_head`, from the input state's well-formedness alone. -/

/-- W7, delete then add: `k_2 = k_0`, from the truncated readings. -/
theorem fixture_W7_k_restored (dMeasure : Field → CodeState → Nat) :
    Derives dMeasure [fixture_W7_initial, deleteState fixture_W7_initial 0, fixture_W7_result]
      (Ann.eq (AExpr.atom ⟨2, Field.k⟩) (AExpr.atom ⟨0, Field.k⟩)) :=
  Derives.transit_eq_eq _ _ _
    (Derives.instAddKSub 1 Sector.X [1, 3] _ _ rfl rfl fixture_W7_step2)
    (Derives.eq_sym _ _ (Derives.instDeleteKSub 0 0 _ _ rfl rfl fixture_W7_step1))

theorem fixture_W7_k_restored_models (dMeasure : Field → CodeState → Nat)
    (hmono : MeasureMonotone dMeasure) :
    Models dMeasure [fixture_W7_initial, deleteState fixture_W7_initial 0, fixture_W7_result]
      (Ann.eq (AExpr.atom ⟨2, Field.k⟩) (AExpr.atom ⟨0, Field.k⟩)) :=
  judgment_soundness_of_head dMeasure hmono _ fixture_W7_chain
    (fun s hs => by rw [← Option.some.inj hs]; exact fixture_W7_initial_wf) _
    (fixture_W7_k_restored dMeasure)

/-- Undoing W5: deleting the row W5 minted. -/
theorem fixture_W5_undo_step :
    Eval (Command.delete 2) fixture_W5_result (deleteState fixture_W5_result 2) :=
  Eval.delete (by decide) (independentGenerator_of_bool (by decide)) rfl

theorem addThenDelete_chain :
    Chain [fixture_W5_initial, fixture_W5_result, deleteState fixture_W5_result 2] :=
  Chain.cons fixture_W5_eval (Chain.cons fixture_W5_undo_step (Chain.single _))

/-- Add then delete: `k_2 = k_0`, from the exact additive readings. -/
theorem addThenDelete_k_restored (dMeasure : Field → CodeState → Nat) :
    Derives dMeasure [fixture_W5_initial, fixture_W5_result, deleteState fixture_W5_result 2]
      (Ann.eq (AExpr.atom ⟨2, Field.k⟩) (AExpr.atom ⟨0, Field.k⟩)) :=
  Derives.transit_eq_eq _ _ _
    (Derives.instDeleteK 1 2 _ _ rfl rfl fixture_W5_undo_step)
    (Derives.eq_sym _ _ (Derives.instAddK 0 Sector.Z [1] _ _ rfl rfl fixture_W5_eval))

theorem addThenDelete_k_restored_models (dMeasure : Field → CodeState → Nat)
    (hmono : MeasureMonotone dMeasure) :
    Models dMeasure [fixture_W5_initial, fixture_W5_result, deleteState fixture_W5_result 2]
      (Ann.eq (AExpr.atom ⟨2, Field.k⟩) (AExpr.atom ⟨0, Field.k⟩)) :=
  judgment_soundness_of_head dMeasure hmono _ addThenDelete_chain
    (fun s hs => by rw [← Option.some.inj hs]; exact fixture_W5_initial_wf) _
    (addThenDelete_k_restored dMeasure)

/-! ## Gate 6, `E-SPLIT`, `P-RELABEL`, and `E-DECOUPLE` replays (W30–W45) -/

theorem fixture_W30_initial_wf : EncodingWellFormed fixture_W30_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W30_result_wf : EncodingWellFormed fixture_W30_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W32_result_wf : EncodingWellFormed fixture_W32_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W34_result_wf : EncodingWellFormed fixture_W34_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W36_result_wf : EncodingWellFormed fixture_W36_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W38_result_wf : EncodingWellFormed fixture_W38_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W40_initial_wf : EncodingWellFormed fixture_W40_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W40_result_wf : EncodingWellFormed fixture_W40_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W42_result_wf : EncodingWellFormed fixture_W42_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W44_initial_wf : EncodingWellFormed fixture_W44_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W44_result_wf : EncodingWellFormed fixture_W44_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W46_initial_wf : EncodingWellFormed fixture_W46_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W46_result_wf : EncodingWellFormed fixture_W46_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W48_result_wf : EncodingWellFormed fixture_W48_result :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W50_initial_wf : EncodingWellFormed fixture_W50_initial :=
  encodingWellFormed_of_bool (by decide)
theorem fixture_W50_result_wf : EncodingWellFormed fixture_W50_result :=
  encodingWellFormed_of_bool (by decide)

/-- W30: `peel(1, X; a1)`. -/
theorem fixture_W30_eval :
    Eval (Command.peel 1 Sector.X 0) fixture_W30_initial fixture_W30_result :=
  Eval.peel (by decide) ⟨{ id := 0, sector := Sector.X, support := [1, 2] }, by simp [fixture_W30_initial], rfl, rfl, by decide⟩
    (by decide) (by rintro ⟨r, hr, hsec, hsup⟩; simp [fixture_W30_initial] at hr; rcases hr with rfl | rfl <;> simp_all [oppositeSector])
    (by decide)

/-- W31: `peel(2, X; a1)` on W0 fails unique touch. -/
theorem fixture_W31_no_eval :
    ¬ ∃ t, Eval (Command.peel 2 Sector.X 0) fixture_W0_initial t := by
  rintro ⟨t, h⟩
  cases h with
  | peel _ _ hlen _ _ => exact absurd hlen (by decide)

/-- W32: `puncture(1)` on W0. -/
theorem fixture_W32_eval :
    Eval (Command.puncture 1) fixture_W0_initial fixture_W32_result :=
  Eval.puncture (by decide) (by decide)

/-- W33: `puncture(9)` on W0 fails qubit membership. -/
theorem fixture_W33_no_eval :
    ¬ ∃ t, Eval (Command.puncture 9) fixture_W0_initial t := by
  rintro ⟨t, h⟩
  cases h with
  | puncture hq _ => exact absurd hq (by decide)

/-- Helper: `extend_ok` from decidable pieces. -/
theorem extend_ok_W34 : extend_ok fixture_W0_initial [4] [(Sector.X, [4])] := by
  refine ⟨by intro q hq; simp at hq; subst hq; decide, by decide, ?_, ?_⟩
  · intro rec hrec; simp at hrec; subst hrec; exact ⟨by decide, by decide, by decide, by decide⟩
  · have hext : (extendRun fixture_W0_initial [4] [(Sector.X, [4])]).isOk = true := by decide
    cases hrun : extendRun fixture_W0_initial [4] [(Sector.X, [4])] with
    | ok _ => trivial
    | error _ => rw [hrun] at hext; simp [Except.toBool] at hext

/-- W34: `extend([4]; [(X, [4])])` on W0. -/
theorem fixture_W34_eval :
    Eval (Command.extend [4] [(Sector.X, [4])]) fixture_W0_initial fixture_W34_result :=
  Eval.extend extend_ok_W34 (by decide) (by decide)

/-- W35: `extend([1]; [])` on W0 fails disjointness. -/
theorem fixture_W35_no_eval :
    ¬ ∃ t, Eval (Command.extend [1] []) fixture_W0_initial t := by
  rintro ⟨t, h⟩
  cases h with
  | extend hok _ _ =>
      have h1 : ¬ fixture_W0_initial.Q.contains 1 := hok.1 1 (by simp)
      exact absurd h1 (by decide)

/-- W36: `hadamard([1, 2, 3])` on W0. -/
theorem fixture_W36_eval :
    Eval (Command.hadamard [1, 2, 3]) fixture_W0_initial fixture_W36_result :=
  Eval.hadamard (Or.inl (List.Perm.refl _)) (by decide)

/-- W37: `hadamard([1])` on W0 fails the splitting guard. -/
theorem fixture_W37_no_eval :
    ¬ ∃ t, Eval (Command.hadamard [1]) fixture_W0_initial t := by
  rintro ⟨t, h⟩
  cases h with
  | hadamard hperm _ =>
      rcases hperm with hp | he
      · exact absurd hp.length_eq (by decide)
      · exact absurd he (by decide)
  | hadamardSplit _ hguard _ _ => exact absurd hguard (by decide)

/-- W38: `rebase(X; [[1, 1], [0, 1]])` on W0. -/
theorem fixture_W38_eval :
    Eval (Command.rebase Sector.X [[1, 1], [0, 1]]) fixture_W0_initial fixture_W38_result := by
  refine Eval.rebase (by decide) ?_ (by decide) (by decide)
  refine ⟨by decide, ?_, by decide⟩
  intro cs hcs
  simp at hcs
  rcases hcs with rfl | rfl
  · exact ⟨by decide, by intro c hc; simp at hc; rcases hc with rfl | rfl <;> simp⟩
  · exact ⟨by decide, by intro c hc; simp at hc; rcases hc with rfl | rfl <;> simp⟩

/-- W39: `rebase(X; [[1, 1], [1, 1]])` on W0 fails invertibility. -/
theorem fixture_W39_no_eval :
    ¬ ∃ t, Eval (Command.rebase Sector.X [[1, 1], [1, 1]]) fixture_W0_initial t := by
  rintro ⟨t, h⟩
  cases h with
  | rebase _ hok _ _ =>
      have hrank : rankBitmasks (([[1, 1], [1, 1]] : List (List Nat)).map matrixRowMask) =
          (sectorRows fixture_W0_initial Sector.X).length := hok.2.2
      exact absurd hrank (by decide)

/-- W40: `split([1, 2]; [a1])`. -/
theorem fixture_W40_eval :
    Eval (Command.split [1, 2] [0]) fixture_W40_initial fixture_W40_result := by
  refine Eval.split (by decide) (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> decide)
    (by decide) (by intro r hr; simp at hr; subst hr; exact ⟨{ id := 0, sector := Sector.X, support := [1, 2, 3, 4] }, by simp [fixture_W40_initial], rfl⟩)
    (by
      intro row hrow
      simp [fixture_W40_initial] at hrow
      rcases hrow with rfl | rfl | rfl
      · exact Or.inr (Or.inr (by simp))
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inl (by decide)))
    (by decide)

/-- W41: `split([1, 2]; [])` omits crossing row `a1`. -/
theorem fixture_W41_no_eval :
    ¬ ∃ t, Eval (Command.split [1, 2] []) fixture_W40_initial t := by
  rintro ⟨t, h⟩
  cases h with
  | split _ _ _ _ hcut _ =>
      have h0 : ({ id := 0, sector := Sector.X, support := [1, 2, 3, 4] } : Row) ∈ fixture_W40_initial.rows := by
        simp [fixture_W40_initial]
      rcases hcut _ h0 with h1 | h2 | h3
      · exact absurd (h1 3 (by simp)) (by decide)
      · exact absurd (h2 1 (by simp)) (by decide)
      · exact absurd h3 (by simp)

/-- W42: `relabel([(1, 10), (2, 20), (3, 30)])` on W0. -/
theorem fixture_W42_eval :
    Eval (Command.relabel [(1, 10), (2, 20), (3, 30)]) fixture_W0_initial fixture_W42_result := by
  refine Eval.relabel ?_ (by decide)
  refine ⟨by decide, by decide, ?_⟩
  intro q
  simp [fixture_W0_initial]

/-- W43: `relabel([(1, 10), (2, 20)])` on W0 fails domain equality. -/
theorem fixture_W43_no_eval :
    ¬ ∃ t, Eval (Command.relabel [(1, 10), (2, 20)]) fixture_W0_initial t := by
  rintro ⟨t, h⟩
  cases h with
  | relabel hok _ =>
      have h3 : 3 ∈ ([(1, 10), (2, 20)] : List (Nat × Nat)).map Prod.fst :=
        (hok.2.2 3).mpr (by decide)
      exact absurd h3 (by decide)

/-- Helper: `SameSectorSpan` from the Boolean `inSpanRowsBool` check. -/
theorem sameSectorSpan_of_bool {t : CodeState} {σ : Sector} {target : List (List Nat)}
    (h1 : (t.rows.filter (fun r => r.sector == σ)).all
      (fun r => inSpanRowsBool t.Q (target.map (fun sup => (⟨0, σ, sup⟩ : Row))) (rowVector t.Q r)) = true)
    (h2 : target.all
      (fun sup => inSpanRowsBool t.Q (t.rows.filter (fun r => r.sector == σ)) (rowVector t.Q ⟨0, σ, sup⟩)) = true) :
    SameSectorSpan t σ target := by
  constructor
  · intro r hr
    exact (inSpanRowsBool_iff _ _ _).mp (List.all_eq_true.mp h1 r hr)
  · intro sup hsup
    exact (inSpanRowsBool_iff _ _ _).mp (List.all_eq_true.mp h2 sup hsup)

/-- Helper: `Eval` for the inner `extend ; cnotSwap` of `W44`. -/
theorem fixture_W44_inner_eval :
    Eval
      (Command.seq
        (Command.extend (decoupleDelta fixture_W44_initial [2] [Sector.X])
          (decoupleAdds fixture_W44_initial [2] [Sector.X]))
        (Command.cnotSwap (decoupleU fixture_W44_initial [2] 1 [Sector.X]
          [TorusGate.sum 1 0 [[0]]])))
      fixture_W44_initial fixture_W44_result := by
  have hDelta : decoupleDelta fixture_W44_initial [2] [Sector.X] = [2, 3] := by decide
  have hAdds : decoupleAdds fixture_W44_initial [2] [Sector.X] =
      [(Sector.X, [2]), (Sector.X, [3])] := by decide
  refine Eval.seq (s1 := extendState fixture_W44_initial
    (decoupleDelta fixture_W44_initial [2] [Sector.X])
    (decoupleAdds fixture_W44_initial [2] [Sector.X])) ?_ ?_
  · rw [hDelta, hAdds]
    refine Eval.extend ?_ rfl (by decide)
    refine ⟨?_, by decide, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · decide
      · rcases List.mem_cons.mp hq with rfl | hq
        · decide
        · cases hq
    · intro rec hrec
      rcases List.mem_cons.mp hrec with rfl | hrec
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · rcases List.mem_cons.mp hrec with rfl | hrec
        · exact ⟨by decide, by decide, by decide, by decide⟩
        · cases hrec
    · have hext : (extendRun fixture_W44_initial [2, 3] [(Sector.X, [2]), (Sector.X, [3])]).isOk = true := by decide
      cases hrun : extendRun fixture_W44_initial [2, 3] [(Sector.X, [2]), (Sector.X, [3])] with
      | ok _ => trivial
      | error _ => rw [hrun] at hext; cases hext
  · refine Eval.cnotSwap ?_ (by decide)
    unfold cnotMatrix_ok
    decide

/-- W44: `decouple` positive on `L = [2], q = 1, A = [X]` with `sum 1 0 [[0]]`. -/
theorem fixture_W44_eval :
    Eval (Command.decouple [2] 1 [Sector.X] [TorusGate.sum 1 0 [[0]]]
        [[[[0], [1]], []], [[], [[0]]]] [[[[0], [1]], []]])
      fixture_W44_initial fixture_W44_result := by
  refine Eval.decouple (by decide) (by decide) fixture_W44_inner_eval ?_ ?_
  · exact sameSectorSpan_of_bool (by decide) (by decide)
  · exact sameSectorSpan_of_bool (by decide) (by decide)

/-- Helper: `Eval` for the inner `extend ; cnotSwap` of `W45`. -/
theorem fixture_W45_inner_eval :
    Eval
      (Command.seq
        (Command.extend (decoupleDelta fixture_W44_initial [2] [Sector.X])
          (decoupleAdds fixture_W44_initial [2] [Sector.X]))
        (Command.cnotSwap (decoupleU fixture_W44_initial [2] 1 [Sector.X] [])))
      fixture_W44_initial
      { Q := [0, 1, 2, 3],
        rows := [
          { id := 0, sector := Sector.X, support := [0, 1] },
          { id := 10000, sector := Sector.Z, support := [0, 1] },
          { id := 1, sector := Sector.X, support := [2] },
          { id := 2, sector := Sector.X, support := [3] }
        ],
        used := [0, 10000, 1, 2] } := by
  have hDelta : decoupleDelta fixture_W44_initial [2] [Sector.X] = [2, 3] := by decide
  have hAdds : decoupleAdds fixture_W44_initial [2] [Sector.X] =
      [(Sector.X, [2]), (Sector.X, [3])] := by decide
  refine Eval.seq (s1 := extendState fixture_W44_initial
    (decoupleDelta fixture_W44_initial [2] [Sector.X])
    (decoupleAdds fixture_W44_initial [2] [Sector.X])) ?_ ?_
  · rw [hDelta, hAdds]
    refine Eval.extend ?_ rfl (by decide)
    refine ⟨?_, by decide, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · decide
      · rcases List.mem_cons.mp hq with rfl | hq
        · decide
        · cases hq
    · intro rec hrec
      rcases List.mem_cons.mp hrec with rfl | hrec
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · rcases List.mem_cons.mp hrec with rfl | hrec
        · exact ⟨by decide, by decide, by decide, by decide⟩
        · cases hrec
    · have hext : (extendRun fixture_W44_initial [2, 3] [(Sector.X, [2]), (Sector.X, [3])]).isOk = true := by decide
      cases hrun : extendRun fixture_W44_initial [2, 3] [(Sector.X, [2]), (Sector.X, [3])] with
      | ok _ => trivial
      | error _ => rw [hrun] at hext; cases hext
  · refine Eval.cnotSwap ?_ (by decide)
    unfold cnotMatrix_ok
    decide

/-- W45: `decouple` refusal (target span mismatch: ancilla `[2]` not spanned). -/
theorem fixture_W45_no_eval :
    ¬ ∃ t, Eval (Command.decouple [2] 1 [Sector.X] [] [[[[0], [1]], []], [[], [[0], [1]]]] [[[[0], [1]], []]])
      fixture_W44_initial t := by
  rintro ⟨t, h⟩
  cases h with
  | decouple _ _ hinner hX _ =>
      have ht := eval_deterministic _ _ _ _ hinner fixture_W45_inner_eval
      subst ht
      have hbool : inSpanRowsBool [0, 1, 2, 3]
          ((decouplePolyRows fixture_W44_initial [2] 1 [Sector.X] [[[[0], [1]], []], [[], [[0], [1]]]]).map
            (fun sup => ({ id := 0, sector := Sector.X, support := sup } : Row)))
          (rowVector [0, 1, 2, 3] { id := 1, sector := Sector.X, support := [2] }) = false := by decide
      have hr : ({ id := 1, sector := Sector.X, support := [2] } : Row) ∈
          ({ Q := [0, 1, 2, 3],
             rows := [
               { id := 0, sector := Sector.X, support := [0, 1] },
               { id := 10000, sector := Sector.Z, support := [0, 1] },
               { id := 1, sector := Sector.X, support := [2] },
               { id := 2, sector := Sector.X, support := [3] }
             ],
             used := [0, 10000, 1, 2] } : CodeState).rows.filter (fun r => r.sector == Sector.X) :=
        List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), rfl⟩
      have hspan := hX.1 _ hr
      have htrue : inSpanRowsBool [0, 1, 2, 3]
          ((decouplePolyRows fixture_W44_initial [2] 1 [Sector.X] [[[[0], [1]], []], [[], [[0], [1]]]]).map
            (fun sup => ({ id := 0, sector := Sector.X, support := sup } : Row)))
          (rowVector [0, 1, 2, 3] { id := 1, sector := Sector.X, support := [2] }) = true :=
        (inSpanRowsBool_iff _ _ _).mpr hspan
      rw [htrue] at hbool
      cases hbool

/-- W46: `graft(0, X; [a1, a2])`. -/
theorem fixture_W46_eval :
    Eval (Command.graft 0 Sector.X [0, 1]) fixture_W46_initial fixture_W46_result := by
  apply Eval.graft
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · rfl
  · decide

/-- W47: `graft(0, X; [a1])` omits touching row `a2`. -/
theorem fixture_W47_no_eval :
    ¬ ∃ t, Eval (Command.graft 0 Sector.X [0]) fixture_W46_initial t := by
  rintro ⟨t, h⟩
  cases h with
  | graft _ _ _ hlen _ _ _ _ _ _ =>
      exact absurd hlen (by decide)

/-- W48: `cnotSwap([[1, 1, 0], [0, 1, 0], [0, 0, 1]])` on W0. -/
theorem fixture_W48_eval :
    Eval (Command.cnotSwap [[true, true, false], [false, true, false], [false, false, true]])
      fixture_W0_initial fixture_W48_result := by
  refine Eval.cnotSwap ?_ (by decide)
  unfold cnotMatrix_ok
  decide

/-- W49: `cnotSwap([[1, 1, 0], [1, 1, 0], [0, 0, 1]])` on W0 fails invertibility. -/
theorem fixture_W49_no_eval :
    ¬ ∃ t, Eval (Command.cnotSwap [[true, true, false], [true, true, false], [false, false, true]])
      fixture_W0_initial t := by
  rintro ⟨t, h⟩
  cases h with
  | cnotSwap hok _ =>
      exact absurd hok (by unfold cnotMatrix_ok; decide)

/-- W50: `hadamard([0, 1, 2])` on split-subset state. -/
theorem fixture_W50_eval :
    Eval (Command.hadamard [0, 1, 2]) fixture_W50_initial fixture_W50_result :=
  Eval.hadamardSplit (by decide) (by decide) (by decide) (by decide)

end CodeCalculus
