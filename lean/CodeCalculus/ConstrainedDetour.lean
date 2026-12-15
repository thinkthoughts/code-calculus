import CodeCalculus.ConstrainedReachability

namespace CodeCalculus

open CodeCalculus.Locality

/-!
# Constrained reachability: detours, valleys, and the layout radius

Mechanizes part of `spec/OPERATIONAL_SEMANTICS.md` §4.81,
which continues §4.77 (`ConstrainedReachability.lean`).

* `along_valley_iff`, `along_peak_iff`: for a predicate reflected by
  deletions and preserved by additions (such as `d ≥ t`), a
  delete-then-add path stays inside it iff its valley (the state between the
  two phases) does, and an add-then-delete path stays inside it iff its two
  endpoints do. `along_delete_then_add_dist` and `along_add_then_delete_dist`
  are the distance instances.
* `add_delete_applicable_iff_same`: for one deleted row and one added row of
  the same sector, add-then-delete applies iff delete-then-add applies and
  the added support is outside the span of the sector's rows. Together with
  `delete_add_applicable_iff` (§4.10, opposite sectors) this is the
  one-row case of §4.77, Proposition 2, in both sectors.
* `detour_one_row`: the one-row detour characterization under `d ≥ t`.
* `swap_witness_*`: §4.77, Example 3, replayed move by move with the exact
  distance. `exchange_blocked`: a same-sector exchange that no reordering
  rescues and whose valley violates `d ≥ 2`.
* `kernel_dispMax_le_reach`, `elementary_dispMax_le_reach` and the instances
  `kernel_r_le_reach`, `elementary_r_le_reach`: a bound `r ≤ r0` on the
  interaction radius in a fixed layout `δ` does not restrict reachability
  beyond its endpoints, on the kernel and the elementary fragments.
-/

/-! ## Valleys and peaks -/

/-- A delete-then-add path stays inside `φ` iff its valley does, when
    deletions reflect `φ` and additions preserve it. -/
theorem along_valley {φ : CodeState → Prop}
    (hdel : ∀ r s t, Eval (.delete r) s t → EncodingWellFormed s → φ t → φ s)
    (hadd : ∀ σ S s t, Eval (.addStab σ S) s t → EncodingWellFormed s → φ s → φ t)
    {m1 m2 : Command} (hm1 : Uses true false false false m1)
    (hm2 : Uses false true false false m2) {s u t : CodeState}
    (h1 : Eval m1 s u) (h2 : Eval m2 u t) (hwf : EncodingWellFormed s) (hu : φ u) :
    Along φ (.seq m1 m2) s t := by
  have a1 := along_backward φ (del := true) (add := false) (punct := false) (ext := false)
    (by
      intro m a b hm _ he hwa hb
      cases m with
      | skip => cases he; exact hb
      | delete r => exact hdel r a b he hwa hb
      | addStab _ _ => exact Bool.noConfusion (hm : false = true)
      | puncture _ => exact Bool.noConfusion (hm : false = true)
      | extend _ _ => exact Bool.noConfusion (hm.1 : false = true)
      | seq _ _ => exact False.elim (by assumption)
      | _ => exact False.elim hm)
    m1 hm1 h1 hwf hu
  have hwfu := wf_of_eval (graftFree_of_uses _ hm1) h1 hwf
  have a2 := along_forward φ (del := false) (add := true) (punct := false) (ext := false)
    (by
      intro m a b hm _ he hwa ha
      cases m with
      | skip => cases he; exact ha
      | addStab σ S => exact hadd σ S a b he hwa ha
      | delete _ => exact Bool.noConfusion (hm : false = true)
      | puncture _ => exact Bool.noConfusion (hm : false = true)
      | extend _ _ => exact Bool.noConfusion (hm.1 : false = true)
      | seq _ _ => exact False.elim (by assumption)
      | _ => exact False.elim hm)
    m2 hm2 h2 hwfu hu
  exact Along.seq a1 a2

theorem along_valley_iff {φ : CodeState → Prop}
    (hdel : ∀ r s t, Eval (.delete r) s t → EncodingWellFormed s → φ t → φ s)
    (hadd : ∀ σ S s t, Eval (.addStab σ S) s t → EncodingWellFormed s → φ s → φ t)
    {m1 m2 : Command} (hm1 : Uses true false false false m1)
    (hm2 : Uses false true false false m2) {s t : CodeState} (hwf : EncodingWellFormed s) :
    Along φ (.seq m1 m2) s t ↔ ∃ u, Eval m1 s u ∧ Eval m2 u t ∧ φ u := by
  constructor
  · intro h
    cases h with
    | atom ha _ _ _ => exact False.elim ha
    | seq a1 a2 => exact ⟨_, a1.eval, a2.eval, a1.tgt⟩
  · rintro ⟨u, h1, h2, hu⟩
    exact along_valley hdel hadd hm1 hm2 h1 h2 hwf hu

/-- An add-then-delete path stays inside `φ` iff its endpoints do, when
    additions preserve `φ` and deletions reflect it. -/
theorem along_peak_iff {φ : CodeState → Prop}
    (hdel : ∀ r s t, Eval (.delete r) s t → EncodingWellFormed s → φ t → φ s)
    (hadd : ∀ σ S s t, Eval (.addStab σ S) s t → EncodingWellFormed s → φ s → φ t)
    {m1 m2 : Command} (hm1 : Uses false true false false m1)
    (hm2 : Uses true false false false m2) {s t : CodeState} (hwf : EncodingWellFormed s) :
    Along φ (.seq m1 m2) s t ↔ Eval (.seq m1 m2) s t ∧ φ s ∧ φ t := by
  constructor
  · intro h
    exact ⟨h.eval, h.src, h.tgt⟩
  · rintro ⟨h, hs, ht⟩
    cases h with
    | seq h1 h2 =>
        have a1 := along_forward φ (del := false) (add := true) (punct := false) (ext := false)
          (by
            intro m a b hm _ he hwa ha
            cases m with
            | skip => cases he; exact ha
            | addStab σ S => exact hadd σ S a b he hwa ha
            | delete _ => exact Bool.noConfusion (hm : false = true)
            | puncture _ => exact Bool.noConfusion (hm : false = true)
            | extend _ _ => exact Bool.noConfusion (hm.1 : false = true)
            | seq _ _ => exact False.elim (by assumption)
            | _ => exact False.elim hm)
          m1 hm1 h1 hwf hs
        have hwfu := wf_of_eval (graftFree_of_uses _ hm1) h1 hwf
        have a2 := along_backward φ (del := true) (add := false) (punct := false) (ext := false)
          (by
            intro m a b hm _ he hwa hb
            cases m with
            | skip => cases he; exact hb
            | delete r => exact hdel r a b he hwa hb
            | addStab _ _ => exact Bool.noConfusion (hm : false = true)
            | puncture _ => exact Bool.noConfusion (hm : false = true)
            | extend _ _ => exact Bool.noConfusion (hm.1 : false = true)
            | seq _ _ => exact False.elim (by assumption)
            | _ => exact False.elim hm)
          m2 hm2 h2 hwfu ht
        exact Along.seq a1 a2

theorem distAtLeast_delete_reflect (t0 : Nat) :
    ∀ r s t, Eval (.delete r) s t → EncodingWellFormed s → DistAtLeast t0 t → DistAtLeast t0 s :=
  fun _ _ _ he _ ht σ => ExtNat.le_trans_cr (ht σ) (exactDistanceExt_delete_le he σ)

theorem distAtLeast_add_preserve (t0 : Nat) :
    ∀ σ S s t, Eval (.addStab σ S) s t → EncodingWellFormed s → DistAtLeast t0 s →
      DistAtLeast t0 t :=
  fun _ _ _ _ he _ hs σ => ExtNat.le_trans_cr (hs σ) (exactDistanceExt_add_le he σ)

/-- §4.81, Theorem 7, distance instance: a delete-then-add kernel path keeps
    `d ≥ t0` iff its valley has `d ≥ t0`. -/
theorem along_delete_then_add_dist (t0 : Nat) {m1 m2 : Command}
    (hm1 : Uses true false false false m1) (hm2 : Uses false true false false m2)
    {s t : CodeState} (hwf : EncodingWellFormed s) :
    Along (DistAtLeast t0) (.seq m1 m2) s t ↔
      ∃ u, Eval m1 s u ∧ Eval m2 u t ∧ DistAtLeast t0 u :=
  along_valley_iff (distAtLeast_delete_reflect t0) (distAtLeast_add_preserve t0) hm1 hm2 hwf

/-- §4.81, Theorem 7, distance instance: an add-then-delete kernel path keeps
    `d ≥ t0` iff its endpoints have `d ≥ t0`. -/
theorem along_add_then_delete_dist (t0 : Nat) {m1 m2 : Command}
    (hm1 : Uses false true false false m1) (hm2 : Uses true false false false m2)
    {s t : CodeState} (hwf : EncodingWellFormed s) :
    Along (DistAtLeast t0) (.seq m1 m2) s t ↔
      Eval (.seq m1 m2) s t ∧ DistAtLeast t0 s ∧ DistAtLeast t0 t :=
  along_peak_iff (distAtLeast_delete_reflect t0) (distAtLeast_add_preserve t0) hm1 hm2 hwf

/-! ## One deletion and one addition in the same sector -/

/-- If a displayed row is independent and the added support is outside the
    span of its sector, the row stays independent after the addition. -/
theorem independentGenerator_addState_same {s : CodeState} (hwf : EncodingWellFormed s)
    {row : Row} (hmem : row ∈ s.rows) {support : List Nat}
    (hout : ¬ inSpanRows s.Q (sectorRows s row.sector)
      (rowVector s.Q ⟨canonicalMint s.used, row.sector, support⟩))
    (h : IndependentGenerator row.id s) :
    IndependentGenerator row.id (addState s row.sector support) := by
  have hids : (s.rows.map Row.id).Nodup := hwf.2.1
  have hd : DisplayedGenerator row.id s := ⟨row, hmem, rfl⟩
  have hne : canonicalMint s.used ≠ row.id := fun e =>
    ne_canonicalMint_of_displayed hwf hd e.symm
  unfold IndependentGenerator at h ⊢
  rw [rowById_addState row.sector support hd]
  rw [rowById_of_mem s hids row hmem] at h ⊢
  intro hspan
  apply hout
  let P := s.rows.filter (fun r' => r'.sector = row.sector ∧ r'.id ≠ row.id)
  have e : (addState s row.sector support).rows.filter
      (fun r' => r'.sector = row.sector ∧ r'.id ≠ row.id) =
      P ++ [⟨canonicalMint s.used, row.sector, support⟩] := by
    rw [addState_rows, List.filter_append]
    congr 1
    simp [addRow, hne]
  have hspan' : inSpanRows s.Q (P ++ [⟨canonicalMint s.used, row.sector, support⟩])
      (rowVector s.Q row) := by
    rw [← e]; exact hspan
  rcases (inSpanRows_append_singleton_iff s.Q P _ _ (rowVector_length s.Q row)).mp hspan' with
    h1 | h2
  · exact absurd h1 h
  · -- the new vector is `row ⊕ (row ⊕ new)`, both in the sector span
    have hPsub : P.Sublist (sectorRows s row.sector) := by
      apply filter_sublist_filter_of_imp
      intro x _ hx
      simp only [decide_eq_true_eq] at hx ⊢
      exact hx.1
    have hrowIn : row ∈ sectorRows s row.sector :=
      List.mem_filter.mpr ⟨hmem, decide_eq_true rfl⟩
    have hA := inSpanRows_of_mem s.Q hrowIn
    have hB := inSpanRows_of_sublist s.Q hPsub _ h2
    have hx := inSpanRows_xor s.Q _ hA hB
    rw [xorVec_cancel_left (rowVector s.Q row)
      (rowVector s.Q ⟨canonicalMint s.used, row.sector, support⟩)
      (by rw [rowVector_length, rowVector_length])] at hx
    exact hx

/-- §4.81, the one-row case of §4.77, Proposition 2, in one sector: for a
    displayed row and an addition in its own sector, add-then-delete applies
    iff delete-then-add applies and the added support is outside the span of
    the sector's rows. -/
theorem add_delete_applicable_iff_same {s : CodeState} (hwf : EncodingWellFormed s)
    {row : Row} (hmem : row ∈ s.rows) {support : List Nat} :
    (∃ t, Eval (Command.seq (Command.addStab row.sector support) (Command.delete row.id)) s t) ↔
      (∃ t, Eval (Command.seq (Command.delete row.id) (Command.addStab row.sector support)) s t) ∧
        ¬ inSpanRows s.Q (sectorRows s row.sector)
          (rowVector s.Q ⟨canonicalMint s.used, row.sector, support⟩) := by
  have hd : DisplayedGenerator row.id s := ⟨row, hmem, rfl⟩
  constructor
  · rintro ⟨t, h⟩
    exact ⟨⟨t, eval_add_delete_to_delete_add_of_displayed hwf hd h⟩,
      (eval_add_delete_iff.mp h).1.2.2.2.2.1⟩
  · rintro ⟨⟨t, h⟩, hout⟩
    obtain ⟨_, hi, ha', _⟩ := eval_delete_add_iff.mp h
    obtain ⟨h1, h2, h3, h4, _, h7⟩ := ha'
    have ha : AddApplies s row.sector support := by
      refine ⟨h1, h2, h3, ?_, hout, h7⟩
      intro x hx hxs
      have hxid : x.id ≠ row.id := by
        intro e
        rw [id_inj_of_nodup hwf.2.1 hx hmem e] at hxs
        cases hσ : row.sector <;> rw [hσ] at hxs <;> exact Sector.noConfusion hxs
      exact h4 x (List.mem_filter.mpr ⟨hx, decide_eq_true hxid⟩) hxs
    exact ⟨_, eval_add_delete_iff.mpr ⟨ha, ⟨row, List.mem_append_left _ hmem, rfl⟩,
      independentGenerator_addState_same hwf hmem hout hi, rfl⟩⟩

/-- §4.81, Theorem 8 (the one-row detour under `d ≥ t0`). Let the detour
    `delete ρ; add σ S` evaluate `s` to `t`.
    (a) Every evaluation of the reordered `add σ S; delete ρ` from `s` ends at
        the same `t`, and the reordered path keeps `d ≥ t0` iff both
        endpoints do.
    (b) The detour itself keeps `d ≥ t0` iff its valley `deleteState s ρ`
        does.
    Whether the reordered command applies is decided by §4.10 (opposite
    sectors, `delete_add_applicable_iff`) and `add_delete_applicable_iff_same`
    (one sector); the statement is phrased without excluded middle, so that it
    stays free of `Classical.choice`. -/
theorem detour_one_row (t0 : Nat) {s t : CodeState} (hwf : EncodingWellFormed s)
    {r : Nat} {σ : Sector} {S : List Nat}
    (h : Eval (Command.seq (Command.delete r) (Command.addStab σ S)) s t) :
    (∀ t', Eval (Command.seq (Command.addStab σ S) (Command.delete r)) s t' →
      t' = t ∧
      (Along (DistAtLeast t0) (Command.seq (Command.addStab σ S) (Command.delete r)) s t ↔
        DistAtLeast t0 s ∧ DistAtLeast t0 t)) ∧
    (Along (DistAtLeast t0) (Command.seq (Command.delete r) (Command.addStab σ S)) s t ↔
      DistAtLeast t0 (deleteState s r)) := by
  refine ⟨fun t' h' => ?_, ?_⟩
  · have e := delete_add_results_eq hwf h h'
    subst e
    refine ⟨rfl, ?_⟩
    rw [along_add_then_delete_dist t0 (m1 := .addStab σ S) (m2 := .delete r) rfl rfl hwf]
    exact ⟨fun ⟨_, a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨h', a, b⟩⟩
  · rw [along_delete_then_add_dist t0 (m1 := .delete r) (m2 := .addStab σ S) rfl rfl hwf]
    constructor
    · rintro ⟨u, h1, _, hu⟩
      rw [← eval_delete_eq h1]; exact hu
    · intro hu
      cases h with
      | seq h1 h2 => exact ⟨_, h1, h2, (eval_delete_eq h1) ▸ hu⟩

/-! ## §4.77, Example 3, replayed -/

/-- The five-qubit state of §4.77, Example 3: `k = 2`, `d = 2`. -/
def swapC : CodeState :=
  ⟨[0, 1, 2, 3, 4], [⟨0, .X, [0, 1, 2, 3, 4]⟩, ⟨1, .Z, [0, 1]⟩, ⟨2, .Z, [0, 2, 3, 4]⟩],
    [0, 1, 2]⟩

/-- The common end state of both orders. -/
def swapT : CodeState :=
  ⟨[0, 1, 2, 3, 4], [⟨0, .X, [0, 1, 2, 3, 4]⟩, ⟨2, .Z, [0, 2, 3, 4]⟩, ⟨3, .Z, [1, 2]⟩],
    [0, 1, 2, 3]⟩

theorem wf_swapC : EncodingWellFormed swapC := (wellFormedBool_iff _).mp (by decide)

theorem swap_witness_peak :
    Eval (Command.addStab Sector.Z [1, 2]) swapC (addState swapC .Z [1, 2]) ∧
      Eval (Command.delete 1) (addState swapC .Z [1, 2]) swapT :=
  ⟨Eval.add (by decide) (by decide) (by decide) (by decide)
      (not_inSpanRows_of_bool (by decide)) rfl (by decide),
    Eval.delete (by decide) (independentGenerator_of_bool (by decide)) (by decide)⟩

theorem swap_witness_valley :
    Eval (Command.delete 1) swapC (deleteState swapC 1) ∧
      Eval (Command.addStab Sector.Z [1, 2]) (deleteState swapC 1) swapT :=
  ⟨Eval.delete (by decide) (independentGenerator_of_bool (by decide)) rfl,
    Eval.add (by decide) (by decide) (by decide) (by decide)
      (not_inSpanRows_of_bool (by decide)) (by decide) (by decide)⟩

theorem swap_distances :
    (∀ σ, exactDistanceExt σ swapC = .finite 2) ∧
      (∀ σ, exactDistanceExt σ (addState swapC .Z [1, 2]) = .finite 2) ∧
      (∀ σ, exactDistanceExt σ swapT = .finite 2) ∧
      exactDistanceExt Sector.X (deleteState swapC 1) = .finite 1 := by
  refine ⟨fun σ => ?_, fun σ => ?_, fun σ => ?_, by decide⟩ <;> cases σ <;> decide

/-- §4.77, Example 3, in Lean: the add-then-delete order keeps `d ≥ 2`, and
    the delete-then-add order, which ends at the same state, does not. -/
theorem swap_witness :
    Along (DistAtLeast 2)
        (Command.seq (Command.addStab Sector.Z [1, 2]) (Command.delete 1)) swapC swapT ∧
      Eval (Command.seq (Command.delete 1) (Command.addStab Sector.Z [1, 2])) swapC swapT ∧
      ¬ Along (DistAtLeast 2)
        (Command.seq (Command.delete 1) (Command.addStab Sector.Z [1, 2])) swapC swapT := by
  obtain ⟨d1, d2, d3, d4⟩ := swap_distances
  have two : ∀ σ c, exactDistanceExt σ c = .finite 2 → ExtNat.finite 2 ≤ exactDistanceExt σ c :=
    fun _ _ e => by rw [e]; exact Nat.le_refl 2
  refine ⟨?_, Eval.seq swap_witness_valley.1 swap_witness_valley.2, ?_⟩
  · exact Along.seq
      (Along.atom trivial swap_witness_peak.1 (fun σ => two σ _ (d1 σ)) (fun σ => two σ _ (d2 σ)))
      (Along.atom trivial swap_witness_peak.2 (fun σ => two σ _ (d2 σ)) (fun σ => two σ _ (d3 σ)))
  · intro h
    have hu := ((along_delete_then_add_dist 2 (m1 := .delete 1) (m2 := .addStab .Z [1, 2])
      rfl rfl wf_swapC).mp h)
    obtain ⟨u, h1, _, hu⟩ := hu
    rw [eval_delete_eq h1] at hu
    have := hu Sector.X
    rw [d4] at this
    exact (by decide : ¬ (2 : Nat) ≤ 1) this

/-! ## A same-sector exchange that no reordering rescues -/

/-- The `[[4,1,2]]` display of §4.77, Example 4. -/
def exch412 : CodeState :=
  ⟨[0, 1, 2, 3], [⟨0, .X, [0, 1, 2, 3]⟩, ⟨1, .Z, [1, 2]⟩, ⟨2, .Z, [0, 3]⟩], [0, 1, 2]⟩

theorem wf_exch412 : EncodingWellFormed exch412 := (wellFormedBool_iff _).mp (by decide)

/-- Replacing the `Z`-row `{1,2}` by `{0,1,2,3}` keeps the row spaces. The
    delete-then-add detour applies; the reordered command does not, since
    `{0,1,2,3}` is in the `Z`-span; and the valley has `d_X = 1`, so the
    detour violates `d ≥ 2` although both endpoints have `d = 2`. -/
theorem exchange_blocked :
    (∃ t, Eval (Command.seq (Command.delete 1) (Command.addStab Sector.Z [0, 1, 2, 3]))
        exch412 t) ∧
      (¬ ∃ t, Eval (Command.seq (Command.addStab Sector.Z [0, 1, 2, 3]) (Command.delete 1))
        exch412 t) ∧
      DistAtLeast 2 exch412 ∧
      exactDistanceExt Sector.X (deleteState exch412 1) = .finite 1 := by
  have hev : Eval (Command.seq (Command.delete 1) (Command.addStab Sector.Z [0, 1, 2, 3]))
      exch412 (addState (deleteState exch412 1) .Z [0, 1, 2, 3]) :=
    Eval.seq (Eval.delete (by decide) (independentGenerator_of_bool (by decide)) rfl)
      (Eval.add (by decide) (by decide) (by decide) (by decide)
        (not_inSpanRows_of_bool (by decide)) rfl (by decide))
  have hmem : (⟨1, .Z, [1, 2]⟩ : Row) ∈ exch412.rows := .tail _ (.head _)
  refine ⟨⟨_, hev⟩, ?_, ?_, by decide⟩
  · intro hre
    have := ((add_delete_applicable_iff_same wf_exch412 hmem (support := [0, 1, 2, 3])).mp
      hre).2
    exact this (inSpanRows_of_bool (by decide))
  · intro σ
    have e : exactDistanceExt σ exch412 = .finite 2 := by cases σ <;> decide
    rw [e]; exact Nat.le_refl 2

/-! ## `r ≤ r0` under a fixed layout, and any display maximum -/

theorem dispMax_of_sameDisplay (f : List Nat → Nat) {t c : CodeState} (h : SameDisplay t c) :
    dispMax f t = dispMax f c := by
  have e : ∀ s : CodeState,
      dispMax f s = maxOf (fun p : Sector × List Nat => f p.2) (s.rows.map display) := by
    intro s
    rw [maxOf_map]
    rfl
  rw [e t, e c, h.2]

/-- A bound on any maximum over the displayed supports does not restrict
    kernel reachability beyond its endpoints. -/
theorem kernel_dispMax_le_reach (f : List Nat → Nat) (b : Nat) (c1 c2 : CodeState)
    (h1 : EncodingWellFormed c1) (h2 : EncodingWellFormed c2)
    (hQ : ∀ q, q ∈ c1.Q ↔ q ∈ c2.Q)
    (hcap : c1.used.length + c2.rows.length ≤ totalIdentifiers)
    (hb1 : dispMax f c1 ≤ b) (hb2 : dispMax f c2 ≤ b) :
    ConstrainedReach KernelFrag (fun c => dispMax f c ≤ b) c1 c2 := by
  apply kernel_valley_reach _ _ _ c1 c2 h1 h2 hQ hcap hb1
  · intro t _ hs
    rw [dispMax_of_sameDisplay f hs]; exact hb2
  · intro r s t he _ hs
    exact Nat.le_trans (dispMax_delete f he).2 hs
  · intro σ S s t he _ ht
    rw [dispMax_add f he] at ht
    exact Nat.le_trans (Nat.le_max_left _ _) ht

theorem dispMax_punctureState_le (f : List Nat → Nat) (s : CodeState) (q : Nat) :
    dispMax f (punctureState s q) ≤ dispMax f s :=
  maxOf_le_of_subset _ (fun _ h => (List.mem_filter.mp h).1)

theorem dispMax_extendState_nil (f : List Nat → Nat) (s : CodeState) (delta : List Nat) :
    dispMax f (extendState s delta []) = dispMax f s := by
  simp [dispMax, extendState, extendMintedRows]

/-- The same over the elementary fragment, by the four-phase path of §4.59. -/
theorem elementary_dispMax_le_reach (f : List Nat → Nat) (b : Nat) (c1 c2 : CodeState)
    (h1 : EncodingWellFormed c1) (h2 : EncodingWellFormed c2)
    (hcap : c1.used.length + c2.rows.length ≤ totalIdentifiers)
    (hb1 : dispMax f c1 ≤ b) (hb2 : dispMax f c2 ≤ b) :
    ConstrainedReach Elementary (fun c => dispMax f c ≤ b) c1 c2 := by
  obtain ⟨md, hmd, hed⟩ := delete_all_reach c1.rows.length c1 (Nat.le_refl _) h1
  obtain ⟨mp, hmp, hep⟩ := puncture_all_reach c1.Q.length c1.Q c1.used (Nat.le_refl _) h1.1
  obtain ⟨me, Q', hme, hee, hndQ', hmemQ'⟩ :=
    extend_all_reach c2.Q [] c1.used List.Pairwise.nil h2.1 (fun _ _ h => by cases h)
  obtain ⟨ma, t, hma, hea, hwf, hQ, hdisp, _⟩ :=
    add_all_reach c2 h2 c2.rows [] ⟨Q', [], c1.used⟩ rfl (wf_rowless Q' c1.used hndQ')
      (fun q => by rw [hmemQ' q]; simp) rfl hcap
  have hsame : SameDisplay t c2 := by
    refine ⟨?_, hdisp⟩
    intro q
    rw [hQ, hmemQ' q]
    simp
  have hfwd : ∀ (pd pp pe : Bool) (m : Command) (s u : CodeState),
      Uses pd false pp pe m → AtomicCmd m → Eval m s u → EncodingWellFormed s →
      dispMax f s ≤ b → dispMax f u ≤ b := by
    intro pd pp pe m s u hm _ he _ hs
    cases m with
    | skip => cases he; exact hs
    | delete _ => exact Nat.le_trans (dispMax_delete f he).2 hs
    | puncture q =>
        cases he with
        | puncture _ heq => rw [heq]; exact Nat.le_trans (dispMax_punctureState_le f s q) hs
    | extend delta adds =>
        obtain ⟨_, _, hadds⟩ := hm
        subst hadds
        cases he with
        | extend _ heq _ => rw [heq, dispMax_extendState_nil]; exact hs
    | addStab _ _ => exact Bool.noConfusion (hm : false = true)
    | seq _ _ => exact False.elim (by assumption)
    | _ => exact False.elim hm
  have ad := along_forward (fun c => dispMax f c ≤ b) (hfwd true false false) md hmd hed h1 hb1
  have hwfd : EncodingWellFormed ⟨c1.Q, [], c1.used⟩ := wf_rowless c1.Q c1.used h1.1
  have ap := along_forward (fun c => dispMax f c ≤ b) (hfwd false true false) mp hmp hep hwfd
    ad.tgt
  have hwfp : EncodingWellFormed ⟨[], [], c1.used⟩ := wf_rowless [] c1.used List.Pairwise.nil
  have ae := along_forward (fun c => dispMax f c ≤ b) (hfwd false false true) me hme hee hwfp
    ap.tgt
  have aa := along_backward (fun c => dispMax f c ≤ b) (del := false) (add := true)
    (punct := false) (ext := false)
    (by
      intro m s u hm _ he _ hs
      cases m with
      | skip => cases he; exact hs
      | addStab σ S =>
          rw [dispMax_add f he] at hs
          exact Nat.le_trans (Nat.le_max_left _ _) hs
      | delete _ => exact Bool.noConfusion (hm : false = true)
      | puncture _ => exact Bool.noConfusion (hm : false = true)
      | extend _ _ => exact Bool.noConfusion (hm.1 : false = true)
      | seq _ _ => exact False.elim (by assumption)
      | _ => exact False.elim hm)
    ma hma hea (wf_rowless Q' c1.used hndQ') (by rw [dispMax_of_sameDisplay f hsame]; exact hb2)
  exact ⟨.seq md (.seq mp (.seq me ma)), t,
    ⟨uses_elementary _ hmd, uses_elementary _ hmp, uses_elementary _ hme,
      uses_elementary _ hma⟩,
    Along.seq ad (Along.seq ap (Along.seq ae aa)), hwf, hsame⟩

/-- §4.81, Theorem 9: in a fixed layout `δ`, `r ≤ r0` does not restrict
    kernel reachability beyond its endpoints. -/
theorem kernel_r_le_reach (δ : Nat → Nat → Nat) (r0 : Nat) (c1 c2 : CodeState)
    (h1 : EncodingWellFormed c1) (h2 : EncodingWellFormed c2)
    (hQ : ∀ q, q ∈ c1.Q ↔ q ∈ c2.Q)
    (hcap : c1.used.length + c2.rows.length ≤ totalIdentifiers)
    (hr1 : radius δ c1 ≤ r0) (hr2 : radius δ c2 ≤ r0) :
    ConstrainedReach KernelFrag (fun c => radius δ c ≤ r0) c1 c2 :=
  kernel_dispMax_le_reach (diam δ) r0 c1 c2 h1 h2 hQ hcap hr1 hr2

/-- §4.81, Theorem 9, over the elementary fragment. -/
theorem elementary_r_le_reach (δ : Nat → Nat → Nat) (r0 : Nat) (c1 c2 : CodeState)
    (h1 : EncodingWellFormed c1) (h2 : EncodingWellFormed c2)
    (hcap : c1.used.length + c2.rows.length ≤ totalIdentifiers)
    (hr1 : radius δ c1 ≤ r0) (hr2 : radius δ c2 ≤ r0) :
    ConstrainedReach Elementary (fun c => radius δ c ≤ r0) c1 c2 :=
  elementary_dispMax_le_reach (diam δ) r0 c1 c2 h1 h2 hcap hr1 hr2

end CodeCalculus
