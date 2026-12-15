import CodeCalculus.StabilizerSort
import CodeCalculus.ExactPermute
import CodeCalculus.GraftWellFormedness
import CodeCalculus.ConstructorWellFormedness
import CodeCalculus.WellFormedness

/-!
# `X-SYMPLECTIC-HALVE` along arbitrary halving data

`StabilizerSort.lean` proves the halving in paired coordinates, where qubit
position `i` is paired with position `i + n`. The command `shalve π` of
`XEval` takes halving data `π`, an ordered list of pairs whose paired order
`pairedQ π` is a permutation of the parent's `Q`, relabels the parent to that
order (`pairedState π s`, same rows and `used`) and halves there
(`halveBy π s`). This module mechanizes the reduction of hand derivation
`spec/OPERATIONAL_SEMANTICS.md` §4.83 item (6): the relabeling to paired
order changes no invariant, rank or distance, so every paired-coordinate
theorem holds for arbitrary halving data.

* `I2_pairedState`, `wf_pairedState`: the relabeled parent is well-formed.
* `stateK_pairedState`, `exactDistance?_pairedState`: `k` and both exact
  sector distances are unchanged by the relabeling.
* `halveBy_wellFormed`: **output well-formedness**. The halved state of a
  well-formed parent satisfying the premise satisfies J1–J4 (`WellFormed`),
  and `xeval_shalve_wf` states it for every applicable `shalve` transition.
* `halveBy_k`, `halveBy_distance`, `halveBy_exactDistance_X_eq_Z`: the
  structural and distance cells against the parent's `stateK` and
  `exactDistance?`, for arbitrary halving data.
-/

namespace CodeCalculus

open Symplectic

namespace SymplecticHalving

/-! ## The relabeled parent -/

theorem pairedState_rows (π : List (Nat × Nat)) (s : CodeState) :
    (pairedState π s).rows = s.rows := rfl

theorem pairedState_Q (π : List (Nat × Nat)) (s : CodeState) :
    (pairedState π s).Q = pairedQ π := rfl

theorem sectorRows_pairedState (π : List (Nat × Nat)) (s : CodeState) (σ : Sector) :
    sectorRows (pairedState π s) σ = sectorRows s σ := rfl

/-- I2 survives the relabeling. -/
theorem I2_pairedState {π : List (Nat × Nat)} {s : CodeState} (hperm : (pairedQ π).Perm s.Q)
    (h : I2 s) : I2 (pairedState π s) := by
  intro r hr
  have h1 := h r hr
  unfold IndependentGenerator at h1 ⊢
  have e : rowById (pairedState π s) r.id = rowById s r.id := rfl
  rw [e]
  cases hrow : rowById s r.id with
  | none =>
      rw [hrow] at h1
      exact h1
  | some row =>
      rw [hrow] at h1
      dsimp only at h1 ⊢
      intro hin
      rw [pairedState_Q, pairedState_rows] at hin
      apply h1
      have hsub : ∀ q ∈ s.Q, q ∈ pairedQ π := fun q hq => hperm.mem_iff.mpr hq
      have h2 := inSpanRows_reindex (pairedQ π) s.Q _ _ hsub hin
      rw [reindex_rowVector (pairedQ π) s.Q row hsub] at h2
      exact h2

/-- The relabeled parent of a well-formed state is well-formed. -/
theorem wf_pairedState {π : List (Nat × Nat)} {s : CodeState} (hperm : (pairedQ π).Perm s.Q)
    (h : EncodingWellFormed s) : EncodingWellFormed (pairedState π s) := by
  obtain ⟨hQ, hids, hused, hsupp, hnd, hsort, hI1, hI2⟩ := h
  refine ⟨hperm.nodup_iff.mpr hQ, hids, hused, ?_, hnd, hsort, hI1, I2_pairedState hperm hI2⟩
  show s.rows.all (fun r => r.support.all (fun q => (pairedQ π).contains q))
  rw [List.all_eq_true] at hsupp ⊢
  intro r hr
  have h1 := hsupp r hr
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  have h2 := h1 q hq
  rw [List.contains_iff_mem] at h2 ⊢
  exact hperm.mem_iff.mpr h2

/-- `k` is unchanged by the relabeling. -/
theorem stateK_pairedState {π : List (Nat × Nat)} {s : CodeState} (hperm : (pairedQ π).Perm s.Q)
    (h : EncodingWellFormed s) : stateK (pairedState π s) = stateK s := by
  have hwf' := wf_pairedState hperm h
  unfold stateK
  rw [sectorRank_eq_length_of_I2 _ hwf'.1 hwf'.2.1 hwf'.2.2.2.2.2.2.2,
    sectorRank_eq_length_of_I2 _ hwf'.1 hwf'.2.1 hwf'.2.2.2.2.2.2.2,
    sectorRank_eq_length_of_I2 _ h.1 h.2.1 h.2.2.2.2.2.2.2,
    sectorRank_eq_length_of_I2 _ h.1 h.2.1 h.2.2.2.2.2.2.2, pairedState_Q, hperm.length_eq]
  rfl

/-- Both exact sector distances are unchanged by the relabeling. -/
theorem exactDistance?_pairedState {π : List (Nat × Nat)} {s : CodeState}
    (hperm : (pairedQ π).Perm s.Q) (hQ : s.Q.Nodup) (σ : Sector) :
    exactDistance? σ (pairedState π s) = exactDistance? σ s :=
  exactDistance?_perm (s := s) (t := pairedState π s) rfl hperm hQ σ

/-! ## Output well-formedness -/

theorem inj_of_nodup_map {α β : Type} (f : α → β) :
    ∀ (l : List α), (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, a, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: l, hnd, a, ha, b, hb, hab => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact absurd (hab ▸ List.mem_map_of_mem hb') hnd.1
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd (hab.symm ▸ List.mem_map_of_mem ha') hnd.1
        · exact inj_of_nodup_map f l hnd.2 a ha' b hb' hab

/-- The rows of the halved state, as the parent's `X` rows zipped with the
    fresh identifiers. -/
theorem halveState_rows_eq (n : Nat) (s : CodeState) :
    (halveState n s).rows =
      ((sectorRows s Sector.X).zip (mintFresh s.used (sectorRows s Sector.X).length)).map
        (fun p => halveRow n (rowVector s.Q p.1) p.2) := by
  unfold halveState sectorVecs
  simp only [List.length_map]
  rw [List.zip_map_left, List.map_map]
  rfl

theorem inSpan_iff_inSpanRows (Q : List Nat) (rows : List Row) (v : List Bool) :
    InSpan Q.length (rows.map (rowVector Q)) v ↔ inSpanRows Q rows v := by
  unfold InSpan inSpanRows
  rw [List.length_map]

/-- J2 of the halved state: a halved row is a parent `X` row, and the other
    halved rows are the other parent `X` rows, so I2 of the parent applies. -/
theorem halveState_J2 (n : Nat) (s : CodeState) (hn : s.Q.length = 2 * n)
    (hids : (s.rows.map Row.id).Nodup) (hI2 : I2 s) : (halveState n s).J2 := by
  intro r hr
  rw [halveState_rows_eq] at hr ⊢
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  let L := (sectorRows s Sector.X).zip (mintFresh s.used (sectorRows s Sector.X).length)
  let G := fun p : Row × Nat => halveRow n (rowVector s.Q p.1) p.2
  have hlenL : (mintFresh s.used (sectorRows s Sector.X).length).length =
      (sectorRows s Sector.X).length := mintFresh_length _ _
  have hfst : L.map Prod.fst = sectorRows s Sector.X :=
    List.map_fst_zip (by rw [hlenL]; exact Nat.le_refl _)
  have hsnd : L.map Prod.snd = mintFresh s.used (sectorRows s Sector.X).length :=
    List.map_snd_zip (by rw [hlenL]; exact Nat.le_refl _)
  have hp1 : p.1 ∈ sectorRows s Sector.X := (List.of_mem_zip hp).1
  have hp1r : p.1 ∈ s.rows := (List.mem_filter.mp hp1).1
  have hp1X : p.1.sector = Sector.X := of_decide_eq_true (List.mem_filter.mp hp1).2
  have hsecids : ((sectorRows s Sector.X).map Row.id).Nodup :=
    hids.sublist (List.filter_sublist.map Row.id)
  have hidsL : (L.map (fun q => q.1.id)).Nodup := by
    have : L.map (fun q => q.1.id) = (L.map Prod.fst).map Row.id := by rw [List.map_map]; rfl
    rw [this, hfst]
    exact hsecids
  have hsndL : (L.map Prod.snd).Nodup := by
    rw [hsnd]
    exact mintFresh_nodup _ _
  have hvec : ∀ q ∈ L, symVec (List.range n) (G q) = rowVector s.Q q.1 := by
    intro q _
    exact symVec_halveRow n _ (by rw [rowVector_length, hn]) q.2
  -- the other halved rows are the other parent `X` rows
  have hfilt : (L.map G).filter (fun r' => r'.id ≠ (G p).id) =
      (L.filter (fun q => q.1.id ≠ p.1.id)).map G := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro q hq
    have e1 : (q.2 = p.2) ↔ (q.1.id = p.1.id) := by
      constructor
      · intro h
        rw [inj_of_nodup_map Prod.snd L hsndL q hq p hp h]
      · intro h
        rw [inj_of_nodup_map (fun q => q.1.id) L hidsL q hq p hp h]
    show decide ((G q).id ≠ (G p).id) = decide (q.1.id ≠ p.1.id)
    show decide (q.2 ≠ p.2) = decide (q.1.id ≠ p.1.id)
    exact decide_eq_decide.mpr (not_congr e1)
  have hpeers : (L.filter (fun q => q.1.id ≠ p.1.id)).map Prod.fst =
      s.rows.filter (fun r' => r'.sector = p.1.sector ∧ r'.id ≠ p.1.id) := by
    have hmf : (L.filter (fun q => decide (q.1.id ≠ p.1.id))).map Prod.fst =
        (L.map Prod.fst).filter (fun r' => decide (r'.id ≠ p.1.id)) := by
      rw [List.filter_map]
      rfl
    rw [hmf, hfst]
    unfold sectorRows
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    rw [hp1X]
    simp [Bool.and_comm]
  have hI := hI2 p.1 hp1r
  unfold IndependentGenerator at hI
  rw [rowById_of_mem s hids p.1 hp1r] at hI
  dsimp only at hI
  show ¬ InSpan (2 * (List.range n).length)
    (((L.map G).filter (fun r' => r'.id ≠ (G p).id)).map (symVec (List.range n)))
    (symVec (List.range n) (G p))
  intro hin
  apply hI
  rw [← inSpan_iff_inSpanRows, ← hpeers, hn, List.map_map]
  rw [hfilt, List.map_map, List.length_range, hvec p hp] at hin
  refine (congrArg (fun l => InSpan (2 * n) l (rowVector s.Q p.1)) ?_).mp hin
  apply List.map_congr_left
  intro q hq
  exact hvec q (List.mem_filter.mp hq).1

/-- The list-level conditions (J3, J4) of the halved state. -/
theorem halveState_ListWF (n : Nat) (s : CodeState) : (halveState n s).ListWF := by
  have hrows := halveState_rows_eq n s
  let ids := mintFresh s.used (sectorRows s Sector.X).length
  have hlen : ids.length = (sectorRows s Sector.X).length := mintFresh_length _ _
  have hmapid : (halveState n s).rows.map PauliRow.id = ids := by
    rw [hrows, List.map_map]
    show ((sectorRows s Sector.X).zip ids).map Prod.snd = ids
    exact List.map_snd_zip (by rw [hlen]; exact Nat.le_refl _)
  have hmem : ∀ r ∈ (halveState n s).rows, ∃ v id, r = halveRow n v id := by
    intro r hr
    rw [hrows] at hr
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, _, rfl⟩
  refine ⟨nodup_range_cf _, ?_, ?_, ?_, ?_⟩
  · rw [hmapid]
    exact mintFresh_nodup _ _
  · intro r hr
    have hid : r.id ∈ ids := by
      rw [← hmapid]
      exact List.mem_map_of_mem hr
    show r.id ∈ s.used ++ mintFresh s.used (sectorVecs s Sector.X).length
    rw [show (sectorVecs s Sector.X).length = (sectorRows s Sector.X).length from
      List.length_map ..]
    exact List.mem_append_right _ hid
  · intro r hr
    obtain ⟨v, id, rfl⟩ := hmem r hr
    exact ⟨supportOfVector_subset n _, supportOfVector_subset n _⟩
  · intro r hr
    obtain ⟨v, id, rfl⟩ := hmem r hr
    exact ⟨supportOfVector_nodup n _, supportOfVector_nodup n _,
      supportOfVector_sorted n _, supportOfVector_sorted n _⟩

/-! ## Arbitrary halving data -/

/-- **Output well-formedness of `X-SYMPLECTIC-HALVE`.** For a well-formed
    parent and halving data satisfying the premise, the halved state satisfies
    J1–J4. -/
theorem halveBy_wellFormed {π : List (Nat × Nat)} {s : CodeState} (h : EncodingWellFormed s)
    (hperm : (pairedQ π).Perm s.Q)
    (hprem : HalvePremise π.length (sectorVecs (pairedState π s) Sector.X)
      (sectorVecs (pairedState π s) Sector.Z)) :
    (halveBy π s).WellFormed := by
  have hwf' := wf_pairedState hperm h
  have hn : (pairedState π s).Q.length = 2 * π.length := pairedQ_length π
  exact ⟨halveState_ListWF _ _, halveState_J1 _ _ hn hprem,
    halveState_J2 _ _ hn hwf'.2.1 hwf'.2.2.2.2.2.2.2⟩

/-- Every applicable `shalve` transition yields a well-formed stabilizer-sort
    state. -/
theorem xeval_shalve_wf {π : List (Nat × Nat)} {s : CodeState} {y : SortedState}
    (h : XEval (XCommand.shalve π) (SortedState.css s) y) :
    ∃ t, y = SortedState.stab t ∧ t.WellFormed := by
  cases h with
  | shalve hwf hperm hprem _ => exact ⟨_, rfl, halveBy_wellFormed hwf hperm hprem⟩

/-- `n' = n / 2` for arbitrary halving data. -/
theorem halveBy_n {π : List (Nat × Nat)} {s : CodeState} (hperm : (pairedQ π).Perm s.Q) :
    s.Q.length = 2 * (halveBy π s).Q.length := by
  rw [← hperm.length_eq, pairedQ_length]
  exact congrArg (2 * ·) (halveState_n _ _).symm

/-- `k' = k / 2` for arbitrary halving data. -/
theorem halveBy_k {π : List (Nat × Nat)} {s : CodeState} (h : EncodingWellFormed s)
    (hperm : (pairedQ π).Perm s.Q)
    (hprem : HalvePremise π.length (sectorVecs (pairedState π s) Sector.X)
      (sectorVecs (pairedState π s) Sector.Z)) :
    stateK s = 2 * (halveBy π s).k := by
  rw [← stateK_pairedState hperm h]
  exact halveState_k _ _ (wf_pairedState hperm h).1 (pairedQ_length π) hprem

/-- `⌈d_σ / 2⌉ ≤ d' ≤ d_σ` for arbitrary halving data, against the parent's
    exact sector distance. -/
theorem halveBy_distance {π : List (Nat × Nat)} {s : CodeState} (h : EncodingWellFormed s)
    (hperm : (pairedQ π).Perm s.Q)
    (hprem : HalvePremise π.length (sectorVecs (pairedState π s) Sector.X)
      (sectorVecs (pairedState π s) Sector.Z))
    {d d' : Nat} (hd' : (halveBy π s).PauliDistance d') (σ : Sector)
    (hd : exactDistance? σ s = some d) : d' ≤ d ∧ d ≤ 2 * d' := by
  rw [← exactDistance?_pairedState hperm h.1 σ] at hd
  exact halveState_distance _ _ (pairedQ_length π) hprem hd' σ hd

/-- A halving parent has equal sector distances, for arbitrary halving data. -/
theorem halveBy_exactDistance_X_eq_Z {π : List (Nat × Nat)} {s : CodeState}
    (h : EncodingWellFormed s) (hperm : (pairedQ π).Perm s.Q)
    (hprem : HalvePremise π.length (sectorVecs (pairedState π s) Sector.X)
      (sectorVecs (pairedState π s) Sector.Z)) {dX dZ : Nat}
    (hX : exactDistance? Sector.X s = some dX) (hZ : exactDistance? Sector.Z s = some dZ) :
    dX = dZ := by
  rw [← exactDistance?_pairedState hperm h.1] at hX hZ
  exact halve_exactDistance_X_eq_Z _ _ (pairedQ_length π) hprem hX hZ

end SymplecticHalving

end CodeCalculus
