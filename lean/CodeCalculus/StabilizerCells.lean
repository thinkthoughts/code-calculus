import CodeCalculus.SymplecticIntervals

/-!
# Distance and weight cells of the stabilizer-sort kernel, and `w ≤ w'` under doubling

Follow-up to `StabilizerKernel.lean` (hand derivations
`spec/OPERATIONAL_SEMANTICS.md` §4.94; cells `spec/JUDGMENT_LAYER.md` §2o,
signed off by the maintainer 2026-12-12). Mirroring the CSS kernel cells:

* **Pauli distance `d`** (read in `ExtNat` by `PauliDistExt`):
  - `C-SKIP`: unchanged (`stabSkip_dist`);
  - `C-DELETE-CHECK`: `d' ≤ d` and `d' ≤ |g|`, the Pauli weight of the deleted
    row, which is a logical of the child (`stabDelete_dist`,
    `deleted_row_logical`);
  - `C-ADD-CHECK`: `d ≤ d'` (`stabAdd_dist`);
  - `C-DIRECT-SUM`: `d = min (d₁, d₂)` (`stabDirectSum_dist`).
* **Interval rules**, sound for those cells: skip the identity; deletion
  `[L, U] ↦ [0, min (U, |g|)]` (`stabDelete_interval_sound`); addition
  `[L, U] ↦ [L, ∞]` (`stabAdd_interval_sound`); direct sum
  `[min (L₁, L₂), min (U₁, U₂)]` (`stabDirectSum_interval_sound`).
* **Weight `w`** (`stabMaxWeight`): skip unchanged; deletion `w' ≤ w`
  (`stabDelete_maxWeight_le`); addition `w' = max (w, |x ∪ z|)`
  (`stabAdd_maxWeight`); direct sum `w = max (w₁, w₂)`
  (`stabDirectSum_maxWeight`).
* **`w ≤ w'` under doubling** (`symplecticDouble_maxWeight_ge`): on a
  well-formed parent every parent row vector is an `X` row of the double
  (`double_retains_row`).

No `sorry`, no axiom.
-/

namespace CodeCalculus

open Symplectic StabilizerKernel SymplecticIntervals Locality

namespace StabilizerCells

/-! ## Logical inclusions -/

/-- A logical of a list of generators is a logical of any sublist. -/
theorem logical_of_sublist {n : Nat} {gs gs' : List (List Bool)} (hsub : gs'.Sublist gs)
    (hlen : ∀ g ∈ gs, g.length = 2 * n) {v : List Bool} (hv : PauliLogical n gs v) :
    PauliLogical n gs' v :=
  ⟨hv.1, fun g hg => hv.2.1 g (hsub.subset hg),
    fun h => hv.2.2 (inSpan_of_sublist _ hsub hlen hv.1 h)⟩

/-- If every logical of `t` is a logical of `t'` (on the same namespace
    length), the distance of `t'` is at most that of `t`. -/
theorem dist_le_of_logical_imp {t t' : StabState} (hn : t'.Q.length = t.Q.length)
    (himp : ∀ v, PauliLogical t.Q.length t.vecs v → PauliLogical t'.Q.length t'.vecs v)
    {e e' : ExtNat} (he : PauliDistExt t e) (he' : PauliDistExt t' e') : e' ≤ e := by
  rcases he with ⟨rfl, _⟩ | ⟨d, rfl, ⟨⟨v, hv, hw⟩, _⟩⟩
  · exact le_inf' _
  · rcases he' with ⟨rfl, hno⟩ | ⟨d', rfl, ⟨_, hmin⟩⟩
    · exact absurd (himp v hv) (hno v)
    · have := hmin v (himp v hv)
      rw [hn, hw] at this
      exact this

theorem pauliDistExt_unique {t : StabState} {e e' : ExtNat} (he : PauliDistExt t e)
    (he' : PauliDistExt t e') : e = e' := by
  have h1 := dist_le_of_logical_imp rfl (fun _ h => h) he he'
  have h2 := dist_le_of_logical_imp rfl (fun _ h => h) he' he
  revert h1 h2
  cases e <;> cases e'
  · intro h1 h2
    have a : _ ≤ _ := h1
    have b : _ ≤ _ := h2
    exact congrArg ExtNat.finite (Nat.le_antisymm b a)
  · intro h1 h2; first | exact absurd h1 id | exact absurd h2 id
  · intro h1 h2; first | exact absurd h1 id | exact absurd h2 id
  · intro _ _; rfl

/-! ## `C-SKIP` -/

theorem stabSkip_dist {t : StabState} {e e' : ExtNat} (he : PauliDistExt t e)
    (he' : PauliDistExt t e') : e' = e := pauliDistExt_unique he' he

/-! ## `C-DELETE-CHECK` -/

theorem stabDelete_vecs_sublist (t : StabState) (r : Nat) :
    (stabDeleteState t r).vecs.Sublist t.vecs :=
  (List.filter_sublist : (t.rows.filter (fun row => row.id ≠ r)).Sublist t.rows).map _

/-- The deleted row is a logical of the child. -/
theorem deleted_row_logical (t : StabState) (h : t.WellFormed) (row : PauliRow)
    (hrow : row ∈ t.rows) :
    PauliLogical (stabDeleteState t row.id).Q.length (stabDeleteState t row.id).vecs
      (symVec t.Q row) := by
  refine ⟨length_symVec _ _, ?_, h.2.2 row hrow⟩
  intro g hg
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hg
  exact h.2.1 row hrow r' (List.mem_filter.mp hr').1

/-- **Deletion distance cell.** `d' ≤ d`, and `d' ≤ |g|` for the deleted row
    `g`; in particular the child has a logical. -/
theorem stabDelete_dist {t : StabState} (h : t.WellFormed) {row : PauliRow}
    (hrow : row ∈ t.rows) {e e' : ExtNat} (he : PauliDistExt t e)
    (he' : PauliDistExt (stabDeleteState t row.id) e') :
    e' ≤ e ∧ e' ≤ ExtNat.finite (pauliWeight t.Q.length (symVec t.Q row)) := by
  refine ⟨dist_le_of_logical_imp (t := t) (t' := stabDeleteState t row.id) rfl
    (fun v hv => logical_of_sublist (stabDelete_vecs_sublist t row.id) t.length_vecs hv) he he',
    ?_⟩
  rcases he' with ⟨rfl, hno⟩ | ⟨d', rfl, ⟨_, hmin⟩⟩
  · exact absurd (deleted_row_logical t h row hrow) (hno _)
  · exact hmin _ (deleted_row_logical t h row hrow)

/-- **Deletion interval rule** `[L, U] ↦ [0, min (U, |g|)]` is sound. -/
theorem stabDelete_interval_sound {t : StabState} (h : t.WellFormed) {row : PauliRow}
    (hrow : row ∈ t.rows) {e e' L U : ExtNat} (he : PauliDistExt t e)
    (he' : PauliDistExt (stabDeleteState t row.id) e') (hU : e ≤ U) (_hL : L ≤ e) :
    ExtNat.finite 0 ≤ e' ∧
      e' ≤ ExtNat.min U (ExtNat.finite (pauliWeight t.Q.length (symVec t.Q row))) := by
  obtain ⟨h1, h2⟩ := stabDelete_dist h hrow he he'
  refine ⟨?_, le_min' (le_trans' h1 hU) h2⟩
  cases e'
  · exact Nat.zero_le _
  · trivial

/-! ## `C-ADD-CHECK` -/

/-- **Addition distance cell.** `d ≤ d'`: a logical of the child is a logical
    of the parent. -/
theorem stabAdd_dist {t : StabState} {x z : List Nat} {e e' : ExtNat}
    (he : PauliDistExt t e) (he' : PauliDistExt (stabAddState t x z) e') : e ≤ e' := by
  have hv : (stabAddState t x z).vecs = t.vecs ++ [symVec t.Q (stabAddRow t x z)] :=
    List.map_append ..
  refine dist_le_of_logical_imp (t := stabAddState t x z) (t' := t) rfl (fun v hlog => ?_) he' he
  have hlen : ∀ g ∈ (stabAddState t x z).vecs, g.length = 2 * t.Q.length :=
    fun g hg => (stabAddState t x z).length_vecs g hg
  have hsub : t.vecs.Sublist (stabAddState t x z).vecs := by
    rw [hv]; exact List.sublist_append_left _ _
  exact logical_of_sublist hsub hlen hlog

/-- **Addition interval rule** `[L, U] ↦ [L, ∞]` is sound. -/
theorem stabAdd_interval_sound {t : StabState} {x z : List Nat} {e e' L : ExtNat}
    (he : PauliDistExt t e) (he' : PauliDistExt (stabAddState t x z) e') (hL : L ≤ e) :
    L ≤ e' ∧ e' ≤ ExtNat.inf :=
  ⟨le_trans' hL (stabAdd_dist he he'), le_inf' _⟩

/-! ## `C-DIRECT-SUM` -/

/-- The extension of a vector over `Q₁` by zeros over `Q₂`, in both halves. -/
def extLeft (n₁ n₂ : Nat) (v : List Bool) : List Bool :=
  (v.take n₁ ++ List.replicate n₂ false) ++ (v.drop n₁ ++ List.replicate n₂ false)

/-- The extension of a vector over `Q₂` by zeros over `Q₁`, in both halves. -/
def extRight (n₁ n₂ : Nat) (v : List Bool) : List Bool :=
  (List.replicate n₁ false ++ v.take n₂) ++ (List.replicate n₁ false ++ v.drop n₂)

theorem length_extLeft (n₁ n₂ : Nat) (v : List Bool) (hv : v.length = 2 * n₁) :
    (extLeft n₁ n₂ v).length = 2 * (n₁ + n₂) := by
  unfold extLeft
  simp only [List.length_append, List.length_take, List.length_drop, List.length_replicate, hv]
  omega

theorem length_extRight (n₁ n₂ : Nat) (v : List Bool) (hv : v.length = 2 * n₂) :
    (extRight n₁ n₂ v).length = 2 * (n₁ + n₂) := by
  unfold extRight
  simp only [List.length_append, List.length_take, List.length_drop, List.length_replicate, hv]
  omega

theorem additive_extLeft (n₁ n₂ : Nat) :
    AdditiveMap (2 * n₁) (2 * (n₁ + n₂)) (extLeft n₁ n₂) where
  add := fun a b ha hb => by
    unfold extLeft
    rw [xorVec_take _ a b (by rw [ha, hb]), xorVec_drop _ a b (by rw [ha, hb]),
      xorVec_append _ _ _ _ (by
        simp only [List.length_append, List.length_take, List.length_replicate, ha, hb]),
      xorVec_append _ _ _ _ (by simp only [List.length_take, ha, hb]),
      xorVec_append _ _ _ _ (by simp only [List.length_drop, ha, hb]),
      xorVec_replicate_false_left _ _ List.length_replicate]
  zero := by
    unfold extLeft
    rw [List.take_replicate, List.drop_replicate, List.replicate_append_replicate,
      List.replicate_append_replicate, List.replicate_append_replicate]
    congr 1
    omega
  len := fun a ha => length_extLeft n₁ n₂ a ha

theorem additive_extRight (n₁ n₂ : Nat) :
    AdditiveMap (2 * n₂) (2 * (n₁ + n₂)) (extRight n₁ n₂) where
  add := fun a b ha hb => by
    unfold extRight
    rw [xorVec_take _ a b (by rw [ha, hb]), xorVec_drop _ a b (by rw [ha, hb]),
      xorVec_append _ _ _ _ (by
        simp only [List.length_append, List.length_take, List.length_replicate, ha, hb]),
      xorVec_append _ _ _ _ (by simp only [List.length_replicate]),
      xorVec_append _ _ _ _ (by simp only [List.length_replicate]),
      xorVec_replicate_false_left _ _ List.length_replicate]
  zero := by
    unfold extRight
    rw [List.take_replicate, List.drop_replicate, List.replicate_append_replicate,
      List.replicate_append_replicate, List.replicate_append_replicate]
    congr 1
    omega
  len := fun a ha => length_extRight n₁ n₂ a ha

theorem extLeft_symVec (Q₁ Q₂ : List Nat) (r : PauliRow) (hx : ∀ q ∈ Q₂, q ∉ r.x)
    (hz : ∀ q ∈ Q₂, q ∉ r.z) :
    extLeft Q₁.length Q₂.length (symVec Q₁ r) = symVec (Q₁ ++ Q₂) r := by
  obtain ⟨h1, h2⟩ := parts_zero Q₂ r hx hz
  unfold extLeft
  rw [symVec_eq_parts, symVec_eq_parts, xPart_append, zPart_append, h1, h2,
    List.take_left' (length_xPart Q₁ r), List.drop_left' (length_xPart Q₁ r)]

theorem extRight_symVec (Q₁ Q₂ : List Nat) (r : PauliRow) (hx : ∀ q ∈ Q₁, q ∉ r.x)
    (hz : ∀ q ∈ Q₁, q ∉ r.z) :
    extRight Q₁.length Q₂.length (symVec Q₂ r) = symVec (Q₁ ++ Q₂) r := by
  obtain ⟨h1, h2⟩ := parts_zero Q₁ r hx hz
  unfold extRight
  rw [symVec_eq_parts, symVec_eq_parts, xPart_append, zPart_append, h1, h2,
    List.take_left' (length_xPart Q₂ r), List.drop_left' (length_xPart Q₂ r)]

theorem weight_replicate_false : ∀ n : Nat, weight (List.replicate n false) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, weight_cons, weight_replicate_false n]; rfl

theorem zipWith_or_replicate_left' : ∀ n : Nat,
    List.zipWith (· || ·) (List.replicate n false) (List.replicate n false) =
      List.replicate n false
  | 0 => rfl
  | n + 1 => by
      rw [List.replicate_succ, List.zipWith_cons_cons, zipWith_or_replicate_left' n]; rfl

/-- The four blocks of a vector over `Q₁ ++ Q₂`. -/
theorem eq_blocks (n₁ n₂ : Nat) (v : List Bool) :
    v = ((v.take (n₁ + n₂)).take n₁ ++ (v.take (n₁ + n₂)).drop n₁) ++
      ((v.drop (n₁ + n₂)).take n₁ ++ (v.drop (n₁ + n₂)).drop n₁) := by
  rw [List.take_append_drop, List.take_append_drop, List.take_append_drop]

theorem block_lengths (n₁ n₂ : Nat) (v : List Bool) (hv : v.length = 2 * (n₁ + n₂)) :
    ((v.take (n₁ + n₂)).take n₁).length = n₁ ∧ ((v.take (n₁ + n₂)).drop n₁).length = n₂ ∧
      ((v.drop (n₁ + n₂)).take n₁).length = n₁ ∧ ((v.drop (n₁ + n₂)).drop n₁).length = n₂ := by
  -- `min` is discharged by `Nat.min_eq_left`, not by `omega`, which would
  -- pull `Classical.choice` in here
  have hT : (v.take (n₁ + n₂)).length = n₁ + n₂ := by
    rw [List.length_take, hv]; exact Nat.min_eq_left (by omega)
  have hD : (v.drop (n₁ + n₂)).length = n₁ + n₂ := by
    rw [List.length_drop, hv]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.length_take, hT]; exact Nat.min_eq_left (by omega)
  · rw [List.length_drop, hT]; omega
  · rw [List.length_take, hD]; exact Nat.min_eq_left (by omega)
  · rw [List.length_drop, hD]; omega

/-- A vector over `Q₁ ++ Q₂` is the sum of the extensions of its two
    restrictions. -/
theorem eq_xor_ext (n₁ n₂ : Nat) (v : List Bool) (hv : v.length = 2 * (n₁ + n₂)) :
    v = xorVec (extLeft n₁ n₂ (restrictLeft n₁ n₂ v)) (extRight n₁ n₂ (restrictRight n₁ n₂ v)) := by
  obtain ⟨h1, h2, h3, h4⟩ := block_lengths n₁ n₂ v hv
  unfold extLeft extRight restrictLeft restrictRight
  rw [List.take_left' h1, List.drop_left' h1, List.take_left' h2, List.drop_left' h2,
    xorVec_append _ _ _ _ (by
      simp only [List.length_append, List.length_replicate, h1, h2]),
    xorVec_append _ _ _ _ (by rw [h1, List.length_replicate]),
    xorVec_append _ _ _ _ (by rw [h3, List.length_replicate]),
    xorVec_replicate_false_right _ _ h1, xorVec_replicate_false_left _ _ h2,
    xorVec_replicate_false_right _ _ h3, xorVec_replicate_false_left _ _ h4]
  exact eq_blocks n₁ n₂ v

/-- The form of a vector over `Q₁ ++ Q₂` against a row of the first summand
    is the form of its first restriction against the row over `Q₁`. -/
theorem dotPar_restrictLeft (Q₁ Q₂ : List Nat) (v : List Bool)
    (hv : v.length = 2 * (Q₁.length + Q₂.length)) (r : PauliRow) (hx : ∀ q ∈ Q₂, q ∉ r.x)
    (hz : ∀ q ∈ Q₂, q ∉ r.z) :
    dotPar v (swapHalves (Q₁ ++ Q₂).length (symVec (Q₁ ++ Q₂) r)) =
      dotPar (restrictLeft Q₁.length Q₂.length v) (swapHalves Q₁.length (symVec Q₁ r)) := by
  obtain ⟨h1, h2, h3, _⟩ := block_lengths Q₁.length Q₂.length v hv
  obtain ⟨e1, e2⟩ := parts_zero Q₂ r hx hz
  have lx := length_xPart Q₁ r
  have lz := length_zPart Q₁ r
  rw [symVec_eq_parts, symVec_eq_parts, xPart_append, zPart_append, e1, e2,
    swapHalves_append _ _ _ (by simp only [List.length_append, List.length_replicate, lx]),
    swapHalves_append _ _ _ lx]
  unfold restrictLeft
  conv => lhs; rw [eq_blocks Q₁.length Q₂.length v]
  rw [dotPar_append _ _ _ _ (by simp only [List.length_append, List.length_replicate, h1, h2, lz]),
    dotPar_append _ _ _ _ (by rw [h1, lz]), dotPar_append _ _ _ _ (by rw [h3, lx]),
    dotPar_append _ _ _ _ (by rw [h1, lz]), dotPar_replicate_false, dotPar_replicate_false]
  omega

theorem dotPar_restrictRight (Q₁ Q₂ : List Nat) (v : List Bool)
    (hv : v.length = 2 * (Q₁.length + Q₂.length)) (r : PauliRow) (hx : ∀ q ∈ Q₁, q ∉ r.x)
    (hz : ∀ q ∈ Q₁, q ∉ r.z) :
    dotPar v (swapHalves (Q₁ ++ Q₂).length (symVec (Q₁ ++ Q₂) r)) =
      dotPar (restrictRight Q₁.length Q₂.length v) (swapHalves Q₂.length (symVec Q₂ r)) := by
  obtain ⟨h1, h2, _, h4⟩ := block_lengths Q₁.length Q₂.length v hv
  obtain ⟨e1, e2⟩ := parts_zero Q₁ r hx hz
  have lx := length_xPart Q₂ r
  have lz := length_zPart Q₂ r
  rw [symVec_eq_parts, symVec_eq_parts, xPart_append, zPart_append, e1, e2,
    swapHalves_append _ _ _ (by simp only [List.length_append, List.length_replicate, lx]),
    swapHalves_append _ _ _ lx]
  unfold restrictRight
  conv => lhs; rw [eq_blocks Q₁.length Q₂.length v]
  rw [dotPar_append _ _ _ _ (by simp only [List.length_append, List.length_replicate, h1, h2, lz]),
    dotPar_append _ _ _ _ (by rw [h1, List.length_replicate]),
    dotPar_append _ _ _ _ (by rw [List.length_replicate]; omega),
    dotPar_append _ _ _ _ (by rw [h2, lz]), dotPar_replicate_false, dotPar_replicate_false]
  omega

theorem weight_zipWith_append (a b c d : List Bool) (h : a.length = c.length) :
    weight (List.zipWith (· || ·) (a ++ b) (c ++ d)) =
      weight (List.zipWith (· || ·) a c) + weight (List.zipWith (· || ·) b d) := by
  rw [List.zipWith_append h, weight_append_eq]

/-- The Pauli weight splits over the two restrictions. -/
theorem pauliWeight_restrict (n₁ n₂ : Nat) (v : List Bool) (hv : v.length = 2 * (n₁ + n₂)) :
    pauliWeight (n₁ + n₂) v =
      pauliWeight n₁ (restrictLeft n₁ n₂ v) + pauliWeight n₂ (restrictRight n₁ n₂ v) := by
  obtain ⟨h1, h2, h3, h4⟩ := block_lengths n₁ n₂ v hv
  unfold pauliWeight restrictLeft restrictRight
  rw [List.take_left' h1, List.drop_left' h1, List.take_left' h2, List.drop_left' h2]
  conv => lhs; rw [eq_blocks n₁ n₂ v]
  have hl : (((v.take (n₁ + n₂)).take n₁ ++ (v.take (n₁ + n₂)).drop n₁)).length = n₁ + n₂ := by
    rw [List.length_append, h1, h2]
  rw [List.take_left' hl, List.drop_left' hl, weight_zipWith_append _ _ _ _ (by rw [h1, h3])]

theorem pauliWeight_extLeft (n₁ n₂ : Nat) (u : List Bool) (hu : u.length = 2 * n₁) :
    pauliWeight (n₁ + n₂) (extLeft n₁ n₂ u) = pauliWeight n₁ u := by
  have hl := length_extLeft n₁ n₂ u hu
  rw [pauliWeight_restrict n₁ n₂ _ hl]
  have hrl : restrictLeft n₁ n₂ (extLeft n₁ n₂ u) = u := by
    have ht := length_take_half n₁ u hu
    unfold restrictLeft extLeft
    have hl1 : (u.take n₁ ++ List.replicate n₂ false).length = n₁ + n₂ := by
      rw [List.length_append, ht, List.length_replicate]
    rw [List.take_left' hl1, List.drop_left' hl1, List.take_left' ht,
      List.take_left' (length_drop_half n₁ u hu), List.take_append_drop]
  have hrr : restrictRight n₁ n₂ (extLeft n₁ n₂ u) = List.replicate (2 * n₂) false := by
    have ht := length_take_half n₁ u hu
    unfold restrictRight extLeft
    have hl1 : (u.take n₁ ++ List.replicate n₂ false).length = n₁ + n₂ := by
      rw [List.length_append, ht, List.length_replicate]
    rw [List.take_left' hl1, List.drop_left' hl1, List.drop_left' ht,
      List.drop_left' (length_drop_half n₁ u hu), List.replicate_append_replicate]
    congr 1; omega
  rw [hrl, hrr]
  have : pauliWeight n₂ (List.replicate (2 * n₂) false) = 0 := by
    unfold pauliWeight
    rw [List.take_replicate, List.drop_replicate,
      show min n₂ (2 * n₂) = n₂ by omega, show 2 * n₂ - n₂ = n₂ by omega]
    have e := zipWith_or_replicate_left' n₂
    rw [e]
    exact weight_replicate_false n₂
  omega

theorem restrict_extLeft (n₁ n₂ : Nat) (u : List Bool) (hu : u.length = 2 * n₁) :
    restrictLeft n₁ n₂ (extLeft n₁ n₂ u) = u ∧
      restrictRight n₁ n₂ (extLeft n₁ n₂ u) = List.replicate (2 * n₂) false := by
  have ht := length_take_half n₁ u hu
  have hl1 : (u.take n₁ ++ List.replicate n₂ false).length = n₁ + n₂ := by
    rw [List.length_append, ht, List.length_replicate]
  constructor
  · unfold restrictLeft extLeft
    rw [List.take_left' hl1, List.drop_left' hl1, List.take_left' ht,
      List.take_left' (length_drop_half n₁ u hu), List.take_append_drop]
  · unfold restrictRight extLeft
    rw [List.take_left' hl1, List.drop_left' hl1, List.drop_left' ht,
      List.drop_left' (length_drop_half n₁ u hu), List.replicate_append_replicate]
    congr 1; omega

theorem restrict_extRight (n₁ n₂ : Nat) (u : List Bool) (hu : u.length = 2 * n₂) :
    restrictLeft n₁ n₂ (extRight n₁ n₂ u) = List.replicate (2 * n₁) false ∧
      restrictRight n₁ n₂ (extRight n₁ n₂ u) = u := by
  have ht := length_take_half n₂ u hu
  have hl1 : (List.replicate n₁ false ++ u.take n₂).length = n₁ + n₂ := by
    rw [List.length_append, ht, List.length_replicate]
  have hr : (List.replicate n₁ false).length = n₁ := List.length_replicate
  constructor
  · unfold restrictLeft extRight
    rw [List.take_left' hl1, List.drop_left' hl1, List.take_left' hr, List.take_left' hr,
      List.replicate_append_replicate]
    congr 1; omega
  · unfold restrictRight extRight
    rw [List.take_left' hl1, List.drop_left' hl1, List.drop_left' hr, List.drop_left' hr,
      List.take_append_drop]

theorem pauliWeight_replicate_false (n : Nat) :
    pauliWeight n (List.replicate (2 * n) false) = 0 := by
  unfold pauliWeight
  rw [List.take_replicate, List.drop_replicate,
    show min n (2 * n) = n by omega, show 2 * n - n = n by omega,
    zipWith_or_replicate_left' n]
  exact weight_replicate_false n

theorem pauliWeight_extRight (n₁ n₂ : Nat) (u : List Bool) (hu : u.length = 2 * n₂) :
    pauliWeight (n₁ + n₂) (extRight n₁ n₂ u) = pauliWeight n₂ u := by
  rw [pauliWeight_restrict n₁ n₂ _ (length_extRight n₁ n₂ u hu),
    (restrict_extRight n₁ n₂ u hu).1, (restrict_extRight n₁ n₂ u hu).2,
    pauliWeight_replicate_false, Nat.zero_add]

/-- Executable span test. -/
def inSpanB (N : Nat) (gs : List (List Bool)) (v : List Bool) : Bool :=
  (allBoolLists gs.length).any (fun cs => combineRows N gs cs == v)

theorem inSpanB_iff (N : Nat) (gs : List (List Bool)) (v : List Bool) :
    inSpanB N gs v = true ↔ InSpan N gs v := by
  unfold inSpanB InSpan
  simp only [List.any_eq_true, beq_iff_eq, exact_mem_allBoolLists]

theorem inSpan_map_additive' {N M : Nat} {f : List Bool → List Bool} (hf : AdditiveMap N M f)
    (gs : List (List Bool)) (hgs : ∀ g ∈ gs, g.length = N) {v : List Bool}
    (h : InSpan N gs v) : InSpan M (gs.map f) (f v) := by
  obtain ⟨cs, hlen, hc⟩ := h
  refine ⟨cs, by rw [List.length_map]; exact hlen, ?_⟩
  rw [← hc]
  exact (combineRows_map_additive hf gs cs hgs).symm

/-- The sum of two span members is a span member. -/
theorem inSpan_xor (N : Nat) (gs : List (List Bool)) (hgs : ∀ g ∈ gs, g.length = N)
    {u w : List Bool} (hu : u.length = N) (hw : w.length = N) (h1 : InSpan N gs u)
    (h2 : InSpan N gs w) : InSpan N gs (xorVec u w) := by
  refine inSpan_trans N [u, w] gs ?_ hgs ?_ (by rw [xorVec_length _ _ (by rw [hu, hw]), hu]) ?_
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu
    · rw [List.mem_singleton.mp hx]; exact hw
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · rw [List.mem_singleton.mp hx]; exact h2
  · refine ⟨[true, true], rfl, ?_⟩
    show xorVec u (xorVec w (List.replicate N false)) = _
    rw [xorVec_replicate_false_right N w hw]

theorem length_sumVecs {a b : StabState} (u : List Bool)
    (hu : u ∈ a.vecs.map (extLeft a.Q.length b.Q.length) ++
      b.vecs.map (extRight a.Q.length b.Q.length)) :
    u.length = 2 * (a.Q.length + b.Q.length) := by
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
    exact length_extLeft _ _ g (a.length_vecs g hg)
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
    exact length_extRight _ _ g (b.length_vecs g hg)

/-- The vectors of the direct sum: the extensions of the summands' vectors. -/
theorem directSum_vecs {a b : StabState} (hQ : DisjointList a.Q b.Q) (ha : a.ListWF)
    (hb : b.ListWF) :
    (stabDirectSumState a b).vecs =
      a.vecs.map (extLeft a.Q.length b.Q.length) ++
        b.vecs.map (extRight a.Q.length b.Q.length) := by
  show (a.rows ++ b.rows).map (symVec (a.Q ++ b.Q)) = _
  rw [List.map_append]
  unfold StabState.vecs
  rw [List.map_map, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro r hr
    exact (extLeft_symVec a.Q b.Q r (avoid_of_disjoint hQ ha r hr).1
      (avoid_of_disjoint hQ ha r hr).2).symm
  · apply List.map_congr_left
    intro r hr
    exact (extRight_symVec a.Q b.Q r (avoid_of_disjoint' hQ hb r hr).1
      (avoid_of_disjoint' hQ hb r hr).2).symm

theorem directSum_n (a b : StabState) :
    (stabDirectSumState a b).Q.length = a.Q.length + b.Q.length := List.length_append ..

/-- A logical of the first summand, extended by zeros, is a logical of the
    sum, of the same Pauli weight. -/
theorem lift_left {a b : StabState} (hQ : DisjointList a.Q b.Q) (ha : a.ListWF)
    (hb : b.ListWF) {u : List Bool} (hu : PauliLogical a.Q.length a.vecs u) :
    PauliLogical (stabDirectSumState a b).Q.length (stabDirectSumState a b).vecs
      (extLeft a.Q.length b.Q.length u) ∧
    pauliWeight (stabDirectSumState a b).Q.length (extLeft a.Q.length b.Q.length u) =
      pauliWeight a.Q.length u := by
  have hl := length_extLeft a.Q.length b.Q.length u hu.1
  obtain ⟨hrl, hrr⟩ := restrict_extLeft a.Q.length b.Q.length u hu.1
  rw [directSum_n, directSum_vecs hQ ha hb, pauliWeight_extLeft _ _ _ hu.1]
  refine ⟨⟨hl, ?_, ?_⟩, rfl⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg0
      have av := avoid_of_disjoint hQ ha r hr
      rw [extLeft_symVec a.Q b.Q r av.1 av.2, ← List.length_append,
        dotPar_restrictLeft a.Q b.Q _ hl r av.1 av.2, hrl]
      exact hu.2.1 _ hg0
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg0
      have av := avoid_of_disjoint' hQ hb r hr
      rw [extRight_symVec a.Q b.Q r av.1 av.2, ← List.length_append,
        dotPar_restrictRight a.Q b.Q _ hl r av.1 av.2, hrr, dotPar_comm, dotPar_replicate_false]
  · intro hin
    apply hu.2.2
    have h1 := inSpan_proj_left (additive_restrictLeft a.Q.length b.Q.length) _ _
      (fun u hu => length_sumVecs u (List.mem_append_left _ hu))
      (fun u hu => length_sumVecs u (List.mem_append_right _ hu)) (by
        intro w hw
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
        exact (restrict_extRight _ _ g (b.length_vecs g hg)).1) hin
    rw [hrl, List.map_map] at h1
    have e : ∀ g ∈ a.vecs, (restrictLeft a.Q.length b.Q.length ∘
        extLeft a.Q.length b.Q.length) g = g :=
      fun g hg => (restrict_extLeft _ _ g (a.length_vecs g hg)).1
    rw [List.map_congr_left e, List.map_id'] at h1
    exact h1

theorem lift_right {a b : StabState} (hQ : DisjointList a.Q b.Q) (ha : a.ListWF)
    (hb : b.ListWF) {u : List Bool} (hu : PauliLogical b.Q.length b.vecs u) :
    PauliLogical (stabDirectSumState a b).Q.length (stabDirectSumState a b).vecs
      (extRight a.Q.length b.Q.length u) ∧
    pauliWeight (stabDirectSumState a b).Q.length (extRight a.Q.length b.Q.length u) =
      pauliWeight b.Q.length u := by
  have hl := length_extRight a.Q.length b.Q.length u hu.1
  obtain ⟨hrl, hrr⟩ := restrict_extRight a.Q.length b.Q.length u hu.1
  rw [directSum_n, directSum_vecs hQ ha hb, pauliWeight_extRight _ _ _ hu.1]
  refine ⟨⟨hl, ?_, ?_⟩, rfl⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg0
      have av := avoid_of_disjoint hQ ha r hr
      rw [extLeft_symVec a.Q b.Q r av.1 av.2, ← List.length_append,
        dotPar_restrictLeft a.Q b.Q _ hl r av.1 av.2, hrl, dotPar_comm, dotPar_replicate_false]
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg0
      have av := avoid_of_disjoint' hQ hb r hr
      rw [extRight_symVec a.Q b.Q r av.1 av.2, ← List.length_append,
        dotPar_restrictRight a.Q b.Q _ hl r av.1 av.2, hrr]
      exact hu.2.1 _ hg0
  · intro hin
    apply hu.2.2
    have h1 := inSpan_proj_right (additive_restrictRight a.Q.length b.Q.length) _ _
      (fun u hu => length_sumVecs u (List.mem_append_left _ hu))
      (fun u hu => length_sumVecs u (List.mem_append_right _ hu)) (by
        intro w hw
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
        exact (restrict_extLeft _ _ g (a.length_vecs g hg)).2) hin
    rw [hrr, List.map_map] at h1
    have e : ∀ g ∈ b.vecs, (restrictRight a.Q.length b.Q.length ∘
        extRight a.Q.length b.Q.length) g = g :=
      fun g hg => (restrict_extRight _ _ g (b.length_vecs g hg)).2
    rw [List.map_congr_left e, List.map_id'] at h1
    exact h1

/-- A logical of the sum restricts to a logical of one summand, of no larger
    Pauli weight. -/
theorem split_logical {a b : StabState} (hQ : DisjointList a.Q b.Q) (ha : a.ListWF)
    (hb : b.ListWF) {v : List Bool}
    (hv : PauliLogical (stabDirectSumState a b).Q.length (stabDirectSumState a b).vecs v) :
    (PauliLogical a.Q.length a.vecs (restrictLeft a.Q.length b.Q.length v) ∧
      pauliWeight a.Q.length (restrictLeft a.Q.length b.Q.length v) ≤
        pauliWeight (stabDirectSumState a b).Q.length v) ∨
    (PauliLogical b.Q.length b.vecs (restrictRight a.Q.length b.Q.length v) ∧
      pauliWeight b.Q.length (restrictRight a.Q.length b.Q.length v) ≤
        pauliWeight (stabDirectSumState a b).Q.length v) := by
  rw [directSum_n, directSum_vecs hQ ha hb] at hv
  rw [directSum_n]
  obtain ⟨hl, hc, hs⟩ := hv
  have hw := pauliWeight_restrict a.Q.length b.Q.length v hl
  have hla : (restrictLeft a.Q.length b.Q.length v).length = 2 * a.Q.length :=
    (additive_restrictLeft a.Q.length b.Q.length).len v hl
  have hlb : (restrictRight a.Q.length b.Q.length v).length = 2 * b.Q.length :=
    (additive_restrictRight a.Q.length b.Q.length).len v hl
  have ca : ∀ g ∈ a.vecs, dotPar (restrictLeft a.Q.length b.Q.length v)
      (swapHalves a.Q.length g) % 2 = 0 := by
    intro g hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    have av := avoid_of_disjoint hQ ha r hr
    have := hc _ (List.mem_append_left _ (List.mem_map_of_mem hg))
    rw [extLeft_symVec a.Q b.Q r av.1 av.2, ← List.length_append,
      dotPar_restrictLeft a.Q b.Q _ hl r av.1 av.2] at this
    exact this
  have cb : ∀ g ∈ b.vecs, dotPar (restrictRight a.Q.length b.Q.length v)
      (swapHalves b.Q.length g) % 2 = 0 := by
    intro g hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    have av := avoid_of_disjoint' hQ hb r hr
    have := hc _ (List.mem_append_right _ (List.mem_map_of_mem hg))
    rw [extRight_symVec a.Q b.Q r av.1 av.2, ← List.length_append,
      dotPar_restrictRight a.Q b.Q _ hl r av.1 av.2] at this
    exact this
  have hboth : ¬ (InSpan (2 * a.Q.length) a.vecs (restrictLeft a.Q.length b.Q.length v) ∧
      InSpan (2 * b.Q.length) b.vecs (restrictRight a.Q.length b.Q.length v)) := by
    rintro ⟨h1, h2⟩
    apply hs
    have e1 := inSpan_map_additive' (additive_extLeft a.Q.length b.Q.length) _ a.length_vecs h1
    have e2 := inSpan_map_additive' (additive_extRight a.Q.length b.Q.length) _ b.length_vecs h2
    have hsum : ∀ u ∈ a.vecs.map (extLeft a.Q.length b.Q.length) ++
        b.vecs.map (extRight a.Q.length b.Q.length), u.length = 2 * (a.Q.length + b.Q.length) :=
      fun u hu => length_sumVecs u hu
    have e1' := inSpan_of_sublist _ (List.sublist_append_left _ _) hsum
      (length_extLeft _ _ _ hla) e1
    have e2' := inSpan_of_sublist _ (List.sublist_append_right _ _) hsum
      (length_extRight _ _ _ hlb) e2
    rw [eq_xor_ext a.Q.length b.Q.length v hl]
    exact inSpan_xor _ _ hsum (length_extLeft _ _ _ hla) (length_extRight _ _ _ hlb) e1' e2'
  cases hB : inSpanB (2 * a.Q.length) a.vecs (restrictLeft a.Q.length b.Q.length v) with
  | true =>
      have h1 := (inSpanB_iff _ _ _).mp hB
      right
      exact ⟨⟨hlb, cb, fun h2 => hboth ⟨h1, h2⟩⟩, by omega⟩
  | false =>
      have h1 : ¬ InSpan (2 * a.Q.length) a.vecs (restrictLeft a.Q.length b.Q.length v) :=
        fun h => absurd ((inSpanB_iff _ _ _).mpr h) (by rw [hB]; decide)
      left
      exact ⟨⟨hla, ca, h1⟩, by omega⟩

/-- **Direct-sum distance cell.** `d = min (d₁, d₂)`, in `ExtNat`. -/
theorem stabDirectSum_dist {a b : StabState} (hQ : DisjointList a.Q b.Q) (ha : a.ListWF)
    (hb : b.ListWF) {e₁ e₂ : ExtNat} (h₁ : PauliDistExt a e₁) (h₂ : PauliDistExt b e₂) :
    PauliDistExt (stabDirectSumState a b) (ExtNat.min e₁ e₂) := by
  have split := fun v (hv : PauliLogical _ _ v) => split_logical hQ ha hb hv
  have liftA := fun u (hu : PauliLogical a.Q.length a.vecs u) => lift_left (b := b) hQ ha hb hu
  have liftB := fun u (hu : PauliLogical b.Q.length b.vecs u) => lift_right (a := a) hQ ha hb hu
  rcases h₁ with ⟨rfl, nA⟩ | ⟨dA, rfl, ⟨⟨uA, huA, hwA⟩, mA⟩⟩ <;>
    rcases h₂ with ⟨rfl, nB⟩ | ⟨dB, rfl, ⟨⟨uB, huB, hwB⟩, mB⟩⟩
  · left
    refine ⟨rfl, fun w hw => ?_⟩
    rcases split w hw with ⟨h, _⟩ | ⟨h, _⟩
    · exact nA _ h
    · exact nB _ h
  · right
    refine ⟨dB, rfl, ⟨⟨_, (liftB uB huB).1, by rw [(liftB uB huB).2, hwB]⟩, fun w hw => ?_⟩⟩
    rcases split w hw with ⟨h, _⟩ | ⟨h, hle⟩
    · exact absurd h (nA _)
    · exact Nat.le_trans (mB _ h) hle
  · right
    refine ⟨dA, rfl, ⟨⟨_, (liftA uA huA).1, by rw [(liftA uA huA).2, hwA]⟩, fun w hw => ?_⟩⟩
    rcases split w hw with ⟨h, hle⟩ | ⟨h, _⟩
    · exact Nat.le_trans (mA _ h) hle
    · exact absurd h (nB _)
  · right
    refine ⟨Nat.min dA dB, rfl, ⟨?_, fun w hw => ?_⟩⟩
    · by_cases hle : dA ≤ dB
      · rw [show Nat.min dA dB = dA from Nat.min_eq_left hle]
        exact ⟨_, (liftA uA huA).1, by rw [(liftA uA huA).2, hwA]⟩
      · rw [show Nat.min dA dB = dB from Nat.min_eq_right (by omega)]
        exact ⟨_, (liftB uB huB).1, by rw [(liftB uB huB).2, hwB]⟩
    · rcases split w hw with ⟨h, hle⟩ | ⟨h, hle⟩
      · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (mA _ h) hle)
      · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (mB _ h) hle)

theorem extNat_min_mono {a a' b b' : ExtNat} (ha : a ≤ a') (hb : b ≤ b') :
    ExtNat.min a b ≤ ExtNat.min a' b' :=
  le_min' (le_trans' (ExtNat.min_le_left _ _) ha) (le_trans' (ExtNat.min_le_right _ _) hb)

/-- **Direct-sum interval rule** `[min (L₁, L₂), min (U₁, U₂)]` is sound. -/
theorem stabDirectSum_interval_sound {a b : StabState} (hQ : DisjointList a.Q b.Q)
    (ha : a.ListWF) (hb : b.ListWF) {e₁ e₂ e L₁ U₁ L₂ U₂ : ExtNat}
    (h₁ : PauliDistExt a e₁) (h₂ : PauliDistExt b e₂)
    (he : PauliDistExt (stabDirectSumState a b) e)
    (hL₁ : L₁ ≤ e₁) (hU₁ : e₁ ≤ U₁) (hL₂ : L₂ ≤ e₂) (hU₂ : e₂ ≤ U₂) :
    ExtNat.min L₁ L₂ ≤ e ∧ e ≤ ExtNat.min U₁ U₂ := by
  rw [pauliDistExt_unique he (stabDirectSum_dist hQ ha hb h₁ h₂)]
  exact ⟨extNat_min_mono hL₁ hL₂, extNat_min_mono hU₁ hU₂⟩

/-! ## Weight cells -/

theorem stabDelete_maxWeight_le (t : StabState) (r : Nat) :
    stabMaxWeight (stabDeleteState t r) ≤ stabMaxWeight t :=
  maxOf_le_of_subset _ (fun _ hx => (List.mem_filter.mp hx).1)

theorem stabAdd_maxWeight (t : StabState) (x z : List Nat) :
    stabMaxWeight (stabAddState t x z) =
      max (stabMaxWeight t) (pauliWeight t.Q.length (symVec t.Q (stabAddRow t x z))) := by
  unfold stabMaxWeight
  show maxOf _ (t.rows ++ [stabAddRow t x z]) = _
  rw [maxOf_append]
  show max (maxOf (fun r => pauliWeight t.Q.length (symVec t.Q r)) t.rows)
    (max (pauliWeight t.Q.length (symVec t.Q (stabAddRow t x z))) 0) = _
  rw [Nat.max_zero]

theorem pauliWeight_symVec_append (Q₁ Q₂ : List Nat) (r : PauliRow) :
    pauliWeight (Q₁ ++ Q₂).length (symVec (Q₁ ++ Q₂) r) =
      pauliWeight Q₁.length (symVec Q₁ r) + pauliWeight Q₂.length (symVec Q₂ r) := by
  rw [symVec_eq_parts, symVec_eq_parts, symVec_eq_parts,
    pauliWeight_append _ _ _ (length_xPart _ r), pauliWeight_append _ _ _ (length_xPart _ r),
    pauliWeight_append _ _ _ (length_xPart _ r), xPart_append, zPart_append,
    weight_zipWith_append _ _ _ _ (by rw [length_xPart, length_zPart])]

theorem stabDirectSum_maxWeight {a b : StabState} (hQ : DisjointList a.Q b.Q) (ha : a.ListWF)
    (hb : b.ListWF) :
    stabMaxWeight (stabDirectSumState a b) = max (stabMaxWeight a) (stabMaxWeight b) := by
  unfold stabMaxWeight
  show maxOf _ (a.rows ++ b.rows) = _
  rw [maxOf_append]
  congr 1
  · apply maxOf_congr
    intro r hr
    have av := avoid_of_disjoint hQ ha r hr
    show pauliWeight (a.Q ++ b.Q).length (symVec (a.Q ++ b.Q) r) = _
    rw [pauliWeight_symVec_append, symVec_zero_of_avoid b.Q r av.1 av.2,
      pauliWeight_replicate_false, Nat.add_zero]
  · apply maxOf_congr
    intro r hr
    have av := avoid_of_disjoint' hQ hb r hr
    show pauliWeight (a.Q ++ b.Q).length (symVec (a.Q ++ b.Q) r) = _
    rw [pauliWeight_symVec_append, symVec_zero_of_avoid a.Q r av.1 av.2,
      pauliWeight_replicate_false, Nat.zero_add]

/-! ## `w ≤ w'` under doubling -/

/-- On a well-formed parent every parent row vector is an `X` row of the
    double. -/
theorem double_retains_row (t : StabState) (h : t.WellFormed) (row : PauliRow)
    (hrow : row ∈ t.rows) :
    symVec t.Q row ∈ sectorVecs (symplecticDoubleState t) Sector.X := by
  have horth := naturalOrthogonal_double t.Q.length t.vecs t.length_vecs (t.J1_vecs h.2.1)
  have hlenvs := length_symplecticDoubleVectors t.length_vecs
  have hnat : symVec t.Q row ∈ naturalVecs (symplecticDoubleVectors t.Q.length t.vecs)
      Sector.X := by
    rw [naturalVecs_double]
    exact List.mem_map_of_mem hrow
  have hspan := naturalVecs_inSpan_constructedStateFrom t.used (2 * t.Q.length) _ hlenvs
    Sector.X _ hnat
  have hmem := sectorVecs_constructedStateFrom_mem t.used (2 * t.Q.length) _ hlenvs horth
    Sector.X
  have hlenX : ∀ u ∈ sectorVecs (symplecticDoubleState t) Sector.X,
      u.length = 2 * t.Q.length := by
    intro u hu
    have := length_sectorVecs _ Sector.X u hu
    rwa [symplecticDoubleState_n] at this
  by_cases hin : symVec t.Q row ∈ sectorVecs (symplecticDoubleState t) Sector.X
  · exact hin
  · exfalso
    apply h.2.2 row hrow
    refine inSpan_trans _ _ _ hlenX (length_vecs_of _ _) ?_ (length_symVec _ _) hspan
    intro u hu
    have hu' : u ∈ naturalVecs (symplecticDoubleVectors t.Q.length t.vecs) Sector.X :=
      hmem u hu
    rw [naturalVecs_double] at hu'
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hu'
    apply inSpan_of_mem _ _ _ (length_vecs_of _ _)
    apply List.mem_map_of_mem
    refine List.mem_filter.mpr ⟨hr', decide_eq_true ?_⟩
    intro hid
    have := SymplecticHalving.inj_of_nodup_map PauliRow.id t.rows h.1.2.1 r' hr' row hrow hid
    subst this
    exact hin hu

/-- **Doubling weight cell, lower bound** `w ≤ w'`. -/
theorem symplecticDouble_maxWeight_ge (t : StabState) (h : t.WellFormed) :
    stabMaxWeight t ≤ maxWeight (symplecticDoubleState t) := by
  have hwf := wf_symplecticDoubleState t h.2.1
  unfold stabMaxWeight
  rw [maxOf_le_iff]
  intro row hrow
  obtain ⟨r, hr, hrv⟩ := List.mem_map.mp (double_retains_row t h row hrow)
  have hrmem : r ∈ (symplecticDoubleState t).rows := (List.mem_filter.mp hr).1
  have hlen := length_symVec t.Q row
  refine Nat.le_trans (pauliWeight_le_weight _ _ hlen).1 ?_
  rw [← hrv, weight_rowVector _ _ hwf.1
    (by simpa using List.all_eq_true.mp hwf.2.2.2.2.1 r hrmem)
    (supports_subset_of_wf hwf r hrmem)]
  unfold maxWeight dispMax
  exact le_maxOf (fun r : Row => r.support.length) hrmem

end StabilizerCells

end CodeCalculus
