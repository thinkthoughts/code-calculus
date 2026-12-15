import CodeCalculus.StabilizerKernel

/-!
# Items E2 and E4 of the embedding relation `ι` (line `stdStab-1`)

The embedding relation `ι` of `spec/VERSIONING.md` §4.3 is `embedCSS`
(`StabilizerSort.lean`): an `X` row with support `s` becomes the Pauli pair
`(s, ∅)` and a `Z` row the pair `(∅, s)`. `StabilizerSort.lean` mechanizes
E0, E1, E3, E5 and E6. This module mechanizes the two items that were hand
only (`spec/OPERATIONAL_SEMANTICS.md` §4.83 (7), §4.92 (6)–(7)):

* **E2** `j2_embedCSS_iff`: `J2 (ι C) ↔ I2 C`, on a state with repeat-free
  identifiers. An image vector of an `X` row lies in the first summand and one
  of a `Z` row in the second; projecting a dependency onto a summand
  (`projS`) gives a dependency within one sector, and including a
  within-sector dependency into its summand (`injS`) gives one among image
  vectors.
* **E4** `embedCSS_pauliDist`: the Pauli distance of `ι C` is
  `min (d_X C) (d_Z C)` in `ExtNat` (`+∞` when neither sector has a logical).
  The Pauli logicals of `ι C` are the pairs `(a | b)` with `a` orthogonal to
  the `Z` rows, `b` orthogonal to the `X` rows, and `a` outside the `X` span or
  `b` outside the `Z` span (`embed_pauliLogical_iff`); a logical `(a | b)` has
  Pauli weight at least that of whichever part is a CSS logical, and an
  `X`-logical `a` (or `Z`-logical `b`) gives the Pauli logical `(a | 0)`
  (or `(0 | b)`) of the same weight.

No `sorry`, no axiom.
-/

namespace CodeCalculus

open Symplectic

namespace StabilizerEmbedding

open StabilizerKernel

/-! ## Inclusion into and projection onto a summand -/

/-- The inclusion of a vector of length `n` into the `σ` summand of a vector of
    length `2 n`: the `X` summand is the first half, the `Z` summand the
    second. -/
def injS (n : Nat) : Sector → List Bool → List Bool
  | Sector.X, v => v ++ List.replicate n false
  | Sector.Z, v => List.replicate n false ++ v

/-- The projection of a vector of length `2 n` onto its `σ` summand. -/
def projS (n : Nat) : Sector → List Bool → List Bool
  | Sector.X, v => v.take n
  | Sector.Z, v => v.drop n

theorem additive_injS (n : Nat) (σ : Sector) : AdditiveMap n (2 * n) (injS n σ) := by
  cases σ
  · exact ⟨fun a b ha hb => by
        show xorVec a b ++ List.replicate n false =
          xorVec (a ++ List.replicate n false) (b ++ List.replicate n false)
        rw [xorVec_append _ _ _ _ (by rw [ha, hb]),
          xorVec_replicate_false_left n _ List.length_replicate],
      by show List.replicate n false ++ List.replicate n false = _
         rw [List.replicate_append_replicate]; congr 1; omega,
      fun a ha => by
        show (a ++ List.replicate n false).length = _
        rw [List.length_append, List.length_replicate, ha]; omega⟩
  · exact ⟨fun a b ha hb => by
        show List.replicate n false ++ xorVec a b =
          xorVec (List.replicate n false ++ a) (List.replicate n false ++ b)
        rw [xorVec_append _ _ _ _ (by rw [List.length_replicate]),
          xorVec_replicate_false_left n _ List.length_replicate],
      by show List.replicate n false ++ List.replicate n false = _
         rw [List.replicate_append_replicate]; congr 1; omega,
      fun a ha => by
        show (List.replicate n false ++ a).length = _
        rw [List.length_append, List.length_replicate, ha]; omega⟩

theorem additive_projS (n : Nat) (σ : Sector) : AdditiveMap (2 * n) n (projS n σ) := by
  cases σ
  · exact ⟨fun a b ha hb => xorVec_take n a b (by rw [ha, hb]),
      by show (List.replicate (2 * n) false).take n = _
         rw [List.take_replicate]; congr 1; omega,
      fun a ha => length_take_half n a ha⟩
  · exact ⟨fun a b ha hb => xorVec_drop n a b (by rw [ha, hb]),
      by show (List.replicate (2 * n) false).drop n = _
         rw [List.drop_replicate]; congr 1; omega,
      fun a ha => length_drop_half n a ha⟩

theorem projS_injS_same (n : Nat) (σ : Sector) (v : List Bool) (hv : v.length = n) :
    projS n σ (injS n σ v) = v := by
  cases σ
  · show (v ++ List.replicate n false).take n = v
    rw [← hv, List.take_left]
  · show (List.replicate n false ++ v).drop n = v
    have h := List.drop_left (l₁ := List.replicate n false) (l₂ := v)
    rw [List.length_replicate] at h
    exact h

theorem projS_injS_other (n : Nat) (σ τ : Sector) (v : List Bool) (hv : v.length = n)
    (h : σ ≠ τ) : projS n σ (injS n τ v) = List.replicate n false := by
  cases σ <;> cases τ
  · exact absurd rfl h
  · show (List.replicate n false ++ v).take n = _
    have e := List.take_left (l₁ := List.replicate n false) (l₂ := v)
    rw [List.length_replicate] at e
    exact e
  · show (v ++ List.replicate n false).drop n = _
    rw [← hv, List.drop_left, hv]
  · exact absurd rfl h

theorem length_injS (n : Nat) (σ : Sector) (v : List Bool) (hv : v.length = n) :
    (injS n σ v).length = 2 * n := (additive_injS n σ).len v hv

/-- The image vector of a row is its row vector included into its sector's
    summand. -/
theorem symVec_embedRow_injS (Q : List Nat) (r : Row) :
    symVec Q (embedRow r) = injS Q.length r.sector (rowVector Q r) := by
  rw [symVec_embedRow]
  obtain ⟨_, σ, _⟩ := r
  cases σ <;> rfl

theorem embedRow_id (r : Row) : (embedRow r).id = r.id := by
  obtain ⟨_, σ, _⟩ := r
  cases σ <;> rfl

/-- Span membership is carried by an additive map. -/
theorem inSpan_map_additive {N M : Nat} {f : List Bool → List Bool} (hf : AdditiveMap N M f)
    (gs : List (List Bool)) (hgs : ∀ g ∈ gs, g.length = N) {v : List Bool}
    (h : InSpan N gs v) : InSpan M (gs.map f) (f v) := by
  obtain ⟨cs, hlen, hc⟩ := h
  refine ⟨cs, by rw [List.length_map]; exact hlen, ?_⟩
  rw [← hc]
  exact (combineRows_map_additive hf gs cs hgs).symm

/-- The image vectors of a list of rows. -/
theorem vecs_embed (Q : List Nat) (rows : List Row) :
    (rows.map embedRow).map (symVec Q) = rows.map (fun r => injS Q.length r.sector (rowVector Q r)) := by
  rw [List.map_map]
  exact List.map_congr_left (fun r _ => symVec_embedRow_injS Q r)

theorem length_image (Q : List Nat) (rows : List Row) :
    ∀ u ∈ rows.map (fun r => injS Q.length r.sector (rowVector Q r)), u.length = 2 * Q.length := by
  intro u hu
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hu
  exact length_injS _ _ _ (rowVector_length Q r)

theorem length_rowVecs (Q : List Nat) (rows : List Row) :
    ∀ u ∈ rows.map (rowVector Q), u.length = Q.length := by
  intro u hu
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hu
  exact rowVector_length Q r

/-- **The splitting lemma.** The image of `v` in the `σ` summand is in the span
    of the image vectors of `rows` iff `v` is in the span of the row vectors of
    the `σ` rows. -/
theorem inSpan_image_iff (Q : List Nat) (rows : List Row) (σ : Sector) (v : List Bool)
    (hv : v.length = Q.length) :
    InSpan (2 * Q.length) (rows.map (fun r => injS Q.length r.sector (rowVector Q r)))
        (injS Q.length σ v) ↔
      InSpan Q.length ((rows.filter (fun r => r.sector = σ)).map (rowVector Q)) v := by
  have hP := length_rowVecs Q (rows.filter (fun r => r.sector = σ))
  constructor
  · intro h
    have h1 := inSpan_map_additive (additive_projS Q.length σ) _ (length_image Q rows) h
    rw [projS_injS_same _ _ _ hv] at h1
    refine inSpan_trans _ _ _ ?_ hP ?_ hv h1
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      exact (additive_projS Q.length σ).len w (length_image Q rows w hw)
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
      by_cases hs : r.sector = σ
      · rw [hs, projS_injS_same _ _ _ (rowVector_length Q r)]
        exact inSpan_of_mem _ _ _ hP
          (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, decide_eq_true hs⟩))
      · rw [projS_injS_other _ _ _ _ (rowVector_length Q r) (Ne.symm hs)]
        exact zero_inSpan _ _
  · intro h
    have h1 := inSpan_map_additive (additive_injS Q.length σ) _ hP h
    refine inSpan_trans _ _ _ ?_ (length_image Q rows) ?_
      (length_injS _ _ _ hv) h1
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      exact length_injS _ _ _ (hP w hw)
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
      have hr' := List.mem_filter.mp hr
      have hs : r.sector = σ := of_decide_eq_true hr'.2
      apply inSpan_of_mem _ _ _ (length_image Q rows)
      rw [← hs]
      exact List.mem_map_of_mem (f := fun r => injS Q.length r.sector (rowVector Q r)) hr'.1

/-! ## E2 -/

/-- **E2.** On a state with repeat-free identifiers, the embedding satisfies
    J2 exactly when the CSS state satisfies I2. -/
theorem j2_embedCSS_iff (s : CodeState) (hids : (s.rows.map Row.id).Nodup) :
    StabState.J2 (embedCSS s) ↔ I2 s := by
  have key : ∀ r ∈ s.rows,
      InSpan (2 * s.Q.length)
          (((s.rows.map embedRow).filter (fun r' => r'.id ≠ (embedRow r).id)).map (symVec s.Q))
          (symVec s.Q (embedRow r)) ↔
        inSpanRows s.Q (s.rows.filter (fun r' => r'.sector = r.sector ∧ r'.id ≠ r.id))
          (rowVector s.Q r) := by
    intro r _
    have e1 : (s.rows.map embedRow).filter (fun r' => r'.id ≠ (embedRow r).id) =
        (s.rows.filter (fun r' => r'.id ≠ r.id)).map embedRow := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro x _
      simp only [Function.comp_def, embedRow_id]
    rw [e1, vecs_embed, symVec_embedRow_injS,
      inSpan_image_iff s.Q _ r.sector _ (rowVector_length s.Q r), List.filter_filter]
    have e2 : (s.rows.filter (fun x => decide (x.sector = r.sector) && decide (x.id ≠ r.id))) =
        s.rows.filter (fun r' => r'.sector = r.sector ∧ r'.id ≠ r.id) := by
      apply List.filter_congr
      intro x _
      by_cases h1 : x.sector = r.sector <;> by_cases h2 : x.id = r.id <;> simp [h1, h2]
    rw [e2]
    unfold inSpanRows InSpan
    simp only [List.length_map]
  constructor
  · intro h r hr
    rw [independentGenerator_iff s hids r hr, ← key r hr]
    exact h (embedRow r) (List.mem_map_of_mem hr)
  · intro h r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    show ¬ InSpan (2 * s.Q.length)
      (((s.rows.map embedRow).filter (fun r' => r'.id ≠ (embedRow r).id)).map (symVec s.Q))
      (symVec s.Q (embedRow r))
    rw [key r hr, ← independentGenerator_iff s hids r hr]
    exact h r hr

/-! ## E4 -/

theorem swapHalves_injX (n : Nat) (v : List Bool) (hv : v.length = n) :
    swapHalves n (injS n Sector.X v) = injS n Sector.Z v := by
  show swapHalves n (v ++ List.replicate n false) = List.replicate n false ++ v
  exact swapHalves_append n v _ hv

theorem swapHalves_injZ (n : Nat) (v : List Bool) :
    swapHalves n (injS n Sector.Z v) = injS n Sector.X v := by
  show swapHalves n (List.replicate n false ++ v) = v ++ List.replicate n false
  exact swapHalves_append n _ v List.length_replicate

/-- The form of `w` against an image row reads one half of `w`. -/
theorem dotPar_swap_image (n : Nat) (w v : List Bool) (hw : w.length = 2 * n)
    (hv : v.length = n) (σ : Sector) :
    dotPar w (swapHalves n (injS n σ v)) = dotPar (projS n (oppositeSector σ) w) v := by
  have ht := length_take_half n w hw
  conv => lhs; rw [eq_take_append_drop_halves n w]
  cases σ
  · rw [swapHalves_injX n v hv]
    show dotPar (w.take n ++ w.drop n) (List.replicate n false ++ v) = dotPar (w.drop n) v
    rw [dotPar_append _ _ _ _ (by rw [ht, List.length_replicate]), dotPar_replicate_false,
      Nat.zero_add]
  · rw [swapHalves_injZ n v]
    show dotPar (w.take n ++ w.drop n) (v ++ List.replicate n false) = dotPar (w.take n) v
    rw [dotPar_append _ _ _ _ (by rw [ht, hv]), dotPar_replicate_false, Nat.add_zero]

/-- `w = (a | b)` is `injS X a ⊕ injS Z b`. -/
theorem eq_xor_inj (n : Nat) (w : List Bool) (hw : w.length = 2 * n) :
    w = xorVec (injS n Sector.X (w.take n)) (injS n Sector.Z (w.drop n)) := by
  show w = xorVec (w.take n ++ List.replicate n false) (List.replicate n false ++ w.drop n)
  rw [xorVec_append _ _ _ _ (by rw [length_take_half n w hw, List.length_replicate]),
    xorVec_replicate_false_right n _ (length_take_half n w hw),
    xorVec_replicate_false_left n _ (length_drop_half n w hw), List.take_append_drop]

/-- The image span: `(a | b)` is in it iff `a` is in the `X` span and `b` in
    the `Z` span. -/
theorem inSpan_image_split (Q : List Nat) (rows : List Row) (w : List Bool)
    (hw : w.length = 2 * Q.length) :
    InSpan (2 * Q.length) (rows.map (fun r => injS Q.length r.sector (rowVector Q r))) w ↔
      InSpan Q.length ((rows.filter (fun r => r.sector = Sector.X)).map (rowVector Q))
          (w.take Q.length) ∧
        InSpan Q.length ((rows.filter (fun r => r.sector = Sector.Z)).map (rowVector Q))
          (w.drop Q.length) := by
  have hI := length_image Q rows
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h2 := inSpan_map_additive (additive_projS Q.length Sector.X) _ hI h
      refine inSpan_trans _ _ _ ?_ (length_rowVecs Q _) ?_ (length_take_half _ w hw) h2
      · intro u hu
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
        exact (additive_projS Q.length Sector.X).len x (hI x hx)
      · intro u hu
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        by_cases hs : r.sector = Sector.X
        · rw [hs, projS_injS_same _ _ _ (rowVector_length Q r)]
          exact inSpan_of_mem _ _ _ (length_rowVecs Q _)
            (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, decide_eq_true hs⟩))
        · rw [projS_injS_other _ _ _ _ (rowVector_length Q r) (Ne.symm hs)]
          exact zero_inSpan _ _
    · have h2 := inSpan_map_additive (additive_projS Q.length Sector.Z) _ hI h
      refine inSpan_trans _ _ _ ?_ (length_rowVecs Q _) ?_ (length_drop_half _ w hw) h2
      · intro u hu
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
        exact (additive_projS Q.length Sector.Z).len x (hI x hx)
      · intro u hu
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        by_cases hs : r.sector = Sector.Z
        · rw [hs, projS_injS_same _ _ _ (rowVector_length Q r)]
          exact inSpan_of_mem _ _ _ (length_rowVecs Q _)
            (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, decide_eq_true hs⟩))
        · rw [projS_injS_other _ _ _ _ (rowVector_length Q r) (Ne.symm hs)]
          exact zero_inSpan _ _
  · rintro ⟨ha, hb⟩
    have ha' := (inSpan_image_iff Q rows Sector.X _ (length_take_half _ w hw)).mpr ha
    have hb' := (inSpan_image_iff Q rows Sector.Z _ (length_drop_half _ w hw)).mpr hb
    refine inSpan_trans _ [injS Q.length Sector.X (w.take Q.length),
      injS Q.length Sector.Z (w.drop Q.length)] _ ?_ hI ?_ hw ?_
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact length_injS _ _ _ (length_take_half _ w hw)
      · rw [List.mem_singleton.mp hu]
        exact length_injS _ _ _ (length_drop_half _ w hw)
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ha'
      · rw [List.mem_singleton.mp hu]; exact hb'
    · refine ⟨[true, true], rfl, ?_⟩
      show xorVec _ (xorVec _ (List.replicate (2 * Q.length) false)) = w
      rw [xorVec_replicate_false_right _ _ (length_injS _ _ _ (length_drop_half _ w hw))]
      exact (eq_xor_inj Q.length w hw).symm

/-- **The Pauli logicals of `ι C`.** Writing `w = (a | b)`, `w` is a logical of
    the embedding iff `a` has even overlap with every `Z` row, `b` with every
    `X` row, and `a` is outside the `X` span or `b` outside the `Z` span. -/
theorem embed_pauliLogical_iff (s : CodeState) (w : List Bool) :
    PauliLogical s.Q.length (embedCSS s).vecs w ↔
      w.length = 2 * s.Q.length ∧
      (∀ z ∈ sectorVecs s Sector.Z, dotPar (w.take s.Q.length) z % 2 = 0) ∧
      (∀ x ∈ sectorVecs s Sector.X, dotPar (w.drop s.Q.length) x % 2 = 0) ∧
      ¬ (InSpan s.Q.length (sectorVecs s Sector.X) (w.take s.Q.length) ∧
        InSpan s.Q.length (sectorVecs s Sector.Z) (w.drop s.Q.length)) := by
  have hv : (embedCSS s).vecs =
      s.rows.map (fun r => injS s.Q.length r.sector (rowVector s.Q r)) :=
    vecs_embed s.Q s.rows
  unfold PauliLogical
  rw [hv]
  constructor
  · rintro ⟨hw, hc, hs⟩
    refine ⟨hw, ?_, ?_, fun h => hs ((inSpan_image_split s.Q s.rows w hw).mpr h)⟩
    · intro z hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      have hr' := List.mem_filter.mp hr
      have := hc _ (List.mem_map_of_mem (f := fun r => injS s.Q.length r.sector
        (rowVector s.Q r)) hr'.1)
      rw [dotPar_swap_image _ _ _ hw (rowVector_length s.Q r), of_decide_eq_true hr'.2] at this
      exact this
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      have hr' := List.mem_filter.mp hr
      have := hc _ (List.mem_map_of_mem (f := fun r => injS s.Q.length r.sector
        (rowVector s.Q r)) hr'.1)
      rw [dotPar_swap_image _ _ _ hw (rowVector_length s.Q r), of_decide_eq_true hr'.2] at this
      exact this
  · rintro ⟨hw, hz, hx, hs⟩
    refine ⟨hw, ?_, fun h => hs ((inSpan_image_split s.Q s.rows w hw).mp h)⟩
    intro g hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    rw [dotPar_swap_image _ _ _ hw (rowVector_length s.Q r)]
    cases hσ : r.sector
    · exact hx _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, decide_eq_true hσ⟩))
    · exact hz _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, decide_eq_true hσ⟩))

theorem weight_le_zipWith_or_left : ∀ (a b : List Bool), a.length = b.length →
    weight a ≤ weight (List.zipWith (· || ·) a b)
  | [], [], _ => Nat.le_refl _
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: a, y :: b, h => by
      have ih := weight_le_zipWith_or_left a b (Nat.succ.inj h)
      rw [List.zipWith_cons_cons, weight_cons, weight_cons]
      have hb : ∀ x y : Bool, (if x = true then 1 else 0) ≤ (if (x || y) = true then 1 else 0) := by
        decide
      have := hb x y
      omega

theorem weight_le_zipWith_or_right : ∀ (a b : List Bool), a.length = b.length →
    weight b ≤ weight (List.zipWith (· || ·) a b)
  | [], [], _ => Nat.le_refl _
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: a, y :: b, h => by
      have ih := weight_le_zipWith_or_right a b (Nat.succ.inj h)
      rw [List.zipWith_cons_cons, weight_cons, weight_cons]
      have hb : ∀ x y : Bool, (if y = true then 1 else 0) ≤ (if (x || y) = true then 1 else 0) := by
        decide
      have := hb x y
      omega

theorem zipWith_or_replicate_right : ∀ (a : List Bool),
    List.zipWith (· || ·) a (List.replicate a.length false) = a
  | [] => rfl
  | x :: a => by
      rw [List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
        zipWith_or_replicate_right a, Bool.or_false]

theorem zipWith_or_replicate_left : ∀ (b : List Bool),
    List.zipWith (· || ·) (List.replicate b.length false) b = b
  | [] => rfl
  | y :: b => by
      rw [List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
        zipWith_or_replicate_left b, Bool.false_or]

theorem pauliWeight_ge_take (n : Nat) (w : List Bool) (hw : w.length = 2 * n) :
    weight (w.take n) ≤ pauliWeight n w :=
  weight_le_zipWith_or_left _ _ (by rw [length_take_half n w hw, length_drop_half n w hw])

theorem pauliWeight_ge_drop (n : Nat) (w : List Bool) (hw : w.length = 2 * n) :
    weight (w.drop n) ≤ pauliWeight n w :=
  weight_le_zipWith_or_right _ _ (by rw [length_take_half n w hw, length_drop_half n w hw])

theorem pauliWeight_injX (n : Nat) (a : List Bool) (ha : a.length = n) :
    pauliWeight n (injS n Sector.X a) = weight a := by
  show pauliWeight n (a ++ List.replicate n false) = _
  rw [pauliWeight_append n _ _ ha, ← ha, zipWith_or_replicate_right]

theorem pauliWeight_injZ (n : Nat) (b : List Bool) (hb : b.length = n) :
    pauliWeight n (injS n Sector.Z b) = weight b := by
  show pauliWeight n (List.replicate n false ++ b) = _
  rw [pauliWeight_append n _ _ List.length_replicate, ← hb, zipWith_or_replicate_left]

/-- Span membership over a sector's row vectors is `inSpanRows`. -/
theorem inSpan_sectorVecs_iff (s : CodeState) (σ : Sector) (v : List Bool) :
    InSpan s.Q.length (sectorVecs s σ) v ↔ inSpanRows s.Q (sectorRows s σ) v := by
  unfold InSpan inSpanRows sectorVecs
  simp only [List.length_map]

/-- A sector distance read in `ExtNat`: `+∞` when there is no logical. -/
def CssDistExt (P : List Bool → Prop) (e : ExtNat) : Prop :=
  (e = ExtNat.inf ∧ ∀ v, ¬ P v) ∨ (∃ d, e = ExtNat.finite d ∧ IsMinWeight P weight d)

theorem cssDistExt_exactDistance (s : CodeState) (σ : Sector) :
    CssDistExt (CssLogical s.Q.length (sectorVecs s σ) (sectorVecs s (oppositeSector σ)))
      (ExtNat.ofOption (exactDistance? σ s)) := by
  cases h : exactDistance? σ s with
  | none => exact Or.inl ⟨rfl, (exactDistance?_eq_none_iff_noLogical s σ).mp h⟩
  | some d => exact Or.inr ⟨d, rfl, exactDistance?_isMinWeight h⟩

/-- **E4.** The Pauli distance of `ι C` is `min (d_X C) (d_Z C)`, read in
    `ExtNat` with `+∞` for a sector without logicals. -/
theorem embedCSS_pauliDist (s : CodeState) :
    PauliDistExt (embedCSS s)
      (ExtNat.min (ExtNat.ofOption (exactDistance? Sector.X s))
        (ExtNat.ofOption (exactDistance? Sector.Z s))) := by
  have hX := cssDistExt_exactDistance s Sector.X
  have hZ := cssDistExt_exactDistance s Sector.Z
  simp only [oppositeSector] at hX hZ
  generalize ExtNat.ofOption (exactDistance? Sector.X s) = eX at hX ⊢
  generalize ExtNat.ofOption (exactDistance? Sector.Z s) = eZ at hZ ⊢
  have hn : (embedCSS s).Q.length = s.Q.length := rfl
  -- every Pauli logical has an `X`-logical or a `Z`-logical part of no larger weight
  have split : ∀ w, PauliLogical (embedCSS s).Q.length (embedCSS s).vecs w →
      (CssLogical s.Q.length (sectorVecs s Sector.X) (sectorVecs s Sector.Z) (w.take s.Q.length) ∧
        weight (w.take s.Q.length) ≤ pauliWeight s.Q.length w) ∨
      (CssLogical s.Q.length (sectorVecs s Sector.Z) (sectorVecs s Sector.X) (w.drop s.Q.length) ∧
        weight (w.drop s.Q.length) ≤ pauliWeight s.Q.length w) := by
    intro w hw
    rw [hn] at hw
    obtain ⟨hl, hz, hx, hs⟩ := (embed_pauliLogical_iff s w).mp hw
    -- decided through `inSpanRowsBool`, so no classical case split
    cases hb : inSpanRowsBool s.Q (sectorRows s Sector.X) (w.take s.Q.length) with
    | true =>
        have ha := (inSpan_sectorVecs_iff s Sector.X _).mpr
          ((exact_inSpanRowsBool_iff _ _ _).mp hb)
        right
        exact ⟨⟨length_drop_half _ w hl, hx, fun hb' => hs ⟨ha, hb'⟩⟩, pauliWeight_ge_drop _ w hl⟩
    | false =>
        have ha : ¬ InSpan s.Q.length (sectorVecs s Sector.X) (w.take s.Q.length) := fun h =>
          absurd ((exact_inSpanRowsBool_iff _ _ _).mpr ((inSpan_sectorVecs_iff s Sector.X _).mp h))
            (by rw [hb]; decide)
        left
        exact ⟨⟨length_take_half _ w hl, hz, ha⟩, pauliWeight_ge_take _ w hl⟩
  -- an `X`-logical `a` gives the Pauli logical `(a | 0)` of the same weight
  have liftX : ∀ a, CssLogical s.Q.length (sectorVecs s Sector.X) (sectorVecs s Sector.Z) a →
      PauliLogical (embedCSS s).Q.length (embedCSS s).vecs (injS s.Q.length Sector.X a) ∧
        pauliWeight (embedCSS s).Q.length (injS s.Q.length Sector.X a) = weight a := by
    intro a ⟨hl, hz, hs⟩
    have hl2 := length_injS _ Sector.X a hl
    rw [hn]
    refine ⟨(embed_pauliLogical_iff s _).mpr ⟨hl2, ?_, ?_, ?_⟩, pauliWeight_injX _ a hl⟩
    · show ∀ z ∈ _, dotPar (projS s.Q.length Sector.X (injS s.Q.length Sector.X a)) z % 2 = 0
      rw [projS_injS_same _ _ _ hl]; exact hz
    · show ∀ x ∈ _, dotPar (projS s.Q.length Sector.Z (injS s.Q.length Sector.X a)) x % 2 = 0
      rw [projS_injS_other _ _ _ _ hl (by decide)]
      intro x _
      rw [dotPar_comm, dotPar_replicate_false]
    · rintro ⟨h1, _⟩
      apply hs
      have e : projS s.Q.length Sector.X (injS s.Q.length Sector.X a) = a :=
        projS_injS_same _ _ _ hl
      exact e ▸ h1
  have liftZ : ∀ b, CssLogical s.Q.length (sectorVecs s Sector.Z) (sectorVecs s Sector.X) b →
      PauliLogical (embedCSS s).Q.length (embedCSS s).vecs (injS s.Q.length Sector.Z b) ∧
        pauliWeight (embedCSS s).Q.length (injS s.Q.length Sector.Z b) = weight b := by
    intro b ⟨hl, hx, hs⟩
    have hl2 := length_injS _ Sector.Z b hl
    rw [hn]
    refine ⟨(embed_pauliLogical_iff s _).mpr ⟨hl2, ?_, ?_, ?_⟩, pauliWeight_injZ _ b hl⟩
    · show ∀ z ∈ _, dotPar (projS s.Q.length Sector.X (injS s.Q.length Sector.Z b)) z % 2 = 0
      rw [projS_injS_other _ _ _ _ hl (by decide)]
      intro z _
      rw [dotPar_comm, dotPar_replicate_false]
    · show ∀ x ∈ _, dotPar (projS s.Q.length Sector.Z (injS s.Q.length Sector.Z b)) x % 2 = 0
      rw [projS_injS_same _ _ _ hl]; exact hx
    · rintro ⟨_, h2⟩
      apply hs
      have e : projS s.Q.length Sector.Z (injS s.Q.length Sector.Z b) = b :=
        projS_injS_same _ _ _ hl
      exact e ▸ h2
  rcases hX with ⟨rfl, nX⟩ | ⟨dX, rfl, ⟨⟨aX, haX, hwX⟩, mX⟩⟩ <;>
    rcases hZ with ⟨rfl, nZ⟩ | ⟨dZ, rfl, ⟨⟨aZ, haZ, hwZ⟩, mZ⟩⟩
  · left
    refine ⟨rfl, fun w hw => ?_⟩
    rcases split w hw with ⟨h, _⟩ | ⟨h, _⟩
    · exact nX _ h
    · exact nZ _ h
  · right
    refine ⟨dZ, rfl, ⟨⟨_, (liftZ aZ haZ).1, by rw [(liftZ aZ haZ).2, hwZ]⟩, fun w hw => ?_⟩⟩
    rcases split w hw with ⟨h, _⟩ | ⟨h, hle⟩
    · exact absurd h (nX _)
    · exact Nat.le_trans (mZ _ h) hle
  · right
    refine ⟨dX, rfl, ⟨⟨_, (liftX aX haX).1, by rw [(liftX aX haX).2, hwX]⟩, fun w hw => ?_⟩⟩
    rcases split w hw with ⟨h, hle⟩ | ⟨h, _⟩
    · exact Nat.le_trans (mX _ h) hle
    · exact absurd h (nZ _)
  · right
    refine ⟨Nat.min dX dZ, rfl, ⟨?_, fun w hw => ?_⟩⟩
    · by_cases hle : dX ≤ dZ
      · rw [show Nat.min dX dZ = dX from Nat.min_eq_left hle]
        exact ⟨_, (liftX aX haX).1, by rw [(liftX aX haX).2, hwX]⟩
      · rw [show Nat.min dX dZ = dZ from Nat.min_eq_right (by omega)]
        exact ⟨_, (liftZ aZ haZ).1, by rw [(liftZ aZ haZ).2, hwZ]⟩
    · rcases split w hw with ⟨h, hle⟩ | ⟨h, hle⟩
      · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (mX _ h) hle)
      · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (mZ _ h) hle)

end StabilizerEmbedding

end CodeCalculus
