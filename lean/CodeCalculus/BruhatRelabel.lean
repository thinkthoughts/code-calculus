import CodeCalculus.BruhatFastClass

/-!
# `L-BRUHAT`: transport of commutation across relabellings

The kernel checks the commutation premise of `L-BRUHAT` on a list of Coxeter
matrices, each in one labelling of its nodes (`BruhatLocal.lean`,
`BruhatFastClass.lean`). This file transports it to every relabelling
`M' i j = M (σ i) (σ j)` by a bijection `σ` of the nodes, with no further
certificate evaluation (hand derivation `spec/OPERATIONAL_SEMANTICS.md`
§4.100).

The computed objects of `L-BRUHAT` are not simply permuted by a relabelling:
the descent takes the *least* index with a negative coordinate, so the descent
word of the relabelled weight is a descent of the original weight in another
order. The transport therefore proves, from the facts `LocalFacts M N O` that
every certificate yields, that the descent and the computed lower covers do not
depend on that order:

* every negative coordinate is a descent (`negative_descends`). The proof is the
  rank-two argument: if `λ_i < 0` and `λ_d < 0`, the alternating product of
  `s_d` and `s_i` of length `m_id` descends from `λ` step by step, its other
  reading equals it (the braid relation on weights, `altSeq_braid`), so the
  first step `s_i` descends too. The rank-two sign and braid computations are
  checked for the finite labels `2, 3, 4, 6` (`rank2_finite`);
* the one-letter deletions of *any* reduced word of `λ` give the computed lower
  covers of `λ` (`delW_reduced`), by the lifting property and thinness, which
  `LocalFacts` carries.

With these, the facts `LocalFacts` hold for the relabelled matrix on the
relabelled orbit (`localFacts_relabel`), whenever `σ` keeps the orientation of
every edge with label `4` or `6` (`RelabelCompat`; the crystallographic Cartan
entries of those edges are not symmetric). So the commutation premise holds for
every relabelling of a certified matrix that keeps that orientation
(`bruhat_naturalCommute_relabelCertified`). For the certified types this covers
every labelling: every relabelling of `A₄`, `D₄` and `A₅` (simply laced), and of
`B₄`, `C₄` and `F₄`, whose edge of label `4` is either kept or reversed, the
reversed case being the certificate of the other member of the pair `B₄`, `C₄`
or of `F₄` itself (`relabelCertified_B4`, `relabelCertified_C4`,
`relabelCertified_F4`).
-/

namespace CodeCalculus

/-! ## Relabellings -/

/-- The Coxeter matrix relabelled by `σ`: entry `(i, j)` is `M (σ i) (σ j)`. -/
def relabelCox (σ : Nat → Nat) (M : List (List Nat)) : List (List Nat) :=
  (List.range M.length).map (fun i => (List.range M.length).map (fun j => coxLabel M (σ i) (σ j)))

/-- A weight relabelled by `σ`: coordinate `j` is `λ (σ j)`. -/
def permW (σ : Nat → Nat) (n : Nat) (lam : List Int) : List Int :=
  (List.range n).map (fun j => lam.getD (σ j) 0)

/-- `σ` is a bijection of `{0, …, n - 1}` with inverse `τ`. -/
structure IsBij (n : Nat) (σ τ : Nat → Nat) : Prop where
  map_lt : ∀ i, i < n → σ i < n
  inv_lt : ∀ i, i < n → τ i < n
  inv_left : ∀ i, i < n → τ (σ i) = i
  inv_right : ∀ i, i < n → σ (τ i) = i

/-- `σ` keeps the orientation of every edge whose crystallographic Cartan pair
    is not symmetric: an edge whose order `σ` reverses has a symmetric label in
    `{2, 3}`. -/
def RelabelCompat (M : List (List Nat)) (σ : Nat → Nat) : Prop :=
  ∀ a b, a < M.length → b < M.length → a < b → σ b < σ a →
    coxLabel M (σ a) (σ b) = coxLabel M (σ b) (σ a) ∧
    (coxLabel M (σ a) (σ b) = 2 ∨ coxLabel M (σ a) (σ b) = 3)

/-- Every off-diagonal label is finite: `2`, `3`, `4` or `6`. -/
def finiteLabelsB (M : List (List Nat)) : Bool :=
  (List.range M.length).all (fun a => (List.range M.length).all (fun b =>
    !decide (a < b) || (decide (coxLabel M a b = 2) || decide (coxLabel M a b = 3) ||
      decide (coxLabel M a b = 4) || decide (coxLabel M a b = 6))))

theorem finiteLabels_of {M : List (List Nat)} (h : finiteLabelsB M = true) {a b : Nat}
    (ha : a < M.length) (hb : b < M.length) (hab : a < b) :
    coxLabel M a b = 2 ∨ coxLabel M a b = 3 ∨ coxLabel M a b = 4 ∨ coxLabel M a b = 6 := by
  unfold finiteLabelsB at h
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    at h2
  rcases h2 with h2 | h2
  · exact absurd hab h2
  · rcases h2 with ((h2 | h2) | h2) | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h2))

theorem length_relabelCox (σ : Nat → Nat) (M : List (List Nat)) :
    (relabelCox σ M).length = M.length := by
  unfold relabelCox
  rw [List.length_map, List.length_range]

theorem coxLabel_relabelCox (σ : Nat → Nat) (M : List (List Nat)) {a b : Nat}
    (ha : a < M.length) (hb : b < M.length) :
    coxLabel (relabelCox σ M) a b = coxLabel M (σ a) (σ b) := by
  show ((relabelCox σ M).getD a []).getD b 1 = _
  unfold relabelCox
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha,
    List.getElem?_range hb, Option.map_some, Option.getD_some]

theorem length_permW (σ : Nat → Nat) (n : Nat) (lam : List Int) : (permW σ n lam).length = n := by
  unfold permW
  rw [List.length_map, List.length_range]

theorem getD_permW (σ : Nat → Nat) {n : Nat} (lam : List Int) {a : Nat} (ha : a < n) :
    (permW σ n lam).getD a 0 = lam.getD (σ a) 0 := by
  unfold permW
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha]
  rfl

/-- Two weights of one length with the same coordinates are equal. -/
theorem ext_getD {l1 l2 : List Int} (hl : l1.length = l2.length)
    (h : ∀ a, a < l1.length → l1.getD a 0 = l2.getD a 0) : l1 = l2 := by
  apply List.ext_getElem hl
  intro a h1 h2
  have := h a h1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] at this
  exact this

theorem getD_replicate_one {n a : Nat} (ha : a < n) : (List.replicate n (1 : Int)).getD a 0 = 1 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  simp only [ha, ↓reduceIte]
  rfl

theorem permW_rho {σ τ : Nat → Nat} {n : Nat} (hb : IsBij n σ τ) :
    permW σ n (List.replicate n 1) = List.replicate n 1 := by
  apply ext_getD (by rw [length_permW, List.length_replicate])
  intro a ha
  rw [length_permW] at ha
  rw [getD_permW σ _ ha, getD_replicate_one (hb.map_lt a ha), getD_replicate_one ha]

/-- `permW` is injective on weights of length `n`. -/
theorem permW_inj {σ τ : Nat → Nat} {n : Nat} (hb : IsBij n σ τ) {x y : List Int}
    (hx : x.length = n) (hy : y.length = n) (h : permW σ n x = permW σ n y) : x = y := by
  apply ext_getD (hx.trans hy.symm)
  intro a ha
  rw [hx] at ha
  have : (permW σ n x).getD (τ a) 0 = (permW σ n y).getD (τ a) 0 := by rw [h]
  rw [getD_permW σ _ (hb.inv_lt a ha), getD_permW σ _ (hb.inv_lt a ha), hb.inv_right a ha] at this
  exact this

theorem cartanEntry_self (M : List (List Nat)) (i : Nat) : cartanEntry M i i = 2 := by
  unfold cartanEntry
  simp only [↓reduceIte]

/-- The Cartan entries of the relabelled matrix are those of `M`, read through
    `σ`, when `σ` keeps the orientation of the asymmetric edges. -/
theorem cartanEntry_relabel {M : List (List Nat)} {σ τ : Nat → Nat} (hb : IsBij M.length σ τ)
    (hc : RelabelCompat M σ) {a b : Nat} (ha : a < M.length) (hbl : b < M.length) :
    cartanEntry (relabelCox σ M) a b = cartanEntry M (σ a) (σ b) := by
  have hinj : ∀ x y, x < M.length → y < M.length → σ x = σ y → x = y := by
    intro x y hx hy hxy
    rw [← hb.inv_left x hx, ← hb.inv_left y hy, hxy]
  by_cases hab : a = b
  · subst hab
    rw [cartanEntry_self, cartanEntry_self]
  have hsab : σ a ≠ σ b := fun h => hab (hinj a b ha hbl h)
  unfold cartanEntry
  rw [if_neg hab, if_neg hsab]
  by_cases hlt : a < b
  · rw [if_pos hlt, coxLabel_relabelCox σ M ha hbl]
    by_cases hslt : σ a < σ b
    · rw [if_pos hslt]
    · rw [if_neg hslt]
      have hlt' : σ b < σ a := by omega
      obtain ⟨hsym, hl⟩ := hc a b ha hbl hlt hlt'
      rw [← hsym]
      rcases hl with h | h <;> rw [h] <;> rfl
  · rw [if_neg hlt, coxLabel_relabelCox σ M hbl ha]
    have hba : b < a := by omega
    by_cases hslt : σ a < σ b
    · rw [if_pos hslt]
      obtain ⟨hsym, hl⟩ := hc b a hbl ha hba hslt
      rw [hsym]
      rw [hsym] at hl
      rcases hl with h | h <;> rw [h] <;> rfl
    · rw [if_neg hslt]

theorem length_wordWeight (M : List (List Nat)) :
    ∀ (s : List Nat), (wordWeight M s).length = M.length
  | [] => by rw [wordWeight_nil, List.length_replicate]
  | i :: s => by rw [wordWeight_cons, length_reflectWeight, length_wordWeight M s]

/-- A relabelling commutes with the reflections. -/
theorem reflect_relabel {M : List (List Nat)} {σ τ : Nat → Nat} (hb : IsBij M.length σ τ)
    (hc : RelabelCompat M σ) {lam : List Int} (hl : lam.length = M.length) {j : Nat}
    (hj : j < M.length) :
    reflectWeight (relabelCox σ M) (permW σ M.length lam) j =
      permW σ M.length (reflectWeight M lam (σ j)) := by
  apply ext_getD (by rw [length_reflectWeight, length_permW, length_permW])
  intro a ha
  rw [length_reflectWeight, length_permW] at ha
  rw [getD_reflectWeight, length_permW, if_pos ha, getD_permW σ _ ha, getD_permW σ _ hj,
    getD_permW σ _ ha, getD_reflectWeight, hl, if_pos (hb.map_lt a ha),
    cartanEntry_relabel hb hc ha hj]

theorem wordWeight_relabel {M : List (List Nat)} {σ τ : Nat → Nat} (hb : IsBij M.length σ τ)
    (hc : RelabelCompat M σ) :
    ∀ (u : List Nat), (∀ j ∈ u, j < M.length) →
      wordWeight (relabelCox σ M) u = permW σ M.length (wordWeight M (u.map σ))
  | [], _ => by
      rw [List.map_nil, wordWeight_nil, wordWeight_nil, length_relabelCox, permW_rho hb]
  | j :: u, h => by
      rw [wordWeight_cons, List.map_cons, wordWeight_cons,
        wordWeight_relabel hb hc u (fun k hk => h k (List.mem_cons_of_mem j hk))]
      exact reflect_relabel hb hc (length_wordWeight M _) (h j (List.mem_cons_self ..))

/-! ## The first negative coordinate -/

theorem firstNegative_neg {lam : List Int} {d : Nat} (h : firstNegative lam = some d) :
    lam.getD d 0 < 0 := by
  unfold firstNegative at h
  have h2 := List.find?_some h
  exact of_decide_eq_true h2

theorem firstNegative_none {lam : List Int} (h : firstNegative lam = none) {j : Nat}
    (hj : j < lam.length) : ¬ lam.getD j 0 < 0 := by
  unfold firstNegative at h
  intro hneg
  exact List.find?_eq_none.mp h j (List.mem_range.mpr hj) (decide_eq_true hneg)

theorem firstNegative_some_of_neg {lam : List Int} {j : Nat} (hj : j < lam.length)
    (hneg : lam.getD j 0 < 0) : ∃ d, firstNegative lam = some d := by
  cases h : firstNegative lam with
  | none => exact absurd hneg (firstNegative_none h hj)
  | some d => exact ⟨d, rfl⟩

/-! ## Words reaching an orbit element -/

/-- `λ` is the weight of a word in the generators. -/
def IsWW (M : List (List Nat)) (lam : List Int) : Prop :=
  ∃ s : List Nat, (∀ i ∈ s, i < M.length) ∧ wordWeight M s = lam

theorem IsWW.length {M : List (List Nat)} {lam : List Int} (h : IsWW M lam) :
    lam.length = M.length := by
  obtain ⟨s, _, rfl⟩ := h
  exact length_wordWeight M s

theorem IsWW.refl {M : List (List Nat)} {lam : List Int} (h : IsWW M lam) {i : Nat}
    (hi : i < M.length) : IsWW M (reflectWeight M lam i) := by
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨i :: s, fun j hj => ?_, rfl⟩
  rcases List.mem_cons.mp hj with rfl | hj
  · exact hi
  · exact hs j hj

theorem IsWW.rho (M : List (List Nat)) : IsWW M (List.replicate M.length 1) :=
  ⟨[], fun _ h => absurd h List.not_mem_nil, rfl⟩

theorem IsWW.of_word {M : List (List Nat)} {s : List Nat} (hs : ∀ i ∈ s, i < M.length) :
    IsWW M (wordWeight M s) := ⟨s, hs, rfl⟩

/-- The one-letter deletions of a word `v` whose length drops by one: the
    computed lower covers read off `v`. -/
def delW (M : List (List Nat)) (N : Nat) (v : List Nat) : List (List Int) :=
  ((List.range v.length).map (fun a => wordWeight M (v.eraseIdx a))).filter
    (fun u => bLen M N u + 1 == v.length)

theorem rawLC_eq_delW (M : List (List Nat)) (N : Nat) (c : List Int) :
    rawLC M N c = delW M N (descentWord M N c) := rfl

theorem mem_delW (M : List (List Nat)) (N : Nat) (v : List Nat) (z : List Int) :
    z ∈ delW M N v ↔ ∃ a, a < v.length ∧ wordWeight M (v.eraseIdx a) = z ∧
      bLen M N z + 1 = v.length := by
  unfold delW
  rw [List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hl⟩
    exact ⟨a, List.mem_range.mp ha, rfl, Nat.eq_of_beq_eq_true hl⟩
  · rintro ⟨a, ha, rfl, hl⟩
    exact ⟨⟨a, List.mem_range.mpr ha, rfl⟩, by rw [hl]; exact Nat.beq_refl _⟩

theorem map_eraseIdx {α β : Type} (f : α → β) :
    ∀ (l : List α) (a : Nat), (l.eraseIdx a).map f = (l.map f).eraseIdx a
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | x :: l, a + 1 => by
      rw [List.eraseIdx_cons_succ, List.map_cons, List.map_cons, List.eraseIdx_cons_succ,
        map_eraseIdx f l a]

/-! ## Consequences of the local facts -/

section Facts

variable {M : List (List Nat)} {N : Nat} {O : List (List Int)}

theorem IsWW.mem (hf : LocalFacts M N O) {lam : List Int} (h : IsWW M lam) : lam ∈ O := by
  obtain ⟨s, hs, rfl⟩ := h
  exact wordWeight_mem_L hf s hs

theorem fuel_pos (hf : LocalFacts M N O) : 0 < N := by
  have := hf.len_lt _ hf.rho_mem
  omega

theorem bLen_lt_of_IsWW (hf : LocalFacts M N O) {lam : List Int} (h : IsWW M lam) :
    bLen M N lam < N := hf.len_lt lam (h.mem hf)

/-- A computed lower cover is one shorter. -/
theorem bLen_of_mem_rawLC {z c : List Int} (hz : z ∈ rawLC M N c) :
    bLen M N z + 1 = bLen M N c := by
  obtain ⟨_, _, _, h⟩ := (mem_rawLC M N c z).mp hz
  exact h

theorem IsWW.of_mem_rawLC {z c : List Int} (hc : IsWW M c) (hz : z ∈ rawLC M N c) : IsWW M z := by
  obtain ⟨a, _, rfl, _⟩ := (mem_rawLC M N c z).mp hz
  refine IsWW.of_word (fun i hi => ?_)
  have := descentWord_letters M N c i (List.mem_of_mem_eraseIdx hi)
  rw [hc.length] at this
  exact this

theorem bLen_step (hf : LocalFacts M N O) {lam : List Int} (h : IsWW M lam) {d : Nat}
    (hd : firstNegative lam = some d) :
    bLen M N (reflectWeight M lam d) + 1 = bLen M N lam := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := fuel_pos hf; omega⟩
  have hdl : d < M.length := h.length ▸ firstNegative_lt hd
  have hN := bLen_lt_of_IsWW hf (h.refl hdl)
  have e : descentWord M N' (reflectWeight M lam d) =
      descentWord M (N' + 1) (reflectWeight M lam d) :=
    descentWord_eq_of_ge M hN (by unfold bLen at hN; omega)
  unfold bLen
  rw [descentWord_succ_some M N' hd, List.length_cons, e]

theorem bLen_zero_of_none (hf : LocalFacts M N O) {lam : List Int}
    (hn : firstNegative lam = none) : bLen M N lam = 0 := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := fuel_pos hf; omega⟩
  unfold bLen
  rw [descentWord_succ_none M N' hn]
  rfl

theorem none_of_bLen_zero (hf : LocalFacts M N O) {lam : List Int} (h0 : bLen M N lam = 0) :
    firstNegative lam = none := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := fuel_pos hf; omega⟩
  cases hn : firstNegative lam with
  | none => rfl
  | some d =>
      unfold bLen at h0
      rw [descentWord_succ_some M N' hn, List.length_cons] at h0
      omega

/-- The only weight of a word with no negative coordinate is `ρ`. -/
theorem eq_rho_of_bLen_zero (hf : LocalFacts M N O) :
    ∀ (s : List Nat), (∀ i ∈ s, i < M.length) → bLen M N (wordWeight M s) = 0 →
      wordWeight M s = List.replicate M.length 1
  | [], _, _ => rfl
  | i :: s, h, h0 => by
      have hs : ∀ j ∈ s, j < M.length := fun j hj => h j (List.mem_cons_of_mem i hj)
      have hi : i < M.length := h i (List.mem_cons_self ..)
      have hlam : IsWW M (wordWeight M (i :: s)) := IsWW.of_word h
      have hrl := hf.refl_len _ (hlam.mem hf) i hi
      rw [wordWeight_cons, reflectWeight_involutive] at hrl
      rw [wordWeight_cons] at h0
      by_cases hmu : bLen M N (wordWeight M s) = 0
      · have hrho := eq_rho_of_bLen_zero hf s hs hmu
        have hn := none_of_bLen_zero hf h0
        rw [hrho] at hn
        have hlt : i < (reflectWeight M (List.replicate M.length 1) i).length := by
          rw [length_reflectWeight, List.length_replicate]
          exact hi
        have := firstNegative_none hn hlt
        rw [getD_reflectWeight_self, getD_replicate_one hi] at this
        exact absurd (by omega) this
      · have hdown := hf.down _ (wordWeight_mem_L hf s hs) i hi (by omega)
        obtain ⟨a, ha, he, _⟩ := (mem_rawLC M N _ _).mp hdown
        have hlen1 : (descentWord M N (wordWeight M s)).length = 1 := by
          have : bLen M N (wordWeight M s) = (descentWord M N (wordWeight M s)).length := rfl
          omega
        rw [wordWeight_cons]
        rw [← he]
        cases hw : descentWord M N (wordWeight M s) with
        | nil => rw [hw] at hlen1; exact absurd hlen1 (by decide)
        | cons e rest =>
            rw [hw] at hlen1 ha
            cases rest with
            | cons _ _ => simp only [List.length_cons] at hlen1; omega
            | nil =>
                have ha0 : a = 0 := by simp only [List.length_cons, List.length_nil] at ha; omega
                subst ha0
                rfl

end Facts

/-! ## Rank two: every negative coordinate is a descent -/

/-- The signs met along the alternating product of `s_d` (flag `true`) and
    `s_i` (flag `false`), read on the coordinates `(x, y) = (λ_i, λ_d)` with
    `α = a_id` and `β = a_di`: each step reflects a negative coordinate. -/
def negRun (α β : Int) : Bool → Nat → Int → Int → Prop
  | _, 0, _, _ => True
  | true, t + 1, x, y => y < 0 ∧ negRun α β false t (x - y * α) (-y)
  | false, t + 1, x, y => x < 0 ∧ negRun α β true t (-x) (y - x * β)

/-- The total multiples of the columns `i` and `d` subtracted along the
    alternating product, read on the coordinates `(λ_i, λ_d)`. -/
def r2 (α β : Int) : Bool → Nat → Int → Int → Int × Int
  | _, 0, _, _ => (0, 0)
  | true, t + 1, x, y =>
      ((r2 α β false t (x - y * α) (-y)).1, (r2 α β false t (x - y * α) (-y)).2 + y)
  | false, t + 1, x, y =>
      ((r2 α β true t (-x) (y - x * β)).1 + x, (r2 α β true t (-x) (y - x * β)).2)

/-- The alternating product of `s_d` and `s_i`, from `s_d` when the flag is
    `true`, applied to a weight. -/
def altSeq (M : List (List Nat)) (i d : Nat) : Bool → Nat → List Int → List Int
  | _, 0, lam => lam
  | true, t + 1, lam => altSeq M i d false t (reflectWeight M lam d)
  | false, t + 1, lam => altSeq M i d true t (reflectWeight M lam i)

/-- The Cartan pairs `(a_id, a_di)` of the finite labels. -/
def R2Finite (α β : Int) : Prop :=
  (α = 0 ∧ β = 0) ∨ (α = -1 ∧ β = -1) ∨ (α = -1 ∧ β = -2) ∨ (α = -2 ∧ β = -1) ∨
    (α = -1 ∧ β = -3) ∨ (α = -3 ∧ β = -1)

/-- The rank-two computation: from two negative coordinates, the alternating
    product from `s_d` of length `m` (the label) reflects a negative coordinate
    at every step, and the two alternating products of length `m` subtract the
    same multiples of the two columns (the braid relation). -/
theorem rank2_finite {α β : Int} (h : R2Finite α β) {x y : Int} (hx : x < 0) (hy : y < 0) :
    ∃ m, 1 ≤ m ∧ negRun α β true m x y ∧ r2 α β true m x y = r2 α β false m x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨2, by decide, ?_, ?_⟩
    · simp only [negRun]; refine ⟨?_, ?_, trivial⟩ <;> omega
    · simp only [r2, Prod.mk.injEq]; refine ⟨?_, ?_⟩ <;> omega
  · refine ⟨3, by decide, ?_, ?_⟩
    · simp only [negRun]; refine ⟨?_, ?_, ?_, trivial⟩ <;> omega
    · simp only [r2, Prod.mk.injEq]; refine ⟨?_, ?_⟩ <;> omega
  · refine ⟨4, by decide, ?_, ?_⟩
    · simp only [negRun]; refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> omega
    · simp only [r2, Prod.mk.injEq]; refine ⟨?_, ?_⟩ <;> omega
  · refine ⟨4, by decide, ?_, ?_⟩
    · simp only [negRun]; refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> omega
    · simp only [r2, Prod.mk.injEq]; refine ⟨?_, ?_⟩ <;> omega
  · refine ⟨6, by decide, ?_, ?_⟩
    · simp only [negRun]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> omega
    · simp only [r2, Prod.mk.injEq]; refine ⟨?_, ?_⟩ <;> omega
  · refine ⟨6, by decide, ?_, ?_⟩
    · simp only [negRun]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> omega
    · simp only [r2, Prod.mk.injEq]; refine ⟨?_, ?_⟩ <;> omega

/-- A finite label gives a finite Cartan pair. -/
theorem cartan_R2Finite {M : List (List Nat)} (hfin : finiteLabelsB M = true) {i d : Nat}
    (hi : i < M.length) (hd : d < M.length) (hid : i ≠ d) :
    R2Finite (cartanEntry M i d) (cartanEntry M d i) := by
  unfold cartanEntry
  rw [if_neg hid, if_neg (Ne.symm hid)]
  by_cases h : i < d
  · rw [if_pos h, if_neg (by omega)]
    rcases finiteLabels_of hfin hi hd h with hL | hL | hL | hL <;> rw [hL] <;>
      simp only [cartanPair, Option.getD_some, R2Finite] <;> decide
  · rw [if_neg h, if_pos (by omega)]
    rcases finiteLabels_of hfin hd hi (by omega) with hL | hL | hL | hL <;> rw [hL] <;>
      simp only [cartanPair, Option.getD_some, R2Finite] <;> decide

theorem length_altSeq (M : List (List Nat)) (i d : Nat) :
    ∀ (f : Bool) (t : Nat) (lam : List Int), (altSeq M i d f t lam).length = lam.length
  | _, 0, _ => rfl
  | true, t + 1, lam => by
      simp only [altSeq]
      rw [length_altSeq M i d false t, length_reflectWeight]
  | false, t + 1, lam => by
      simp only [altSeq]
      rw [length_altSeq M i d true t, length_reflectWeight]

/-- The coordinates of an alternating product: `λ` minus multiples of the
    columns `i` and `d`, the multiples read off `(λ_i, λ_d)` alone. -/
theorem altSeq_getD (M : List (List Nat)) {i d : Nat} (hi : i < M.length) (hd : d < M.length) :
    ∀ (f : Bool) (t : Nat) (lam : List Int), lam.length = M.length → ∀ j, j < M.length →
      (altSeq M i d f t lam).getD j 0 = lam.getD j 0 -
        (r2 (cartanEntry M i d) (cartanEntry M d i) f t (lam.getD i 0) (lam.getD d 0)).1 *
          cartanEntry M j i -
        (r2 (cartanEntry M i d) (cartanEntry M d i) f t (lam.getD i 0) (lam.getD d 0)).2 *
          cartanEntry M j d
  | _, 0, lam, _, j, _ => by
      simp only [altSeq, r2, Int.zero_mul]
      omega
  | true, t + 1, lam, hl, j, hj => by
      have hjl : j < lam.length := hl ▸ hj
      have hil : i < lam.length := hl ▸ hi
      simp only [altSeq, r2]
      rw [altSeq_getD M hi hd false t _ (by rw [length_reflectWeight, hl]) j hj]
      rw [getD_reflectWeight, if_pos hjl, getD_reflectWeight, if_pos hil, getD_reflectWeight_self]
      rw [Int.add_mul]
      omega
  | false, t + 1, lam, hl, j, hj => by
      have hjl : j < lam.length := hl ▸ hj
      have hdl : d < lam.length := hl ▸ hd
      simp only [altSeq, r2]
      rw [altSeq_getD M hi hd true t _ (by rw [length_reflectWeight, hl]) j hj]
      rw [getD_reflectWeight_self, getD_reflectWeight, if_pos hjl, getD_reflectWeight, if_pos hdl]
      rw [Int.add_mul]
      omega

/-- The braid relation on weights, from the rank-two computation. -/
theorem altSeq_braid (M : List (List Nat)) {i d : Nat} (hi : i < M.length) (hd : d < M.length)
    {lam : List Int} (hl : lam.length = M.length) {m : Nat}
    (h : r2 (cartanEntry M i d) (cartanEntry M d i) true m (lam.getD i 0) (lam.getD d 0) =
      r2 (cartanEntry M i d) (cartanEntry M d i) false m (lam.getD i 0) (lam.getD d 0)) :
    altSeq M i d true m lam = altSeq M i d false m lam := by
  apply ext_getD (by rw [length_altSeq, length_altSeq])
  intro j hj
  rw [length_altSeq, hl] at hj
  rw [altSeq_getD M hi hd true m lam hl j hj, altSeq_getD M hi hd false m lam hl j hj, h]

section Descent

variable {M : List (List Nat)} {N : Nat} {O : List (List Int)}

/-- Along the alternating product, every step lengthens by at most one. -/
theorem altSeq_up_bound (hf : LocalFacts M N O) {i d : Nat} (hi : i < M.length)
    (hd : d < M.length) :
    ∀ (t : Nat) (f : Bool) (mu : List Int), IsWW M mu →
      bLen M N mu ≤ bLen M N (altSeq M i d f t mu) + t
  | 0, _, mu, _ => by simp only [altSeq]; omega
  | t + 1, true, mu, hmu => by
      simp only [altSeq]
      have h1 := hf.refl_len _ ((hmu.refl hd).mem hf) d hd
      rw [reflectWeight_involutive] at h1
      have h2 := altSeq_up_bound hf hi hd t false _ (hmu.refl hd)
      omega
  | t + 1, false, mu, hmu => by
      simp only [altSeq]
      have h1 := hf.refl_len _ ((hmu.refl hi).mem hf) i hi
      rw [reflectWeight_involutive] at h1
      have h2 := altSeq_up_bound hf hi hd t true _ (hmu.refl hi)
      omega

/-- Along an alternating product whose steps reflect negative coordinates,
    every step descends, given that negative coordinates descend up to `K`. -/
theorem altSeq_down_chain (hf : LocalFacts M N O) {i d K : Nat} (hi : i < M.length)
    (hd : d < M.length)
    (hSD : ∀ nu, IsWW M nu → bLen M N nu ≤ K → ∀ g, g < M.length → nu.getD g 0 < 0 →
      bLen M N (reflectWeight M nu g) + 1 = bLen M N nu) :
    ∀ (t : Nat) (f : Bool) (mu : List Int), IsWW M mu → bLen M N mu ≤ K →
      negRun (cartanEntry M i d) (cartanEntry M d i) f t (mu.getD i 0) (mu.getD d 0) →
      bLen M N (altSeq M i d f t mu) + t = bLen M N mu
  | 0, _, mu, _, _, _ => by simp only [altSeq]; omega
  | t + 1, true, mu, hmu, hK, hrun => by
      simp only [altSeq]
      simp only [negRun] at hrun
      have h1 := hSD mu hmu hK d hd hrun.1
      have hil : i < mu.length := hmu.length ▸ hi
      have hci : (reflectWeight M mu d).getD i 0 =
          mu.getD i 0 - mu.getD d 0 * cartanEntry M i d := by
        rw [getD_reflectWeight, if_pos hil]
      have hcd : (reflectWeight M mu d).getD d 0 = - mu.getD d 0 :=
        getD_reflectWeight_self M mu d
      have h2 := altSeq_down_chain hf hi hd hSD t false _ (hmu.refl hd) (by omega)
        (by rw [hci, hcd]; exact hrun.2)
      omega
  | t + 1, false, mu, hmu, hK, hrun => by
      simp only [altSeq]
      simp only [negRun] at hrun
      have h1 := hSD mu hmu hK i hi hrun.1
      have hdl : d < mu.length := hmu.length ▸ hd
      have hci : (reflectWeight M mu i).getD i 0 = - mu.getD i 0 :=
        getD_reflectWeight_self M mu i
      have hcd : (reflectWeight M mu i).getD d 0 =
          mu.getD d 0 - mu.getD i 0 * cartanEntry M d i := by
        rw [getD_reflectWeight, if_pos hdl]
      have h2 := altSeq_down_chain hf hi hd hSD t true _ (hmu.refl hi) (by omega)
        (by rw [hci, hcd]; exact hrun.2)
      omega

/-- Every negative coordinate of an orbit element is a descent: `s_i` shortens
    `λ` by one whenever `λ_i < 0`, whichever negative coordinate `i` is. -/
theorem negative_descends (hf : LocalFacts M N O) (hfin : finiteLabelsB M = true) :
    ∀ (K : Nat) (lam : List Int), IsWW M lam → bLen M N lam ≤ K → ∀ i, i < M.length →
      lam.getD i 0 < 0 → bLen M N (reflectWeight M lam i) + 1 = bLen M N lam
  | 0, lam, hlam, hK, i, hi, hneg => by
      have hn := none_of_bLen_zero hf (by omega : bLen M N lam = 0)
      exact absurd hneg (firstNegative_none hn (hlam.length ▸ hi))
  | K + 1, lam, hlam, hK, i, hi, hneg => by
      have ih := negative_descends hf hfin K
      by_cases hk : bLen M N lam ≤ K
      · exact ih lam hlam hk i hi hneg
      have hil : i < lam.length := hlam.length ▸ hi
      obtain ⟨d, hdn⟩ := firstNegative_some_of_neg hil hneg
      have hdl : d < M.length := hlam.length ▸ firstNegative_lt hdn
      have hstep := bLen_step hf hlam hdn
      by_cases hid : i = d
      · subst hid
        exact hstep
      obtain ⟨m, hm1, hrun, hbr⟩ := rank2_finite (cartan_R2Finite hfin hi hdl hid) hneg
        (firstNegative_neg hdn)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [negRun] at hrun
      have hci : (reflectWeight M lam d).getD i 0 =
          lam.getD i 0 - lam.getD d 0 * cartanEntry M i d := by
        rw [getD_reflectWeight, if_pos hil]
      have hcd : (reflectWeight M lam d).getD d 0 = - lam.getD d 0 :=
        getD_reflectWeight_self M lam d
      have hdown := altSeq_down_chain hf hi hdl ih m' false _ (hlam.refl hdl) (by omega)
        (by rw [hci, hcd]; exact hrun.2)
      have hbraid := altSeq_braid M hi hdl hlam.length hbr
      have e1 : altSeq M i d true (m' + 1) lam =
          altSeq M i d false m' (reflectWeight M lam d) := by
        simp only [altSeq]
      have e2 : altSeq M i d false (m' + 1) lam =
          altSeq M i d true m' (reflectWeight M lam i) := by
        simp only [altSeq]
      rw [e1, e2] at hbraid
      have hup := altSeq_up_bound hf hi hdl m' true _ (hlam.refl hi)
      rw [← hbraid] at hup
      have hrl := hf.refl_len _ ((hlam.refl hi).mem hf) i hi
      rw [reflectWeight_involutive] at hrl
      omega

/-! ## The covers read off any reduced word -/

/-- A list without repeats, of even length, containing `x`, has another member. -/
theorem exists_ne_of_even : ∀ {L : List (List Int)} {x : List Int}, L.Nodup → x ∈ L →
    L.length % 2 = 0 → ∃ y ∈ L, y ≠ x
  | [], _, _, hx, _ => absurd hx List.not_mem_nil
  | a :: L, x, hnd, hx, hev => by
      cases hax : weightEq a x with
      | false =>
          refine ⟨a, List.mem_cons_self .., fun h => ?_⟩
          rw [h, (weightEq_iff x x).mpr rfl] at hax
          exact Bool.noConfusion hax
      | true =>
          have hax' := (weightEq_iff a x).mp hax
          subst hax'
          have hnot := (List.nodup_cons.mp hnd).1
          cases L with
          | nil => simp only [List.length_cons, List.length_nil] at hev; omega
          | cons b L =>
              refine ⟨b, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun h => ?_⟩
              exact hnot (h ▸ List.mem_cons_self ..)

/-- The lifting property upwards, from thinness: if `s_j` lengthens `μ` and
    `z`, a computed lower cover of `μ`, then `s_j z` is a computed lower cover
    of `s_j μ`. -/
theorem lift_up (hf : LocalFacts M N O) {mu z : List Int} (hmu : IsWW M mu) {j : Nat}
    (hj : j < M.length) (hup : bLen M N mu < bLen M N (reflectWeight M mu j))
    (hz : z ∈ rawLC M N mu) (hzup : bLen M N z < bLen M N (reflectWeight M z j)) :
    reflectWeight M z j ∈ rawLC M N (reflectWeight M mu j) := by
  have hc := hmu.refl hj
  have hmuc : mu ∈ rawLC M N (reflectWeight M mu j) := by
    have := hf.down _ (hc.mem hf) j hj (by rw [reflectWeight_involutive]; exact hup)
    rw [reflectWeight_involutive] at this
    exact this
  obtain ⟨C, hCnd, hCmem, hCthin⟩ := hf.thin _ (hc.mem hf)
  have hmuC : mu ∈ C := (hCmem mu).mpr hmuc
  have hev := hCthin mu hmuC z hz
  have hmuF : mu ∈ C.filter (fun b' => memW z (rawLC M N b')) :=
    List.mem_filter.mpr ⟨hmuC, (memW_iff _ _).mpr hz⟩
  obtain ⟨b, hbF, hbne⟩ := exists_ne_of_even (nodup_filter_cf _ C hCnd) hmuF hev
  obtain ⟨hbC, hzb⟩ := List.mem_filter.mp hbF
  have hbc : b ∈ rawLC M N (reflectWeight M mu j) := (hCmem b).mp hbC
  have hzb' : z ∈ rawLC M N b := (memW_iff _ _).mp hzb
  have hbW : IsWW M b := hc.of_mem_rawLC hbc
  rcases hf.up mu (hmu.mem hf) j hj (by omega) b hbc with h | he
  · exact absurd h hbne
  have heW : IsWW M (reflectWeight M b j) := hbW.refl hj
  have l1 := bLen_of_mem_rawLC hmuc
  have l2 := bLen_of_mem_rawLC hbc
  have l3 := bLen_of_mem_rawLC he
  have l4 := bLen_of_mem_rawLC hz
  rcases hf.up _ (heW.mem hf) j hj
      (by rw [reflectWeight_involutive]; omega) z
      (by rw [reflectWeight_involutive]; exact hzb') with h | h
  · rw [h, reflectWeight_involutive]
    exact hbc
  · have l5 := bLen_of_mem_rawLC h
    exfalso; omega

/-- The one-letter deletions of any reduced word of `λ` that drop the length by
    one are exactly the computed lower covers of `λ`. -/
theorem delW_reduced (hf : LocalFacts M N O) :
    ∀ (v : List Nat), (∀ j ∈ v, j < M.length) → bLen M N (wordWeight M v) = v.length →
      ∀ z, z ∈ delW M N v ↔ z ∈ rawLC M N (wordWeight M v)
  | [], _, h0, z => by
      rw [wordWeight_nil] at h0 ⊢
      rw [rawLC_of_bLen_zero h0]
      constructor
      · intro h
        obtain ⟨a, ha, _, _⟩ := (mem_delW M N [] z).mp h
        exact absurd ha (Nat.not_lt_zero _)
      · intro h
        exact absurd h List.not_mem_nil
  | j :: v, hv, hred, z => by
      have hv' : ∀ k ∈ v, k < M.length := fun k hk => hv k (List.mem_cons_of_mem j hk)
      have hj : j < M.length := hv j (List.mem_cons_self ..)
      have hmu : IsWW M (wordWeight M v) := IsWW.of_word hv'
      rw [wordWeight_cons] at hred ⊢
      simp only [List.length_cons] at hred
      have hle := bLen_wordWeight_le_L hf v hv'
      have hrl := hf.refl_len _ (hmu.mem hf) j hj
      have hmulen : bLen M N (wordWeight M v) = v.length := by omega
      have ih := delW_reduced hf v hv' hmulen
      constructor
      · intro hz
        obtain ⟨a, ha, he, hl⟩ := (mem_delW M N _ z).mp hz
        simp only [List.length_cons] at ha hl
        cases a with
        | zero =>
            rw [List.eraseIdx_cons_zero] at he
            subst he
            have := hf.down _ ((hmu.refl hj).mem hf) j hj (by rw [reflectWeight_involutive]; omega)
            rw [reflectWeight_involutive] at this
            exact this
        | succ a =>
            rw [List.eraseIdx_cons_succ, wordWeight_cons] at he
            subst he
            have hletters : ∀ k ∈ v.eraseIdx a, k < M.length :=
              fun k hk => hv' k (List.mem_of_mem_eraseIdx hk)
            have hz'W : IsWW M (wordWeight M (v.eraseIdx a)) := IsWW.of_word hletters
            have hle' := bLen_wordWeight_le_L hf _ hletters
            rw [List.length_eraseIdx_of_lt (by omega)] at hle'
            have hrl' := hf.refl_len _ (hz'W.mem hf) j hj
            have hz'mem : wordWeight M (v.eraseIdx a) ∈ delW M N v :=
              (mem_delW M N v _).mpr ⟨a, by omega, rfl, by omega⟩
            exact lift_up hf hmu hj (by omega) ((ih _).mp hz'mem) (by omega)
      · intro hz
        have hzl := bLen_of_mem_rawLC hz
        rcases hf.up _ (hmu.mem hf) j hj (by omega) z hz with h | h
        · subst h
          exact (mem_delW M N _ _).mpr ⟨0, by simp only [List.length_cons]; omega,
            by rw [List.eraseIdx_cons_zero], by simp only [List.length_cons]; omega⟩
        · obtain ⟨a, ha, he, _⟩ := (mem_delW M N v _).mp ((ih _).mpr h)
          refine (mem_delW M N _ _).mpr ⟨a + 1, by simp only [List.length_cons]; omega, ?_,
            by simp only [List.length_cons]; omega⟩
          rw [List.eraseIdx_cons_succ, wordWeight_cons, he, reflectWeight_involutive]

/-! ## The descent of a relabelled weight -/

variable {σ τ : Nat → Nat}

/-- The descent word of a relabelled orbit element, read back through `σ`, is a
    reduced word of the element. -/
theorem desc_relabel (hf : LocalFacts M N O) (hfin : finiteLabelsB M = true)
    (hb : IsBij M.length σ τ) (hc : RelabelCompat M σ) :
    ∀ (f : Nat) (lam : List Int), IsWW M lam → bLen M N lam < f →
      (descentWord (relabelCox σ M) f (permW σ M.length lam)).length = bLen M N lam ∧
      wordWeight M ((descentWord (relabelCox σ M) f (permW σ M.length lam)).map σ) = lam ∧
      ∀ j ∈ descentWord (relabelCox σ M) f (permW σ M.length lam), j < M.length
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, lam, hlam, hlt => by
      cases hfn : firstNegative (permW σ M.length lam) with
      | none =>
          rw [descentWord_succ_none _ f hfn]
          have hn : firstNegative lam = none := by
            cases h2 : firstNegative lam with
            | none => rfl
            | some d =>
                have hdl : d < M.length := hlam.length ▸ firstNegative_lt h2
                have := firstNegative_none hfn (j := τ d)
                  (by rw [length_permW]; exact hb.inv_lt d hdl)
                rw [getD_permW σ _ (hb.inv_lt d hdl), hb.inv_right d hdl] at this
                exact absurd (firstNegative_neg h2) this
          have h0 := bLen_zero_of_none hf hn
          obtain ⟨s, hs, rfl⟩ := hlam
          refine ⟨by rw [h0]; rfl, (eq_rho_of_bLen_zero hf s hs h0).symm,
            fun _ h => absurd h List.not_mem_nil⟩
      | some j =>
          have hjl : j < M.length := by
            have := firstNegative_lt hfn
            rw [length_permW] at this
            exact this
          have hneg := firstNegative_neg hfn
          rw [getD_permW σ _ hjl] at hneg
          have hsd := negative_descends hf hfin _ lam hlam (Nat.le_refl _) (σ j)
            (hb.map_lt j hjl) hneg
          rw [descentWord_succ_some _ f hfn, reflect_relabel hb hc hlam.length hjl]
          obtain ⟨h1, h2, h3⟩ := desc_relabel hf hfin hb hc f _ (hlam.refl (hb.map_lt j hjl))
            (by omega)
          refine ⟨by rw [List.length_cons, h1]; omega, ?_, fun k hk => ?_⟩
          · rw [List.map_cons, wordWeight_cons, h2, reflectWeight_involutive]
          · rcases List.mem_cons.mp hk with rfl | hk
            · exact hjl
            · exact h3 k hk

/-- The length of a relabelled orbit element is its length. -/
theorem bLen_relabel (hf : LocalFacts M N O) (hfin : finiteLabelsB M = true)
    (hb : IsBij M.length σ τ) (hc : RelabelCompat M σ) {lam : List Int} (hlam : IsWW M lam) :
    bLen (relabelCox σ M) N (permW σ M.length lam) = bLen M N lam :=
  (desc_relabel hf hfin hb hc N lam hlam (bLen_lt_of_IsWW hf hlam)).1

/-- The computed lower covers of a relabelled orbit element are the relabelled
    computed lower covers. -/
theorem rawLC_relabel (hf : LocalFacts M N O) (hfin : finiteLabelsB M = true)
    (hb : IsBij M.length σ τ) (hc : RelabelCompat M σ) {lam : List Int} (hlam : IsWW M lam)
    (z' : List Int) :
    z' ∈ rawLC (relabelCox σ M) N (permW σ M.length lam) ↔
      ∃ z, z ∈ rawLC M N lam ∧ permW σ M.length z = z' := by
  obtain ⟨h1, h2, h3⟩ := desc_relabel hf hfin hb hc N lam hlam (bLen_lt_of_IsWW hf hlam)
  have hv : ∀ k ∈ (descentWord (relabelCox σ M) N (permW σ M.length lam)).map σ,
      k < M.length := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    exact hb.map_lt j (h3 j hj)
  have hred : bLen M N (wordWeight M
      ((descentWord (relabelCox σ M) N (permW σ M.length lam)).map σ)) =
      ((descentWord (relabelCox σ M) N (permW σ M.length lam)).map σ).length := by
    rw [h2, List.length_map, h1]
  have hD := delW_reduced hf _ hv hred
  rw [h2] at hD
  have hww : ∀ a, wordWeight (relabelCox σ M)
      ((descentWord (relabelCox σ M) N (permW σ M.length lam)).eraseIdx a) =
      permW σ M.length (wordWeight M
        (((descentWord (relabelCox σ M) N (permW σ M.length lam)).map σ).eraseIdx a)) := by
    intro a
    rw [wordWeight_relabel hb hc _ (fun k hk => h3 k (List.mem_of_mem_eraseIdx hk)),
      map_eraseIdx]
  have hdelW : ∀ a, IsWW M (wordWeight M
      (((descentWord (relabelCox σ M) N (permW σ M.length lam)).map σ).eraseIdx a)) :=
    fun a => IsWW.of_word (fun k hk => hv k (List.mem_of_mem_eraseIdx hk))
  rw [mem_rawLC]
  constructor
  · rintro ⟨a, ha, he, hl⟩
    rw [hww a] at he
    subst he
    rw [bLen_relabel hf hfin hb hc (hdelW a)] at hl
    refine ⟨_, (hD _).mp ((mem_delW M N _ _).mpr ⟨a, by rw [List.length_map]; exact ha, rfl,
      by rw [List.length_map]; exact hl⟩), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, ha, he, hl⟩ := (mem_delW M N _ _).mp ((hD z).mpr hz)
    rw [List.length_map] at ha hl
    refine ⟨a, ha, by rw [hww a, he], ?_⟩
    rw [bLen_relabel hf hfin hb hc (hlam.of_mem_rawLC hz)]
    exact hl

/-! ## The relabelled orbit -/

/-- The descent of `λ` reads back to `λ`: `λ` is reached from `ρ` by its
    descent word. -/
def reachB (M : List (List Nat)) (N : Nat) (lam : List Int) : Bool :=
  weightEq (wordWeight M (descentWord M N lam)) lam

theorem wordWeight_descent (hf : LocalFacts M N O) :
    ∀ (f : Nat) (lam : List Int), IsWW M lam → bLen M N lam < f →
      wordWeight M (descentWord M f lam) = lam
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, lam, hlam, hlt => by
      cases hfn : firstNegative lam with
      | none =>
          rw [descentWord_succ_none M f hfn]
          obtain ⟨s, hs, rfl⟩ := hlam
          exact (eq_rho_of_bLen_zero hf s hs (bLen_zero_of_none hf hfn)).symm
      | some d =>
          have hdl : d < M.length := hlam.length ▸ firstNegative_lt hfn
          have hstep := bLen_step hf hlam hfn
          rw [descentWord_succ_some M f hfn, wordWeight_cons,
            wordWeight_descent hf f _ (hlam.refl hdl) (by omega), reflectWeight_involutive]

theorem reachB_of_IsWW (hf : LocalFacts M N O) {lam : List Int} (h : IsWW M lam) :
    reachB M N lam = true :=
  (weightEq_iff _ _).mpr (wordWeight_descent hf N lam h (bLen_lt_of_IsWW hf h))

theorem IsWW_of_reachB {lam : List Int} (h : reachB M N lam = true) : IsWW M lam := by
  have he := (weightEq_iff _ _).mp h
  have hl : lam.length = M.length := by rw [← he, length_wordWeight]
  refine ⟨_, fun i hi => ?_, he⟩
  have := descentWord_letters M N lam i hi
  rw [hl] at this
  exact this

/-- The relabelled orbit: the orbit elements reached from `ρ`, relabelled. -/
def relabelOrbit (σ : Nat → Nat) (M : List (List Nat)) (N : Nat) (O : List (List Int)) :
    List (List Int) :=
  (O.filter (reachB M N)).map (permW σ M.length)

theorem mem_relabelOrbit (hf : LocalFacts M N O) (lam' : List Int) :
    lam' ∈ relabelOrbit σ M N O ↔ ∃ lam, IsWW M lam ∧ permW σ M.length lam = lam' := by
  unfold relabelOrbit
  rw [List.mem_map]
  constructor
  · rintro ⟨lam, hl, rfl⟩
    exact ⟨lam, IsWW_of_reachB (List.mem_filter.mp hl).2, rfl⟩
  · rintro ⟨lam, hlam, rfl⟩
    exact ⟨lam, List.mem_filter.mpr ⟨hlam.mem hf, reachB_of_IsWW hf hlam⟩, rfl⟩

/-- **Transport.** The facts that a certificate yields for `M` hold for every
    relabelling `σ` of `M` that keeps the orientation of the edges of label
    `4` and `6`, on the relabelled orbit. No certificate is evaluated. -/
theorem localFacts_relabel (hf : LocalFacts M N O) (hfin : finiteLabelsB M = true)
    (hb : IsBij M.length σ τ) (hc : RelabelCompat M σ) :
    LocalFacts (relabelCox σ M) N (relabelOrbit σ M N O) where
  rho_mem := by
    rw [length_relabelCox, ← permW_rho hb, mem_relabelOrbit hf]
    exact ⟨_, IsWW.rho M, rfl⟩
  rho_len := by
    rw [length_relabelCox, ← permW_rho hb, bLen_relabel hf hfin hb hc (IsWW.rho M)]
    exact hf.rho_len
  len_lt := by
    intro lam' h
    obtain ⟨lam, hlam, rfl⟩ := (mem_relabelOrbit hf lam').mp h
    rw [bLen_relabel hf hfin hb hc hlam]
    exact bLen_lt_of_IsWW hf hlam
  refl_mem := by
    intro lam' h i hi
    rw [length_relabelCox] at hi
    obtain ⟨lam, hlam, rfl⟩ := (mem_relabelOrbit hf lam').mp h
    rw [reflect_relabel hb hc hlam.length hi, mem_relabelOrbit hf]
    exact ⟨_, hlam.refl (hb.map_lt i hi), rfl⟩
  refl_len := by
    intro lam' h i hi
    rw [length_relabelCox] at hi
    obtain ⟨lam, hlam, rfl⟩ := (mem_relabelOrbit hf lam').mp h
    rw [reflect_relabel hb hc hlam.length hi,
      bLen_relabel hf hfin hb hc (hlam.refl (hb.map_lt i hi)), bLen_relabel hf hfin hb hc hlam]
    exact hf.refl_len _ (hlam.mem hf) _ (hb.map_lt i hi)
  down := by
    intro lam' h i hi hlt
    rw [length_relabelCox] at hi
    obtain ⟨lam, hlam, rfl⟩ := (mem_relabelOrbit hf lam').mp h
    rw [reflect_relabel hb hc hlam.length hi] at hlt ⊢
    rw [bLen_relabel hf hfin hb hc (hlam.refl (hb.map_lt i hi)),
      bLen_relabel hf hfin hb hc hlam] at hlt
    rw [rawLC_relabel hf hfin hb hc hlam]
    exact ⟨_, hf.down _ (hlam.mem hf) _ (hb.map_lt i hi) hlt, rfl⟩
  up := by
    intro lam' h i hi hnlt z' hz'
    rw [length_relabelCox] at hi
    obtain ⟨lam, hlam, rfl⟩ := (mem_relabelOrbit hf lam').mp h
    rw [reflect_relabel hb hc hlam.length hi] at hnlt hz'
    rw [bLen_relabel hf hfin hb hc (hlam.refl (hb.map_lt i hi)),
      bLen_relabel hf hfin hb hc hlam] at hnlt
    rw [rawLC_relabel hf hfin hb hc (hlam.refl (hb.map_lt i hi))] at hz'
    obtain ⟨z, hz, rfl⟩ := hz'
    have hzW : IsWW M z := (hlam.refl (hb.map_lt i hi)).of_mem_rawLC hz
    rcases hf.up _ (hlam.mem hf) _ (hb.map_lt i hi) hnlt z hz with h1 | h1
    · exact Or.inl (by rw [h1])
    · refine Or.inr ?_
      rw [reflect_relabel hb hc hzW.length hi, rawLC_relabel hf hfin hb hc hlam]
      exact ⟨_, h1, rfl⟩
  thin := by
    intro c' h
    obtain ⟨c, hcW, rfl⟩ := (mem_relabelOrbit hf c').mp h
    obtain ⟨C, hCnd, hCmem, hCthin⟩ := hf.thin c (hcW.mem hf)
    have hCW : ∀ b ∈ C, IsWW M b := fun b hb' => hcW.of_mem_rawLC ((hCmem b).mp hb')
    refine ⟨C.map (permW σ M.length), ?_, ?_, ?_⟩
    · apply nodup_map_of_inj_on _ C hCnd
      intro x hx y hy hxy
      exact permW_inj hb (hCW x hx).length (hCW y hy).length hxy
    · intro b'
      rw [rawLC_relabel hf hfin hb hc hcW, List.mem_map]
      constructor
      · rintro ⟨b, hbC, rfl⟩
        exact ⟨b, (hCmem b).mp hbC, rfl⟩
      · rintro ⟨b, hbc, rfl⟩
        exact ⟨b, (hCmem b).mpr hbc, rfl⟩
    · intro b' hb' a' ha'
      obtain ⟨b, hbC, rfl⟩ := List.mem_map.mp hb'
      rw [rawLC_relabel hf hfin hb hc (hCW b hbC)] at ha'
      obtain ⟨a, ha, rfl⟩ := ha'
      have haW : IsWW M a := (hCW b hbC).of_mem_rawLC ha
      rw [List.filter_map, List.length_map]
      have hcongr : C.filter ((fun b'' => memW (permW σ M.length a)
          (rawLC (relabelCox σ M) N b'')) ∘ permW σ M.length) =
          C.filter (fun b'' => memW a (rawLC M N b'')) := by
        apply List.filter_congr
        intro x hx
        apply Bool.eq_iff_iff.mpr
        simp only [Function.comp]
        rw [memW_iff, memW_iff, rawLC_relabel hf hfin hb hc (hCW x hx)]
        constructor
        · rintro ⟨z, hz, he⟩
          have hzW : IsWW M z := (hCW x hx).of_mem_rawLC hz
          rw [← permW_inj hb hzW.length haW.length he]
          exact hz
        · intro h'
          exact ⟨a, h', rfl⟩
      rw [hcongr]
      exact hCthin b hbC a ha

end Descent

/-! ## Commutation for relabelled matrices -/

section Transport

variable {M : List (List Nat)} {N : Nat} {O : List (List Int)} {σ τ : Nat → Nat}
  {words : List (List Nat)} {p : Nat}

/-- `L-BRUHAT` commutation transported to a relabelling: if `M` has the facts a
    certificate yields, then for every relabelling `σ` that keeps the
    orientation of the edges of label `4` and `6`, every typed input on the
    relabelled matrix has commuting natural rows. -/
theorem bruhat_naturalCommute_relabel (hf : LocalFacts M N O) (hfin : finiteLabelsB M = true)
    (hb : IsBij M.length σ τ) (hc : RelabelCompat M σ)
    (hty : bruhatTyped (relabelCox σ M) words p = true) :
    naturalCommuteBool (naturalRows (bruhatQubits (relabelCox σ M) words p)
      (bruhatVectors (relabelCox σ M) words p)) = true :=
  naturalCommuteBool_of_orthogonal
    (bruhat_naturalOrthogonal_of_localFacts (localFacts_relabel hf hfin hb hc) hty)

theorem wf_bruhatState_relabel (hf : LocalFacts M N O) (hfin : finiteLabelsB M = true)
    (hb : IsBij M.length σ τ) (hc : RelabelCompat M σ)
    (hty : bruhatTyped (relabelCox σ M) words p = true) :
    EncodingWellFormed (bruhatState (relabelCox σ M) words p) :=
  wf_constructedState _ _
    (bruhat_naturalOrthogonal_of_localFacts (localFacts_relabel hf hfin hb hc) hty)

theorem evalExpr_bruhat_relabel (hf : LocalFacts M N O) (hfin : finiteLabelsB M = true)
    (hb : IsBij M.length σ τ) (hc : RelabelCompat M σ)
    (hty : bruhatTyped (relabelCox σ M) words p = true)
    (hcap : MintsWithinCapacity [] (bruhatState (relabelCox σ M) words p).rows.length) :
    EvalExpr (StateExpr.bruhat (relabelCox σ M) words p) (bruhatState (relabelCox σ M) words p) :=
  EvalExpr.bruhat hty (bruhat_naturalCommute_relabel hf hfin hb hc hty) hcap

end Transport

/-! ## The certified class, closed under relabelling -/

/-- Every certified matrix has finite labels. This reads the matrices only;
    no certificate is evaluated. -/
theorem finiteLabels_certified : bruhatCertifiedMatrices.all finiteLabelsB = true := by
  decide +kernel

theorem localFacts_of_certified {M : List (List Nat)} (hM : M ∈ bruhatCertifiedMatrices) :
    ∃ N O, LocalFacts M N O := by
  rcases List.mem_append.mp hM with h | h
  · obtain ⟨N, Ls, hc⟩ := exists_localCert_of_certified h
    exact ⟨N, Ls.flatten, localFacts_of_cert hc⟩
  · obtain ⟨Ls, Ts, Ms, hc⟩ := exists_fastCert_of_certified h
    exact ⟨Ls.length, Ls.flatten, localFacts_of_fastCert hc⟩

/-- `M'` is a relabelling of a certified matrix by a bijection that keeps the
    orientation of the edges of label `4` and `6`. -/
def RelabelCertified (M' : List (List Nat)) : Prop :=
  ∃ M ∈ bruhatCertifiedMatrices, ∃ σ τ : Nat → Nat,
    IsBij M.length σ τ ∧ RelabelCompat M σ ∧ M' = relabelCox σ M

/-- `L-BRUHAT` on every relabelling of a certified matrix that keeps the
    orientation of the edges of label `4` and `6`: for every list of words and
    every `p` with typed input, the natural rows commute. -/
theorem bruhat_naturalCommute_relabelCertified {M' : List (List Nat)} {words : List (List Nat)}
    {p : Nat} (hM : RelabelCertified M') (hty : bruhatTyped M' words p = true) :
    naturalCommuteBool (naturalRows (bruhatQubits M' words p) (bruhatVectors M' words p)) =
      true := by
  obtain ⟨M, hMc, σ, τ, hb, hc, rfl⟩ := hM
  obtain ⟨N, O, hf⟩ := localFacts_of_certified hMc
  exact bruhat_naturalCommute_relabel hf (List.all_eq_true.mp finiteLabels_certified M hMc)
    hb hc hty

theorem wf_bruhatState_relabelCertified {M' : List (List Nat)} {words : List (List Nat)}
    {p : Nat} (hM : RelabelCertified M') (hty : bruhatTyped M' words p = true) :
    EncodingWellFormed (bruhatState M' words p) := by
  obtain ⟨M, hMc, σ, τ, hb, hc, rfl⟩ := hM
  obtain ⟨N, O, hf⟩ := localFacts_of_certified hMc
  exact wf_bruhatState_relabel hf (List.all_eq_true.mp finiteLabels_certified M hMc) hb hc hty

theorem evalExpr_bruhat_relabelCertified {M' : List (List Nat)} {words : List (List Nat)}
    {p : Nat} (hM : RelabelCertified M') (hty : bruhatTyped M' words p = true)
    (hcap : MintsWithinCapacity [] (bruhatState M' words p).rows.length) :
    EvalExpr (StateExpr.bruhat M' words p) (bruhatState M' words p) :=
  EvalExpr.bruhat hty (bruhat_naturalCommute_relabelCertified hM hty) hcap

/-! ## Every labelling of the certified types -/

theorem IsBij.comp {n : Nat} {σ τ φ ψ : Nat → Nat} (h1 : IsBij n σ τ) (h2 : IsBij n φ ψ) :
    IsBij n (fun i => φ (σ i)) (fun i => τ (ψ i)) where
  map_lt i hi := h2.map_lt _ (h1.map_lt i hi)
  inv_lt i hi := h1.inv_lt _ (h2.inv_lt i hi)
  inv_left i hi := by
    rw [h2.inv_left _ (h1.map_lt i hi), h1.inv_left i hi]
  inv_right i hi := by
    rw [h1.inv_right _ (h2.inv_lt i hi), h2.inv_right i hi]

theorem relabelCox_congr {σ σ' : Nat → Nat} (M : List (List Nat))
    (h : ∀ i, i < M.length → σ i = σ' i) : relabelCox σ M = relabelCox σ' M := by
  unfold relabelCox
  apply List.map_congr_left
  intro i hi
  apply List.map_congr_left
  intro j hj
  rw [h i (List.mem_range.mp hi), h j (List.mem_range.mp hj)]

theorem relabelCox_relabelCox {σ φ : Nat → Nat} (M : List (List Nat))
    (hσ : ∀ i, i < M.length → σ i < M.length) :
    relabelCox σ (relabelCox φ M) = relabelCox (fun i => φ (σ i)) M := by
  rw [relabelCox.eq_1 σ (relabelCox φ M), relabelCox.eq_1 (fun i => φ (σ i)) M,
    length_relabelCox]
  apply List.map_congr_left
  intro i hi
  apply List.map_congr_left
  intro j hj
  exact coxLabel_relabelCox φ M (hσ i (List.mem_range.mp hi)) (hσ j (List.mem_range.mp hj))

/-- Every off-diagonal label is symmetric and in `{2, 3}`. -/
def simplyLacedB (M : List (List Nat)) : Bool :=
  (List.range M.length).all (fun a => (List.range M.length).all (fun b =>
    decide (a = b) || (decide (coxLabel M a b = coxLabel M b a) &&
      (decide (coxLabel M a b = 2) || decide (coxLabel M a b = 3)))))

/-- Every off-diagonal label is symmetric, and in `{2, 3}` outside the edge
    `{u, v}`. -/
def flipLabelsB (M : List (List Nat)) (u v : Nat) : Bool :=
  (List.range M.length).all (fun a => (List.range M.length).all (fun b =>
    decide (a = b) || (decide (coxLabel M a b = coxLabel M b a) &&
      (decide (a = u ∧ b = v) || decide (a = v ∧ b = u) ||
        decide (coxLabel M a b = 2) || decide (coxLabel M a b = 3)))))

theorem flipLabels_of {M : List (List Nat)} {u v : Nat} (h : flipLabelsB M u v = true) {a b : Nat}
    (ha : a < M.length) (hb : b < M.length) (hab : a ≠ b) :
    coxLabel M a b = coxLabel M b a ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u) ∨
      coxLabel M a b = 2 ∨ coxLabel M a b = 3) := by
  unfold flipLabelsB at h
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with h2 | ⟨hs, h2⟩
  · exact absurd h2 hab
  · refine ⟨hs, ?_⟩
    rcases h2 with ((h2 | h2) | h2) | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h2))

theorem simplyLaced_of {M : List (List Nat)} (h : simplyLacedB M = true) {a b : Nat}
    (ha : a < M.length) (hb : b < M.length) (hab : a ≠ b) :
    coxLabel M a b = coxLabel M b a ∧ (coxLabel M a b = 2 ∨ coxLabel M a b = 3) := by
  unfold simplyLacedB at h
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with h2 | ⟨hs, h2⟩
  · exact absurd h2 hab
  · exact ⟨hs, h2⟩

theorem IsBij.inj {n : Nat} {σ τ : Nat → Nat} (hb : IsBij n σ τ) {x y : Nat} (hx : x < n)
    (hy : y < n) (h : σ x = σ y) : x = y := by
  rw [← hb.inv_left x hx, ← hb.inv_left y hy, h]

/-- A simply laced certified matrix is certified in every labelling. -/
theorem relabelCertified_of_simplyLaced {M : List (List Nat)} {σ τ : Nat → Nat}
    (hM : M ∈ bruhatCertifiedMatrices) (hsl : simplyLacedB M = true)
    (hb : IsBij M.length σ τ) : RelabelCertified (relabelCox σ M) := by
  refine ⟨M, hM, σ, τ, hb, ?_, rfl⟩
  intro a b ha hbl hab _
  exact simplyLaced_of hsl (hb.map_lt a ha) (hb.map_lt b hbl)
    (fun h => absurd (hb.inj ha hbl h) (by omega))

/-- A certified matrix whose only asymmetric edge is `{u, v}`, `u < v`, and
    whose relabelling by an involution `φ` reversing that edge is certified too,
    is certified in every labelling: a relabelling keeps the orientation of the
    edge, or it is a relabelling of the reversed matrix that keeps it. -/
theorem relabelCertified_of_flip {M : List (List Nat)} {φ σ τ : Nat → Nat} {u v : Nat}
    (hM : M ∈ bruhatCertifiedMatrices) (hM2 : relabelCox φ M ∈ bruhatCertifiedMatrices)
    (hφ : IsBij M.length φ φ) (huv : u < v)
    (hφuv : φ v < φ u) (hfl : flipLabelsB M u v = true) (hb : IsBij M.length σ τ) :
    RelabelCertified (relabelCox σ M) := by
  by_cases h : τ u < τ v
  · refine ⟨M, hM, σ, τ, hb, ?_, rfl⟩
    intro a b ha hbl hab hsba
    obtain ⟨hs, hl⟩ := flipLabels_of hfl (hb.map_lt a ha) (hb.map_lt b hbl)
      (fun h' => absurd (hb.inj ha hbl h') (by omega))
    refine ⟨hs, ?_⟩
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hl | hl
    · omega
    · have ea : a = τ v := by rw [← h1, hb.inv_left a ha]
      have eb : b = τ u := by rw [← h2, hb.inv_left b hbl]
      omega
    · exact Or.inl hl
    · exact Or.inr hl
  · have hφσ : IsBij M.length (fun i => φ (σ i)) (fun i => τ (φ i)) := hb.comp hφ
    refine ⟨relabelCox φ M, hM2, fun i => φ (σ i), fun i => τ (φ i),
      by rw [length_relabelCox]; exact hφσ, ?_, ?_⟩
    · intro a b ha hbl hab hs
      rw [length_relabelCox] at ha hbl
      have hσa := hb.map_lt a ha
      have hσb := hb.map_lt b hbl
      simp only at hs ⊢
      rw [coxLabel_relabelCox φ M (hφ.map_lt _ hσa) (hφ.map_lt _ hσb),
        coxLabel_relabelCox φ M (hφ.map_lt _ hσb) (hφ.map_lt _ hσa),
        hφ.inv_left _ hσa, hφ.inv_left _ hσb]
      obtain ⟨hsym, hl⟩ := flipLabels_of hfl hσa hσb
        (fun h' => absurd (hb.inj ha hbl h') (by omega))
      refine ⟨hsym, ?_⟩
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hl | hl
      · have ea : a = τ u := by rw [← h1, hb.inv_left a ha]
        have eb : b = τ v := by rw [← h2, hb.inv_left b hbl]
        omega
      · rw [h1, h2] at hs
        omega
      · exact Or.inl hl
      · exact Or.inr hl
    · rw [relabelCox_relabelCox M (fun i hi => hφσ.map_lt i hi)]
      apply relabelCox_congr
      intro i hi
      exact (hφ.inv_left _ (hb.map_lt i hi)).symm

/-- The reversal of four nodes. -/
def rev4 (i : Nat) : Nat := 3 - i

theorem isBij_rev4 : IsBij 4 rev4 rev4 where
  map_lt i hi := by unfold rev4; omega
  inv_lt i hi := by unfold rev4; omega
  inv_left i hi := by unfold rev4; omega
  inv_right i hi := by unfold rev4; omega

theorem fastMB4_mem : fastMB4 ∈ bruhatCertifiedMatrices :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem fastMC4_mem : fastMC4 ∈ bruhatCertifiedMatrices :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_self ..)))

theorem fastMF4_mem : fastMF4 ∈ bruhatCertifiedMatrices :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

theorem fastMD4_mem : fastMD4 ∈ bruhatCertifiedMatrices :=
  List.mem_append_right _ (List.mem_cons_self ..)

theorem fastMA5_mem : fastMA5 ∈ bruhatCertifiedMatrices :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))

/-- `A₄`, with its nodes labelled along the path, as certified in
    `BruhatLocal.lean`. -/
def bruhatMA4 : List (List Nat) := [[1, 3, 2, 2], [3, 1, 3, 2], [2, 3, 1, 3], [2, 2, 3, 1]]

theorem bruhatMA4_mem : bruhatMA4 ∈ bruhatCertifiedMatrices := by
  have h : bruhatCertifiedMatrices.any (fun M' => decide (bruhatMA4 = M')) = true := by
    decide +kernel
  obtain ⟨M', hM', he⟩ := List.any_eq_true.mp h
  rw [of_decide_eq_true he]
  exact hM'

/-- The reversal of `B₄` is the certified `C₄`. -/
theorem relabel_rev4_B4 : relabelCox rev4 fastMB4 = fastMC4 := by decide +kernel

/-- `F₄` is its own reversal. -/
theorem relabel_rev4_F4 : relabelCox rev4 fastMF4 = fastMF4 := by decide +kernel

/-- Every labelling of `B₄`. -/
theorem relabelCertified_B4 {σ τ : Nat → Nat} (hb : IsBij 4 σ τ) :
    RelabelCertified (relabelCox σ fastMB4) :=
  relabelCertified_of_flip (u := 2) (v := 3) fastMB4_mem (relabel_rev4_B4 ▸ fastMC4_mem)
    isBij_rev4 (by decide) (by decide) (by decide +kernel) hb

/-- Every labelling of `C₄`. -/
theorem relabelCertified_C4 {σ τ : Nat → Nat} (hb : IsBij 4 σ τ) :
    RelabelCertified (relabelCox σ fastMC4) := by
  rw [← relabel_rev4_B4, relabelCox_relabelCox fastMB4 (fun i hi => hb.map_lt i hi)]
  exact relabelCertified_B4 (hb.comp isBij_rev4)

/-- Every labelling of `F₄`. -/
theorem relabelCertified_F4 {σ τ : Nat → Nat} (hb : IsBij 4 σ τ) :
    RelabelCertified (relabelCox σ fastMF4) :=
  relabelCertified_of_flip (u := 1) (v := 2) fastMF4_mem (relabel_rev4_F4 ▸ fastMF4_mem)
    isBij_rev4 (by decide) (by decide) (by decide +kernel) hb

/-- Every labelling of `A₄`. -/
theorem relabelCertified_A4 {σ τ : Nat → Nat} (hb : IsBij 4 σ τ) :
    RelabelCertified (relabelCox σ bruhatMA4) :=
  relabelCertified_of_simplyLaced bruhatMA4_mem (by decide +kernel) hb

/-- Every labelling of `D₄`. -/
theorem relabelCertified_D4 {σ τ : Nat → Nat} (hb : IsBij 4 σ τ) :
    RelabelCertified (relabelCox σ fastMD4) :=
  relabelCertified_of_simplyLaced fastMD4_mem (by decide +kernel) hb

/-- Every labelling of `A₅`. -/
theorem relabelCertified_A5 {σ τ : Nat → Nat} (hb : IsBij 5 σ τ) :
    RelabelCertified (relabelCox σ fastMA5) :=
  relabelCertified_of_simplyLaced fastMA5_mem (by decide +kernel) hb

end CodeCalculus
