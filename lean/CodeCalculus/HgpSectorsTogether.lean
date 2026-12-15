import CodeCalculus.HgpNonReachability
import CodeCalculus.FamilyTransitions
import CodeCalculus.ConstructorRank
import CodeCalculus.GraftWellFormedness

/-!
# Lemma 3 for the HGP family, and Proposition 7 applied to it (§4.59)

`spec/OPERATIONAL_SEMANTICS.md` §4.59, Lemma 3, says that a member of the
HGP family displays an `X`-row exactly when it displays a `Z`-row. This module
mechanizes the HGP half of that lemma and applies `not_joined_of_rowless`
(Proposition 7) to it.

* `rankBitmasks_eq_zero_iff`: the greedy rank of a list of masks is zero
  exactly when every mask is zero.
* `sectorRows_constructedState_nil_iff`: a well-formed constructed state
  displays no row of a sector exactly when every natural mask of that sector
  is zero (the retained display spans what the natural rows span).
* `hgp_x_rows_nil_iff`, `hgp_z_rows_nil_iff`: for typed inputs, the value of
  `hgp(H₁, H₂)` displays no `X`-row, and no `Z`-row, exactly when both
  matrices are zero. This is the computation of Lemma 3.
* `codeEquiv_sector_nil_iff`: `CodeEquiv` between well-formed states keeps
  whether a sector displays a row.
* `hgpMember_sectorsTogether`: every well-formed member of the HGP family
  satisfies `SectorsTogether` (Lemma 3 for `L-HGP`).
* `hgp_rowless_not_joined`: an elementary command that runs from a
  check-free well-formed state and passes, after each atomic command, only
  through members of the HGP family ends at a check-free state (Proposition 7
  for `L-HGP`).

The lifted half of Lemma 3, and Corollary 2, which also uses the closed form
of `k` and the trivial-group identification of `lift` with `hgp`, are not
mechanized here.
-/

namespace CodeCalculus

/-! ### Greedy rank zero -/

theorem foldl_insertBasis_length_ge (l b : List Nat) :
    b.length ≤ (l.foldl insertBasis b).length := by
  induction l generalizing b with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
      rw [List.foldl_cons]
      refine Nat.le_trans ?_ (ih _)
      show b.length ≤ (if reduceByBasis b x = 0 then b else reduceByBasis b x :: b).length
      split
      · exact Nat.le_refl _
      · exact Nat.le_succ _

theorem insertBasis_nil (x : Nat) : insertBasis [] x = if x = 0 then [] else [x] := rfl

theorem rankBitmasks_eq_zero_iff (l : List Nat) : rankBitmasks l = 0 ↔ ∀ x ∈ l, x = 0 := by
  unfold rankBitmasks
  induction l with
  | nil => exact ⟨fun _ _ hx => (nomatch hx), fun _ => rfl⟩
  | cons x xs ih =>
      rw [List.foldl_cons, insertBasis_nil]
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte]
        rw [ih]
        constructor
        · intro h y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · first | rfl | exact hx
          · exact h y hy
        · intro h y hy
          exact h y (List.mem_cons_of_mem _ hy)
      · simp only [hx, ↓reduceIte]
        constructor
        · intro h
          have := foldl_insertBasis_length_ge xs [x]
          rw [h] at this
          exact absurd this (by simp)
        · intro h
          exact absurd (h x (List.mem_cons_self ..)) hx

/-! ### Constructed states -/

theorem sectorRows_constructedState_nil_iff (n : Nat) (vs : List (Sector × List Bool))
    (hwf : EncodingWellFormed (constructedState n vs)) (σ : Sector) :
    sectorRows (constructedState n vs) σ = [] ↔ ∀ x ∈ naturalMasks n vs σ, x = 0 := by
  rw [← rankBitmasks_eq_zero_iff, ← sectorRank_constructedState,
    sectorRank_eq_length_of_I2 _ hwf.1 hwf.2.1 hwf.2.2.2.2.2.2.2 σ]
  exact List.length_eq_zero_iff.symm

/-- A mask of a vector of length `n` is zero exactly when every entry is
    `false`. -/
theorem vecMask_eq_zero_iff (n : Nat) (v : List Bool) (hv : v.length = n) :
    vecMask n v = 0 ↔ ∀ e ∈ v, e = false := by
  constructor
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hb := testBit_vecMask n v i
    rw [h, Nat.zero_testBit] at hb
    have hin : i < n := hv ▸ hi
    rw [decide_eq_true hin, Bool.true_and, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some] at hb
    exact hb.symm
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_vecMask, Nat.zero_testBit]
    cases hi : decide (i < n) with
    | false => rfl
    | true =>
        have hin : i < v.length := hv ▸ of_decide_eq_true hi
        rw [Bool.true_and, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin,
          Option.getD_some]
        exact h _ (List.getElem_mem hin)

/-! ### The natural rows of `hgp(H₁, H₂)` -/

theorem hgpXVector_length (H1 H2 : List (List Bool)) (aj : Nat × Nat) :
    (hgpXVector H1 H2 aj).length = hgpQubits H1 H2 := by
  unfold hgpXVector hgpQubits
  rw [List.length_append, List.length_map, List.length_map, length_indexPairs,
    length_indexPairs]

theorem hgpZVector_length (H1 H2 : List (List Bool)) (ib : Nat × Nat) :
    (hgpZVector H1 H2 ib).length = hgpQubits H1 H2 := by
  unfold hgpZVector hgpQubits
  rw [List.length_append, List.length_map, List.length_map, length_indexPairs,
    length_indexPairs]

theorem filter_map_all {α β : Type} (l : List α) (f : α → β) (p : β → Bool)
    (h : ∀ a, p (f a) = true) : (l.map f).filter p = l.map f := by
  induction l with
  | nil => rfl
  | cons a as ih => rw [List.map_cons, List.filter_cons_of_pos (h a), ih]

theorem filter_map_none {α β : Type} (l : List α) (f : α → β) (p : β → Bool)
    (h : ∀ a, p (f a) = false) : (l.map f).filter p = [] := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      rw [List.map_cons, List.filter_cons_of_neg (by rw [h a]; exact Bool.false_ne_true), ih]

theorem naturalMasks_hgp_X (H1 H2 : List (List Bool)) :
    naturalMasks (hgpQubits H1 H2) (hgpVectors H1 H2) Sector.X =
      (indexPairs H1.length (matCols H2)).map
        (fun aj => vecMask (hgpQubits H1 H2) (hgpXVector H1 H2 aj)) := by
  unfold naturalMasks hgpVectors
  rw [List.filter_append, filter_map_all _ _ _ (fun _ => rfl),
    filter_map_none _ _ _ (fun _ => rfl), List.append_nil, List.map_map]
  rfl

theorem naturalMasks_hgp_Z (H1 H2 : List (List Bool)) :
    naturalMasks (hgpQubits H1 H2) (hgpVectors H1 H2) Sector.Z =
      (indexPairs (matCols H1) H2.length).map
        (fun ib => vecMask (hgpQubits H1 H2) (hgpZVector H1 H2 ib)) := by
  unfold naturalMasks hgpVectors
  rw [List.filter_append, filter_map_none _ _ _ (fun _ => rfl),
    filter_map_all _ _ _ (fun _ => rfl), List.nil_append, List.map_map]
  rfl

/-- Both matrices are zero on their index range. -/
def BothZero (H1 H2 : List (List Bool)) : Prop :=
  (∀ a i, a < H1.length → i < matCols H1 → matEntry H1 a i = false) ∧
  (∀ b j, b < H2.length → j < matCols H2 → matEntry H2 b j = false)

theorem hgpXVector_zero_iff (H1 H2 : List (List Bool)) (a j : Nat) :
    (∀ e ∈ hgpXVector H1 H2 (a, j), e = false) ↔
      (∀ i, i < matCols H1 → j < matCols H2 → matEntry H1 a i = false) ∧
      (∀ b, a < H1.length → b < H2.length → matEntry H2 b j = false) := by
  unfold hgpXVector
  constructor
  · intro h
    refine ⟨fun i hi hj => ?_, fun b ha hb => ?_⟩
    · have := h _ (List.mem_append_left _
        (List.mem_map.mpr ⟨(i, j), mem_indexPairs.mpr ⟨hi, hj⟩, rfl⟩))
      simpa using this
    · have := h _ (List.mem_append_right _
        (List.mem_map.mpr ⟨(a, b), mem_indexPairs.mpr ⟨ha, hb⟩, rfl⟩))
      simpa using this
  · rintro ⟨h1, h2⟩ e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨⟨i, j'⟩, hij, rfl⟩ := List.mem_map.mp he
      obtain ⟨hi, hj⟩ := mem_indexPairs.mp hij
      by_cases hjj : j' = j
      · subst hjj
        simp [h1 i hi hj]
      · simp [hjj]
    · obtain ⟨⟨a', b⟩, hab, rfl⟩ := List.mem_map.mp he
      obtain ⟨ha, hb⟩ := mem_indexPairs.mp hab
      by_cases haa : a' = a
      · subst haa
        simp [h2 b ha hb]
      · simp [haa]

theorem hgpZVector_zero_iff (H1 H2 : List (List Bool)) (i b : Nat) :
    (∀ e ∈ hgpZVector H1 H2 (i, b), e = false) ↔
      (∀ j, i < matCols H1 → j < matCols H2 → matEntry H2 b j = false) ∧
      (∀ a, a < H1.length → b < H2.length → matEntry H1 a i = false) := by
  unfold hgpZVector
  constructor
  · intro h
    refine ⟨fun j hi hj => ?_, fun a ha hb => ?_⟩
    · have := h _ (List.mem_append_left _
        (List.mem_map.mpr ⟨(i, j), mem_indexPairs.mpr ⟨hi, hj⟩, rfl⟩))
      simpa using this
    · have := h _ (List.mem_append_right _
        (List.mem_map.mpr ⟨(a, b), mem_indexPairs.mpr ⟨ha, hb⟩, rfl⟩))
      simpa using this
  · rintro ⟨h1, h2⟩ e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨⟨i', j⟩, hij, rfl⟩ := List.mem_map.mp he
      obtain ⟨hi, hj⟩ := mem_indexPairs.mp hij
      by_cases hii : i' = i
      · subst hii
        simp [h1 j hi hj]
      · simp [hii]
    · obtain ⟨⟨a, b'⟩, hab, rfl⟩ := List.mem_map.mp he
      obtain ⟨ha, hb⟩ := mem_indexPairs.mp hab
      by_cases hbb : b' = b
      · subst hbb
        simp [h2 a ha hb]
      · simp [hbb]

/-- §4.59, Lemma 3, `X` side: for nonempty matrices, the natural `X`-rows of
    `hgp(H₁, H₂)` all vanish exactly when both matrices are zero. -/
theorem hgp_x_masks_zero_iff (H1 H2 : List (List Bool))
    (hm1 : 1 ≤ H1.length) (hn2 : 1 ≤ matCols H2) :
    (∀ x ∈ naturalMasks (hgpQubits H1 H2) (hgpVectors H1 H2) Sector.X, x = 0) ↔
      BothZero H1 H2 := by
  rw [naturalMasks_hgp_X]
  constructor
  · intro h
    have hv : ∀ a j, a < H1.length → j < matCols H2 →
        ∀ e ∈ hgpXVector H1 H2 (a, j), e = false := by
      intro a j ha hj
      refine (vecMask_eq_zero_iff _ _ (hgpXVector_length H1 H2 (a, j))).mp ?_
      exact h _ (List.mem_map_of_mem (mem_indexPairs.mpr ⟨ha, hj⟩))
    refine ⟨fun a i ha hi => ?_, fun b j hb hj => ?_⟩
    · exact ((hgpXVector_zero_iff H1 H2 a 0).mp (hv a 0 ha hn2)).1 i hi hn2
    · exact ((hgpXVector_zero_iff H1 H2 0 j).mp (hv 0 j hm1 hj)).2 b hm1 hb
  · rintro ⟨h1, h2⟩ x hx
    obtain ⟨⟨a, j⟩, haj, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ha, hj⟩ := mem_indexPairs.mp haj
    refine (vecMask_eq_zero_iff _ _ (hgpXVector_length H1 H2 (a, j))).mpr ?_
    exact (hgpXVector_zero_iff H1 H2 a j).mpr
      ⟨fun i hi _ => h1 a i ha hi, fun b _ hb => h2 b j hb hj⟩

/-- §4.59, Lemma 3, `Z` side. -/
theorem hgp_z_masks_zero_iff (H1 H2 : List (List Bool))
    (hn1 : 1 ≤ matCols H1) (hm2 : 1 ≤ H2.length) :
    (∀ x ∈ naturalMasks (hgpQubits H1 H2) (hgpVectors H1 H2) Sector.Z, x = 0) ↔
      BothZero H1 H2 := by
  rw [naturalMasks_hgp_Z]
  constructor
  · intro h
    have hv : ∀ i b, i < matCols H1 → b < H2.length →
        ∀ e ∈ hgpZVector H1 H2 (i, b), e = false := by
      intro i b hi hb
      refine (vecMask_eq_zero_iff _ _ (hgpZVector_length H1 H2 (i, b))).mp ?_
      exact h _ (List.mem_map_of_mem (mem_indexPairs.mpr ⟨hi, hb⟩))
    refine ⟨fun a i ha hi => ?_, fun b j hb hj => ?_⟩
    · exact ((hgpZVector_zero_iff H1 H2 i 0).mp (hv i 0 hi hm2)).2 a ha hm2
    · exact ((hgpZVector_zero_iff H1 H2 0 b).mp (hv 0 b hn1 hb)).1 j hn1 hj
  · rintro ⟨h1, h2⟩ x hx
    obtain ⟨⟨i, b⟩, hib, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hi, hb⟩ := mem_indexPairs.mp hib
    refine (vecMask_eq_zero_iff _ _ (hgpZVector_length H1 H2 (i, b))).mpr ?_
    exact (hgpZVector_zero_iff H1 H2 i b).mpr
      ⟨fun j _ hj => h2 b j hb hj, fun a ha _ => h1 a i ha hi⟩

/-- The value of a typed `hgp(H₁, H₂)` displays an `X`-row exactly when it
    displays a `Z`-row. -/
theorem hgpState_sectorsTogether {H1 H2 : List (List Bool)}
    (h1 : binaryMatrixTyped H1 = true) (h2 : binaryMatrixTyped H2 = true) :
    SectorsTogether (hgpState H1 H2) := by
  obtain ⟨hm1, hn1⟩ := typed_pos h1
  obtain ⟨hm2, hn2⟩ := typed_pos h2
  have hwf := wf_hgpState H1 H2
  unfold SectorsTogether hgpState
  unfold hgpState at hwf
  rw [sectorRows_constructedState_nil_iff _ _ hwf, sectorRows_constructedState_nil_iff _ _ hwf,
    hgp_x_masks_zero_iff H1 H2 hm1 hn2, hgp_z_masks_zero_iff H1 H2 hn1 hm2]

/-! ### Transfer along `CodeEquiv` -/

/-- A well-formed state whose rows of a sector all lie, over some list `Q`
    with the same labels as its namespace, in the span of no row, displays
    no row of that sector. -/
theorem sector_nil_of_spanLE_nil_on {u : CodeState} (hwf : EncodingWellFormed u)
    {Q : List Nat} (hQ : ∀ q, q ∈ u.Q ↔ q ∈ Q) {σ : Sector}
    (h : SpanLE Q (sectorRows u σ) []) : sectorRows u σ = [] := by
  cases hrows : sectorRows u σ with
  | nil => rfl
  | cons τ rest =>
      have hτ : τ ∈ sectorRows u σ := by rw [hrows]; exact List.Mem.head _
      have hτrows := (mem_sectorRows hτ).1
      have hin := h _ (inSpanRows_of_mem Q hτ)
      obtain ⟨cs, _, hpt⟩ := (inSpanRows_rowVector_iff Q [] τ).mp hin
      have hall : ∀ q ∈ u.Q, τ.support.contains q = false := by
        intro q hq
        rw [← hpt q ((hQ q).mp hq)]
        simp [pointCombine]
      exact absurd (support_nil_of_all_false (supports_subset_of_wf hwf τ hτrows) hall)
        (support_ne_nil_of_wf hwf hτrows)

/-- `CodeEquiv` between well-formed states keeps whether a sector displays a
    row. -/
theorem codeEquiv_sector_nil_iff {s t : CodeState} (hs : EncodingWellFormed s)
    (ht : EncodingWellFormed t) (h : CodeEquiv s t) (σ : Sector) :
    sectorRows s σ = [] ↔ sectorRows t σ = [] := by
  obtain ⟨sig, hok, hQ, hspan⟩ := h
  have hs' := wf_relabelState hs hok
  constructor
  · intro hnil
    have hnil' : sectorRows (relabelState s sig) σ = [] := by
      rw [sectorRows_relabelState, hnil]; rfl
    have h2 := (hspan σ).2
    rw [hnil'] at h2
    exact sector_nil_of_spanLE_nil ht h2
  · intro hnil
    have h1 := (hspan σ).1
    rw [hnil] at h1
    have hnil' := sector_nil_of_spanLE_nil_on hs' hQ h1
    rw [sectorRows_relabelState] at hnil'
    exact List.map_eq_nil_iff.mp hnil'

/-! ### Lemma 3 and Proposition 7 for `L-HGP` -/

/-- §4.59, Lemma 3, for `L-HGP`: every well-formed member of the HGP family
    displays an `X`-row exactly when it displays a `Z`-row. -/
theorem hgpMember_sectorsTogether {s : CodeState} (hs : EncodingWellFormed s)
    (hm : HgpMember s) : SectorsTogether s := by
  obtain ⟨H1, H2, t, ht, heq⟩ := hm
  cases ht with
  | hgp h1 h2 _ =>
      have htog := hgpState_sectorsTogether h1 h2
      have hwf := wf_hgpState H1 H2
      unfold SectorsTogether at htog ⊢
      rw [codeEquiv_sector_nil_iff hs hwf heq Sector.X,
        codeEquiv_sector_nil_iff hs hwf heq Sector.Z]
      exact htog

/-- §4.59, Proposition 7, for `L-HGP`: an elementary command that runs from
    a well-formed check-free state and passes, after each atomic command,
    only through members of the HGP family ends at a check-free state. So a
    check-free member is joined inside the family to no member that displays
    a row. -/
theorem hgp_rowless_not_joined {m : Command} {s t : CodeState} {cs : List CodeState}
    (hm : Elementary m) (h : Trace m s cs t) (hwf : EncodingWellFormed s)
    (hs : s.rows = []) (hcs : ∀ c ∈ cs, HgpMember c) : t.rows = [] :=
  not_joined_of_rowless (fun c => EncodingWellFormed c ∧ HgpMember c)
    (fun _ hc => hgpMember_sectorsTogether hc.1 hc.2) hm h hs
    (fun c hc => ⟨trace_wf h hwf c hc, hcs c hc⟩)

end CodeCalculus
