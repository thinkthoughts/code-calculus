import CodeCalculus.ConstructorAssembly
import CodeCalculus.ConstructorRankTyped

/-!
# `L-MONOMIAL`: commutation and `k = |Γ|`

The Lean counterpart of `spec/OPERATIONAL_SEMANTICS.md` §4.51 for
`monomial(m; Δ; Γ)` (`OBL-BRUHAT-MONOMIAL-BOOTSTRAP`).

* Commutation. The natural rows of `monomialVectors` have pairwise even
  overlap across the sectors for every input (`monomial_naturalCommute`). So
  the commutation premise of `EvalExpr.monomial` is derived, not assumed
  (`evalExpr_monomial_of_typed`), and the constructed state is well-formed
  with no hypothesis (`wf_monomialState`). The proof is the one of §4.51: the
  rows vanish on `Γ` because `Γ` is a downset, the overlap of the rows of
  `A ∈ Δ` and `B ∈ Δ^⊥` counts the points above `A ∪ B`, and `A ∪ B` misses a
  coordinate because `Δ` is a downset and `B ∈ Δ^⊥`. That count is a power of
  two above `1`, hence even (`coverAll_count_even`).
* `k = |Γ|`. On typed input (`Γ ⊆ Δ ⊆ Δ^⊥`) the natural rows of each sector
  are independent: listed in increasing bitmask order, each row has a pivot,
  the point equal to its own monomial, that no later row touches
  (`independentMasks_cons_pivot`). With `|Δ^⊥| = 2^m - |Δ|`
  (`length_dualDownset`) the rank bookkeeping gives `k = |Γ|`
  (`monomialState_k`, `evalExpr_monomial_k_closed`).

Every proof avoids `Classical.choice`: `Nat.testBit_two_pow_sub_succ` and
`List.all_eq_false` are replaced by `testBit_compl_of_add` and an explicit
case split on `List.any`.
-/

namespace CodeCalculus

/-! ## The commutation test from orthogonality -/

/-- Pairwise even overlap across the sectors gives the boolean commutation
    test of the rules (the converse of `naturalOrthogonal_of_commuteBool`). -/
theorem naturalCommuteBool_of_orthogonal {rows : List (Sector × List Nat)}
    (h : NaturalOrthogonal rows) : naturalCommuteBool rows = true := by
  unfold naturalCommuteBool
  rw [List.all_eq_true]
  intro x hx
  rw [List.all_eq_true]
  intro y hy
  rw [Bool.or_eq_true]
  cases hxs : x.1 <;> cases hys : y.1
  · exact Or.inl (decide_eq_true rfl)
  · refine Or.inr ?_
    rw [h x hx y hy (by rw [hxs, hys]; rfl)]
    rfl
  · refine Or.inr ?_
    rw [h x hx y hy (by rw [hxs, hys]; rfl)]
    rfl
  · exact Or.inl (decide_eq_true rfl)

/-! ## Bit facts -/

/-- `a ⊆ x` as bit sets. -/
def SubBits (a x : Nat) : Prop := ∀ j, a.testBit j = true → x.testBit j = true

theorem beq_and_iff_subBits (x a : Nat) : (x &&& a == a) = true ↔ SubBits a x := by
  constructor
  · intro h j hj
    have h' : x &&& a = a := Nat.eq_of_beq_eq_true h
    rw [← h', Nat.testBit_and] at hj
    exact (Bool.and_eq_true _ _ ▸ hj).1
  · intro h
    have h' : x &&& a = a := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and]
      cases ha : a.testBit j with
      | false => exact Bool.and_false _
      | true => rw [h j ha]; rfl
    rw [h']
    exact Nat.beq_refl a

theorem beq_and_iff_subBits' (y M : Nat) : (y &&& M == y) = true ↔ SubBits y M := by
  rw [Nat.and_comm]
  exact beq_and_iff_subBits M y

theorem subBits_le {a x : Nat} (h : SubBits a x) : a ≤ x := by
  have h' : x &&& a = a := Nat.eq_of_beq_eq_true ((beq_and_iff_subBits x a).mpr h)
  rw [← h']
  exact Nat.and_le_left

theorem testBit_eq_false_of_lt_two_pow {a m j : Nat} (ha : a < 2 ^ m) (hj : m ≤ j) :
    a.testBit j = false := by
  cases h : a.testBit j with
  | false => rfl
  | true =>
      have h1 := Nat.ge_two_pow_of_testBit h
      have h2 : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
      omega

/-- The bits of `c` with `c + b + 1 = 2^m` are the complement of those of `b`
    below `m` (`Nat.testBit_two_pow_sub_succ` without `Classical.choice`). -/
theorem testBit_compl_of_add : ∀ (m c b : Nat), c + b + 1 = 2 ^ m → ∀ j,
    c.testBit j = (decide (j < m) && !b.testBit j)
  | 0, c, b, h, j => by
      have hc : c = 0 := by rw [Nat.pow_zero] at h; omega
      rw [hc, Nat.zero_testBit]
      exact (Bool.and_eq_false_imp.mpr (fun hlt => absurd (of_decide_eq_true hlt)
        (Nat.not_lt_zero j))).symm
  | m + 1, c, b, h, 0 => by
      rw [Nat.testBit_zero, Nat.testBit_zero]
      have hpos := Nat.two_pow_pos m
      rw [Nat.pow_succ] at h
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · have hc : c % 2 = 1 := by omega
        rw [hc, hb]
        rfl
      · have hc : c % 2 = 0 := by omega
        rw [hc, hb]
        rfl
  | m + 1, c, b, h, j + 1 => by
      rw [Nat.testBit_add_one, Nat.testBit_add_one]
      have hpos := Nat.two_pow_pos m
      rw [Nat.pow_succ] at h
      rw [testBit_compl_of_add m (c / 2) (b / 2) (by omega) j]
      rw [decide_eq_decide.mpr Nat.succ_lt_succ_iff.symm]

/-! ## Counting the points above a set that misses a coordinate -/

/-- `x` has every bit `j < m` with `r j`. -/
def coverAll (r : Nat → Bool) (m x : Nat) : Bool :=
  (List.range m).all (fun j => !r j || x.testBit j)

theorem coverAll_succ (r : Nat → Bool) (m x : Nat) :
    coverAll r (m + 1) x = (coverAll r m x && (!r m || x.testBit m)) := by
  unfold coverAll
  rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]

theorem coverAll_congr (r : Nat → Bool) (m x y : Nat)
    (h : ∀ j, j < m → x.testBit j = y.testBit j) : coverAll r m x = coverAll r m y := by
  unfold coverAll
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro H j hj
    rw [← h j (List.mem_range.mp hj)]
    exact H j hj
  · intro H j hj
    rw [h j (List.mem_range.mp hj)]
    exact H j hj

/-- If `r` misses some coordinate `i < m`, an even number of points of
    `𝔽₂^m` cover `r`. -/
theorem coverAll_count_even : ∀ (m : Nat) (r : Nat → Bool) (i : Nat), i < m → r i = false →
    ((List.range (2 ^ m)).filter (coverAll r m)).length % 2 = 0
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | m + 1, r, i, hi, hri => by
      have hsplit : List.range (2 ^ (m + 1)) =
          List.range (2 ^ m) ++ (List.range (2 ^ m)).map (fun x => 2 ^ m + x) := by
        rw [Nat.pow_succ, Nat.mul_two]
        exact List.range_add
      rw [hsplit, List.filter_append, List.length_append, List.filter_map, List.length_map]
      have hlo : (List.range (2 ^ m)).filter (coverAll r (m + 1)) =
          (List.range (2 ^ m)).filter (fun x => coverAll r m x && !r m) := by
        apply List.filter_congr
        intro x hx
        rw [coverAll_succ, Nat.testBit_lt_two_pow (List.mem_range.mp hx), Bool.or_false]
      have hhi : (List.range (2 ^ m)).filter (coverAll r (m + 1) ∘ (fun x => 2 ^ m + x)) =
          (List.range (2 ^ m)).filter (coverAll r m) := by
        apply List.filter_congr
        intro x hx
        show coverAll r (m + 1) (2 ^ m + x) = coverAll r m x
        rw [coverAll_succ, Nat.testBit_two_pow_add_eq,
          Nat.testBit_lt_two_pow (List.mem_range.mp hx), Bool.not_false, Bool.or_true,
          Bool.and_true]
        exact coverAll_congr r m _ _ (fun j hj => Nat.testBit_two_pow_add_gt hj x)
      rw [hlo, hhi]
      cases hrm : r m with
      | false =>
          have h1 : (List.range (2 ^ m)).filter (fun x => coverAll r m x && !false) =
              (List.range (2 ^ m)).filter (coverAll r m) :=
            List.filter_congr (fun x _ => Bool.and_true _)
          rw [h1]
          omega
      | true =>
          have h1 : (List.range (2 ^ m)).filter (fun x => coverAll r m x && !true) = [] :=
            filter_eq_nil_of_forall_not (fun x _ hx => by
              rw [Bool.not_true, Bool.and_false] at hx
              exact Bool.false_ne_true hx)
          have him : i < m := by
            rcases Nat.lt_or_ge i m with h | h
            · exact h
            · have : i = m := by omega
              rw [this, hrm] at hri
              exact absurd hri (by decide : true ≠ false)
          rw [h1, List.length_nil, Nat.zero_add]
          exact coverAll_count_even m r i him hri

/-! ## Downsets of `𝔽₂^m` -/

theorem mem_downClosure {m : Nat} {gens : List (List Nat)} {x : Nat} :
    x ∈ downClosure m gens ↔
      x < 2 ^ m ∧ ∃ g ∈ gens, SubBits x (indexMask g) := by
  unfold downClosure
  rw [List.mem_filter, List.mem_range, List.any_eq_true]
  constructor
  · rintro ⟨h1, g, hg, h2⟩
    exact ⟨h1, g, hg, (beq_and_iff_subBits' x _).mp h2⟩
  · rintro ⟨h1, g, hg, h2⟩
    exact ⟨h1, g, hg, (beq_and_iff_subBits' x _).mpr h2⟩

/-- A down-closure is a downset. -/
theorem downClosure_down {m : Nat} {gens : List (List Nat)} {x y : Nat}
    (hx : x ∈ downClosure m gens) (hyx : SubBits y x) : y ∈ downClosure m gens := by
  obtain ⟨hlt, g, hg, hsub⟩ := mem_downClosure.mp hx
  exact mem_downClosure.mpr ⟨Nat.lt_of_le_of_lt (subBits_le hyx) hlt, g, hg,
    fun j hj => hsub j (hyx j hj)⟩

theorem lt_of_mem_downClosure {m : Nat} {gens : List (List Nat)} {x : Nat}
    (hx : x ∈ downClosure m gens) : x < 2 ^ m :=
  (mem_downClosure.mp hx).1

theorem mem_dualDownset {m : Nat} {D : List Nat} {b : Nat} :
    b ∈ dualDownset m D ↔ b < 2 ^ m ∧ D.contains (2 ^ m - 1 - b) = false := by
  unfold dualDownset
  rw [List.mem_filter, List.mem_range, Bool.not_eq_true']

theorem contains_eq_false_of_not_mem {l : List Nat} {x : Nat} (h : x ∉ l) :
    l.contains x = false := by
  cases hc : l.contains x with
  | false => rfl
  | true => exact absurd (List.contains_iff_mem.mp hc) h

/-- Some coordinate `i < m` lies in neither `a ∈ Δ` nor `b ∈ Δ^⊥`. -/
theorem monomial_free_bit {m : Nat} {delta : List (List Nat)} {a b : Nat}
    (ha : a ∈ downClosure m delta) (hb : b ∈ dualDownset m (downClosure m delta)) :
    ∃ i, i < m ∧ (a.testBit i || b.testBit i) = false := by
  obtain ⟨hblt, hbD⟩ := mem_dualDownset.mp hb
  cases hany : (List.range m).any (fun j => !(a.testBit j || b.testBit j)) with
  | true =>
      obtain ⟨i, hi, hp⟩ := List.any_eq_true.mp hany
      refine ⟨i, List.mem_range.mp hi, ?_⟩
      cases h : (a.testBit i || b.testBit i) with
      | false => rfl
      | true => rw [h] at hp; exact absurd hp Bool.false_ne_true
  | false =>
      exfalso
      have hall : ∀ j, j < m → (a.testBit j || b.testBit j) = true := by
        intro j hj
        cases h : (a.testBit j || b.testBit j) with
        | true => rfl
        | false =>
            have : (List.range m).any (fun j => !(a.testBit j || b.testBit j)) = true :=
              List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, by rw [h]; rfl⟩
            rw [hany] at this
            exact absurd this Bool.false_ne_true
      have hpos := Nat.two_pow_pos m
      have hc := testBit_compl_of_add m (2 ^ m - 1 - b) b (by omega)
      have hsub : SubBits (2 ^ m - 1 - b) a := by
        intro j hj
        rw [hc j, Bool.and_eq_true] at hj
        have hjm := of_decide_eq_true hj.1
        have hbj : b.testBit j = false := by
          cases h : b.testBit j with
          | false => rfl
          | true => rw [h] at hj; exact absurd hj.2 Bool.false_ne_true
        have := hall j hjm
        rw [hbj, Bool.or_false] at this
        exact this
      have hmem := downClosure_down ha hsub
      rw [List.contains_iff_mem.mpr hmem] at hbD
      exact (by decide : true ≠ false) hbD

/-! ## The overlap of two natural rows -/

section MonomialOverlap

variable (m : Nat) (delta gamma : List (List Nat))

/-- A row of `monomialVectors`: `ev(x^a)` on the unpunctured points. -/
def monomialRow (a : Nat) : List Bool :=
  (monomialPoints m gamma).map (fun x => x &&& a == a)

theorem length_monomialRow (a : Nat) :
    (monomialRow m gamma a).length = (monomialPoints m gamma).length := by
  unfold monomialRow
  rw [List.length_map]

/-- The `X`-monomials `Δ \ Γ`, in increasing order. -/
def monomialXs : List Nat :=
  (downClosure m delta).filter (fun a => !(downClosure m gamma).contains a)

/-- The `Z`-monomials `Δ^⊥ \ Γ`, in increasing order. -/
def monomialZs : List Nat :=
  (dualDownset m (downClosure m delta)).filter (fun a => !(downClosure m gamma).contains a)

theorem monomialVectors_eq :
    monomialVectors m delta gamma =
      ((monomialXs m delta gamma).map (monomialRow m gamma)).map (fun v => (Sector.X, v)) ++
      ((monomialZs m delta gamma).map (monomialRow m gamma)).map (fun v => (Sector.Z, v)) := by
  unfold monomialVectors
  rw [List.map_map, List.map_map]
  rfl

/-- A point above a monomial outside the downset `Γ` lies outside `Γ`. -/
theorem not_mem_gamma_of_above {a x : Nat}
    (ha : a ∉ downClosure m gamma) (hax : SubBits a x) : x ∉ downClosure m gamma :=
  fun hx => ha (downClosure_down hx hax)

/-- The overlap of the row of `a ∈ Δ \ Γ` and the row of `b ∈ Δ^⊥ \ Γ` is
    even. -/
theorem monomial_cross {a b : Nat} (ha : a ∈ monomialXs m delta gamma)
    (hb : b ∈ monomialZs m delta gamma) :
    dotPar (monomialRow m gamma a) (monomialRow m gamma b) % 2 = 0 := by
  unfold monomialXs at ha
  unfold monomialZs at hb
  rw [List.mem_filter] at ha hb
  have haD := ha.1
  have hbD := hb.1
  have haG : a ∉ downClosure m gamma := fun h => by
    have := ha.2
    rw [List.contains_iff_mem.mpr h] at this
    exact Bool.false_ne_true this
  have halt := lt_of_mem_downClosure haD
  have hblt := (mem_dualDownset.mp hbD).1
  obtain ⟨i, hi, hri⟩ := monomial_free_bit haD hbD
  unfold monomialRow
  rw [dotPar_map_map_gen]
  unfold monomialPoints
  rw [List.filter_filter]
  have hcongr : (List.range (2 ^ m)).filter
      (fun x => ((x &&& a == a) && (x &&& b == b)) && !(downClosure m gamma).contains x) =
      (List.range (2 ^ m)).filter (coverAll (fun j => a.testBit j || b.testBit j) m) := by
    apply List.filter_congr
    intro x _
    rw [Bool.eq_iff_iff]
    unfold coverAll
    rw [List.all_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_and_iff_subBits,
      beq_and_iff_subBits]
    constructor
    · rintro ⟨⟨hax, hbx⟩, _⟩ j _
      show (!(a.testBit j || b.testBit j) || x.testBit j) = true
      cases hj : (a.testBit j || b.testBit j) with
      | false => rfl
      | true =>
          rw [Bool.not_true, Bool.false_or]
          rcases Bool.or_eq_true _ _ ▸ hj with h | h
          · exact hax j h
          · exact hbx j h
    · intro H
      have hcov : ∀ j, (a.testBit j || b.testBit j) = true → x.testBit j = true := by
        intro j hj
        rcases Nat.lt_or_ge j m with hjm | hjm
        · have := H j (List.mem_range.mpr hjm)
          change (!(a.testBit j || b.testBit j) || x.testBit j) = true at this
          rw [hj, Bool.not_true, Bool.false_or] at this
          exact this
        · rw [testBit_eq_false_of_lt_two_pow halt hjm,
            testBit_eq_false_of_lt_two_pow hblt hjm] at hj
          exact absurd hj Bool.false_ne_true
      have hax : SubBits a x := fun j h => hcov j (by rw [h]; rfl)
      have hbx : SubBits b x := fun j h => hcov j (by rw [h, Bool.or_true])
      refine ⟨⟨hax, hbx⟩, ?_⟩
      rw [contains_eq_false_of_not_mem (not_mem_gamma_of_above m gamma haG hax)]
      rfl
  rw [hcongr]
  exact coverAll_count_even m _ i hi hri

end MonomialOverlap

/-- `L-MONOMIAL`: the natural rows have pairwise even overlap across the
    sectors for every input (§4.51). -/
theorem monomial_naturalOrthogonal (m : Nat) (delta gamma : List (List Nat)) :
    NaturalOrthogonal (naturalRows (monomialPoints m gamma).length
      (monomialVectors m delta gamma)) := by
  rw [monomialVectors_eq]
  apply naturalOrthogonal_of_cross
  · intro v hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    exact length_monomialRow m gamma a
  · intro v hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    exact length_monomialRow m gamma a
  · intro vx hvx vz hvz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hvx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hvz
    exact monomial_cross m delta gamma ha hb

/-- The commutation premise of `EvalExpr.monomial` holds for every input. -/
theorem monomial_naturalCommute (m : Nat) (delta gamma : List (List Nat)) :
    naturalCommuteBool (naturalRows (monomialPoints m gamma).length
      (monomialVectors m delta gamma)) = true :=
  naturalCommuteBool_of_orthogonal (monomial_naturalOrthogonal m delta gamma)

/-- The constructed state of `monomial(m; Δ; Γ)` is well-formed, for every
    input. -/
theorem wf_monomialState (m : Nat) (delta gamma : List (List Nat)) :
    EncodingWellFormed (monomialState m delta gamma) :=
  wf_constructedState _ _ (monomial_naturalOrthogonal m delta gamma)

/-- Introduction of `L-MONOMIAL` from the typing and capacity premises: the
    commutation premise is derived (`monomial_naturalCommute`). -/
theorem evalExpr_monomial_of_typed {m : Nat} {delta gamma : List (List Nat)}
    (hty : monomialTyped m delta gamma = true)
    (hcap : MintsWithinCapacity [] (monomialState m delta gamma).rows.length) :
    EvalExpr (StateExpr.monomial m delta gamma) (monomialState m delta gamma) :=
  EvalExpr.monomial hty (monomial_naturalCommute m delta gamma) hcap

/-! ## `k = |Γ|` -/

/-- A pivot bit that the tail never sets extends independence by the head. -/
theorem independentMasks_cons_pivot {x : Nat} {xs : List Nat} (j : Nat)
    (hx : x.testBit j = true) (hxs : ∀ y ∈ xs, y.testBit j = false)
    (h : independentMasks xs) : independentMasks (x :: xs) := by
  intro cs hlen h01 hzero
  cases cs with
  | nil => exact absurd hlen (by rw [List.length_nil, List.length_cons]; exact Nat.noConfusion)
  | cons c cs =>
      have hlen' : cs.length = xs.length := Nat.succ.inj hlen
      have h01' : ∀ d ∈ cs, d = 0 ∨ d = 1 := fun d hd => h01 d (List.mem_cons_of_mem _ hd)
      rw [combineMasks_cons] at hzero
      have hbit : (combineMasks xs cs).testBit j = false :=
        testBit_false_of_inSpan hxs ⟨cs, hlen', h01', rfl⟩
      have hc0 : c = 0 := by
        rcases h01 c (List.mem_cons_self ..) with h0 | h1
        · exact h0
        · exfalso
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hzero
          have := congrArg (fun v => v.testBit j) hzero
          rw [Nat.testBit_xor, hx, hbit, Nat.zero_testBit] at this
          exact Bool.noConfusion this
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hc0]; decide)), Nat.zero_xor] at hzero
      have hrest := h cs hlen' h01' hzero
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hc0
      · exact hrest d hd'

theorem getD_map_of_lt {α β : Type} (f : α → β) (l : List α) (d : β) (j : Nat)
    (hj : j < l.length) : (l.map f).getD j d = f l[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

section MonomialRank

variable (m : Nat) (delta gamma : List (List Nat))

/-- The rows of an increasing list of unpunctured monomials have independent
    masks: the row of `a` is set at the point `a`, which no row of a larger
    monomial touches. -/
theorem monomialRows_indep : ∀ L : List Nat, L.Pairwise (· < ·) →
    (∀ a ∈ L, a ∈ monomialPoints m gamma) →
    independentMasks (L.map (fun a =>
      vecMask (monomialPoints m gamma).length (monomialRow m gamma a)))
  | [], _, _ => by
      intro cs hlen _ _ c hc
      cases cs with
      | nil => exact absurd hc List.not_mem_nil
      | cons _ _ => exact absurd hlen (Nat.succ_ne_zero _)
  | a :: L, hpw, hmem => by
      rw [List.map_cons]
      obtain ⟨j, hj, hja⟩ := List.getElem_of_mem (hmem a (List.mem_cons_self ..))
      have hrow : ∀ b, (vecMask (monomialPoints m gamma).length
          (monomialRow m gamma b)).testBit j = (a &&& b == b) := by
        intro b
        rw [testBit_vecMask, decide_eq_true hj, Bool.true_and]
        unfold monomialRow
        rw [getD_map_of_lt _ _ _ _ hj, hja]
      apply independentMasks_cons_pivot j
      · rw [hrow, Nat.and_self]
        exact Nat.beq_refl a
      · intro y hy
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
        rw [hrow]
        have hab : a < b := List.rel_of_pairwise_cons hpw hb
        cases h : (a &&& b == b) with
        | false => rfl
        | true =>
            have h' : a &&& b = b := Nat.eq_of_beq_eq_true h
            have : a &&& b ≤ a := Nat.and_le_left
            omega
      · exact monomialRows_indep L (List.Pairwise.of_cons hpw)
          (fun b hb => hmem b (List.mem_cons_of_mem _ hb))

theorem monomialVectors_eq' :
    monomialVectors m delta gamma =
      (monomialXs m delta gamma).map (fun a => (Sector.X, monomialRow m gamma a)) ++
      (monomialZs m delta gamma).map (fun a => (Sector.Z, monomialRow m gamma a)) := rfl

theorem mem_monomialPoints {x : Nat} :
    x ∈ monomialPoints m gamma ↔ x < 2 ^ m ∧ (downClosure m gamma).contains x = false := by
  unfold monomialPoints
  rw [List.mem_filter, List.mem_range, Bool.not_eq_true']

theorem monomialXs_points : ∀ a ∈ monomialXs m delta gamma, a ∈ monomialPoints m gamma := by
  intro a ha
  unfold monomialXs at ha
  rw [List.mem_filter, Bool.not_eq_true'] at ha
  exact (mem_monomialPoints m gamma).mpr ⟨lt_of_mem_downClosure ha.1, ha.2⟩

theorem monomialZs_points : ∀ a ∈ monomialZs m delta gamma, a ∈ monomialPoints m gamma := by
  intro a ha
  unfold monomialZs at ha
  rw [List.mem_filter, Bool.not_eq_true'] at ha
  exact (mem_monomialPoints m gamma).mpr ⟨(mem_dualDownset.mp ha.1).1, ha.2⟩

theorem pairwise_downClosure (gens : List (List Nat)) :
    (downClosure m gens).Pairwise (· < ·) :=
  List.Pairwise.filter _ (pairwise_lt_range_cf _)

theorem pairwise_dualDownset (D : List Nat) : (dualDownset m D).Pairwise (· < ·) :=
  List.Pairwise.filter _ (pairwise_lt_range_cf _)

/-- The ranks of the natural rows are the numbers of monomials of each
    sector. -/
theorem monomial_ranks :
    rankBitmasks (naturalMasks (monomialPoints m gamma).length
        (monomialVectors m delta gamma) Sector.X) = (monomialXs m delta gamma).length ∧
    rankBitmasks (naturalMasks (monomialPoints m gamma).length
        (monomialVectors m delta gamma) Sector.Z) = (monomialZs m delta gamma).length := by
  obtain ⟨hX, hZ⟩ := naturalMasks_XZ (monomialPoints m gamma).length (monomialRow m gamma)
    (monomialRow m gamma) (monomialXs m delta gamma) (monomialZs m delta gamma)
  rw [monomialVectors_eq', hX, hZ]
  refine ⟨?_, ?_⟩
  · rw [rankBitmasks_of_indep (monomialRows_indep m gamma (monomialXs m delta gamma)
      (List.Pairwise.filter _ (pairwise_downClosure m delta))
      (monomialXs_points m delta gamma)), List.length_map]
  · rw [rankBitmasks_of_indep (monomialRows_indep m gamma (monomialZs m delta gamma)
      (List.Pairwise.filter _ (pairwise_dualDownset m _))
      (monomialZs_points m delta gamma)), List.length_map]

end MonomialRank

/-! ### Counting -/

theorem length_filter_add_filter_not {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: l => by
      have ih := length_filter_add_filter_not p l
      cases hp : p x with
      | true =>
          rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by rw [hp]; decide),
            List.length_cons, List.length_cons]
          omega
      | false =>
          rw [List.filter_cons_of_neg (by rw [hp]; decide),
            List.filter_cons_of_pos (by rw [hp]; rfl), List.length_cons, List.length_cons]
          omega

theorem filter_contains_eq {l : List Nat} (p : Nat → Bool) :
    l.filter (fun x => (l.filter p).contains x) = l.filter p := by
  apply List.filter_congr
  intro x hx
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- Reversing `0, …, N - 1` preserves a count. -/
theorem length_filter_range_reverse (N : Nat) (P : Nat → Bool) :
    ((List.range N).filter (fun a => P (N - 1 - a))).length =
      ((List.range N).filter P).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  have h1 : (List.range N).countP (fun a => P (N - 1 - a)) =
      ((List.range N).map (fun a => 0 + N - 1 - a)).countP P := by
    rw [List.countP_map]
    apply List.countP_congr
    intro x _
    show P (N - 1 - x) = true ↔ P (0 + N - 1 - x) = true
    rw [Nat.zero_add]
  rw [h1, ← List.reverse_range', ← List.range_eq_range', List.countP_reverse]

/-- `|Δ^⊥| = 2^m - |Δ|`, as `|Δ^⊥| + |Δ| = 2^m`. -/
theorem length_dualDownset (m : Nat) (gens : List (List Nat)) :
    (dualDownset m (downClosure m gens)).length + (downClosure m gens).length = 2 ^ m := by
  have h := length_filter_add_filter_not (fun a => (downClosure m gens).contains (2 ^ m - 1 - a))
    (List.range (2 ^ m))
  rw [List.length_range, length_filter_range_reverse (2 ^ m)
    (fun a => (downClosure m gens).contains a)] at h
  have h2 : (List.range (2 ^ m)).filter (fun a => (downClosure m gens).contains a) =
      downClosure m gens :=
    filter_contains_eq (fun x => gens.any (fun g => x &&& indexMask g == x))
  rw [h2] at h
  have h3 : (dualDownset m (downClosure m gens)).length =
      ((List.range (2 ^ m)).filter
        (fun a => !(downClosure m gens).contains (2 ^ m - 1 - a))).length := rfl
  omega

/-- For filters `S ⊆ T` of `0, …, N - 1`, filtering `T` by membership in `S`
    has the length of `S`. -/
theorem length_filter_contains_sub (N : Nat) (pT pS : Nat → Bool)
    (hsub : ∀ x, x ∈ (List.range N).filter pS → x ∈ (List.range N).filter pT) :
    (((List.range N).filter pT).filter
      (fun x => ((List.range N).filter pS).contains x)).length =
      ((List.range N).filter pS).length := by
  rw [List.filter_filter]
  have h : (List.range N).filter (fun x => ((List.range N).filter pS).contains x && pT x) =
      (List.range N).filter (fun x => ((List.range N).filter pS).contains x) := by
    apply List.filter_congr
    intro x _
    cases hc : ((List.range N).filter pS).contains x with
    | false => rfl
    | true =>
        have := hsub x (List.contains_iff_mem.mp hc)
        rw [List.mem_filter] at this
        rw [this.2]
        rfl
  rw [h, filter_contains_eq]

/-- `L-MONOMIAL`, §4.51: on typed input the constructed state has
    `k = |Γ|`. -/
theorem monomialState_k {m : Nat} {delta gamma : List (List Nat)}
    (hty : monomialTyped m delta gamma = true) :
    stateK (monomialState m delta gamma) = (downClosure m gamma).length := by
  unfold monomialTyped at hty
  simp only [Bool.and_eq_true, List.all_eq_true] at hty
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hGD⟩, hDDd⟩ := hty
  have hGD' : ∀ x, x ∈ downClosure m gamma → x ∈ downClosure m delta :=
    fun x hx => List.contains_iff_mem.mp (hGD x hx)
  have hDDd' : ∀ x, x ∈ downClosure m delta → x ∈ dualDownset m (downClosure m delta) :=
    fun x hx => List.contains_iff_mem.mp (hDDd x hx)
  unfold monomialState
  rw [stateK_constructedState, (monomial_ranks m delta gamma).1,
    (monomial_ranks m delta gamma).2]
  have hP := length_filter_add_filter_not (fun x => (downClosure m gamma).contains x)
    (List.range (2 ^ m))
  have hG : (List.range (2 ^ m)).filter (fun x => (downClosure m gamma).contains x) =
      downClosure m gamma :=
    filter_contains_eq (fun x => gamma.any (fun g => x &&& indexMask g == x))
  rw [List.length_range, hG] at hP
  have hP' : (monomialPoints m gamma).length =
      ((List.range (2 ^ m)).filter (fun x => !(downClosure m gamma).contains x)).length := rfl
  have hX := length_filter_add_filter_not (fun x => (downClosure m gamma).contains x)
    (downClosure m delta)
  have hX1 := length_filter_contains_sub (2 ^ m)
    (fun x => delta.any (fun g => x &&& indexMask g == x))
    (fun x => gamma.any (fun g => x &&& indexMask g == x)) hGD'
  have hX' : (monomialXs m delta gamma).length =
      ((downClosure m delta).filter (fun x => !(downClosure m gamma).contains x)).length := rfl
  have hX1' : ((downClosure m delta).filter
      (fun x => (downClosure m gamma).contains x)).length = (downClosure m gamma).length := hX1
  have hZ := length_filter_add_filter_not (fun x => (downClosure m gamma).contains x)
    (dualDownset m (downClosure m delta))
  have hZ1 := length_filter_contains_sub (2 ^ m)
    (fun a => !(downClosure m delta).contains (2 ^ m - 1 - a))
    (fun x => gamma.any (fun g => x &&& indexMask g == x)) (fun x hx => hDDd' x (hGD' x hx))
  have hZ' : (monomialZs m delta gamma).length =
      ((dualDownset m (downClosure m delta)).filter
        (fun x => !(downClosure m gamma).contains x)).length := rfl
  have hZ1' : ((dualDownset m (downClosure m delta)).filter
      (fun x => (downClosure m gamma).contains x)).length = (downClosure m gamma).length := hZ1
  have hD := length_dualDownset m delta
  omega

/-- `L-MONOMIAL`: every evaluation of `monomial(m; Δ; Γ)` has `k = |Γ|`
    (§4.51), the closed form of the card. -/
theorem evalExpr_monomial_k_closed {m : Nat} {delta gamma : List (List Nat)} {s : CodeState}
    (h : EvalExpr (StateExpr.monomial m delta gamma) s) :
    stateK s = (downClosure m gamma).length := by
  cases h with
  | monomial hty _ _ => exact monomialState_k hty

end CodeCalculus
