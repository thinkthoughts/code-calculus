import CodeCalculus.SplitHadamard
import CodeCalculus.GraftWellFormedness
import CodeCalculus.ConstructorRankNatural
import CodeCalculus.ExactPeel

/-!
# Derived output well-formedness and `k' = k` for the split-subset `E-LOCAL-HADAMARD`

`Eval.hadamardSplit` has neither an output well-formedness premise nor a
`k' = k` premise (decided 2026-12-11). This module proves both from the
well-formedness of the parent and the row-space splitting guard
(`spec/OPERATIONAL_SEMANTICS.md` §4.27(b)): `wf_splitHadamardState`,
`stateK_splitHadamardState`, with the introduction lemma
`eval_hadamardSplit_of_wf`. Mint capacity stays a premise of the rule and of
the introduction lemma.

The child's sector-`σ` rows span the outer pieces of the parent's `σ` rows
together with the inner pieces of the opposite-sector rows. The two groups have
disjoint supports, which gives `k' = k` by rank arithmetic. Independence (I2)
holds because the `T`-pure rows are independent and the update keeps a further
piece only when it raises the rank.
-/

namespace CodeCalculus

/-! ## Lists of masks of full rank -/

/-- The masks are linearly independent, read as greedy rank. -/
def FullRank (l : List Nat) : Prop := rankBitmasks l = l.length

theorem fullRank_perm {a b : List Nat} (p : a.Perm b) (h : FullRank a) : FullRank b := by
  unfold FullRank at *
  rw [← rankBitmasks_perm p, h, p.length_eq]

theorem fullRank_left (a b : List Nat) (h : FullRank (a ++ b)) : FullRank a := by
  unfold FullRank rankBitmasks at *
  rw [List.foldl_append, List.length_append] at h
  have h1 := foldl_insertBasis_length_le b (a.foldl insertBasis [])
  have h2 := foldl_insertBasis_length_le a []
  simp only [List.length_nil, Nat.zero_add] at h2
  omega

theorem fullRank_append_singleton (l : List Nat) (m : Nat) (h : FullRank l)
    (hm : reduceByBasis (l.foldl insertBasis []) m ≠ 0) : FullRank (l ++ [m]) := by
  unfold FullRank rankBitmasks at *
  rw [List.foldl_append, List.length_append]
  have e : insertBasis (l.foldl insertBasis []) m =
      reduceByBasis (l.foldl insertBasis []) m :: l.foldl insertBasis [] := by
    simp [insertBasis, hm]
  show (insertBasis (l.foldl insertBasis []) m).length = l.length + 1
  rw [e, List.length_cons, h]

theorem filter_split_perm {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.filter p ++ l.filter (fun x => !p x)).Perm l
  | [] => List.Perm.refl _
  | x :: xs => by
      have ih := filter_split_perm p xs
      cases hp : p x with
      | true =>
          simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.cons_append]
          exact ih.cons x
      | false =>
          simp only [List.filter_cons, hp, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          exact List.perm_middle.trans (ih.cons x)

theorem fullRank_map_filter {α : Type} (f : α → Nat) (p : α → Bool) (l : List α)
    (h : FullRank (l.map f)) : FullRank ((l.filter p).map f) := by
  apply fullRank_left _ ((l.filter (fun x => !p x)).map f)
  rw [← List.map_append]
  exact fullRank_perm ((filter_split_perm p l).map f).symm h

/-! ## Supports of masks -/

/-- Every set bit of `m` satisfies `P`. -/
def BitsWithin (P : Nat → Prop) (m : Nat) : Prop := ∀ i, m.testBit i = true → P i

theorem bitsWithin_combine (P : Nat → Prop) : ∀ (xs cs : List Nat),
    (∀ x ∈ xs, BitsWithin P x) → BitsWithin P (combineMasks xs cs)
  | [], _, _ => fun i hi => by simp [combineMasks, Nat.zero_testBit] at hi
  | _ :: _, [], _ => fun i hi => by simp [combineMasks, Nat.zero_testBit] at hi
  | m :: ms, c :: cs, h => fun i hi => by
      simp only [combineMasks, Nat.testBit_xor] at hi
      have ih := bitsWithin_combine P ms cs (fun x hx => h x (List.mem_cons_of_mem _ hx)) i
      cases hr : (combineMasks ms cs).testBit i with
      | true => exact ih hr
      | false =>
          rw [hr, Bool.xor_false] at hi
          split at hi
          · exact h m (List.mem_cons_self ..) i hi
          · simp [Nat.zero_testBit] at hi

theorem bitsWithin_span {P : Nat → Prop} {xs : List Nat} {a : Nat}
    (h : ∀ x ∈ xs, BitsWithin P x) (ha : inSpanMasks xs a) : BitsWithin P a := by
  obtain ⟨cs, _, _, hc⟩ := ha
  rw [← hc]
  exact bitsWithin_combine P xs cs h

/-- Ranks add over two groups of masks with disjoint supports. -/
theorem rankBitmasks_append_of_bits (P Q : Nat → Prop) (hPQ : ∀ i, P i → Q i → False)
    (xs ys : List Nat) (hx : ∀ x ∈ xs, BitsWithin P x) (hy : ∀ y ∈ ys, BitsWithin Q y) :
    rankBitmasks (xs ++ ys) = rankBitmasks xs + rankBitmasks ys := by
  apply rankBitmasks_append_of_disjoint
  intro a b ha hb hab
  have e : a = b := xor_eq_zero_cancel hab
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro hi
  exact hPQ i (bitsWithin_span hx ha i hi) (bitsWithin_span hy hb i (e ▸ hi))

/-! ## The two pieces of a support -/

theorem testBit_pieceMask (Q : List Nat) (hQ : Q.Nodup) (sup : List Nat) (i : Nat) :
    (pieceMask Q sup).testBit i = qubitBit Q sup i :=
  testBit_rowBitmask Q hQ ⟨0, Sector.X, sup⟩ i

/-- Bit `i` names a qubit of `Q` whose membership in `T` is `b`. -/
def BitSide (Q T : List Nat) (b : Bool) (i : Nat) : Prop :=
  ∃ q, Q[i]? = some q ∧ T.contains q = b

theorem bitSide_disjoint (Q T : List Nat) (i : Nat) (h1 : BitSide Q T false i)
    (h2 : BitSide Q T true i) : False := by
  obtain ⟨q, hq, hf⟩ := h1
  obtain ⟨q', hq', ht⟩ := h2
  rw [hq] at hq'
  cases hq'
  rw [hf] at ht
  exact Bool.noConfusion ht

theorem outer_within (Q : List Nat) (hQ : Q.Nodup) (T sup : List Nat) :
    BitsWithin (BitSide Q T false) (pieceMask Q (outerPiece T sup)) := by
  intro i hi
  rw [testBit_pieceMask Q hQ] at hi
  unfold qubitBit at hi
  cases hq : Q[i]? with
  | none => rw [hq] at hi; exact Bool.noConfusion hi
  | some q =>
      rw [hq] at hi
      have hm := List.mem_filter.mp (List.contains_iff_mem.mp hi)
      refine ⟨q, hq, ?_⟩
      have := of_decide_eq_true hm.2
      exact Bool.eq_false_iff.mpr this

theorem inner_within (Q : List Nat) (hQ : Q.Nodup) (T sup : List Nat) :
    BitsWithin (BitSide Q T true) (pieceMask Q (innerPiece T sup)) := by
  intro i hi
  rw [testBit_pieceMask Q hQ] at hi
  unfold qubitBit at hi
  cases hq : Q[i]? with
  | none => rw [hq] at hi; exact Bool.noConfusion hi
  | some q =>
      rw [hq] at hi
      exact ⟨q, hq, (List.mem_filter.mp (List.contains_iff_mem.mp hi)).2⟩

theorem contains_piece (p : Nat → Bool) (sup : List Nat) (q : Nat) :
    (sup.filter p).contains q = (sup.contains q && p q) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, List.contains_iff_mem, List.contains_iff_mem, List.mem_filter]

/-- A support's mask is the sum of the masks of its two pieces. -/
theorem pieceMask_split (Q : List Nat) (hQ : Q.Nodup) (T sup : List Nat) :
    pieceMask Q sup =
      pieceMask Q (outerPiece T sup) ^^^ pieceMask Q (innerPiece T sup) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_pieceMask Q hQ, testBit_pieceMask Q hQ, testBit_pieceMask Q hQ]
  unfold qubitBit outerPiece innerPiece
  cases Q[i]? with
  | none => rfl
  | some q =>
      dsimp only
      rw [contains_piece, contains_piece]
      cases sup.contains q <;> cases h : T.contains q <;> simp

/-! ## Parent and child ranks -/

/-- The outer-piece masks of the parent's `σ` rows. -/
def outerMasks (s : CodeState) (T : List Nat) (σ : Sector) : List Nat :=
  (sectorRows s σ).map (fun r => pieceMask s.Q (outerPiece T r.support))

/-- The inner-piece masks of the parent's `σ` rows. -/
def innerMasks (s : CodeState) (T : List Nat) (σ : Sector) : List Nat :=
  (sectorRows s σ).map (fun r => pieceMask s.Q (innerPiece T r.support))

theorem rank_outer_inner (s : CodeState) (hQ : s.Q.Nodup) (T : List Nat) (σ τ : Sector) :
    rankBitmasks (outerMasks s T σ ++ innerMasks s T τ) =
      rankBitmasks (outerMasks s T σ) + rankBitmasks (innerMasks s T τ) := by
  apply rankBitmasks_append_of_bits _ _ (bitSide_disjoint s.Q T)
  · intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact outer_within s.Q hQ T r.support
  · intro y hy
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hy
    exact inner_within s.Q hQ T r.support

/-- Under the guard, each inner piece lies in its own sector's span. -/
theorem guard_inner_mask (s : CodeState) (T : List Nat) (hg : splitGuard s T = true)
    (r : Row) (hr : r ∈ s.rows) :
    inSpanMasks ((sectorRows s r.sector).map (rowBitmask s.Q))
      (pieceMask s.Q (innerPiece T r.support)) := by
  have h0 : reduceByBasis (sectorBasis s r.sector)
      (pieceMask s.Q (innerPiece T r.support)) = 0 := by
    simpa using List.all_eq_true.mp hg r hr
  obtain ⟨v', hv', hx⟩ := reduceByBasis_sound (sectorBasis s r.sector)
    (pieceMask s.Q (innerPiece T r.support))
  rw [h0] at hx
  rw [xor_eq_zero_cancel hx.symm]
  exact (spanEq_foldl_insertBasis_nil _ _).mp hv'

/-- Under the guard, a parent sector splits into its outer and inner pieces. -/
theorem sectorRank_split_parent (s : CodeState) (hQ : s.Q.Nodup) (T : List Nat)
    (hg : splitGuard s T = true) (σ : Sector) :
    sectorRank s.Q s.rows σ =
      rankBitmasks (outerMasks s T σ) + rankBitmasks (innerMasks s T σ) := by
  rw [← rank_outer_inner s hQ T σ σ]
  show rankBitmasks ((sectorRows s σ).map (rowBitmask s.Q)) = _
  apply rankBitmasks_eq_of_span_eq
  intro v
  have hpiece : ∀ r ∈ sectorRows s σ,
      inSpanMasks ((sectorRows s σ).map (rowBitmask s.Q))
          (pieceMask s.Q (innerPiece T r.support)) ∧
        inSpanMasks ((sectorRows s σ).map (rowBitmask s.Q))
          (pieceMask s.Q (outerPiece T r.support)) := by
    intro r hr
    obtain ⟨hr', hσ⟩ := mem_sectorRows hr
    have hin := guard_inner_mask s T hg r hr'
    rw [hσ] at hin
    refine ⟨hin, ?_⟩
    have hrow : inSpanMasks ((sectorRows s σ).map (rowBitmask s.Q)) (pieceMask s.Q r.support) :=
      inSpanMasks_of_mem (List.mem_map.mpr ⟨r, hr, rfl⟩)
    have e : pieceMask s.Q (outerPiece T r.support) =
        pieceMask s.Q r.support ^^^ pieceMask s.Q (innerPiece T r.support) := by
      rw [pieceMask_split s.Q hQ T r.support, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [e]
    exact inSpanMasks_xor hrow hin
  constructor
  · intro hv
    refine inSpanMasks_trans ?_ hv
    intro g hg'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg'
    show inSpanMasks _ (pieceMask s.Q r.support)
    rw [pieceMask_split s.Q hQ T r.support]
    exact inSpanMasks_xor
      (inSpanMasks_of_mem (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))
      (inSpanMasks_of_mem (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))
  · intro hv
    refine inSpanMasks_trans ?_ hv
    intro g hg'
    rcases List.mem_append.mp hg' with h | h
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      exact (hpiece r hr).2
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      exact (hpiece r hr).1

theorem sector_eq_or_opposite (a b : Sector) : a = b ∨ a = oppositeSector b := by
  cases a <;> cases b <;> simp [oppositeSector]

/-- A child sector collects the outer pieces of its own parent sector and the
    inner pieces of the opposite one. -/
theorem sectorRank_split_child (s : CodeState) (hQ : s.Q.Nodup) (T : List Nat) (σ : Sector) :
    sectorRank s.Q (splitHadamardState s T).rows σ =
      rankBitmasks (outerMasks s T σ) + rankBitmasks (innerMasks s T (oppositeSector σ)) := by
  rw [← rank_outer_inner s hQ T σ (oppositeSector σ)]
  show rankBitmasks ((sectorRows (splitHadamardState s T) σ).map (rowBitmask s.Q)) = _
  apply rankBitmasks_eq_of_span_eq
  intro v
  constructor
  · intro hv
    refine inSpanMasks_trans ?_ hv
    intro g hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hc', hcσ⟩ := mem_sectorRows hc
    obtain ⟨r, hr, hp⟩ := splitRow_origin s T c hc'
    apply inSpanMasks_of_mem
    show pieceMask s.Q c.support ∈ _
    rcases hp with ⟨hτ, hsup⟩ | ⟨hτ, hsup⟩
    · apply List.mem_append_left
      refine List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, by rw [hsup]⟩
      exact decide_eq_true (by rw [← hτ, hcσ])
    · apply List.mem_append_right
      refine List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, by rw [hsup]⟩
      apply decide_eq_true
      rw [← hcσ, hτ]
      cases r.sector <;> rfl
  · intro hv
    refine inSpanMasks_trans ?_ hv
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      obtain ⟨hr', hrσ⟩ := mem_sectorRows hr
      exact piece_inSpan_child_masks s T r hr' σ _ (Or.inl ⟨hrσ.symm, rfl⟩)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      obtain ⟨hr', hrσ⟩ := mem_sectorRows hr
      refine piece_inSpan_child_masks s T r hr' σ _ (Or.inr ⟨?_, rfl⟩)
      rw [hrσ]
      cases σ <;> rfl

/-- The split update preserves `k` (§4.27(b)). -/
theorem stateK_splitHadamardState (s : CodeState) (T : List Nat) (hwf : EncodingWellFormed s)
    (hg : splitGuard s T = true) : stateK (splitHadamardState s T) = stateK s := by
  have hQ := hwf.1
  unfold stateK
  rw [splitHadamardState_Q, sectorRank_split_child s hQ T, sectorRank_split_child s hQ T,
    sectorRank_split_parent s hQ T hg, sectorRank_split_parent s hQ T hg]
  show s.Q.length -
      (rankBitmasks (outerMasks s T Sector.X) + rankBitmasks (innerMasks s T Sector.Z)) -
      (rankBitmasks (outerMasks s T Sector.Z) + rankBitmasks (innerMasks s T Sector.X)) = _
  omega

/-! ## Independence of the kept rows -/

/-- Append `l` to the sector-`τ` list. -/
def addTo (L : Sector → List Nat) (τ : Sector) (l : List Nat) : Sector → List Nat :=
  fun σ => if τ = σ then L σ ++ l else L σ

/-- The running bases built from the lists `L`. -/
def basesOf (L : Sector → List Nat) : List Nat × List Nat :=
  ((L Sector.X).foldl insertBasis [], (L Sector.Z).foldl insertBasis [])

theorem basisFor_basesOf (L : Sector → List Nat) (τ : Sector) :
    basisFor (basesOf L).1 (basesOf L).2 τ = (L τ).foldl insertBasis [] := by
  cases τ <;> rfl

theorem pieceStep_basesOf (Q : List Nat) (L : Sector → List Nat) (τ : Sector) (p : List Nat)
    (h : ∀ σ, FullRank (L σ)) :
    (pieceStep Q (basesOf L) τ p).2 =
        basesOf (addTo L τ
          (if (pieceStep Q (basesOf L) τ p).1 then [pieceMask Q p] else [])) ∧
      ∀ σ, FullRank (addTo L τ
          (if (pieceStep Q (basesOf L) τ p).1 then [pieceMask Q p] else []) σ) := by
  unfold pieceStep
  rw [basisFor_basesOf]
  by_cases hz : reduceByBasis ((L τ).foldl insertBasis []) (pieceMask Q p) = 0
  · rw [if_pos hz]
    have e : addTo L τ [] = L := by
      funext σ
      simp [addTo]
    simp only [Bool.false_eq_true, ↓reduceIte, e]
    exact ⟨trivial, h⟩
  · rw [if_neg hz]
    simp only [↓reduceIte]
    refine ⟨?_, ?_⟩
    · cases τ <;> simp [insertFor, basesOf, addTo, List.foldl_append]
    · intro σ
      unfold addTo
      by_cases e : τ = σ
      · subst e
        rw [if_pos rfl]
        exact fullRank_append_singleton _ _ (h τ) hz
      · rw [if_neg e]
        exact h σ

theorem entryMasks_mixedEntries (Q T : List Nat) (r : Row) (ko ki : Bool) (σ : Sector) :
    entryMasks Q σ (mixedEntries T r ko ki) =
      (if r.sector = σ then
          (if ko then [pieceMask Q (outerPiece T r.support)] else []) else []) ++
      (if oppositeSector r.sector = σ then
          (if ki then [pieceMask Q (innerPiece T r.support)] else []) else []) := by
  cases ko <;> cases ki <;> cases hr : r.sector <;> cases σ <;>
    simp [entryMasks, mixedEntries, hr, oppositeSector]

/-- Pass 1 over mixed rows keeps each sector's mask list independent. -/
theorem fullRank_splitGo (Q T : List Nat) :
    ∀ (rows : List Row) (L : Sector → List Nat), (∀ r ∈ rows, isPureRow T r = false) →
      (∀ σ, FullRank (L σ)) →
      ∀ σ, FullRank (L σ ++ entryMasks Q σ (splitGo Q T (basesOf L) rows))
  | [], L, _, h, σ => by
      simpa [splitGo, entryMasks] using h σ
  | r :: rs, L, hmix, h, σ => by
      have hr : isPureRow T r = false := hmix r (List.mem_cons_self ..)
      have hrs : ∀ r' ∈ rs, isPureRow T r' = false :=
        fun r' h' => hmix r' (List.mem_cons_of_mem _ h')
      unfold splitGo
      rw [if_neg (by rw [hr]; exact Bool.false_ne_true)]
      dsimp only
      have h1 := pieceStep_basesOf Q L r.sector (outerPiece T r.support) h
      generalize hs1 : pieceStep Q (basesOf L) r.sector (outerPiece T r.support) = s1 at h1 ⊢
      have h2 := pieceStep_basesOf Q _ (oppositeSector r.sector) (innerPiece T r.support) h1.2
      rw [← h1.1] at h2
      generalize hs2 : pieceStep Q s1.2 (oppositeSector r.sector) (innerPiece T r.support) = s2
        at h2 ⊢
      rw [h2.1]
      have ih := fullRank_splitGo Q T rs _ hrs h2.2 σ
      rw [entryMasks_append, entryMasks_mixedEntries, ← List.append_assoc]
      refine cast (congrArg (fun l => FullRank (l ++ _)) ?_) ih
      unfold addTo
      cases r.sector <;> cases σ <;>
        simp only [oppositeSector, reduceCtorEq, ↓reduceIte, List.append_nil, List.nil_append]

/-- The masks the pure rows of `rows` send to sector `σ`. -/
def pureOf (Q T : List Nat) (σ : Sector) (rows : List Row) : List Nat :=
  ((rows.filter (isPureRow T)).filter (fun r => pureSector T r = σ)).map
    (fun r => pieceMask Q r.support)

/-- Pass 1 emits the pure rows and what it keeps of the mixed rows. -/
theorem entryMasks_splitGo_perm (Q T : List Nat) (σ : Sector) :
    ∀ (rows : List Row) (b : List Nat × List Nat),
      (entryMasks Q σ (splitGo Q T b rows)).Perm
        (pureOf Q T σ rows ++
          entryMasks Q σ (splitGo Q T b (rows.filter (fun r => !isPureRow T r))))
  | [], _ => by simp [splitGo, entryMasks, pureOf]
  | r :: rs, b => by
      cases hp : isPureRow T r with
      | true =>
          have ih := entryMasks_splitGo_perm Q T σ rs b
          have hf : (r :: rs).filter (fun r => !isPureRow T r) =
              rs.filter (fun r => !isPureRow T r) := by
            simp [hp]
          have hgo : splitGo Q T b (r :: rs) =
              (some r.id, pureSector T r, r.support) :: splitGo Q T b rs := by
            rw [splitGo, if_pos hp]
          rw [hf, hgo]
          by_cases hσ : pureSector T r = σ
          · have e1 : entryMasks Q σ ((some r.id, pureSector T r, r.support) :: splitGo Q T b rs) =
                pieceMask Q r.support :: entryMasks Q σ (splitGo Q T b rs) := by
              simp [entryMasks, hσ]
            have e2 : pureOf Q T σ (r :: rs) = pieceMask Q r.support :: pureOf Q T σ rs := by
              simp [pureOf, hp, hσ]
            rw [e1, e2]
            exact ih.cons _
          · have e1 : entryMasks Q σ ((some r.id, pureSector T r, r.support) :: splitGo Q T b rs) =
                entryMasks Q σ (splitGo Q T b rs) := by
              simp [entryMasks, hσ]
            have e2 : pureOf Q T σ (r :: rs) = pureOf Q T σ rs := by
              simp [pureOf, hp, hσ]
            rw [e1, e2]
            exact ih
      | false =>
          have hf : (r :: rs).filter (fun r => !isPureRow T r) =
              r :: rs.filter (fun r => !isPureRow T r) := by
            simp [hp]
          have e2 : pureOf Q T σ (r :: rs) = pureOf Q T σ rs := by
            simp [pureOf, hp]
          rw [hf, e2]
          have hn : ¬ isPureRow T r = true := by rw [hp]; exact Bool.false_ne_true
          rw [splitGo, if_neg hn, splitGo, if_neg hn]
          dsimp only
          rw [entryMasks_append, entryMasks_append]
          refine ((entryMasks_splitGo_perm Q T σ rs _).append_left _).trans ?_
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.perm_append_comm.append_right _

theorem insertRowByRank_perm (x : Row) : ∀ rs : List Row, (insertRowByRank x rs).Perm (x :: rs)
  | [] => List.Perm.refl _
  | r :: rs => by
      unfold insertRowByRank
      split
      · exact List.Perm.refl _
      · exact ((insertRowByRank_perm x rs).cons r).trans (List.Perm.swap x r rs)

theorem sortRowsByRank_perm : ∀ rs : List Row, (sortRowsByRank rs).Perm rs
  | [] => List.Perm.refl _
  | r :: rs => (insertRowByRank_perm r _).trans ((sortRowsByRank_perm rs).cons r)

/-- The pure rows landing in one output sector are independent. -/
theorem fullRank_pureMasks (s : CodeState) (hwf : EncodingWellFormed s) (T : List Nat)
    (σ : Sector) : FullRank (pureMasks s T σ) := by
  have hQ := hwf.1
  have hparent : ∀ τ, FullRank ((sectorRows s τ).map (fun r => pieceMask s.Q r.support)) := by
    intro τ
    have h := sectorRank_eq_length_of_I2 s hQ hwf.2.1 hwf.2.2.2.2.2.2.2 τ
    unfold FullRank
    rw [List.length_map]
    exact h
  -- the same rows, in display order, split by their parent sector
  have hp : (pureMasks s T σ).Perm (pureOf s.Q T σ s.rows) :=
    ((((sortRowsByRank_perm s.rows).filter _).filter _)).map _
  apply fullRank_perm hp.symm
  let sel : Row → Bool := fun r => isPureRow T r && decide (pureSector T r = σ)
  have hsel : pureOf s.Q T σ s.rows =
      (s.rows.filter sel).map (fun r => pieceMask s.Q r.support) := by
    unfold pureOf
    rw [List.filter_filter]
    exact congrArg (List.map _) (List.filter_congr (fun r _ => Bool.and_comm _ _))
  have hsplit : ((s.rows.filter sel).map (fun r => pieceMask s.Q r.support)).Perm
      (((sectorRows s σ).filter sel).map (fun r => pieceMask s.Q r.support) ++
        ((sectorRows s (oppositeSector σ)).filter sel).map
          (fun r => pieceMask s.Q r.support)) := by
    rw [← List.map_append]
    apply List.Perm.map
    have e1 : (sectorRows s σ).filter sel =
        (s.rows.filter sel).filter (fun r => decide (r.sector = σ)) := by
      unfold sectorRows
      rw [List.filter_filter, List.filter_filter]
      exact List.filter_congr (fun r _ => Bool.and_comm _ _)
    have e2 : (sectorRows s (oppositeSector σ)).filter sel =
        (s.rows.filter sel).filter (fun r => !decide (r.sector = σ)) := by
      unfold sectorRows
      rw [List.filter_filter, List.filter_filter]
      apply List.filter_congr
      intro r _
      rw [Bool.and_comm]
      congr 1
      cases r.sector <;> cases σ <;> rfl
    rw [e1, e2]
    exact (filter_split_perm _ _).symm
  rw [hsel]
  apply fullRank_perm hsplit.symm
  have hA := fullRank_map_filter (fun r => pieceMask s.Q r.support) sel _ (hparent σ)
  have hB := fullRank_map_filter (fun r => pieceMask s.Q r.support) sel _
    (hparent (oppositeSector σ))
  unfold FullRank at hA hB ⊢
  rw [rankBitmasks_append_of_bits _ _ (bitSide_disjoint s.Q T), List.length_append, hA, hB]
  · -- rows kept in their own sector avoid `T`
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hr1, hr2⟩ := List.mem_filter.mp hr
    obtain ⟨_, hrσ⟩ := mem_sectorRows hr1
    simp only [sel, Bool.and_eq_true] at hr2
    have hps := of_decide_eq_true hr2.2
    have hi : innerPiece T r.support = [] := by
      cases hi : (innerPiece T r.support).isEmpty with
      | true => exact List.isEmpty_iff.mp hi
      | false =>
          exfalso
          have ho : (outerPiece T r.support).isEmpty = true := by
            have h := hr2.1
            unfold isPureRow at h
            rwa [hi, Bool.false_or] at h
          unfold pureSector at hps
          rw [if_pos ⟨ho, by rw [hi]; exact Bool.false_ne_true⟩, hrσ] at hps
          cases σ <;> exact Sector.noConfusion hps
    rw [← outerPiece_eq_of_inner_nil hi]
    exact outer_within s.Q hQ T _
  · -- rows arriving from the opposite sector lie inside `T`
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hr1, hr2⟩ := List.mem_filter.mp hr
    obtain ⟨_, hrσ⟩ := mem_sectorRows hr1
    simp only [sel, Bool.and_eq_true] at hr2
    have hps := of_decide_eq_true hr2.2
    have ho : outerPiece T r.support = [] := by
      unfold pureSector at hps
      split at hps
      · rename_i hc
        exact List.isEmpty_iff.mp hc.1
      · rw [hrσ] at hps
        cases σ <;> exact Sector.noConfusion hps
    rw [← innerPiece_eq_of_outer_nil ho]
    exact inner_within s.Q hQ T _

/-- Every sector of the entry list is independent. -/
theorem fullRank_splitEntries (s : CodeState) (hwf : EncodingWellFormed s) (T : List Nat)
    (σ : Sector) : FullRank (entryMasks s.Q σ (splitEntries s T)) := by
  have hseed : splitSeed s T = basesOf (pureMasks s T) := rfl
  unfold splitEntries
  rw [hseed]
  refine fullRank_perm (entryMasks_splitGo_perm s.Q T σ _ _).symm ?_
  exact fullRank_splitGo s.Q T _ (pureMasks s T)
    (fun r hr => by simpa using (List.mem_filter.mp hr).2)
    (fullRank_pureMasks s hwf T) σ

/-! ## Identifiers and sectors of the assigned rows -/

theorem assignIds_pairs : ∀ (es : List (Option Nat × Sector × List Nat)) (ids : List Nat),
    (es.filter (fun e => e.1.isNone)).length ≤ ids.length →
    (assignIds es ids).map (fun r => (r.sector, r.support)) = es.map (fun e => e.2)
  | [], _, _ => rfl
  | (some _, _, _) :: rest, ids, h => by
      simp only [assignIds, List.map_cons]
      rw [assignIds_pairs rest ids h]
  | (none, _, _) :: rest, [], h => (Nat.not_succ_le_zero _ h).elim
  | (none, _, _) :: rest, _ :: ids, h => by
      simp only [assignIds, List.map_cons]
      rw [assignIds_pairs rest ids (Nat.le_of_succ_le_succ h)]

theorem child_masks (s : CodeState) (T : List Nat) (σ : Sector) :
    (sectorRows (splitHadamardState s T) σ).map (rowBitmask s.Q) =
      entryMasks s.Q σ (splitEntries s T) := by
  have h := assignIds_pairs (splitEntries s T) (mintFresh s.used (splitMintCount s T))
    (by rw [mintFresh_length]; exact Nat.le_refl _)
  have lhs : (sectorRows (splitHadamardState s T) σ).map (rowBitmask s.Q) =
      (((splitHadamardState s T).rows.map (fun r => (r.sector, r.support))).filter
        (fun p => decide (p.1 = σ))).map (fun p => pieceMask s.Q p.2) := by
    rw [List.filter_map, List.map_map]
    rfl
  have rhs : entryMasks s.Q σ (splitEntries s T) =
      (((splitEntries s T).map (fun e => e.2)).filter
        (fun p => decide (p.1 = σ))).map (fun p => pieceMask s.Q p.2) := by
    rw [List.filter_map, List.map_map]
    rfl
  rw [lhs, rhs]
  exact congrArg (fun l => (l.filter (fun p => decide (p.1 = σ))).map
    (fun p => pieceMask s.Q p.2)) h

theorem splitGo_ids_sublist (Q T : List Nat) :
    ∀ (rows : List Row) (b : List Nat × List Nat),
      ((splitGo Q T b rows).filterMap Prod.fst).Sublist (rows.map Row.id)
  | [], _ => List.Sublist.slnil
  | r :: rs, b => by
      unfold splitGo
      split
      · simp only [List.filterMap_cons, List.map_cons]
        exact (splitGo_ids_sublist Q T rs b).cons₂ _
      · dsimp only
        rw [List.filterMap_append, List.map_cons]
        refine List.Sublist.append (l₂ := [r.id]) ?_ (splitGo_ids_sublist Q T rs _)
        unfold mixedEntries
        cases (pieceStep Q b r.sector (outerPiece T r.support)).1 <;>
          cases (pieceStep Q (pieceStep Q b r.sector (outerPiece T r.support)).2
            (oppositeSector r.sector) (innerPiece T r.support)).1 <;>
          simp

theorem mem_assignIds_ids : ∀ (es : List (Option Nat × Sector × List Nat)) (ids : List Nat)
    (x : Nat), x ∈ (assignIds es ids).map Row.id → x ∈ es.filterMap Prod.fst ∨ x ∈ ids
  | [], _, _, h => by simp [assignIds] at h
  | (some i, _, _) :: rest, ids, x, h => by
      simp only [assignIds, List.map_cons, List.mem_cons] at h
      simp only [List.filterMap_cons, List.mem_cons]
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · rcases mem_assignIds_ids rest ids x h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | (none, _, _) :: rest, [], x, h => by
      simp only [assignIds] at h
      simp only [List.filterMap_cons]
      exact mem_assignIds_ids rest [] x h
  | (none, _, _) :: rest, i :: ids, x, h => by
      simp only [assignIds, List.map_cons, List.mem_cons] at h
      simp only [List.filterMap_cons, List.mem_cons]
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · rcases mem_assignIds_ids rest ids x h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem nodup_assignIds : ∀ (es : List (Option Nat × Sector × List Nat)) (ids : List Nat),
    (es.filterMap Prod.fst).Nodup → ids.Nodup →
    (∀ x ∈ ids, x ∉ es.filterMap Prod.fst) → ((assignIds es ids).map Row.id).Nodup
  | [], _, _, _, _ => by simp [assignIds]
  | (some i, _, _) :: rest, ids, hes, hids, hdis => by
      simp only [List.filterMap_cons, List.nodup_cons] at hes
      simp only [assignIds, List.map_cons, List.nodup_cons]
      have hdis' : ∀ x ∈ ids, x ∉ rest.filterMap Prod.fst := fun x hx h =>
        hdis x hx (by simp only [List.filterMap_cons]; exact List.mem_cons_of_mem _ h)
      refine ⟨fun h => ?_, nodup_assignIds rest ids hes.2 hids hdis'⟩
      rcases mem_assignIds_ids rest ids i h with h | h
      · exact hes.1 h
      · exact hdis i h (by simp only [List.filterMap_cons]; exact List.mem_cons_self ..)
  | (none, _, _) :: rest, [], hes, hids, hdis => by
      simp only [assignIds]
      simp only [List.filterMap_cons] at hes
      exact nodup_assignIds rest [] hes hids (fun x hx => nomatch hx)
  | (none, _, _) :: rest, i :: ids, hes, hids, hdis => by
      simp only [List.filterMap_cons] at hes
      rw [List.nodup_cons] at hids
      have hdis' : ∀ x ∈ ids, x ∉ rest.filterMap Prod.fst := fun x hx h =>
        hdis x (List.mem_cons_of_mem _ hx) (by simpa only [List.filterMap_cons] using h)
      simp only [assignIds, List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, nodup_assignIds rest ids hes hids.2 hdis'⟩
      rcases mem_assignIds_ids rest ids i h with h | h
      · exact hdis i (List.mem_cons_self ..) (by simpa only [List.filterMap_cons] using h)
      · exact hids.1 h

/-! ## Commutation -/

/-- A vector spanned by one sector commutes with every row of the other. -/
theorem dotPar_span_even (s : CodeState) (hwf : EncodingWellFormed s) (τ : Sector) (b : Row)
    (hb : b ∈ s.rows) (hbτ : b.sector = oppositeSector τ) (v : List Bool)
    (hv : inSpanRows s.Q (sectorRows s τ) v) : dotPar v (rowVector s.Q b) % 2 = 0 := by
  obtain ⟨cs, _, hc⟩ := hv
  rw [← hc, dotPar_comm]
  apply dotPar_combineRows_even s.Q.length
  · intro u hu
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hu
    exact rowVector_length s.Q r
  · intro u hu
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
    obtain ⟨hr', hrτ⟩ := mem_sectorRows hr
    rw [dotPar_comm]
    exact dotPar_rowVector_even_of_wf hwf hr' hb (by rw [hbτ, hrτ])

/-! ## The theorems -/

theorem splitHadamard_support (s : CodeState) (T : List Nat) (c : Row)
    (hc : c ∈ (splitHadamardState s T).rows) :
    ∃ r ∈ s.rows, c.support.Sublist r.support := by
  obtain ⟨r, hr, hp⟩ := splitRow_origin s T c hc
  refine ⟨r, hr, ?_⟩
  rcases hp with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
  · exact List.filter_sublist
  · exact List.filter_sublist

/-- The split-subset `E-LOCAL-HADAMARD` update preserves well-formedness under
    the row-space splitting guard (§4.27(b)). -/
theorem wf_splitHadamardState (s : CodeState) (T : List Nat) (hwf : EncodingWellFormed s)
    (hg : splitGuard s T = true) : EncodingWellFormed (splitHadamardState s T) := by
  have hQ : s.Q.Nodup := hwf.1
  have hused : ∀ r ∈ s.rows, r.id ∈ s.used := fun r hr =>
    List.contains_iff_mem.mp (List.all_eq_true.mp hwf.2.2.1 r.id (List.mem_map.mpr ⟨r, hr, rfl⟩))
  have hsub : ((splitEntries s T).filterMap Prod.fst).Sublist
      ((sortRowsByRank s.rows).map Row.id) := splitGo_ids_sublist s.Q T _ _
  have hsorted : ((sortRowsByRank s.rows).map Row.id).Perm (s.rows.map Row.id) :=
    (sortRowsByRank_perm s.rows).map _
  have hids : ((splitHadamardState s T).rows.map Row.id).Nodup := by
    apply nodup_assignIds
    · exact (hsorted.nodup_iff.mpr hwf.2.1).sublist hsub
    · exact mintFresh_nodup _ _
    · intro x hx hmem
      have h1 := hsorted.mem_iff.mp (hsub.subset hmem)
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
      exact mintFresh_not_mem _ _ _ hx (hused r hr)
  have hsupp : ∀ c ∈ (splitHadamardState s T).rows, ∀ q ∈ c.support, q ∈ s.Q := by
    intro c hc q hq
    obtain ⟨r, hr, h⟩ := splitHadamard_support s T c hc
    exact supports_subset_of_wf hwf r hr q (h.subset hq)
  have hnodup : ∀ c ∈ (splitHadamardState s T).rows, c.support.Nodup := by
    intro c hc
    obtain ⟨r, hr, h⟩ := splitHadamard_support s T c hc
    exact (support_nodup_of_wf hwf hr).sublist h
  refine ⟨hQ, hids, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.all_eq_true]
    intro x hx
    apply List.contains_iff_mem.mpr
    show x ∈ s.used ++ mintFresh s.used (splitMintCount s T)
    rcases mem_assignIds_ids _ _ x hx with h | h
    · have h1 := hsorted.mem_iff.mp (hsub.subset h)
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
      exact List.mem_append_left _ (hused r hr)
    · exact List.mem_append_right _ h
  · rw [List.all_eq_true]
    intro c hc
    rw [List.all_eq_true]
    intro q hq
    exact List.contains_iff_mem.mpr (hsupp c hc q hq)
  · rw [List.all_eq_true]
    intro c hc
    exact decide_eq_true (hnodup c hc)
  · rw [List.all_eq_true]
    intro c hc
    obtain ⟨r, hr, h⟩ := splitHadamard_support s T c hc
    exact decide_eq_true
      ((of_decide_eq_true (List.all_eq_true.mp hwf.2.2.2.2.2.1 r hr)).sublist h)
  · intro cX cZ hX hZ hsX hsZ
    rw [supportIntersectionSize_eq_dotPar_rowVector s.Q cX cZ hQ (hnodup cX hX) (hsupp cX hX)]
    obtain ⟨a, ha, hva⟩ := child_row_vector s T Sector.X cX
      (List.mem_filter.mpr ⟨hX, decide_eq_true hsX⟩)
    obtain ⟨b, hb, hvb⟩ := child_row_vector s T Sector.Z cZ
      (List.mem_filter.mpr ⟨hZ, decide_eq_true hsZ⟩)
    have hla := rowVector_length s.Q a
    have hlb := rowVector_length s.Q b
    rcases hva with ⟨haσ, hva⟩ | ⟨haσ, hva⟩ <;> rcases hvb with ⟨hbσ, hvb⟩ | ⟨hbσ, hvb⟩ <;>
      rw [hva, hvb]
    · -- outer X against outer Z
      have hpa : (projVec (rMask s.Q T) (rowVector s.Q a)).length = s.Q.length := by
        rw [projVec_length _ _ (by rw [rMask_length, hla])]
        exact hla
      rw [← dotPar_projVec (rMask s.Q T) _ _ (by rw [rMask_length, hpa]) (by rw [hpa, hlb]),
        projVec_idem]
      have h := guard_outer s hQ T hg a ha
      rw [haσ] at h
      exact dotPar_span_even s hwf Sector.X b hb hbσ _ h
    · rw [dotPar_projVec_r_t s.Q T _ _ hla hlb]
    · rw [dotPar_projVec_t_r]
    · -- inner Z against inner X
      have hpa : (projVec (tMask s.Q T) (rowVector s.Q a)).length = s.Q.length := by
        rw [projVec_length _ _ (by rw [tMask_length, hla])]
        exact hla
      rw [← dotPar_projVec (tMask s.Q T) _ _ (by rw [tMask_length, hpa]) (by rw [hpa, hlb]),
        projVec_idem]
      have h := guard_inner s hQ T hg a ha
      rw [haσ] at h
      exact dotPar_span_even s hwf (oppositeSector Sector.X) b hb hbσ _ h
  · apply i2_of_full_rank (splitHadamardState s T) hQ hids
    intro σ
    show rankBitmasks ((sectorRows (splitHadamardState s T) σ).map (rowBitmask s.Q)) = _
    have h := fullRank_splitEntries s hwf T σ
    rw [← child_masks s T σ] at h
    unfold FullRank at h
    rw [h, List.length_map]

/-- `Eval.hadamardSplit` has no output well-formedness or `k' = k` premise
    (2026-12-11); they are `wf_splitHadamardState` and
    `stateK_splitHadamardState`. The parent hypothesis is kept so the
    statement is unchanged for its callers. -/
theorem eval_hadamardSplit_of_wf (s : CodeState) (T : List Nat) (_hwf : EncodingWellFormed s)
    (hsub : ProperSubset T s.Q) (hg : splitGuard s T = true)
    (hcap : MintsWithinCapacity s.used (splitMintCount s T)) :
    Eval (Command.hadamard T) s (splitHadamardState s T) :=
  Eval.hadamardSplit hsub hg rfl hcap

end CodeCalculus
