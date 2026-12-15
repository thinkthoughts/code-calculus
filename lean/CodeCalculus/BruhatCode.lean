import CodeCalculus.MonomialCode

/-!
# `L-BRUHAT`: commutation on a certified class of Coxeter matrices

The Lean counterpart of `spec/OPERATIONAL_SEMANTICS.md` §4.50 for a class of
inputs (`OBL-BRUHAT-MONOMIAL-BOOTSTRAP`; hand derivation §4.79).

The hand derivation reads the computed weights, descent words and lower covers
as Bruhat-order objects through three cited facts about Coxeter groups (§4.50,
(F1)–(F3)), and this development has no Coxeter-group theory (§4.71). This
file proves the commutation without them, for every Coxeter matrix `M` that
admits a finite certificate `bruhatCert M O`. The certificate is a decidable
check on `M` and a finite list `O` of weights only; it mentions neither the
words nor `p`. It asks that `O` contain `ρ`, be closed under the generators,
and have no repeat; that the descent stop on `O` and that a generator lengthen
by at most one; that the computed interval of every `x ∈ O` be closed under
computed lower covers, with `[e, ρ] = {ρ}` and the Demazure step
`I(x) ∪ s_i I(x) = I(δ(i, x))`; and that every computed length-2 interval of
`O` have an even number of middle elements.

From it, for every typed input:

* the subword weights of a word are the computed interval of one element
  (`subword_interval`), hence closed under computed lower covers
  (`subword_downClosed`); this replaces (F2);
* the length stored for a subword is the length of its weight
  (`stored_length`), so the computed lower covers of the rule are the
  certificate's (`lowerCovers_any`); this replaces the use of (F1);
* the overlap of an `X`-row and a `Z`-row counts the middle elements of a
  computed length-2 interval, which the certificate makes even
  (`bruhat_cross`); this replaces (F3).

So `bruhat_naturalCommute_of_cert` derives the commutation premise of
`EvalExpr.bruhat`. The certified class of matrices is checked with the cheaper
local certificate of `BruhatLocal.lean`. An infinite type, such as every
affine type, has an infinite orbit and so no certificate: for those inputs the
commutation stays hand-derived.
-/

namespace CodeCalculus

/-! ## The certificate -/

/-- Membership of a weight in a list of weights, through `weightEq`. -/
def memW (x : List Int) (L : List (List Int)) : Bool := L.any (weightEq x)

/-- The length read off a weight: its descent word with fuel `N`. -/
def bLen (M : List (List Nat)) (N : Nat) (lam : List Int) : Nat :=
  (descentWord M N lam).length

/-- The computed lower covers of `c`: its descent word (fuel `N`) with one
    letter deleted, kept when the length drops by one. -/
def rawLC (M : List (List Nat)) (N : Nat) (c : List Int) : List (List Int) :=
  let w := descentWord M N c
  ((List.range w.length).map (fun a => wordWeight M (w.eraseIdx a))).filter
    (fun u => bLen M N u + 1 == w.length)

/-- Add the computed lower covers of every member, once each. -/
def closeStep (M : List (List Nat)) (N : Nat) (D : List (List Int)) : List (List Int) :=
  D.foldl (fun acc y => (rawLC M N y).foldl
    (fun acc z => if memW z acc then acc else acc ++ [z]) acc) D

/-- The computed lower interval of `x`: one closure step per unit of length,
    from `[x]`. Its closure is checked by the certificate, not assumed. -/
def bInt (M : List (List Nat)) (N : Nat) (x : List Int) : List (List Int) :=
  (List.range (bLen M N x)).foldl (fun D _ => closeStep M N D) [x]

/-- The Demazure step: `s_i x` when the length grows, `x` otherwise. -/
def demStep (M : List (List Nat)) (N : Nat) (x : List Int) (i : Nat) : List Int :=
  if bLen M N x < bLen M N (reflectWeight M x i) then reflectWeight M x i else x

/-- No weight occurs twice. -/
def nodupW : List (List Int) → Bool
  | [] => true
  | x :: xs => !memW x xs && nodupW xs

/-- Equality of two weight lists as sets. -/
def setEqW (A B : List (List Int)) : Bool :=
  A.all (fun a => memW a B) && B.all (fun b => memW b A)

/-- The certificate that a finite list `O` of weights is the whole orbit of
    `ρ` and carries the Bruhat facts that the commutation proof reads. Every
    clause is a finite check on `M` and `O`; none mentions the words or `p`. -/
def bruhatCert (M : List (List Nat)) (O : List (List Int)) : Bool :=
  let n := M.length
  let N := O.length
  let rho := List.replicate n 1
  -- the orbit contains `ρ`, is closed under the generators, and has no repeat
  memW rho O &&
  O.all (fun lam => lam.length == n &&
    (List.range n).all (fun i => memW (reflectWeight M lam i) O)) &&
  nodupW O && bLen M N rho == 0 &&
  -- the descent terminates, and a generator lengthens by at most one
  O.all (fun lam => decide (bLen M N lam < N) &&
    (List.range n).all (fun i => decide (bLen M N (reflectWeight M lam i) ≤ bLen M N lam + 1))) &&
  -- intervals: `[e, ρ] = {ρ}`, closed under lower covers, and the Demazure step
  setEqW (bInt M N rho) [rho] &&
  O.all (fun x => (bInt M N x).all (fun y => (rawLC M N y).all (fun z => memW z (bInt M N x)))) &&
  O.all (fun x => (List.range n).all (fun i =>
    setEqW (bInt M N x ++ (bInt M N x).map (fun y => reflectWeight M y i))
      (bInt M N (demStep M N x i)))) &&
  -- thinness on the computed covers
  O.all (fun a => O.all (fun c =>
    bLen M N c != bLen M N a + 2 ||
    (O.filter (fun b => memW b (rawLC M N c) && memW a (rawLC M N b))).length % 2 == 0))

/-- The orbit of `ρ` by `N` closure rounds. -/
def bruhatOrbit (M : List (List Nat)) (N : Nat) : List (List Int) :=
  (List.range N).foldl (fun D _ => D.foldl (fun acc lam => (List.range M.length).foldl
    (fun acc i => if memW (reflectWeight M lam i) acc then acc
      else acc ++ [reflectWeight M lam i]) acc) D) [List.replicate M.length 1]

/-! ## Weights and membership -/

theorem weightEq_iff : ∀ (a b : List Int), weightEq a b = true ↔ a = b
  | [], [] => by simp [weightEq]
  | [], _ :: _ => by simp [weightEq]
  | _ :: _, [] => by simp [weightEq]
  | x :: xs, y :: ys => by
      unfold weightEq
      rw [Bool.and_eq_true, decide_eq_true_iff, weightEq_iff xs ys, List.cons.injEq]

theorem memW_iff (x : List Int) (L : List (List Int)) : memW x L = true ↔ x ∈ L := by
  unfold memW
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, h⟩
    rw [weightEq_iff] at h
    exact h ▸ hy
  · intro h
    exact ⟨x, h, (weightEq_iff x x).mpr rfl⟩

theorem any_weightEq_iff (x : List Int) (L : List (List Int)) :
    L.any (weightEq x) = true ↔ x ∈ L := memW_iff x L

theorem setEqW_iff {A B : List (List Int)} (h : setEqW A B = true) (u : List Int) :
    u ∈ A ↔ u ∈ B := by
  unfold setEqW at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  exact ⟨fun hu => (memW_iff _ _).mp (h.1 u hu), fun hu => (memW_iff _ _).mp (h.2 u hu)⟩

theorem nodup_of_nodupW : ∀ {L : List (List Int)}, nodupW L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      unfold nodupW at h
      rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, memW_iff] at h
      exact List.nodup_cons.mpr ⟨h.1, nodup_of_nodupW h.2⟩

theorem wordWeight_cons (M : List (List Nat)) (i : Nat) (s : List Nat) :
    wordWeight M (i :: s) = reflectWeight M (wordWeight M s) i := rfl

theorem wordWeight_nil (M : List (List Nat)) :
    wordWeight M [] = List.replicate M.length 1 := rfl

/-! ## Descent words -/

theorem descentWord_length_le (M : List (List Nat)) :
    ∀ (f : Nat) (lam : List Int), (descentWord M f lam).length ≤ f
  | 0, _ => Nat.le_refl 0
  | f + 1, lam => by
      unfold descentWord
      cases firstNegative lam with
      | none => exact Nat.zero_le _
      | some i =>
          have := descentWord_length_le M f (reflectWeight M lam i)
          simp only [List.length_cons]
          omega

/-- A shorter fuel computes a prefix. -/
theorem descentWord_take (M : List (List Nat)) :
    ∀ (g f : Nat) (lam : List Int), g ≤ f →
      descentWord M g lam = (descentWord M f lam).take g
  | 0, _, _, _ => by simp [descentWord]
  | g + 1, 0, _, h => absurd h (by omega)
  | g + 1, f + 1, lam, h => by
      unfold descentWord
      cases firstNegative lam with
      | none => rfl
      | some i =>
          dsimp only
          rw [List.take_succ_cons, descentWord_take M g f _ (by omega)]

/-- A descent that stops before its fuel stops for every larger fuel. -/
theorem descentWord_stable (M : List (List Nat)) :
    ∀ (f g : Nat) (lam : List Int), (descentWord M f lam).length < f → f ≤ g →
      descentWord M g lam = descentWord M f lam
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, 0, _, _, h => absurd h (by omega)
  | f + 1, g + 1, lam, h, hfg => by
      unfold descentWord at h ⊢
      cases hneg : firstNegative lam with
      | none => rfl
      | some i =>
          rw [hneg] at h
          simp only [List.length_cons] at h
          dsimp only
          rw [descentWord_stable M f g _ (by omega) (by omega)]

/-- With a terminating descent at fuel `N`, every fuel at least the length
    computes the same word. -/
theorem descentWord_eq_of_ge (M : List (List Nat)) {N g : Nat} {lam : List Int}
    (hN : (descentWord M N lam).length < N) (hg : (descentWord M N lam).length ≤ g) :
    descentWord M g lam = descentWord M N lam := by
  rcases Nat.le_total g N with h | h
  · rw [descentWord_take M g N lam h, List.take_of_length_le hg]
  · exact descentWord_stable M N g lam hN h

/-! ## Reading the certificate -/

section Cert

variable {M : List (List Nat)} {O : List (List Int)}

theorem cert_parts (h : bruhatCert M O = true) :
    List.replicate M.length 1 ∈ O ∧
    (∀ lam ∈ O, ∀ i, i < M.length → reflectWeight M lam i ∈ O) ∧
    O.Nodup ∧ bLen M O.length (List.replicate M.length 1) = 0 ∧
    (∀ lam ∈ O, bLen M O.length lam < O.length ∧
      ∀ i, i < M.length →
        bLen M O.length (reflectWeight M lam i) ≤ bLen M O.length lam + 1) ∧
    (∀ u, u ∈ bInt M O.length (List.replicate M.length 1) ↔
      u = List.replicate M.length 1) ∧
    (∀ x ∈ O, ∀ y ∈ bInt M O.length x, ∀ z ∈ rawLC M O.length y,
      z ∈ bInt M O.length x) ∧
    (∀ x ∈ O, ∀ i, i < M.length → ∀ u,
      (u ∈ bInt M O.length x ∨
        u ∈ (bInt M O.length x).map (fun y => reflectWeight M y i)) ↔
      u ∈ bInt M O.length (demStep M O.length x i)) ∧
    (∀ a ∈ O, ∀ c ∈ O, bLen M O.length c = bLen M O.length a + 2 →
      (O.filter (fun b => memW b (rawLC M O.length c) &&
        memW a (rawLC M O.length b))).length % 2 = 0) := by
  unfold bruhatCert at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hrho, hcl⟩, hnd⟩, hrl⟩, hdesc⟩, hbase⟩, hclose⟩, hdem⟩, hthin⟩ := h
  refine ⟨(memW_iff _ _).mp hrho, ?_, nodup_of_nodupW hnd, Nat.eq_of_beq_eq_true hrl,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro lam hlam i hi
    exact (memW_iff _ _).mp ((hcl lam hlam).2 i (List.mem_range.mpr hi))
  · intro lam hlam
    refine ⟨of_decide_eq_true (hdesc lam hlam).1, fun i hi => ?_⟩
    exact of_decide_eq_true ((hdesc lam hlam).2 i (List.mem_range.mpr hi))
  · intro u
    rw [setEqW_iff hbase u, List.mem_singleton]
  · intro x hx y hy z hz
    exact (memW_iff _ _).mp (hclose x hx y hy z hz)
  · intro x hx i hi u
    rw [← List.mem_append]
    exact setEqW_iff (hdem x hx i (List.mem_range.mpr hi)) u
  · intro a ha c hc hlen
    have := hthin a ha c hc
    rw [Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    rcases this with h1 | h2
    · exact absurd hlen h1
    · exact Nat.eq_of_beq_eq_true h2

end Cert

/-! ## Subwords -/

/-- The subword of `w` selected by the bits of `mask`. -/
def subSel (w : List Nat) (mask : Nat) : List Nat :=
  (List.range w.length).filterMap (fun a => if mask.testBit a then w[a]? else none)

theorem subwordsOf_eq (w : List Nat) :
    subwordsOf w = (List.range (2 ^ w.length)).map (subSel w) := rfl

theorem subSel_cons (i : Nat) (w : List Nat) (mask : Nat) :
    subSel (i :: w) mask = (if mask.testBit 0 then [i] else []) ++ subSel w (mask / 2) := by
  unfold subSel
  rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
  have htail : (List.range w.length).filterMap
      ((fun a => if mask.testBit a then (i :: w)[a]? else none) ∘ Nat.succ) =
      (List.range w.length).filterMap
        (fun a => if (mask / 2).testBit a then w[a]? else none) := by
    congr 1
    funext a
    simp only [Function.comp, List.getElem?_cons_succ, Nat.testBit_div_two]
  rw [htail]
  cases mask.testBit 0 <;> rfl

theorem mem_subwordsOf_cons (i : Nat) (w t : List Nat) :
    t ∈ subwordsOf (i :: w) ↔ t ∈ subwordsOf w ∨ ∃ t' ∈ subwordsOf w, t = i :: t' := by
  rw [subwordsOf_eq, subwordsOf_eq, List.length_cons, Nat.pow_succ]
  constructor
  · intro h
    obtain ⟨mask, hm, rfl⟩ := List.mem_map.mp h
    have hm' : mask / 2 < 2 ^ w.length := by
      have := List.mem_range.mp hm
      omega
    rw [subSel_cons]
    cases mask.testBit 0
    · left
      exact List.mem_map.mpr ⟨mask / 2, List.mem_range.mpr hm', rfl⟩
    · right
      exact ⟨subSel w (mask / 2), List.mem_map.mpr ⟨mask / 2, List.mem_range.mpr hm', rfl⟩, rfl⟩
  · rintro (h | ⟨t', h, rfl⟩)
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
      have hm := List.mem_range.mp hm
      refine List.mem_map.mpr ⟨2 * m, List.mem_range.mpr (by omega), ?_⟩
      rw [subSel_cons, Nat.testBit_zero]
      have h1 : 2 * m / 2 = m := by omega
      have h2 : ¬ (2 * m % 2 = 1) := by omega
      rw [h1, decide_eq_false h2]
      rfl
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
      have hm := List.mem_range.mp hm
      refine List.mem_map.mpr ⟨2 * m + 1, List.mem_range.mpr (by omega), ?_⟩
      rw [subSel_cons, Nat.testBit_zero]
      have h1 : (2 * m + 1) / 2 = m := by omega
      have h2 : (2 * m + 1) % 2 = 1 := by omega
      rw [h1, decide_eq_true h2]
      rfl

theorem subwordsOf_nil : subwordsOf [] = [[]] := rfl

theorem letters_of_mem_subwordsOf : ∀ (w t : List Nat), t ∈ subwordsOf w → ∀ j ∈ t, j ∈ w
  | [], t, h, j, hj => by
      rw [subwordsOf_nil, List.mem_singleton] at h
      subst h
      exact absurd hj List.not_mem_nil
  | i :: w, t, h, j, hj => by
      rcases (mem_subwordsOf_cons i w t).mp h with h' | ⟨t', h', rfl⟩
      · exact List.mem_cons_of_mem i (letters_of_mem_subwordsOf w t h' j hj)
      · rcases List.mem_cons.mp hj with rfl | hj'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem i (letters_of_mem_subwordsOf w t' h' j hj')

/-! ## Orbit, lengths, and subword sets under the certificate -/

section Certified

variable {M : List (List Nat)} {O : List (List Int)}

theorem wordWeight_mem (hc : bruhatCert M O = true) :
    ∀ (s : List Nat), (∀ i ∈ s, i < M.length) → wordWeight M s ∈ O
  | [], _ => (cert_parts hc).1
  | i :: s, h => by
      rw [wordWeight_cons]
      exact (cert_parts hc).2.1 _
        (wordWeight_mem hc s (fun j hj => h j (List.mem_cons_of_mem i hj))) i
        (h i (List.mem_cons_self ..))

theorem bLen_wordWeight_le (hc : bruhatCert M O = true) :
    ∀ (s : List Nat), (∀ i ∈ s, i < M.length) → bLen M O.length (wordWeight M s) ≤ s.length
  | [], _ => by
      rw [wordWeight_nil, (cert_parts hc).2.2.2.1]
      exact Nat.le_refl 0
  | i :: s, h => by
      have hs : ∀ j ∈ s, j < M.length := fun j hj => h j (List.mem_cons_of_mem i hj)
      have hmem := wordWeight_mem hc s hs
      have := ((cert_parts hc).2.2.2.2.1 _ hmem).2 i (h i (List.mem_cons_self ..))
      have := bLen_wordWeight_le hc s hs
      rw [wordWeight_cons, List.length_cons]
      omega

/-- The length stored for a subword is the length of its weight. -/
theorem stored_length (hc : bruhatCert M O = true) (s : List Nat)
    (hs : ∀ i ∈ s, i < M.length) :
    (descentWord M s.length (wordWeight M s)).length = bLen M O.length (wordWeight M s) := by
  have hN := ((cert_parts hc).2.2.2.2.1 _ (wordWeight_mem hc s hs)).1
  rw [descentWord_eq_of_ge M hN (bLen_wordWeight_le hc s hs)]
  rfl

/-- The weights of the subwords of `w` form the computed interval of one
    orbit element (its Demazure product). -/
theorem subword_interval (hc : bruhatCert M O = true) :
    ∀ (w : List Nat), (∀ i ∈ w, i < M.length) → ∃ x ∈ O, ∀ u,
      (∃ t ∈ subwordsOf w, wordWeight M t = u) ↔ u ∈ bInt M O.length x
  | [], _ => by
      refine ⟨_, (cert_parts hc).1, fun u => ?_⟩
      rw [(cert_parts hc).2.2.2.2.2.1 u, subwordsOf_nil]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [List.mem_singleton] at ht
        subst ht
        rfl
      · intro hu
        exact ⟨[], List.mem_singleton_self _, hu ▸ rfl⟩
  | i :: w, h => by
      have hw : ∀ j ∈ w, j < M.length := fun j hj => h j (List.mem_cons_of_mem i hj)
      have hi : i < M.length := h i (List.mem_cons_self ..)
      obtain ⟨x, hx, hiff⟩ := subword_interval hc w hw
      have hdem : demStep M O.length x i ∈ O := by
        unfold demStep
        split
        · exact (cert_parts hc).2.1 x hx i hi
        · exact hx
      refine ⟨_, hdem, fun u => ?_⟩
      rw [← (cert_parts hc).2.2.2.2.2.2.2.1 x hx i hi u, ← hiff, List.mem_map]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rcases (mem_subwordsOf_cons i w t).mp ht with h1 | ⟨t', h2, rfl⟩
        · exact Or.inl ⟨t, h1, rfl⟩
        · exact Or.inr ⟨wordWeight M t', (hiff _).mp ⟨t', h2, rfl⟩, rfl⟩
      · rintro (⟨t, ht, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨t, (mem_subwordsOf_cons i w t).mpr (Or.inl ht), rfl⟩
        · obtain ⟨t', ht', rfl⟩ := (hiff y).mpr hy
          exact ⟨i :: t', (mem_subwordsOf_cons i w _).mpr (Or.inr ⟨t', ht', rfl⟩), rfl⟩

/-- The weights of the subwords of `w` are closed under computed lower covers. -/
theorem subword_downClosed (hc : bruhatCert M O = true) (w : List Nat)
    (hw : ∀ i ∈ w, i < M.length) {u z : List Int}
    (hu : ∃ t ∈ subwordsOf w, wordWeight M t = u) (hz : z ∈ rawLC M O.length u) :
    ∃ t ∈ subwordsOf w, wordWeight M t = z := by
  obtain ⟨x, hx, hiff⟩ := subword_interval hc w hw
  exact (hiff z).mpr ((cert_parts hc).2.2.2.2.2.2.1 x hx u ((hiff u).mp hu) z hz)

end Certified

/-! ## The selected elements -/

theorem nodup_append_one {α : Type} :
    ∀ (l : List α) (x : α), l.Nodup → x ∉ l → (l ++ [x]).Nodup
  | [], _, _, _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | y :: l, x, h, hx => by
      have h' := List.nodup_cons.mp h
      rw [List.cons_append]
      refine List.nodup_cons.mpr ⟨?_, nodup_append_one l x h'.2
        (fun hm => hx (List.mem_cons_of_mem y hm))⟩
      intro hm
      rcases List.mem_append.mp hm with h1 | h1
      · exact h'.1 h1
      · rw [List.mem_singleton] at h1
        exact hx (h1 ▸ List.mem_cons_self ..)

theorem mem_foldl_keepFirst :
    ∀ (F acc : List (List Int × Nat)) (y : List Int × Nat),
      y ∈ F.foldl keepFirst acc → y ∈ acc ∨ y ∈ F
  | [], _, _, h => Or.inl h
  | x :: F, acc, y, h => by
      rw [List.foldl_cons] at h
      rcases mem_foldl_keepFirst F _ y h with h1 | h2
      · unfold keepFirst at h1
        split at h1
        · exact Or.inl h1
        · rcases List.mem_append.mp h1 with h3 | h3
          · exact Or.inl h3
          · rw [List.mem_singleton] at h3
            exact Or.inr (h3 ▸ List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem x h2)

theorem foldl_keepFirst_keeps :
    ∀ (F acc : List (List Int × Nat)) (y : List Int × Nat),
      y ∈ acc → y ∈ F.foldl keepFirst acc
  | [], _, _, h => h
  | x :: F, acc, y, h => by
      rw [List.foldl_cons]
      apply foldl_keepFirst_keeps F
      unfold keepFirst
      split
      · exact h
      · exact List.mem_append_left _ h

theorem foldl_keepFirst_covers :
    ∀ (F acc : List (List Int × Nat)) (x : List Int × Nat),
      x ∈ F → ∃ y ∈ F.foldl keepFirst acc, y.1 = x.1
  | [], _, _, h => absurd h List.not_mem_nil
  | z :: F, acc, x, h => by
      rw [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · unfold keepFirst
        split
        · rename_i hany
          obtain ⟨y, hy, hyx⟩ := List.any_eq_true.mp hany
          exact ⟨y, foldl_keepFirst_keeps F acc y hy, (weightEq_iff _ _).mp hyx⟩
        · exact ⟨x, foldl_keepFirst_keeps F _ x
            (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩
      · exact foldl_keepFirst_covers F _ x h'

theorem nodup_foldl_keepFirst :
    ∀ (F acc : List (List Int × Nat)), (acc.map Prod.fst).Nodup →
      ((F.foldl keepFirst acc).map Prod.fst).Nodup
  | [], _, h => h
  | x :: F, acc, h => by
      rw [List.foldl_cons]
      apply nodup_foldl_keepFirst F
      unfold keepFirst
      split
      · exact h
      · rename_i hany
        rw [List.map_append, List.map_singleton]
        apply nodup_append_one _ _ h
        intro ha
        obtain ⟨y, hy, hya⟩ := List.mem_map.mp ha
        exact hany (List.any_eq_true.mpr ⟨y, hy, (weightEq_iff _ _).mpr hya⟩)

/-- The weights selected by the words: the subword weights. -/
def EsetW (M : List (List Nat)) (words : List (List Nat)) (u : List Int) : Prop :=
  ∃ w ∈ words, ∃ t ∈ subwordsOf w, wordWeight M t = u

section Elements

variable {M : List (List Nat)} {O : List (List Int)} {words : List (List Nat)}

theorem bruhatElements_eq (M : List (List Nat)) (words : List (List Nat)) :
    bruhatElements M words = (words.flatMap (fun w => (subwordsOf w).map (fun s =>
      (wordWeight M s, (descentWord M s.length (wordWeight M s)).length)))).foldl
        keepFirst [] := rfl

theorem mem_bruhatElements (hc : bruhatCert M O = true)
    (hw : ∀ w ∈ words, ∀ i ∈ w, i < M.length) {y : List Int × Nat}
    (hy : y ∈ bruhatElements M words) :
    EsetW M words y.1 ∧ y.2 = bLen M O.length y.1 := by
  rw [bruhatElements_eq] at hy
  rcases mem_foldl_keepFirst _ [] y hy with h | h
  · exact absurd h List.not_mem_nil
  · obtain ⟨w, hwm, hmem⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
    refine ⟨⟨w, hwm, t, ht, rfl⟩, ?_⟩
    exact stored_length hc t (fun i hi => hw w hwm i (letters_of_mem_subwordsOf w t ht i hi))

theorem bruhatElements_cover (hc : bruhatCert M O = true)
    (hw : ∀ w ∈ words, ∀ i ∈ w, i < M.length) {u : List Int} (hu : EsetW M words u) :
    ∃ y ∈ bruhatElements M words, y.1 = u ∧ y.2 = bLen M O.length u := by
  obtain ⟨w, hwm, t, ht, rfl⟩ := hu
  have hx : (wordWeight M t, (descentWord M t.length (wordWeight M t)).length) ∈
      words.flatMap (fun w => (subwordsOf w).map (fun s =>
        (wordWeight M s, (descentWord M s.length (wordWeight M s)).length))) :=
    List.mem_flatMap.mpr ⟨w, hwm, List.mem_map.mpr ⟨t, ht, rfl⟩⟩
  obtain ⟨y, hy, hyx⟩ := foldl_keepFirst_covers _ [] _ hx
  rw [← bruhatElements_eq] at hy
  refine ⟨y, hy, hyx, ?_⟩
  rw [(mem_bruhatElements hc hw hy).2, hyx]

theorem nodup_bruhatElements (M : List (List Nat)) (words : List (List Nat)) :
    ((bruhatElements M words).map Prod.fst).Nodup :=
  nodup_foldl_keepFirst _ [] List.nodup_nil

theorem EsetW_mem_orbit (hc : bruhatCert M O = true)
    (hw : ∀ w ∈ words, ∀ i ∈ w, i < M.length) {u : List Int} (hu : EsetW M words u) :
    u ∈ O := by
  obtain ⟨w, hwm, t, ht, rfl⟩ := hu
  exact wordWeight_mem hc t (fun i hi => hw w hwm i (letters_of_mem_subwordsOf w t ht i hi))

theorem EsetW_downClosed (hc : bruhatCert M O = true)
    (hw : ∀ w ∈ words, ∀ i ∈ w, i < M.length) {u z : List Int} (hu : EsetW M words u)
    (hz : z ∈ rawLC M O.length u) : EsetW M words z := by
  obtain ⟨w, hwm, hsub⟩ := hu
  exact ⟨w, hwm, subword_downClosed hc w (hw w hwm) hsub hz⟩

end Elements

/-! ## Ranks -/

theorem mem_insertWeight (x y : List Int) :
    ∀ (l : List (List Int)), y ∈ insertWeight x l ↔ y = x ∨ y ∈ l
  | [] => by simp [insertWeight]
  | z :: l => by
      unfold insertWeight
      split
      · exact List.mem_cons
      · rw [List.mem_cons, mem_insertWeight x y l, List.mem_cons]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

theorem nodup_insertWeight (x : List Int) :
    ∀ (l : List (List Int)), x ∉ l → l.Nodup → (insertWeight x l).Nodup
  | [], _, _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | z :: l, hx, hl => by
      unfold insertWeight
      split
      · exact List.nodup_cons.mpr ⟨hx, hl⟩
      · have hl' := List.nodup_cons.mp hl
        refine List.nodup_cons.mpr ⟨?_, nodup_insertWeight x l
          (fun h => hx (List.mem_cons_of_mem z h)) hl'.2⟩
        rw [mem_insertWeight]
        rintro (h | h)
        · exact hx (h ▸ List.mem_cons_self ..)
        · exact hl'.1 h

theorem mem_foldr_insertWeight (y : List Int) :
    ∀ (l : List (List Int)), y ∈ l.foldr insertWeight [] ↔ y ∈ l
  | [] => Iff.rfl
  | x :: l => by
      rw [List.foldr_cons, mem_insertWeight, mem_foldr_insertWeight y l, List.mem_cons]

theorem nodup_foldr_insertWeight :
    ∀ (l : List (List Int)), l.Nodup → (l.foldr insertWeight []).Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
      rw [List.foldr_cons]
      have h' := List.nodup_cons.mp h
      exact nodup_insertWeight x _ (fun hm => h'.1 ((mem_foldr_insertWeight x l).mp hm))
        (nodup_foldr_insertWeight l h'.2)

theorem mem_bruhatRank (E : List (List Int × Nat)) (p : Nat) (b : List Int) :
    b ∈ bruhatRank E p ↔ ∃ y ∈ E, y.2 = p ∧ y.1 = b := by
  unfold bruhatRank
  rw [mem_foldr_insertWeight, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [List.mem_filter] at hy
    exact ⟨y, hy.1, Nat.eq_of_beq_eq_true hy.2, rfl⟩
  · rintro ⟨y, hy, hp, rfl⟩
    exact ⟨y, List.mem_filter.mpr ⟨hy, by rw [hp]; exact Nat.beq_refl p⟩, rfl⟩

theorem nodup_bruhatRank (E : List (List Int × Nat)) (p : Nat)
    (h : (E.map Prod.fst).Nodup) : (bruhatRank E p).Nodup := by
  unfold bruhatRank
  apply nodup_foldr_insertWeight
  exact h.sublist ((List.filter_sublist).map Prod.fst)

/-! ## Counting -/

theorem len_le_of_nodup_sub {α : Type} [DecidableEq α] :
    ∀ (A B : List α), A.Nodup → B.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: A, B, hA, hB, hsub => by
      have hA' := List.nodup_cons.mp hA
      have hxB : x ∈ B := hsub x (List.mem_cons_self ..)
      have hle := len_le_of_nodup_sub A (B.filter (fun y => y ≠ x)) hA'.2
        (hB.filter _) (fun y hy => List.mem_filter.mpr ⟨hsub y (List.mem_cons_of_mem x hy),
          decide_eq_true (fun hyx => hA'.1 (hyx ▸ hy))⟩)
      rw [length_filter_ne_of_nodup_mem hB hxB] at hle
      have := List.length_pos_of_mem hxB
      rw [List.length_cons]
      omega

theorem length_eq_of_nodup_iff {α : Type} [DecidableEq α] (A B : List α)
    (hA : A.Nodup) (hB : B.Nodup) (h : ∀ x, x ∈ A ↔ x ∈ B) : A.length = B.length :=
  Nat.le_antisymm (len_le_of_nodup_sub A B hA hB (fun x hx => (h x).mp hx))
    (len_le_of_nodup_sub B A hB hA (fun x hx => (h x).mpr hx))

theorem dotPar_map {α : Type} (f g : α → Bool) :
    ∀ (l : List α), dotPar (l.map f) (l.map g) = (l.filter (fun b => f b && g b)).length
  | [] => rfl
  | x :: l => by
      rw [List.map_cons, List.map_cons, dotPar, dotPar_map f g l, List.filter_cons]
      cases f x && g x
      · simp
      · simp only [ite_true, List.length_cons]
        omega

/-! ## Commutation from the certificate -/

section Assembly

variable {M : List (List Nat)} {O : List (List Int)} {words : List (List Nat)}

/-- On a selected element of the length it is stored with, the computed
    lower covers of the rule are the certificate's computed lower covers. -/
theorem lowerCovers_any (hc : bruhatCert M O = true)
    (hw : ∀ w ∈ words, ∀ i ∈ w, i < M.length) {c : List Int} (hcE : EsetW M words c)
    (u : List Int) :
    (bruhatLowerCovers M (bruhatElements M words) c (bLen M O.length c)).any (weightEq u) =
      memW u (rawLC M O.length c) := by
  have hcO := EsetW_mem_orbit hc hw hcE
  have hN := ((cert_parts hc).2.2.2.2.1 c hcO).1
  have hdw : descentWord M (bLen M O.length c) c = descentWord M O.length c :=
    descentWord_eq_of_ge M hN (Nat.le_refl _)
  apply Bool.eq_iff_iff.mpr
  rw [any_weightEq_iff, memW_iff]
  unfold bruhatLowerCovers rawLC
  simp only [hdw]
  rw [List.mem_filter, List.mem_filter]
  constructor
  · rintro ⟨hmem, hany⟩
    obtain ⟨y, hy, hyu⟩ := List.any_eq_true.mp hany
    rw [Bool.and_eq_true, weightEq_iff] at hyu
    have hy2 := (mem_bruhatElements hc hw hy).2
    refine ⟨hmem, ?_⟩
    rw [← hyu.1, ← hy2]
    exact hyu.2
  · rintro ⟨hmem, hlen⟩
    have huE : EsetW M words u :=
      EsetW_downClosed hc hw hcE (List.mem_filter.mpr ⟨hmem, hlen⟩)
    obtain ⟨y, hy, hyu, hy2⟩ := bruhatElements_cover hc hw huE
    refine ⟨hmem, List.any_eq_true.mpr ⟨y, hy, ?_⟩⟩
    rw [Bool.and_eq_true, weightEq_iff, hy2]
    exact ⟨hyu, hlen⟩

theorem mem_rank_iff (hc : bruhatCert M O = true)
    (hw : ∀ w ∈ words, ∀ i ∈ w, i < M.length) (p : Nat) (b : List Int) :
    b ∈ bruhatRank (bruhatElements M words) p ↔ EsetW M words b ∧ bLen M O.length b = p := by
  rw [mem_bruhatRank]
  constructor
  · rintro ⟨y, hy, hp, rfl⟩
    have := mem_bruhatElements hc hw hy
    exact ⟨this.1, this.2 ▸ hp⟩
  · rintro ⟨hb, hp⟩
    obtain ⟨y, hy, rfl, hy2⟩ := bruhatElements_cover hc hw hb
    exact ⟨y, hy, hy2.trans hp, rfl⟩

theorem bruhatVectors_eq (M : List (List Nat)) (words : List (List Nat)) (p : Nat) :
    bruhatVectors M words p =
      ((bruhatRank (bruhatElements M words) (p - 1)).map (fun a =>
          (bruhatRank (bruhatElements M words) p).map (fun b =>
            (bruhatLowerCovers M (bruhatElements M words) b p).any (weightEq a)))).map
          (fun v => (Sector.X, v)) ++
      ((bruhatRank (bruhatElements M words) (p + 1)).map (fun c =>
          (bruhatRank (bruhatElements M words) p).map (fun b =>
            (bruhatLowerCovers M (bruhatElements M words) c (p + 1)).any (weightEq b)))).map
          (fun v => (Sector.Z, v)) := by
  unfold bruhatVectors
  rw [List.map_map, List.map_map]
  rfl

/-- The overlap of the `X`-row of `a` and the `Z`-row of `c` is even. -/
theorem bruhat_cross (hc : bruhatCert M O = true)
    (hw : ∀ w ∈ words, ∀ i ∈ w, i < M.length) {p : Nat} (hp : 1 ≤ p) {a c : List Int}
    (ha : a ∈ bruhatRank (bruhatElements M words) (p - 1))
    (hcm : c ∈ bruhatRank (bruhatElements M words) (p + 1)) :
    dotPar ((bruhatRank (bruhatElements M words) p).map (fun b =>
        (bruhatLowerCovers M (bruhatElements M words) b p).any (weightEq a)))
      ((bruhatRank (bruhatElements M words) p).map (fun b =>
        (bruhatLowerCovers M (bruhatElements M words) c (p + 1)).any (weightEq b))) % 2 = 0 := by
  rw [dotPar_map]
  have haE := (mem_rank_iff hc hw _ a).mp ha
  have hcE := (mem_rank_iff hc hw _ c).mp hcm
  let Ψ : List Int → Bool := fun b => memW b (rawLC M O.length c) && memW a (rawLC M O.length b)
  have hlen : ((bruhatRank (bruhatElements M words) p).filter (fun b =>
      (bruhatLowerCovers M (bruhatElements M words) b p).any (weightEq a) &&
      (bruhatLowerCovers M (bruhatElements M words) c (p + 1)).any (weightEq b))).length =
      (O.filter Ψ).length := by
    apply length_eq_of_nodup_iff
    · exact (nodup_bruhatRank _ _ (nodup_bruhatElements M words)).filter _
    · exact (cert_parts hc).2.2.1.filter _
    · intro b
      rw [List.mem_filter, List.mem_filter]
      constructor
      · rintro ⟨hb, hΦ⟩
        have hbE := (mem_rank_iff hc hw _ b).mp hb
        refine ⟨EsetW_mem_orbit hc hw hbE.1, ?_⟩
        have h1 := lowerCovers_any hc hw hbE.1 a
        have h2 := lowerCovers_any hc hw hcE.1 b
        rw [hbE.2] at h1
        rw [hcE.2] at h2
        rw [h1, h2, Bool.and_comm] at hΦ
        exact hΦ
      · rintro ⟨_, hΨ⟩
        have hΨ' := Bool.and_eq_true _ _ ▸ hΨ
        have hbc : b ∈ rawLC M O.length c := (memW_iff _ _).mp hΨ'.1
        have hbE := EsetW_downClosed hc hw hcE.1 hbc
        have hbl : bLen M O.length b + 1 = bLen M O.length c := by
          unfold rawLC at hbc
          exact Nat.eq_of_beq_eq_true (List.mem_filter.mp hbc).2
        have hbp : bLen M O.length b = p := by
          rw [hcE.2] at hbl
          omega
        refine ⟨(mem_rank_iff hc hw _ b).mpr ⟨hbE, hbp⟩, ?_⟩
        have h1 := lowerCovers_any hc hw hbE a
        have h2 := lowerCovers_any hc hw hcE.1 b
        rw [hbp] at h1
        rw [hcE.2] at h2
        rw [h1, h2, Bool.and_comm]
        exact hΨ
  rw [hlen]
  apply (cert_parts hc).2.2.2.2.2.2.2.2 a (EsetW_mem_orbit hc hw haE.1) c
    (EsetW_mem_orbit hc hw hcE.1)
  rw [haE.2, hcE.2]
  omega

theorem bruhatTyped_parts {words : List (List Nat)} {p : Nat}
    (hty : bruhatTyped M words p = true) :
    1 ≤ p ∧ ∀ w ∈ words, ∀ i ∈ w, i < M.length := by
  unfold bruhatTyped at hty
  simp only [Bool.and_eq_true, List.all_eq_true] at hty
  obtain ⟨⟨⟨_, hp⟩, _⟩, hw⟩ := hty
  exact ⟨of_decide_eq_true hp, fun w hwm i hi => of_decide_eq_true ((hw w hwm).1 i hi)⟩

/-- `L-BRUHAT`, certified case: when `O` certifies `M`, the natural rows of
    every typed `bruhat(M; w₁, …, w_r; p)` have pairwise even overlap across
    the sectors. -/
theorem bruhat_naturalOrthogonal_of_cert {p : Nat} (hc : bruhatCert M O = true)
    (hty : bruhatTyped M words p = true) :
    NaturalOrthogonal (naturalRows (bruhatQubits M words p) (bruhatVectors M words p)) := by
  obtain ⟨hp, hw⟩ := bruhatTyped_parts hty
  rw [bruhatVectors_eq]
  apply naturalOrthogonal_of_cross
  · intro v hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    rw [List.length_map]
    rfl
  · intro v hv
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
    rw [List.length_map]
    rfl
  · intro vx hvx vz hvz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hvx
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hvz
    exact bruhat_cross hc hw hp ha hcm

/-- The commutation premise of `EvalExpr.bruhat`, derived from a certificate. -/
theorem bruhat_naturalCommute_of_cert {p : Nat} (hc : bruhatCert M O = true)
    (hty : bruhatTyped M words p = true) :
    naturalCommuteBool (naturalRows (bruhatQubits M words p) (bruhatVectors M words p)) = true :=
  naturalCommuteBool_of_orthogonal (bruhat_naturalOrthogonal_of_cert hc hty)

/-- The constructed state is well-formed on certified, typed input. -/
theorem wf_bruhatState_of_cert {p : Nat} (hc : bruhatCert M O = true)
    (hty : bruhatTyped M words p = true) : EncodingWellFormed (bruhatState M words p) :=
  wf_constructedState _ _ (bruhat_naturalOrthogonal_of_cert hc hty)

/-- Introduction of `L-BRUHAT` from the typing and capacity premises on a
    certified Coxeter matrix: the commutation premise is derived. -/
theorem evalExpr_bruhat_of_cert {p : Nat} (hc : bruhatCert M O = true)
    (hty : bruhatTyped M words p = true)
    (hcap : MintsWithinCapacity [] (bruhatState M words p).rows.length) :
    EvalExpr (StateExpr.bruhat M words p) (bruhatState M words p) :=
  EvalExpr.bruhat hty (bruhat_naturalCommute_of_cert hc hty) hcap

end Assembly

/-! ## A failing check

The kernel evaluation of this certificate on concrete matrices is retired
(decision 2026-12-11): the local certificate of `BruhatLocal.lean` covers a
larger class more cheaply. The check below stays, to show that the certificate
is a test and not a vacuous premise. -/

/-- The affine `Ã₁` has no certificate from its computed orbit: the check is a
    test, not a vacuous premise. -/
theorem bruhat_cert_affine_A1_fails :
    bruhatCert [[1, 0], [0, 1]] (bruhatOrbit [[1, 0], [0, 1]] 5) = false := by
  decide +kernel

end CodeCalculus
