import CodeCalculus.BruhatLocal

/-!
# `L-BRUHAT`: commutation from layered cover data

A third certificate for the conclusion of `BruhatLocal.lean`, cheaper on large
orbits (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.96).

The local certificate recomputes the lower covers of each orbit element from
its descent word: the weight of each one-letter deletion and the descent of
each. Here the covers are read off those of the parent. If `d` is the first
descent letter of `λ` and `c' = s_d λ`, the descent word of `λ` is `d` followed
by that of `c'`, so its deletions are `c'` and `s_d y` for each deletion `y` of
`c'`; the covers of `λ` are `c'` and those `s_d y`, for `y` a cover of `c'`,
of the right length (`fast_cover_step`). This uses only the definition of the
weight of a word, and no fact about Coxeter groups.

The certificate `bruhatFastCert M Ls Ts Ms` reads three lists indexed by
length: the layers `Ls` of the orbit of `ρ`, for each element one neighbour
code per generator (`2 q + 1` for `s_i λ = Ls[k+1][q]`, `2 q` for
`Ls[k-1][q]`), and for each element a cover mask, a number read as a set of
positions in the previous layer. It checks each code, checks each mask
against the mask of the parent by the recursion above, checks the *down* and
*up* clauses of the lifting property on the masks, and checks thinness as an
exclusive or of masks. From it the masks select exactly the computed lower
covers (`fast_cov`), and the facts `LocalFacts` of `BruhatLocal.lean` follow
(`localFacts_of_fastCert`), hence commutation
(`bruhat_naturalCommute_of_fastCert`). The data are evaluated on concrete
matrices in `BruhatFastClass.lean`.
-/

namespace CodeCalculus

/-- The weight at position `q` of layer `k`. -/
def fw (Ls : List (List (List Int))) (k q : Nat) : List Int := (Ls.getD k []).getD q []

/-- The layer that a neighbour code points to: `2 q + 1` points up, `2 q` down. -/
def nbL (k c : Nat) : Nat := if c % 2 = 1 then k + 1 else k - 1

/-- The bits `q` such that some `y` with bit `y` of `m` has code `2 q + 1` at
    generator `d`, read along a layer of codes from position `y`. -/
def maskLift (d m : Nat) : List (List Nat) → Nat → Nat
  | [], _ => 0
  | t :: ts, y =>
      (if m.testBit y && t.getD d 0 % 2 == 1 then 2 ^ (t.getD d 0 / 2) else 0) |||
        maskLift d m ts (y + 1)

/-- The *up* check, read along layer `k` of codes from position `z`. -/
def upWalk (i j mlam mmu : Nat) : List (List Nat) → Nat → Bool
  | [], _ => true
  | t :: ts, z =>
      (!mmu.testBit z || z == j || (t.getD i 0 % 2 == 0 && mlam.testBit (t.getD i 0 / 2))) &&
        upWalk i j mlam mmu ts (z + 1)

/-- The exclusive or of the masks selected by the bits of `m`. -/
def xorWalk (m : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | mb :: ms, b => (if m.testBit b then mb else 0) ^^^ xorWalk m ms (b + 1)

/-- The check of one element `λ` at position `j` of layer `k`, with neighbour
    codes `t` and cover mask `m`. -/
def elemOK (M : List (List Nat)) (N : Nat) (Ls : List (List (List Int)))
    (Ts : List (List (List Nat))) (Ms : List (List Nat)) (k j : Nat) (lam : List Int)
    (t : List Nat) (m : Nat) : Bool :=
  lam.length == M.length && decide (k < N) && t.length == M.length &&
  (List.range M.length).all (fun i =>
    (t.getD i 0 % 2 == 1 || decide (1 ≤ k)) &&
    decide (t.getD i 0 / 2 < (Ls.getD (nbL k (t.getD i 0)) []).length) &&
    weightEq (fw Ls (nbL k (t.getD i 0)) (t.getD i 0 / 2)) (reflectWeight M lam i) &&
    (t.getD i 0 % 2 == 1 || m.testBit (t.getD i 0 / 2)) &&
    (t.getD i 0 % 2 == 0 ||
      upWalk i j m ((Ms.getD (k + 1) []).getD (t.getD i 0 / 2) 0) (Ts.getD k []) 0)) &&
  (match firstNegative lam with
    | none => k == 0 && m == 0
    | some d => decide (1 ≤ k) && t.getD d 0 % 2 == 0 &&
        m == (2 ^ (t.getD d 0 / 2) |||
          maskLift d ((Ms.getD (k - 1) []).getD (t.getD d 0 / 2) 0) (Ts.getD (k - 2) []) 0)) &&
  xorWalk m (Ms.getD (k - 1) []) 0 == 0

/-- The check of layer `k`, read from position `j`. -/
def layerOK (M : List (List Nat)) (N : Nat) (Ls : List (List (List Int)))
    (Ts : List (List (List Nat))) (Ms : List (List Nat)) (k : Nat) :
    List (List Int) → List (List Nat) → List Nat → Nat → Bool
  | [], [], [], _ => true
  | lam :: ls, t :: ts, m :: ms, j =>
      elemOK M N Ls Ts Ms k j lam t m && layerOK M N Ls Ts Ms k ls ts ms (j + 1)
  | _, _, _, _ => false

/-- The check of layer `k` of the certificate data. -/
def fastLayer (M : List (List Nat)) (Ls : List (List (List Int)))
    (Ts : List (List (List Nat))) (Ms : List (List Nat)) (k : Nat) : Bool :=
  layerOK M Ls.length Ls Ts Ms k (Ls.getD k []) (Ts.getD k []) (Ms.getD k []) 0

/-- The global part of the certificate: layer `0` is `[ρ]`, no layer repeats a
    weight, and the three lists of layers have the same length. -/
def bruhatFastHead (M : List (List Nat)) (Ls : List (List (List Int)))
    (Ts : List (List (List Nat))) (Ms : List (List Nat)) : Bool :=
  (match Ls.getD 0 [] with
    | [x] => weightEq x (List.replicate M.length 1)
    | _ => false) &&
  Ls.all nodupW && Ts.length == Ls.length && Ms.length == Ls.length

/-- The fast certificate: the global part and every layer. -/
def bruhatFastCert (M : List (List Nat)) (Ls : List (List (List Int)))
    (Ts : List (List (List Nat))) (Ms : List (List Nat)) : Bool :=
  bruhatFastHead M Ls Ts Ms && (List.range Ls.length).all (fastLayer M Ls Ts Ms)



/-! ## Generic lemmas -/

theorem descentWord_succ_some (M : List (List Nat)) (f : Nat) {lam : List Int} {d : Nat}
    (h : firstNegative lam = some d) :
    descentWord M (f + 1) lam = d :: descentWord M f (reflectWeight M lam d) := by
  rw [descentWord.eq_2, h]

theorem descentWord_succ_none (M : List (List Nat)) (f : Nat) {lam : List Int}
    (h : firstNegative lam = none) : descentWord M (f + 1) lam = [] := by
  rw [descentWord.eq_2, h]

theorem firstNegative_lt {lam : List Int} {d : Nat} (h : firstNegative lam = some d) :
    d < lam.length := by
  unfold firstNegative at h
  exact List.mem_range.mp (List.mem_of_find?_eq_some h)

theorem descentWord_letters (M : List (List Nat)) :
    ∀ (f : Nat) (lam : List Int), ∀ i ∈ descentWord M f lam, i < lam.length
  | 0, _, i, h => absurd h List.not_mem_nil
  | f + 1, lam, i, h => by
      cases hf : firstNegative lam with
      | none =>
          rw [descentWord_succ_none M f hf] at h
          exact absurd h List.not_mem_nil
      | some d =>
          rw [descentWord_succ_some M f hf] at h
          rcases List.mem_cons.mp h with rfl | h'
          · exact firstNegative_lt hf
          · have := descentWord_letters M f _ i h'
            rw [length_reflectWeight] at this
            exact this

theorem fastGetD_mem {α : Type} {d : α} :
    ∀ {L : List α} {i : Nat}, i < L.length → L.getD i d ∈ L
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: L, 0, _ => List.mem_cons_self ..
  | x :: L, i + 1, h => by
      rw [List.getD_cons_succ]
      exact List.mem_cons_of_mem x (fastGetD_mem (by simp only [List.length_cons] at h; omega))

theorem fastExists_getD {α : Type} {d : α} :
    ∀ {L : List α} {y : α}, y ∈ L → ∃ i, i < L.length ∧ L.getD i d = y
  | [], _, h => absurd h List.not_mem_nil
  | x :: L, y, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨0, by simp only [List.length_cons]; omega, rfl⟩
      · obtain ⟨i, hi, he⟩ := fastExists_getD (d := d) h'
        exact ⟨i + 1, by simp only [List.length_cons]; omega, by rw [List.getD_cons_succ]; exact he⟩

theorem getD_inj_of_nodup {α : Type} {d : α} :
    ∀ {L : List α}, L.Nodup → ∀ {i j : Nat}, i < L.length → j < L.length →
      L.getD i d = L.getD j d → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: L, h, i, j, hi, hj, he => by
      have h' := List.nodup_cons.mp h
      simp only [List.length_cons] at hi hj
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j =>
              rw [List.getD_cons_zero, List.getD_cons_succ] at he
              exact absurd (he ▸ fastGetD_mem (d := d) (by omega)) h'.1
      | succ i =>
          cases j with
          | zero =>
              rw [List.getD_cons_zero, List.getD_cons_succ] at he
              exact absurd (he ▸ fastGetD_mem (d := d) (by omega)) h'.1
          | succ j =>
              rw [List.getD_cons_succ, List.getD_cons_succ] at he
              rw [getD_inj_of_nodup h'.2 (by omega) (by omega) he]

theorem lt_length_of_getD {α : Type} {Ls : List (List α)} {k x : Nat}
    (h : x < (Ls.getD k []).length) : k < Ls.length := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hk : Ls[k]? with
  | none =>
      rw [hk] at h
      exact absurd h (Nat.not_lt_zero _)
  | some L => exact (List.getElem?_eq_some_iff.mp hk).1

/-- The membership of a computed lower cover. -/
theorem mem_rawLC (M : List (List Nat)) (N : Nat) (c z : List Int) :
    z ∈ rawLC M N c ↔ ∃ a, a < (descentWord M N c).length ∧
      wordWeight M ((descentWord M N c).eraseIdx a) = z ∧
      bLen M N z + 1 = (descentWord M N c).length := by
  unfold rawLC
  rw [List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hl⟩
    exact ⟨a, List.mem_range.mp ha, rfl, Nat.eq_of_beq_eq_true hl⟩
  · rintro ⟨a, ha, rfl, hl⟩
    exact ⟨⟨a, List.mem_range.mpr ha, rfl⟩, by rw [hl]; exact Nat.beq_refl _⟩

/-! ## The walks -/

theorem maskLift_spec (d m q : Nat) :
    ∀ (ts : List (List Nat)) (y : Nat), (maskLift d m ts y).testBit q = true ↔
      ∃ x, x < ts.length ∧ m.testBit (y + x) = true ∧
        (ts.getD x []).getD d 0 % 2 = 1 ∧ (ts.getD x []).getD d 0 / 2 = q
  | [], y => by
      unfold maskLift
      rw [Nat.zero_testBit]
      constructor
      · intro h
        exact absurd h Bool.false_ne_true
      · rintro ⟨x, hx, _⟩
        exact absurd hx (Nat.not_lt_zero _)
  | t :: ts, y => by
      unfold maskLift
      rw [Nat.testBit_or, Bool.or_eq_true, maskLift_spec d m q ts (y + 1)]
      constructor
      · rintro (h | ⟨x, hx, hb, hc, hq⟩)
        · refine ⟨0, by simp only [List.length_cons]; omega, ?_⟩
          split at h
          · rename_i hcond
            rw [Bool.and_eq_true, beq_iff_eq] at hcond
            rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
            rw [List.getD_cons_zero, Nat.add_zero]
            exact ⟨hcond.1, hcond.2, h⟩
          · rw [Nat.zero_testBit] at h
            exact absurd h Bool.false_ne_true
        · refine ⟨x + 1, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
          · rw [show y + (x + 1) = y + 1 + x by omega]
            exact hb
          · rw [List.getD_cons_succ]
            exact hc
          · rw [List.getD_cons_succ]
            exact hq
      · rintro ⟨x, hx, hb, hc, hq⟩
        cases x with
        | zero =>
            left
            rw [List.getD_cons_zero] at hc hq
            rw [Nat.add_zero] at hb
            rw [if_pos (by rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨hb, hc⟩),
              Nat.testBit_two_pow, decide_eq_true_eq]
            exact hq
        | succ x =>
            right
            rw [List.getD_cons_succ] at hc hq
            simp only [List.length_cons] at hx
            refine ⟨x, by omega, ?_, hc, hq⟩
            rw [show y + 1 + x = y + (x + 1) by omega]
            exact hb

theorem upWalk_spec (i j ml mm : Nat) :
    ∀ (ts : List (List Nat)) (z : Nat), upWalk i j ml mm ts z = true →
      ∀ x, x < ts.length → mm.testBit (z + x) = true →
        z + x = j ∨ ((ts.getD x []).getD i 0 % 2 = 0 ∧
          ml.testBit ((ts.getD x []).getD i 0 / 2) = true)
  | [], _, _, x, hx, _ => absurd hx (Nat.not_lt_zero _)
  | t :: ts, z, h, x, hx, hb => by
      unfold upWalk at h
      rw [Bool.and_eq_true] at h
      cases x with
      | zero =>
          have h1 := h.1
          rw [Nat.add_zero] at hb ⊢
          rw [hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
            Bool.and_eq_true, beq_iff_eq] at h1
          rw [List.getD_cons_zero]
          exact h1
      | succ x =>
          simp only [List.length_cons] at hx
          rw [show z + (x + 1) = z + 1 + x by omega] at hb ⊢
          rw [List.getD_cons_succ]
          exact upWalk_spec i j ml mm ts (z + 1) h.2 x (by omega) hb

/-- The selected members of a list: those whose position carries a bit of `m`. -/
def selW (m : Nat) : List (List Int) → Nat → List (List Int)
  | [], _ => []
  | x :: xs, b => if m.testBit b then x :: selW m xs (b + 1) else selW m xs (b + 1)

theorem selW_sublist (m : Nat) :
    ∀ (L : List (List Int)) (b : Nat), (selW m L b).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, b => by
      unfold selW
      split
      · exact (selW_sublist m xs (b + 1)).cons₂ x
      · exact (selW_sublist m xs (b + 1)).cons x

theorem mem_selW (m : Nat) (y : List Int) :
    ∀ (L : List (List Int)) (b : Nat), y ∈ selW m L b ↔
      ∃ i, i < L.length ∧ m.testBit (b + i) = true ∧ L.getD i [] = y
  | [], _ => by
      constructor
      · intro h
        exact absurd h List.not_mem_nil
      · rintro ⟨i, hi, _⟩
        exact absurd hi (Nat.not_lt_zero _)
  | x :: xs, b => by
      have ih := mem_selW m y xs (b + 1)
      have step : (∃ i, i < xs.length ∧ m.testBit (b + 1 + i) = true ∧ xs.getD i [] = y) ↔
          (∃ i, i < (x :: xs).length ∧ m.testBit (b + i) = true ∧ (x :: xs).getD i [] = y ∧
            i ≠ 0) := by
        constructor
        · rintro ⟨i, hi, hb, he⟩
          refine ⟨i + 1, by simp only [List.length_cons]; omega, ?_, ?_, by omega⟩
          · rw [show b + (i + 1) = b + 1 + i by omega]
            exact hb
          · rw [List.getD_cons_succ]
            exact he
        · rintro ⟨i, hi, hb, he, hne⟩
          cases i with
          | zero => exact absurd rfl hne
          | succ i =>
              simp only [List.length_cons] at hi
              refine ⟨i, by omega, ?_, ?_⟩
              · rw [show b + 1 + i = b + (i + 1) by omega]
                exact hb
              · rw [List.getD_cons_succ] at he
                exact he
      unfold selW
      split
      · rename_i hb
        rw [List.mem_cons, ih, step]
        constructor
        · rintro (rfl | ⟨i, hi, hb', he, _⟩)
          · exact ⟨0, by simp only [List.length_cons]; omega, by rw [Nat.add_zero]; exact hb, rfl⟩
          · exact ⟨i, hi, hb', he⟩
        · rintro ⟨i, hi, hb', he⟩
          cases i with
          | zero =>
              left
              rw [List.getD_cons_zero] at he
              exact he.symm
          | succ i => exact Or.inr ⟨i + 1, hi, hb', he, by omega⟩
      · rename_i hb
        rw [ih, step]
        constructor
        · rintro ⟨i, hi, hb', he, _⟩
          exact ⟨i, hi, hb', he⟩
        · rintro ⟨i, hi, hb', he⟩
          cases i with
          | zero =>
              rw [Nat.add_zero] at hb'
              exact absurd hb' hb
          | succ i => exact ⟨i + 1, hi, hb', he, by omega⟩

/-- The parity of the selected members that satisfy `P` is bit `a` of the
    exclusive or of their masks, when `P` reads bit `a` of the mask. -/
theorem selW_parity (m a : Nat) (P : List Int → Bool) :
    ∀ (L : List (List Int)) (ms : List Nat) (b : Nat), L.length = ms.length →
      (∀ i, i < L.length → P (L.getD i []) = (ms.getD i 0).testBit a) →
      ((selW m L b).filter P).length % 2 =
        if (xorWalk m ms b).testBit a then 1 else 0
  | [], [], _, _, _ => by
      unfold selW xorWalk
      rw [Nat.zero_testBit]
      rfl
  | [], _ :: _, _, h, _ => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, [], _, h, _ => absurd h (Nat.succ_ne_zero _)
  | x :: xs, mb :: ms, b, hlen, hP => by
      have ih := selW_parity m a P xs ms (b + 1) (Nat.succ.inj hlen) (fun i hi => by
        have := hP (i + 1) (Nat.succ_lt_succ hi)
        rw [List.getD_cons_succ, List.getD_cons_succ] at this
        exact this)
      have h0 := hP 0 (Nat.succ_pos _)
      rw [List.getD_cons_zero, List.getD_cons_zero] at h0
      unfold selW xorWalk
      rw [Nat.testBit_xor]
      by_cases hb : m.testBit b = true
      · rw [if_pos hb, if_pos hb, List.filter_cons, h0]
        cases hmb : mb.testBit a
        · rw [if_neg Bool.false_ne_true, Bool.false_xor]
          exact ih
        · rw [if_pos rfl, List.length_cons, Bool.true_xor]
          cases hx : (xorWalk m ms (b + 1)).testBit a
          · rw [hx, if_neg Bool.false_ne_true] at ih
            rw [Bool.not_false, if_pos rfl]
            omega
          · rw [hx, if_pos rfl] at ih
            rw [Bool.not_true, if_neg Bool.false_ne_true]
            omega
      · rw [if_neg hb, if_neg hb, Nat.zero_testBit, Bool.false_xor]
        exact ih


/-! ## Reading the certificate -/

theorem layerOK_spec {M : List (List Nat)} {N : Nat} {Ls : List (List (List Int))}
    {Ts : List (List (List Nat))} {Ms : List (List Nat)} {k : Nat} :
    ∀ (ls : List (List Int)) (ts : List (List Nat)) (ms : List Nat) (j : Nat),
      layerOK M N Ls Ts Ms k ls ts ms j = true →
      ts.length = ls.length ∧ ms.length = ls.length ∧
      ∀ x, x < ls.length →
        elemOK M N Ls Ts Ms k (j + x) (ls.getD x []) (ts.getD x []) (ms.getD x 0) = true
  | [], [], [], _, _ => ⟨rfl, rfl, fun _ hx => absurd hx (Nat.not_lt_zero _)⟩
  | [], [], _ :: _, _, h => by unfold layerOK at h; exact absurd h Bool.false_ne_true
  | [], _ :: _, _, _, h => by unfold layerOK at h; exact absurd h Bool.false_ne_true
  | _ :: _, [], _, _, h => by unfold layerOK at h; exact absurd h Bool.false_ne_true
  | _ :: _, _ :: _, [], _, h => by unfold layerOK at h; exact absurd h Bool.false_ne_true
  | lam :: ls, t :: ts, m :: ms, j, h => by
      unfold layerOK at h
      rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3⟩ := layerOK_spec ls ts ms (j + 1) h.2
      refine ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
        fun x hx => ?_⟩
      cases x with
      | zero => exact h.1
      | succ x =>
          rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ,
            show j + (x + 1) = j + 1 + x by omega]
          exact h3 x (by simp only [List.length_cons] at hx; omega)

/-- The facts that one element check gives. -/
structure ElemFacts (M : List (List Nat)) (N : Nat) (Ls : List (List (List Int)))
    (Ts : List (List (List Nat))) (Ms : List (List Nat)) (k j : Nat) (lam : List Int)
    (t : List Nat) (m : Nat) : Prop where
  len : lam.length = M.length
  fuel : k < N
  nb : ∀ i, i < M.length →
    (t.getD i 0 % 2 = 1 ∨ 1 ≤ k) ∧
    t.getD i 0 / 2 < (Ls.getD (nbL k (t.getD i 0)) []).length ∧
    fw Ls (nbL k (t.getD i 0)) (t.getD i 0 / 2) = reflectWeight M lam i ∧
    (t.getD i 0 % 2 = 1 ∨ m.testBit (t.getD i 0 / 2) = true) ∧
    (t.getD i 0 % 2 = 0 ∨
      upWalk i j m ((Ms.getD (k + 1) []).getD (t.getD i 0 / 2) 0) (Ts.getD k []) 0 = true)
  par : (firstNegative lam = none ∧ k = 0 ∧ m = 0) ∨
    ∃ d, firstNegative lam = some d ∧ 1 ≤ k ∧ t.getD d 0 % 2 = 0 ∧
      m = (2 ^ (t.getD d 0 / 2) |||
        maskLift d ((Ms.getD (k - 1) []).getD (t.getD d 0 / 2) 0) (Ts.getD (k - 2) []) 0)
  thin : xorWalk m (Ms.getD (k - 1) []) 0 = 0

theorem elemFacts_of_elemOK {M : List (List Nat)} {N : Nat} {Ls : List (List (List Int))}
    {Ts : List (List (List Nat))} {Ms : List (List Nat)} {k j : Nat} {lam : List Int}
    {t : List Nat} {m : Nat} (h : elemOK M N Ls Ts Ms k j lam t m = true) :
    ElemFacts M N Ls Ts Ms k j lam t m := by
  unfold elemOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hl, hk⟩, ht⟩, hnb⟩, hpar⟩, hth⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true hl, of_decide_eq_true hk, ?_, ?_, Nat.eq_of_beq_eq_true hth⟩
  · intro i hi
    have := List.all_eq_true.mp hnb i (List.mem_range.mpr hi)
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at this
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
    refine ⟨?_, of_decide_eq_true h2, (weightEq_iff _ _).mp h3, ?_, ?_⟩
    · rw [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (of_decide_eq_true h1)
    · rw [Bool.or_eq_true, beq_iff_eq] at h4
      exact h4
    · rw [Bool.or_eq_true, beq_iff_eq] at h5
      exact h5
  · cases hf : firstNegative lam with
    | none =>
        rw [hf] at hpar
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hpar
        exact Or.inl ⟨rfl, hpar.1, hpar.2⟩
    | some d =>
        rw [hf] at hpar
        dsimp only at hpar
        rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hpar
        exact Or.inr ⟨d, rfl, of_decide_eq_true hpar.1.1, hpar.1.2, hpar.2⟩

section Fast

variable {M : List (List Nat)} {Ls : List (List (List Int))} {Ts : List (List (List Nat))}
  {Ms : List (List Nat)}

/-- The parts of the certificate. -/
structure FastParts (M : List (List Nat)) (Ls : List (List (List Int)))
    (Ts : List (List (List Nat))) (Ms : List (List Nat)) : Prop where
  base : Ls.getD 0 [] = [List.replicate M.length 1]
  nodup : ∀ k, (Ls.getD k []).Nodup
  tlen : ∀ k, (Ts.getD k []).length = (Ls.getD k []).length
  mlen : ∀ k, (Ms.getD k []).length = (Ls.getD k []).length
  elem : ∀ k x, x < (Ls.getD k []).length →
    ElemFacts M Ls.length Ls Ts Ms k x (fw Ls k x) ((Ts.getD k []).getD x [])
      ((Ms.getD k []).getD x 0)

theorem getD_nil_of_length_le {α : Type} {L : List (List α)} {k : Nat} (h : L.length ≤ k) :
    L.getD k [] = [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem fastParts_of_cert (hc : bruhatFastCert M Ls Ts Ms = true) : FastParts M Ls Ts Ms := by
  unfold bruhatFastCert bruhatFastHead at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hb, hnd⟩, htl⟩, hml⟩, hall⟩ := hc
  have htl' := Nat.eq_of_beq_eq_true htl
  have hml' := Nat.eq_of_beq_eq_true hml
  have hlay : ∀ k, k < Ls.length → layerOK M Ls.length Ls Ts Ms k (Ls.getD k [])
      (Ts.getD k []) (Ms.getD k []) 0 = true := fun k hk =>
    (List.all_eq_true.mp hall k (List.mem_range.mpr hk) : fastLayer M Ls Ts Ms k = true)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · revert hb
    cases Ls.getD 0 [] with
    | nil => intro h; exact absurd h Bool.false_ne_true
    | cons x xs =>
        cases xs with
        | nil => intro h; rw [(weightEq_iff _ _).mp h]
        | cons _ _ => intro h; exact absurd h Bool.false_ne_true
  · intro k
    rcases Nat.lt_or_ge k Ls.length with hk | hk
    · exact nodup_of_nodupW (List.all_eq_true.mp hnd _ (fastGetD_mem hk))
    · rw [getD_nil_of_length_le hk]
      exact List.nodup_nil
  · intro k
    rcases Nat.lt_or_ge k Ls.length with hk | hk
    · exact (layerOK_spec _ _ _ 0 (hlay k hk)).1
    · rw [getD_nil_of_length_le hk, getD_nil_of_length_le (by omega)]
      rfl
  · intro k
    rcases Nat.lt_or_ge k Ls.length with hk | hk
    · exact (layerOK_spec _ _ _ 0 (hlay k hk)).2.1
    · rw [getD_nil_of_length_le hk]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  · intro k x hx
    have := (layerOK_spec _ _ _ 0 (hlay k (lt_length_of_getD hx))).2.2 x hx
    rw [Nat.zero_add] at this
    exact elemFacts_of_elemOK this

theorem mem_flatten_iff (y : List Int) :
    y ∈ Ls.flatten ↔ ∃ k x, x < (Ls.getD k []).length ∧ fw Ls k x = y := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := exists_getD_of_mem_flatten h
    obtain ⟨x, hx, he⟩ := fastExists_getD (d := []) hk
    exact ⟨k, x, hx, he⟩
  · rintro ⟨k, x, hx, rfl⟩
    exact mem_flatten_of_getD (fastGetD_mem hx)

variable (hp : FastParts M Ls Ts Ms)
include hp

theorem fast_rho_eq {x : Nat} (hx : x < (Ls.getD 0 []).length) :
    fw Ls 0 x = List.replicate M.length 1 := by
  unfold fw
  rw [hp.base] at hx ⊢
  simp only [List.length_cons, List.length_nil] at hx
  rw [show x = 0 by omega]
  rfl

/-- Every element of layer `k` has length `k`. -/
theorem fast_len : ∀ k x, x < (Ls.getD k []).length → bLen M Ls.length (fw Ls k x) = k
  | 0, x, hx => by
      have hf := hp.elem 0 x hx
      rcases hf.par with ⟨hn, _, _⟩ | ⟨d, _, h1, _⟩
      · obtain ⟨N', hN'⟩ : ∃ N', Ls.length = N' + 1 := ⟨Ls.length - 1, by have := hf.fuel; omega⟩
        unfold bLen
        rw [hN', descentWord_succ_none M N' hn]
        rfl
      · exact absurd h1 (by omega)
  | k + 1, x, hx => by
      have hf := hp.elem (k + 1) x hx
      rcases hf.par with ⟨_, h0, _⟩ | ⟨d, hd, _, hev, _⟩
      · exact absurd h0 (by omega)
      · have hdn : d < M.length := hf.len ▸ firstNegative_lt hd
        obtain ⟨_, hlt, heq, _, _⟩ := hf.nb d hdn
        rw [show nbL (k + 1) _ = k by unfold nbL; rw [if_neg (by omega)]; omega] at hlt heq
        have ih := fast_len k _ hlt
        have hfu := hf.fuel
        obtain ⟨N', hN'⟩ : ∃ N', Ls.length = N' + 1 := ⟨Ls.length - 1, by omega⟩
        unfold bLen at ih ⊢
        rw [hN'] at ih ⊢
        have hs : descentWord M N' (fw Ls k (((Ts.getD (k + 1) []).getD x []).getD d 0 / 2)) =
            descentWord M (N' + 1) (fw Ls k (((Ts.getD (k + 1) []).getD x []).getD d 0 / 2)) :=
          descentWord_eq_of_ge M (by rw [ih]; omega) (by rw [ih]; omega)
        rw [descentWord_succ_some M N' hd, List.length_cons, ← heq, hs, ih]

/-- The parent of an element of layer `k + 1`. -/
theorem fast_parent (k x : Nat) (hx : x < (Ls.getD (k + 1) []).length) :
    ∃ d p, firstNegative (fw Ls (k + 1) x) = some d ∧ d < M.length ∧
      p < (Ls.getD k []).length ∧ fw Ls k p = reflectWeight M (fw Ls (k + 1) x) d ∧
      ((Ms.getD (k + 1) []).getD x 0 = (2 ^ p |||
        maskLift d ((Ms.getD k []).getD p 0) (Ts.getD (k - 1) []) 0)) ∧
      descentWord M Ls.length (fw Ls (k + 1) x) = d :: descentWord M Ls.length (fw Ls k p) := by
  have hf := hp.elem (k + 1) x hx
  rcases hf.par with ⟨_, h0, _⟩ | ⟨d, hd, _, hev, hm⟩
  · exact absurd h0 (by omega)
  · have hdn : d < M.length := hf.len ▸ firstNegative_lt hd
    obtain ⟨_, hlt, heq, _, _⟩ := hf.nb d hdn
    rw [show nbL (k + 1) _ = k by unfold nbL; rw [if_neg (by omega)]; omega] at hlt heq
    refine ⟨d, _, hd, hdn, hlt, heq, ?_, ?_⟩
    · rw [hm, show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega]
    · have ih := fast_len hp k _ hlt
      have hfu := hf.fuel
      obtain ⟨N', hN'⟩ : ∃ N', Ls.length = N' + 1 := ⟨Ls.length - 1, by omega⟩
      unfold bLen at ih
      rw [hN'] at ih ⊢
      have hs : descentWord M N' (fw Ls k (((Ts.getD (k + 1) []).getD x []).getD d 0 / 2)) =
          descentWord M (N' + 1) (fw Ls k (((Ts.getD (k + 1) []).getD x []).getD d 0 / 2)) :=
        descentWord_eq_of_ge M (by rw [ih]; omega) (by rw [ih]; omega)
      rw [descentWord_succ_some M N' hd, ← heq, hs]

/-- The descent word of an element spells it. -/
theorem fast_spell : ∀ k x, x < (Ls.getD k []).length →
    wordWeight M (descentWord M Ls.length (fw Ls k x)) = fw Ls k x
  | 0, x, hx => by
      have h := fast_len hp 0 x hx
      unfold bLen at h
      rw [List.length_eq_zero_iff.mp h, fast_rho_eq hp hx]
      rfl
  | k + 1, x, hx => by
      obtain ⟨d, p, _, _, hpl, heq, _, hdw⟩ := fast_parent hp k x hx
      rw [hdw, wordWeight_cons, fast_spell k p hpl, heq, reflectWeight_involutive]

/-- A neighbour of an element is an element of an adjacent layer. -/
theorem fast_nb (k x : Nat) (hx : x < (Ls.getD k []).length) (i : Nat) (hi : i < M.length) :
    ∃ k' q, q < (Ls.getD k' []).length ∧ fw Ls k' q = reflectWeight M (fw Ls k x) i ∧
      (k' = k + 1 ∨ (k' + 1 = k)) := by
  obtain ⟨h1, hlt, heq, _, _⟩ := (hp.elem k x hx).nb i hi
  refine ⟨_, _, hlt, heq, ?_⟩
  unfold nbL
  split
  · exact Or.inl rfl
  · rename_i hne
    right
    rcases h1 with h1 | h1
    · exact absurd h1 hne
    · omega

theorem fast_wordWeight :
    ∀ (s : List Nat), (∀ i ∈ s, i < M.length) →
      ∃ k x, x < (Ls.getD k []).length ∧ fw Ls k x = wordWeight M s
  | [], _ => by
      have h0 : 0 < (Ls.getD 0 []).length := by rw [hp.base]; simp
      exact ⟨0, 0, h0, by rw [fast_rho_eq hp h0]; rfl⟩
  | i :: s, h => by
      obtain ⟨k, x, hx, he⟩ := fast_wordWeight s (fun j hj => h j (List.mem_cons_of_mem i hj))
      obtain ⟨k', q, hq, heq, _⟩ := fast_nb hp k x hx i (h i (List.mem_cons_self ..))
      exact ⟨k', q, hq, by rw [heq, he, wordWeight_cons]⟩

theorem fast_refl_len (k x : Nat) (hx : x < (Ls.getD k []).length) (i : Nat) (hi : i < M.length) :
    bLen M Ls.length (reflectWeight M (fw Ls k x) i) ≤ k + 1 := by
  obtain ⟨k', q, hq, heq, hk⟩ := fast_nb hp k x hx i hi
  rw [← heq, fast_len hp k' q hq]
  omega

theorem fast_bLen_wordWeight_le :
    ∀ (s : List Nat), (∀ i ∈ s, i < M.length) → bLen M Ls.length (wordWeight M s) ≤ s.length
  | [], _ => by
      have h0 : 0 < (Ls.getD 0 []).length := by rw [hp.base]; simp
      have := fast_len hp 0 0 h0
      rw [fast_rho_eq hp h0] at this
      rw [wordWeight_nil, this]
      exact Nat.le_refl 0
  | i :: s, h => by
      have hs : ∀ j ∈ s, j < M.length := fun j hj => h j (List.mem_cons_of_mem i hj)
      obtain ⟨k, x, hx, he⟩ := fast_wordWeight hp s hs
      have h1 := fast_refl_len hp k x hx i (h i (List.mem_cons_self ..))
      have h2 := fast_bLen_wordWeight_le s hs
      rw [← he, fast_len hp k x hx] at h2
      rw [wordWeight_cons, ← he, List.length_cons]
      omega

/-- The computed lower covers of an element of layer `k + 1`, from those of its
    parent `s_d λ`: the parent, and `s_d y` for each cover `y` of the parent with
    `s_d y` of length `k`. -/
theorem fast_cover_step (k x : Nat) {d p : Nat} (hdn : d < M.length)
    (hpl : p < (Ls.getD k []).length)
    (hdw : descentWord M Ls.length (fw Ls (k + 1) x) = d :: descentWord M Ls.length (fw Ls k p))
    (z : List Int) :
    z ∈ rawLC M Ls.length (fw Ls (k + 1) x) ↔ z = fw Ls k p ∨
      ∃ y ∈ rawLC M Ls.length (fw Ls k p), z = reflectWeight M y d ∧
        bLen M Ls.length z = k := by
  have hlp := fast_len hp k p hpl
  have hwl : (descentWord M Ls.length (fw Ls k p)).length = k := hlp
  have hlet : ∀ i ∈ descentWord M Ls.length (fw Ls k p), i < M.length := by
    intro i hi
    have := descentWord_letters M _ _ i hi
    rw [(hp.elem k p hpl).len] at this
    exact this
  rw [mem_rawLC, hdw, List.length_cons, hwl]
  constructor
  · rintro ⟨a, ha, rfl, hl⟩
    cases a with
    | zero =>
        left
        rw [List.eraseIdx_cons_zero, fast_spell hp k p hpl]
    | succ a =>
        right
        rw [List.eraseIdx_cons_succ, wordWeight_cons] at hl ⊢
        refine ⟨_, ?_, rfl, by omega⟩
        rw [mem_rawLC, hwl]
        refine ⟨a, by omega, rfl, ?_⟩
        have hsub : ∀ i ∈ (descentWord M Ls.length (fw Ls k p)).eraseIdx a, i < M.length :=
          fun i hi => hlet i ((List.eraseIdx_sublist _ a).subset hi)
        have hle := fast_bLen_wordWeight_le hp _ hsub
        rw [List.length_eraseIdx, if_pos (by omega), hwl] at hle
        obtain ⟨k2, x2, hx2, he2⟩ := fast_wordWeight hp _ hsub
        have hup := fast_refl_len hp k2 x2 hx2 d hdn
        rw [he2, ← fast_len hp k2 x2 hx2, he2] at hup
        omega
  · rintro (rfl | ⟨y, hy, rfl, hl⟩)
    · exact ⟨0, by omega, by rw [List.eraseIdx_cons_zero, fast_spell hp k p hpl], by omega⟩
    · rw [mem_rawLC, hwl] at hy
      obtain ⟨a, ha, rfl, _⟩ := hy
      exact ⟨a + 1, by omega, by rw [List.eraseIdx_cons_succ, wordWeight_cons], by omega⟩

/-- The computed lower covers of an element are the members of the previous
    layer that its mask selects. -/
theorem fast_cov : ∀ k x, x < (Ls.getD k []).length → ∀ z,
    z ∈ rawLC M Ls.length (fw Ls k x) ↔
      ∃ b, b < (Ls.getD (k - 1) []).length ∧ ((Ms.getD k []).getD x 0).testBit b = true ∧
        fw Ls (k - 1) b = z
  | 0, x, hx, z => by
      have h0 := fast_len hp 0 x hx
      rw [rawLC_of_bLen_zero h0]
      have hm : (Ms.getD 0 []).getD x 0 = 0 := by
        rcases (hp.elem 0 x hx).par with ⟨_, _, hm⟩ | ⟨_, _, h1, _⟩
        · exact hm
        · exact absurd h1 (by omega)
      rw [hm]
      constructor
      · intro h
        exact absurd h List.not_mem_nil
      · rintro ⟨b, _, hb, _⟩
        rw [Nat.zero_testBit] at hb
        exact absurd hb Bool.false_ne_true
  | k + 1, x, hx, z => by
      obtain ⟨d, p, hd, hdn, hpl, heq, hm, hdw⟩ := fast_parent hp k x hx
      rw [fast_cover_step hp k x hdn hpl hdw z, hm, show k + 1 - 1 = k by omega]
      have hTl : (Ts.getD (k - 1) []).length = (Ls.getD (k - 1) []).length := hp.tlen _
      constructor
      · rintro (rfl | ⟨y, hy, rfl, hl⟩)
        · refine ⟨p, hpl, ?_, rfl⟩
          rw [Nat.testBit_or, Nat.testBit_two_pow, decide_eq_true rfl, Bool.true_or]
        · obtain ⟨b, hb, hbit, rfl⟩ := (fast_cov k p hpl y).mp hy
          have hkpos : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with h | h
            · subst h
              have := fast_len hp 0 p hpl
              rw [rawLC_of_bLen_zero this] at hy
              exact absurd hy List.not_mem_nil
            · exact h
          obtain ⟨h1, hlt, heq2, _, _⟩ := (hp.elem (k - 1) b hb).nb d hdn
          by_cases hodd : ((Ts.getD (k - 1) []).getD b []).getD d 0 % 2 = 1
          · have hnb : nbL (k - 1) (((Ts.getD (k - 1) []).getD b []).getD d 0) = k := by
              unfold nbL; rw [if_pos hodd]; omega
            rw [hnb] at hlt heq2
            refine ⟨_, hlt, ?_, heq2⟩
            rw [Nat.testBit_or, Bool.or_eq_true]
            right
            exact (maskLift_spec d _ _ _ 0).mpr ⟨b, by rw [hTl]; exact hb, by rw [Nat.zero_add]; exact hbit,
              hodd, rfl⟩
          · have hnb : nbL (k - 1) (((Ts.getD (k - 1) []).getD b []).getD d 0) = k - 2 := by
              unfold nbL; rw [if_neg hodd]; omega
            rw [hnb] at hlt heq2
            have := fast_len hp _ _ hlt
            rw [heq2] at this
            omega
      · rintro ⟨b, hb, hbit, rfl⟩
        rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hbit
        rcases hbit with rfl | hbit
        · exact Or.inl rfl
        · obtain ⟨y, hy, hyb, hodd, hq⟩ := (maskLift_spec d _ _ _ 0).mp hbit
          rw [hTl] at hy
          rw [Nat.zero_add] at hyb
          have hymem := (fast_cov k p hpl _).mpr ⟨y, hy, hyb, rfl⟩
          have hkpos : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with h | h
            · subst h
              have := fast_len hp 0 p hpl
              rw [rawLC_of_bLen_zero this] at hymem
              exact absurd hymem List.not_mem_nil
            · exact h
          obtain ⟨_, hlt, heq2, _, _⟩ := (hp.elem (k - 1) y hy).nb d hdn
          have hnb : nbL (k - 1) (((Ts.getD (k - 1) []).getD y []).getD d 0) = k := by
            unfold nbL; rw [if_pos hodd]; omega
          rw [hnb, hq] at hlt heq2
          right
          exact ⟨_, hymem, heq2, fast_len hp k b hb⟩

theorem fast_down (k x : Nat) (hx : x < (Ls.getD k []).length) (i : Nat) (hi : i < M.length)
    (hlt : bLen M Ls.length (reflectWeight M (fw Ls k x) i) < bLen M Ls.length (fw Ls k x)) :
    reflectWeight M (fw Ls k x) i ∈ rawLC M Ls.length (fw Ls k x) := by
  obtain ⟨h1, hq, heq, hbit, _⟩ := (hp.elem k x hx).nb i hi
  rw [fast_len hp k x hx, ← heq, fast_len hp _ _ hq] at hlt
  unfold nbL at hq heq hlt
  split at hlt
  · exact absurd hlt (by omega)
  · rename_i hne
    rw [if_neg hne] at hq heq
    rcases hbit with hbit | hbit
    · exact absurd hbit hne
    · exact (fast_cov hp k x hx _).mpr ⟨_, hq, hbit, heq⟩

theorem fast_up (k x : Nat) (hx : x < (Ls.getD k []).length) (i : Nat) (hi : i < M.length)
    (hnlt : ¬ bLen M Ls.length (reflectWeight M (fw Ls k x) i) < bLen M Ls.length (fw Ls k x))
    (z : List Int) (hz : z ∈ rawLC M Ls.length (reflectWeight M (fw Ls k x) i)) :
    z = fw Ls k x ∨ reflectWeight M z i ∈ rawLC M Ls.length (fw Ls k x) := by
  obtain ⟨h1, hq, heq, _, hup⟩ := (hp.elem k x hx).nb i hi
  rw [fast_len hp k x hx, ← heq, fast_len hp _ _ hq] at hnlt
  unfold nbL at hq heq hnlt
  split at hnlt
  · rename_i hodd
    rw [if_pos hodd] at hq heq
    rcases hup with hup | hup
    · exact absurd hup (by omega)
    rw [← heq] at hz
    obtain ⟨z', hz', hbit, rfl⟩ := (fast_cov hp (k + 1) _ hq z).mp hz
    rw [show k + 1 - 1 = k by omega]
    have hTl : (Ts.getD k []).length = (Ls.getD k []).length := hp.tlen k
    rcases upWalk_spec i x _ _ _ 0 hup z' (by rw [hTl]; exact hz') (by rw [Nat.zero_add]; exact hbit) with
      h | ⟨hev, hb⟩
    · rw [Nat.zero_add] at h
      exact Or.inl (by rw [h])
    · right
      obtain ⟨h1', hq', heq', _, _⟩ := (hp.elem k z' hz').nb i hi
      unfold nbL at hq' heq'
      rw [if_neg (by omega)] at hq' heq'
      rw [← heq']
      exact (fast_cov hp k x hx _).mpr ⟨_, hq', hb, rfl⟩
  · rename_i hne
    rcases h1 with h1 | h1
    · exact absurd h1 hne
    · exact absurd (by omega : k - 1 < k) hnlt

theorem fast_thin (k x : Nat) (hx : x < (Ls.getD k []).length) :
    ∃ C : List (List Int), C.Nodup ∧ (∀ b, b ∈ C ↔ b ∈ rawLC M Ls.length (fw Ls k x)) ∧
      ∀ b ∈ C, ∀ a ∈ rawLC M Ls.length b,
        (C.filter (fun b' => memW a (rawLC M Ls.length b'))).length % 2 = 0 := by
  refine ⟨selW ((Ms.getD k []).getD x 0) (Ls.getD (k - 1) []) 0,
    ((selW_sublist _ _ 0).nodup (hp.nodup (k - 1))), ?_, ?_⟩
  · intro b
    rw [mem_selW, fast_cov hp k x hx]
    constructor
    · rintro ⟨i, hi, hb, he⟩
      exact ⟨i, hi, by rw [Nat.zero_add] at hb; exact hb, he⟩
    · rintro ⟨i, hi, hb, he⟩
      exact ⟨i, hi, by rw [Nat.zero_add]; exact hb, he⟩
  · intro b hb a ha
    obtain ⟨i, hi, _, rfl⟩ := (mem_selW _ _ _ 0).mp hb
    obtain ⟨a1, ha1, _, rfl⟩ := (fast_cov hp (k - 1) i hi a).mp ha
    have hpar := selW_parity ((Ms.getD k []).getD x 0) a1
      (fun b' => memW (fw Ls (k - 1 - 1) a1) (rawLC M Ls.length b'))
      (Ls.getD (k - 1) []) (Ms.getD (k - 1) []) 0 (hp.mlen (k - 1)).symm (by
        intro i' hi'
        change memW _ (rawLC M Ls.length (fw Ls (k - 1) i')) = _
        apply Bool.eq_iff_iff.mpr
        rw [memW_iff, fast_cov hp (k - 1) i' hi']
        constructor
        · rintro ⟨a2, ha2, hb2, he2⟩
          have := getD_inj_of_nodup (hp.nodup (k - 1 - 1)) ha2 ha1 he2
          rw [← this]
          exact hb2
        · intro hb2
          exact ⟨a1, ha1, hb2, rfl⟩)
    rw [hpar, (hp.elem k x hx).thin, Nat.zero_testBit]
    rfl

/-- The facts of the local certificate, from the fast certificate. -/
theorem localFacts_of_fastParts : LocalFacts M Ls.length Ls.flatten := by
  have h0 : 0 < (Ls.getD 0 []).length := by rw [hp.base]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← fast_rho_eq hp h0]
    exact (mem_flatten_iff _).mpr ⟨0, 0, h0, rfl⟩
  · rw [← fast_rho_eq hp h0]
    exact fast_len hp 0 0 h0
  · intro lam hlam
    obtain ⟨k, x, hx, rfl⟩ := (mem_flatten_iff _).mp hlam
    rw [fast_len hp k x hx]
    exact (hp.elem k x hx).fuel
  · intro lam hlam i hi
    obtain ⟨k, x, hx, rfl⟩ := (mem_flatten_iff _).mp hlam
    obtain ⟨k', q, hq, heq, _⟩ := fast_nb hp k x hx i hi
    exact (mem_flatten_iff _).mpr ⟨k', q, hq, heq⟩
  · intro lam hlam i hi
    obtain ⟨k, x, hx, rfl⟩ := (mem_flatten_iff _).mp hlam
    rw [fast_len hp k x hx]
    exact fast_refl_len hp k x hx i hi
  · intro lam hlam i hi hlt
    obtain ⟨k, x, hx, rfl⟩ := (mem_flatten_iff _).mp hlam
    exact fast_down hp k x hx i hi hlt
  · intro lam hlam i hi hnlt z hz
    obtain ⟨k, x, hx, rfl⟩ := (mem_flatten_iff _).mp hlam
    exact fast_up hp k x hx i hi hnlt z hz
  · intro c hcm
    obtain ⟨k, x, hx, rfl⟩ := (mem_flatten_iff _).mp hcm
    exact fast_thin hp k x hx

end Fast

/-! ## Commutation from the fast certificate -/

theorem localFacts_of_fastCert {M : List (List Nat)} {Ls : List (List (List Int))}
    {Ts : List (List (List Nat))} {Ms : List (List Nat)} (hc : bruhatFastCert M Ls Ts Ms = true) :
    LocalFacts M Ls.length Ls.flatten :=
  localFacts_of_fastParts (fastParts_of_cert hc)

theorem bruhat_naturalCommute_of_fastCert {M : List (List Nat)} {Ls : List (List (List Int))}
    {Ts : List (List (List Nat))} {Ms : List (List Nat)} {words : List (List Nat)} {p : Nat}
    (hc : bruhatFastCert M Ls Ts Ms = true) (hty : bruhatTyped M words p = true) :
    naturalCommuteBool (naturalRows (bruhatQubits M words p) (bruhatVectors M words p)) = true :=
  naturalCommuteBool_of_orthogonal
    (bruhat_naturalOrthogonal_of_localFacts (localFacts_of_fastCert hc) hty)

theorem wf_bruhatState_of_fastCert {M : List (List Nat)} {Ls : List (List (List Int))}
    {Ts : List (List (List Nat))} {Ms : List (List Nat)} {words : List (List Nat)} {p : Nat}
    (hc : bruhatFastCert M Ls Ts Ms = true) (hty : bruhatTyped M words p = true) :
    EncodingWellFormed (bruhatState M words p) :=
  wf_constructedState _ _ (bruhat_naturalOrthogonal_of_localFacts (localFacts_of_fastCert hc) hty)

theorem evalExpr_bruhat_of_fastCert {M : List (List Nat)} {Ls : List (List (List Int))}
    {Ts : List (List (List Nat))} {Ms : List (List Nat)} {words : List (List Nat)} {p : Nat}
    (hc : bruhatFastCert M Ls Ts Ms = true) (hty : bruhatTyped M words p = true)
    (hcap : MintsWithinCapacity [] (bruhatState M words p).rows.length) :
    EvalExpr (StateExpr.bruhat M words p) (bruhatState M words p) :=
  EvalExpr.bruhat hty (bruhat_naturalCommute_of_fastCert hc hty) hcap

end CodeCalculus
