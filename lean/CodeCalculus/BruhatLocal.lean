import CodeCalculus.BruhatCode

/-!
# `L-BRUHAT`: commutation from a local certificate

A cheaper certificate than `bruhatCert` (`BruhatCode.lean`), for the same
conclusion (hand derivation `spec/OPERATIONAL_SEMANTICS.md` §4.88).

`bruhatCert` computes the lower interval of every orbit element and checks a
Demazure step on it, and it checks thinness over all pairs of orbit elements.
Its cost grows with the square of the orbit. The proof does not need the
intervals: it needs only that the subword weights of a word be closed under
computed lower covers. That follows by induction on the word from two local
facts about one orbit element `y` and one generator `s_i`, the two cases of the
lifting property read on the computed covers:

* *down*: if `s_i` shortens `y`, then `s_i y` is a computed lower cover of `y`;
* *up*: otherwise, every computed lower cover `z` of `s_i y` is `y`, or `s_i z`
  is a computed lower cover of `y`.

Thinness is checked from each `c` downwards, over the covers of its covers.
The certificate `bruhatLocalCert M N Ls` reads the orbit as a list of layers
by length, so that the neighbours and covers of an element are looked up in
the adjacent layers only, and each element is checked once. Like
`bruhatCert`, it is a check on `M` and finite data only, and it mentions
neither the words nor `p`.

The certified class `bruhatLocalCertifiedMatrices` holds every finite
crystallographic Coxeter matrix of rank at most three, in every labelling of
its nodes, and `A₄`. An infinite type has an infinite orbit and admits no
certificate.
-/

namespace CodeCalculus

/-! ## The local certificate -/

/-- Drop repeated weights, keeping the last occurrence. -/
def dedupW : List (List Int) → List (List Int)
  | [] => []
  | x :: xs => if memW x xs then dedupW xs else x :: dedupW xs

/-- `k y` for the first `y ∈ O` equal to `x`, and `false` when there is none.
    The continuation receives the member of `O` itself rather than `x`, so the
    kernel shares the work done on one orbit element between the places that
    reach it (`withFound_spec`). -/
def withFound (x : List Int) (k : List Int → Bool) : List (List Int) → Bool
  | [] => false
  | y :: ys => if weightEq x y then k y else withFound x k ys

/-- Thinness at `c`, checked against a list `P` that must hold every computed
    lower cover of `c`: the covers of `c`, once each, as members of `P`, and for
    every cover `a` of one of them, the number of them that cover `a` is even. -/
def thinAt (M : List (List Nat)) (N : Nat) (P : List (List Int)) (c : List Int) : Bool :=
  (rawLC M N c).all (fun b => memW b (dedupW (P.filter (fun b => memW b (rawLC M N c))))) &&
  (dedupW (P.filter (fun b => memW b (rawLC M N c)))).all (fun b =>
    (rawLC M N b).all (fun a =>
      ((dedupW (P.filter (fun b => memW b (rawLC M N c)))).filter
        (fun b' => memW a (rawLC M N b'))).length % 2 == 0))

/-- The local check of layer `k`: every `λ ∈ Ls[k]` has length `k`, below the
    fuel `N`; each neighbour `s_i λ` lies in an adjacent layer and is reached
    by the *down* or *up* case of the lifting property on the computed covers;
    and thinness holds at `λ`. -/
def layerCheck (M : List (List Nat)) (N : Nat) (Ls : List (List (List Int))) (k : Nat) : Bool :=
  (Ls.getD k []).all (fun lam =>
    bLen M N lam == k && decide (k < N) &&
    (List.range M.length).all (fun i => withFound (reflectWeight M lam i) (fun mu =>
      decide (bLen M N mu ≤ k + 1) &&
      (if bLen M N mu < k then memW mu (rawLC M N lam)
      else (rawLC M N mu).all (fun z =>
        weightEq z lam || memW (reflectWeight M z i) (rawLC M N lam))))
      (Ls.getD (k + 1) [] ++ Ls.getD (k - 1) [])) &&
    thinAt M N (Ls.getD (k - 1) []) lam)

/-- The local certificate on a list `Ls` of layers: `Ls[k]` lists weights of
    length `k`, and `O`, the concatenation of the layers, contains the orbit of
    `ρ`. Each orbit element is checked once, with one generator at a time; its
    neighbours are looked up in the adjacent layers only. `N` is the fuel of
    the descent. -/
def bruhatLocalCert (M : List (List Nat)) (N : Nat) (Ls : List (List (List Int))) : Bool :=
  memW (List.replicate M.length 1) (Ls.getD 0 []) &&
  bLen M N (List.replicate M.length 1) == 0 &&
  (List.range Ls.length).all (layerCheck M N Ls)

/-- The weights of length `k + 1` reached from a layer of weights of length
    `k`: every `s_i λ` with `λ_i > 0`, once each. -/
def nextLayer (M : List (List Nat)) (layer : List (List Int)) : List (List Int) :=
  dedupW (layer.flatMap (fun lam =>
    ((List.range M.length).filter (fun i => decide (0 < lam.getD i 0))).map
      (reflectWeight M lam)))

/-- `r` further layers after `layer`. -/
def layersFrom (M : List (List Nat)) : Nat → List (List Int) → List (List (List Int))
  | 0, _ => []
  | r + 1, layer => nextLayer M layer :: layersFrom M r (nextLayer M layer)

/-- The layers of the orbit of `ρ`, by length, up to length `r`. The
    certificate checks the result; nothing here is trusted. -/
def bruhatLayers (M : List (List Nat)) (r : Nat) : List (List (List Int)) :=
  [List.replicate M.length 1] :: layersFrom M r [List.replicate M.length 1]

/-- The facts that `bruhatLocalCert` certifies. -/
structure LocalFacts (M : List (List Nat)) (N : Nat) (O : List (List Int)) : Prop where
  rho_mem : List.replicate M.length 1 ∈ O
  rho_len : bLen M N (List.replicate M.length 1) = 0
  len_lt : ∀ lam ∈ O, bLen M N lam < N
  refl_mem : ∀ lam ∈ O, ∀ i, i < M.length → reflectWeight M lam i ∈ O
  refl_len : ∀ lam ∈ O, ∀ i, i < M.length →
    bLen M N (reflectWeight M lam i) ≤ bLen M N lam + 1
  down : ∀ lam ∈ O, ∀ i, i < M.length →
    bLen M N (reflectWeight M lam i) < bLen M N lam →
    reflectWeight M lam i ∈ rawLC M N lam
  up : ∀ lam ∈ O, ∀ i, i < M.length →
    ¬ bLen M N (reflectWeight M lam i) < bLen M N lam →
    ∀ z ∈ rawLC M N (reflectWeight M lam i),
      z = lam ∨ reflectWeight M z i ∈ rawLC M N lam
  thin : ∀ c ∈ O, ∃ C : List (List Int), C.Nodup ∧ (∀ b, b ∈ C ↔ b ∈ rawLC M N c) ∧
    ∀ b ∈ C, ∀ a ∈ rawLC M N b, (C.filter (fun b' => memW a (rawLC M N b'))).length % 2 = 0

theorem mem_dedupW (x : List Int) : ∀ (L : List (List Int)), x ∈ dedupW L ↔ x ∈ L
  | [] => Iff.rfl
  | y :: L => by
      unfold dedupW
      split
      · rename_i hy
        rw [mem_dedupW x L, List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (rfl | h)
          · exact (memW_iff _ _).mp hy
          · exact h
      · rw [List.mem_cons, List.mem_cons, mem_dedupW x L]

theorem nodup_dedupW : ∀ (L : List (List Int)), (dedupW L).Nodup
  | [] => List.nodup_nil
  | y :: L => by
      unfold dedupW
      split
      · exact nodup_dedupW L
      · rename_i hy
        refine List.nodup_cons.mpr ⟨?_, nodup_dedupW L⟩
        rw [mem_dedupW]
        intro h
        exact hy ((memW_iff _ _).mpr h)

theorem withFound_spec (x : List Int) (k : List Int → Bool) :
    ∀ (O : List (List Int)), withFound x k O = true → x ∈ O ∧ k x = true
  | [], h => absurd h Bool.false_ne_true
  | y :: ys, h => by
      unfold withFound at h
      split at h
      · rename_i hxy
        rw [(weightEq_iff x y).mp hxy]
        exact ⟨List.mem_cons_self .., h⟩
      · have := withFound_spec x k ys h
        exact ⟨List.mem_cons_of_mem y this.1, this.2⟩

theorem mem_flatten_of_getD {Ls : List (List (List Int))} {k : Nat} {x : List Int}
    (h : x ∈ Ls.getD k []) : x ∈ Ls.flatten := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hk : Ls[k]? with
  | none =>
      rw [hk] at h
      exact absurd h List.not_mem_nil
  | some L =>
      rw [hk] at h
      exact List.mem_flatten.mpr ⟨L, List.mem_of_getElem? hk, h⟩

theorem exists_getD_of_mem_flatten {Ls : List (List (List Int))} {x : List Int}
    (h : x ∈ Ls.flatten) : ∃ k, k < Ls.length ∧ x ∈ Ls.getD k [] := by
  obtain ⟨L, hL, hx⟩ := List.mem_flatten.mp h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hL
  refine ⟨k, hk, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact hx

theorem thinAt_spec {M : List (List Nat)} {N : Nat} {P : List (List Int)} {c : List Int}
    (h : thinAt M N P c = true) : ∃ C : List (List Int), C.Nodup ∧
      (∀ b, b ∈ C ↔ b ∈ rawLC M N c) ∧
      ∀ b ∈ C, ∀ a ∈ rawLC M N b, (C.filter (fun b' => memW a (rawLC M N b'))).length % 2 = 0 := by
  unfold thinAt at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  refine ⟨_, nodup_dedupW _, fun b => ⟨fun hb => ?_, fun hb => (memW_iff _ _).mp (h.1 b hb)⟩,
    fun b hb a ha => Nat.eq_of_beq_eq_true (List.all_eq_true.mp (h.2 b hb) a ha)⟩
  rw [mem_dedupW, List.mem_filter, memW_iff] at hb
  exact hb.2

theorem localFacts_of_cert {M : List (List Nat)} {N : Nat} {Ls : List (List (List Int))}
    (h : bruhatLocalCert M N Ls = true) : LocalFacts M N Ls.flatten := by
  unfold bruhatLocalCert layerCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hrho, hrl⟩, hO⟩ := h
  have hlay : ∀ lam ∈ Ls.flatten, ∃ k, bLen M N lam = k ∧ k < N ∧
      (∀ i, i < M.length → reflectWeight M lam i ∈ Ls.flatten ∧
        bLen M N (reflectWeight M lam i) ≤ k + 1 ∧
        (if bLen M N (reflectWeight M lam i) < k then
          memW (reflectWeight M lam i) (rawLC M N lam)
        else (rawLC M N (reflectWeight M lam i)).all (fun z =>
          weightEq z lam || memW (reflectWeight M z i) (rawLC M N lam))) = true) ∧
      thinAt M N (Ls.getD (k - 1) []) lam = true := by
    intro lam hl
    obtain ⟨k, hk, hlk⟩ := exists_getD_of_mem_flatten hl
    have h1 := hO k (List.mem_range.mpr hk) lam hlk
    refine ⟨k, Nat.eq_of_beq_eq_true h1.1.1.1, of_decide_eq_true h1.1.1.2, fun i hi => ?_, h1.2⟩
    have h2 := withFound_spec _ _ _ (h1.1.2 i (List.mem_range.mpr hi))
    rw [Bool.and_eq_true] at h2
    rcases List.mem_append.mp h2.1 with h3 | h3
    · exact ⟨mem_flatten_of_getD h3, of_decide_eq_true h2.2.1, h2.2.2⟩
    · exact ⟨mem_flatten_of_getD h3, of_decide_eq_true h2.2.1, h2.2.2⟩
  refine ⟨mem_flatten_of_getD ((memW_iff _ _).mp hrho), Nat.eq_of_beq_eq_true hrl, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro lam hl
    obtain ⟨k, hk, hkN, _⟩ := hlay lam hl
    rw [hk]
    exact hkN
  · intro lam hl i hi
    obtain ⟨k, _, _, hs, _⟩ := hlay lam hl
    exact (hs i hi).1
  · intro lam hl i hi
    obtain ⟨k, hk, _, hs, _⟩ := hlay lam hl
    rw [hk]
    exact (hs i hi).2.1
  · intro lam hl i hi hlt
    obtain ⟨k, hk, _, hs, _⟩ := hlay lam hl
    have h3 := (hs i hi).2.2
    rw [hk] at hlt
    simp only [hlt, ↓reduceIte] at h3
    exact (memW_iff _ _).mp h3
  · intro lam hl i hi hlt z hz
    obtain ⟨k, hk, _, hs, _⟩ := hlay lam hl
    have h3 := (hs i hi).2.2
    rw [hk] at hlt
    simp only [hlt, ↓reduceIte, List.all_eq_true] at h3
    have h4 := h3 z hz
    rw [Bool.or_eq_true, weightEq_iff, memW_iff] at h4
    exact h4
  · intro c hc
    obtain ⟨k, _, _, _, ht⟩ := hlay c hc
    exact thinAt_spec ht

/-! ## Generic facts -/

theorem getD_reflectWeight (M : List (List Nat)) (lam : List Int) (i j : Nat) :
    (reflectWeight M lam i).getD j 0 =
      if j < lam.length then lam.getD j 0 - lam.getD i 0 * cartanEntry M j i else 0 := by
  unfold reflectWeight
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hj : j < lam.length
  · rw [List.getElem?_range hj]
    simp only [hj, ↓reduceIte]
    rfl
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]
    simp only [hj, ↓reduceIte]
    rfl

theorem length_reflectWeight (M : List (List Nat)) (lam : List Int) (i : Nat) :
    (reflectWeight M lam i).length = lam.length := by
  unfold reflectWeight
  rw [List.length_map, List.length_range]

theorem getD_reflectWeight_self (M : List (List Nat)) (lam : List Int) (i : Nat) :
    (reflectWeight M lam i).getD i 0 = - lam.getD i 0 := by
  rw [getD_reflectWeight]
  split
  · have : cartanEntry M i i = 2 := by unfold cartanEntry; simp only [↓reduceIte]
    rw [this]
    omega
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/-- `s_i` is an involution on weights. -/
theorem reflectWeight_involutive (M : List (List Nat)) (lam : List Int) (i : Nat) :
    reflectWeight M (reflectWeight M lam i) i = lam := by
  apply List.ext_getElem
  · rw [length_reflectWeight, length_reflectWeight]
  · intro j h1 h2
    have hj : j < lam.length := h2
    have hg : (reflectWeight M (reflectWeight M lam i) i)[j] =
        (reflectWeight M (reflectWeight M lam i) i).getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
      rfl
    rw [hg, getD_reflectWeight, length_reflectWeight, getD_reflectWeight_self,
      getD_reflectWeight]
    simp only [hj, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp only [Option.getD_some]
    rw [Int.neg_mul]
    omega

/-- The computed lower covers of a weight of length `0` are empty. -/
theorem rawLC_of_bLen_zero {M : List (List Nat)} {N : Nat} {c : List Int}
    (h : bLen M N c = 0) : rawLC M N c = [] := by
  unfold bLen at h
  unfold rawLC
  rw [List.length_eq_zero_iff.mp h]
  rfl

/-! ## Subword sets are closed under computed lower covers -/

section Local

variable {M : List (List Nat)} {N : Nat} {O : List (List Int)}

theorem wordWeight_mem_L (hf : LocalFacts M N O) :
    ∀ (s : List Nat), (∀ i ∈ s, i < M.length) → wordWeight M s ∈ O
  | [], _ => hf.rho_mem
  | i :: s, h => by
      rw [wordWeight_cons]
      exact hf.refl_mem _ (wordWeight_mem_L hf s (fun j hj => h j (List.mem_cons_of_mem i hj)))
        i (h i (List.mem_cons_self ..))

theorem bLen_wordWeight_le_L (hf : LocalFacts M N O) :
    ∀ (s : List Nat), (∀ i ∈ s, i < M.length) → bLen M N (wordWeight M s) ≤ s.length
  | [], _ => by
      rw [wordWeight_nil, hf.rho_len]
      exact Nat.le_refl 0
  | i :: s, h => by
      have hs : ∀ j ∈ s, j < M.length := fun j hj => h j (List.mem_cons_of_mem i hj)
      have := hf.refl_len _ (wordWeight_mem_L hf s hs) i (h i (List.mem_cons_self ..))
      have := bLen_wordWeight_le_L hf s hs
      rw [wordWeight_cons, List.length_cons]
      omega

theorem stored_length_L (hf : LocalFacts M N O) (s : List Nat) (hs : ∀ i ∈ s, i < M.length) :
    (descentWord M s.length (wordWeight M s)).length = bLen M N (wordWeight M s) := by
  have hN := hf.len_lt _ (wordWeight_mem_L hf s hs)
  rw [descentWord_eq_of_ge M hN (bLen_wordWeight_le_L hf s hs)]
  rfl

/-- The subword weights of a word are closed under computed lower covers:
    the lifting property, by induction on the word from the local facts. -/
theorem subword_downClosed_L (hf : LocalFacts M N O) :
    ∀ (w : List Nat), (∀ i ∈ w, i < M.length) → ∀ {u z : List Int},
      (∃ t ∈ subwordsOf w, wordWeight M t = u) → z ∈ rawLC M N u →
      ∃ t ∈ subwordsOf w, wordWeight M t = z
  | [], _, u, z, hu, hz => by
      obtain ⟨t, ht, rfl⟩ := hu
      rw [subwordsOf_nil, List.mem_singleton] at ht
      subst ht
      rw [wordWeight_nil, rawLC_of_bLen_zero hf.rho_len] at hz
      exact absurd hz List.not_mem_nil
  | i :: w, h, u, z, hu, hz => by
      have hw : ∀ j ∈ w, j < M.length := fun j hj => h j (List.mem_cons_of_mem i hj)
      have hi : i < M.length := h i (List.mem_cons_self ..)
      have lift : ∀ {v : List Int}, (∃ t ∈ subwordsOf w, wordWeight M t = v) →
          ∃ t ∈ subwordsOf (i :: w), wordWeight M t = v := by
        rintro v ⟨t, ht, rfl⟩
        exact ⟨t, (mem_subwordsOf_cons i w t).mpr (Or.inl ht), rfl⟩
      obtain ⟨t, ht, rfl⟩ := hu
      rcases (mem_subwordsOf_cons i w t).mp ht with h1 | ⟨t', h2, rfl⟩
      · exact lift (subword_downClosed_L hf w hw ⟨t, h1, rfl⟩ hz)
      · have hy : wordWeight M t' ∈ O := wordWeight_mem_L hf t'
          (fun j hj => hw j (letters_of_mem_subwordsOf w t' h2 j hj))
        rw [wordWeight_cons] at hz
        by_cases hlt : bLen M N (reflectWeight M (wordWeight M t') i) <
            bLen M N (wordWeight M t')
        · have hs := subword_downClosed_L hf w hw ⟨t', h2, rfl⟩ (hf.down _ hy i hi hlt)
          exact lift (subword_downClosed_L hf w hw hs hz)
        · rcases hf.up _ hy i hi hlt z hz with rfl | hz'
          · exact lift ⟨t', h2, rfl⟩
          · obtain ⟨t'', h3, h4⟩ := subword_downClosed_L hf w hw ⟨t', h2, rfl⟩ hz'
            refine ⟨i :: t'', (mem_subwordsOf_cons i w _).mpr (Or.inr ⟨t'', h3, rfl⟩), ?_⟩
            rw [wordWeight_cons, h4, reflectWeight_involutive]

end Local

/-! ## Selected elements, covers and ranks under the local facts -/

section Elements

variable {M : List (List Nat)} {N : Nat} {O : List (List Int)} {words : List (List Nat)}

theorem mem_bruhatElements_L (hf : LocalFacts M N O)
    (hw : ∀ w ∈ words, ∀ i ∈ w, i < M.length) {y : List Int × Nat}
    (hy : y ∈ bruhatElements M words) :
    EsetW M words y.1 ∧ y.2 = bLen M N y.1 := by
  rw [bruhatElements_eq] at hy
  rcases mem_foldl_keepFirst _ [] y hy with h | h
  · exact absurd h List.not_mem_nil
  · obtain ⟨w, hwm, hmem⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
    refine ⟨⟨w, hwm, t, ht, rfl⟩, ?_⟩
    exact stored_length_L hf t (fun i hi => hw w hwm i (letters_of_mem_subwordsOf w t ht i hi))

theorem bruhatElements_cover_L (hf : LocalFacts M N O)
    (hw : ∀ w ∈ words, ∀ i ∈ w, i < M.length) {u : List Int} (hu : EsetW M words u) :
    ∃ y ∈ bruhatElements M words, y.1 = u ∧ y.2 = bLen M N u := by
  obtain ⟨w, hwm, t, ht, rfl⟩ := hu
  have hx : (wordWeight M t, (descentWord M t.length (wordWeight M t)).length) ∈
      words.flatMap (fun w => (subwordsOf w).map (fun s =>
        (wordWeight M s, (descentWord M s.length (wordWeight M s)).length))) :=
    List.mem_flatMap.mpr ⟨w, hwm, List.mem_map.mpr ⟨t, ht, rfl⟩⟩
  obtain ⟨y, hy, hyx⟩ := foldl_keepFirst_covers _ [] _ hx
  rw [← bruhatElements_eq] at hy
  refine ⟨y, hy, hyx, ?_⟩
  rw [(mem_bruhatElements_L hf hw hy).2, hyx]

theorem EsetW_mem_orbit_L (hf : LocalFacts M N O)
    (hw : ∀ w ∈ words, ∀ i ∈ w, i < M.length) {u : List Int} (hu : EsetW M words u) :
    u ∈ O := by
  obtain ⟨w, hwm, t, ht, rfl⟩ := hu
  exact wordWeight_mem_L hf t (fun i hi => hw w hwm i (letters_of_mem_subwordsOf w t ht i hi))

theorem EsetW_downClosed_L (hf : LocalFacts M N O)
    (hw : ∀ w ∈ words, ∀ i ∈ w, i < M.length) {u z : List Int} (hu : EsetW M words u)
    (hz : z ∈ rawLC M N u) : EsetW M words z := by
  obtain ⟨w, hwm, hsub⟩ := hu
  exact ⟨w, hwm, subword_downClosed_L hf w (hw w hwm) hsub hz⟩

theorem lowerCovers_any_L (hf : LocalFacts M N O)
    (hw : ∀ w ∈ words, ∀ i ∈ w, i < M.length) {c : List Int} (hcE : EsetW M words c)
    (u : List Int) :
    (bruhatLowerCovers M (bruhatElements M words) c (bLen M N c)).any (weightEq u) =
      memW u (rawLC M N c) := by
  have hN := hf.len_lt c (EsetW_mem_orbit_L hf hw hcE)
  have hdw : descentWord M (bLen M N c) c = descentWord M N c :=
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
    have hy2 := (mem_bruhatElements_L hf hw hy).2
    refine ⟨hmem, ?_⟩
    rw [← hyu.1, ← hy2]
    exact hyu.2
  · rintro ⟨hmem, hlen⟩
    have huE : EsetW M words u :=
      EsetW_downClosed_L hf hw hcE (List.mem_filter.mpr ⟨hmem, hlen⟩)
    obtain ⟨y, hy, hyu, hy2⟩ := bruhatElements_cover_L hf hw huE
    refine ⟨hmem, List.any_eq_true.mpr ⟨y, hy, ?_⟩⟩
    rw [Bool.and_eq_true, weightEq_iff, hy2]
    exact ⟨hyu, hlen⟩

theorem mem_rank_iff_L (hf : LocalFacts M N O)
    (hw : ∀ w ∈ words, ∀ i ∈ w, i < M.length) (p : Nat) (b : List Int) :
    b ∈ bruhatRank (bruhatElements M words) p ↔ EsetW M words b ∧ bLen M N b = p := by
  rw [mem_bruhatRank]
  constructor
  · rintro ⟨y, hy, hp, rfl⟩
    have := mem_bruhatElements_L hf hw hy
    exact ⟨this.1, this.2 ▸ hp⟩
  · rintro ⟨hb, hp⟩
    obtain ⟨y, hy, rfl, hy2⟩ := bruhatElements_cover_L hf hw hb
    exact ⟨y, hy, hy2.trans hp, rfl⟩

/-- The overlap of the `X`-row of `a` and the `Z`-row of `c` is even. -/
theorem bruhat_cross_L (hf : LocalFacts M N O)
    (hw : ∀ w ∈ words, ∀ i ∈ w, i < M.length) {p : Nat} {a c : List Int}
    (hcm : c ∈ bruhatRank (bruhatElements M words) (p + 1)) :
    dotPar ((bruhatRank (bruhatElements M words) p).map (fun b =>
        (bruhatLowerCovers M (bruhatElements M words) b p).any (weightEq a)))
      ((bruhatRank (bruhatElements M words) p).map (fun b =>
        (bruhatLowerCovers M (bruhatElements M words) c (p + 1)).any (weightEq b))) % 2 = 0 := by
  rw [dotPar_map]
  have hcE := (mem_rank_iff_L hf hw _ c).mp hcm
  obtain ⟨C, hCnd, hCmem, hCthin⟩ := hf.thin c (EsetW_mem_orbit_L hf hw hcE.1)
  let f : List Int → Bool := fun b' => memW a (rawLC M N b')
  have hlen : ((bruhatRank (bruhatElements M words) p).filter (fun b =>
      (bruhatLowerCovers M (bruhatElements M words) b p).any (weightEq a) &&
      (bruhatLowerCovers M (bruhatElements M words) c (p + 1)).any (weightEq b))).length =
      (C.filter f).length := by
    apply length_eq_of_nodup_iff
    · exact (nodup_bruhatRank _ _ (nodup_bruhatElements M words)).filter _
    · exact hCnd.filter _
    · intro b
      rw [List.mem_filter, List.mem_filter, hCmem]
      constructor
      · rintro ⟨hb, hΦ⟩
        have hbE := (mem_rank_iff_L hf hw _ b).mp hb
        have h1 := lowerCovers_any_L hf hw hbE.1 a
        have h2 := lowerCovers_any_L hf hw hcE.1 b
        rw [hbE.2] at h1
        rw [hcE.2] at h2
        rw [h1, h2, Bool.and_eq_true] at hΦ
        exact ⟨(memW_iff _ _).mp hΦ.2, hΦ.1⟩
      · rintro ⟨hbc, hfb⟩
        have hbE := EsetW_downClosed_L hf hw hcE.1 hbc
        have hbl : bLen M N b + 1 = bLen M N c := by
          unfold rawLC at hbc
          exact Nat.eq_of_beq_eq_true (List.mem_filter.mp hbc).2
        have hbp : bLen M N b = p := by
          rw [hcE.2] at hbl
          omega
        refine ⟨(mem_rank_iff_L hf hw _ b).mpr ⟨hbE, hbp⟩, ?_⟩
        have h1 := lowerCovers_any_L hf hw hbE a
        have h2 := lowerCovers_any_L hf hw hcE.1 b
        rw [hbp] at h1
        rw [hcE.2] at h2
        rw [h1, h2, Bool.and_eq_true]
        exact ⟨hfb, (memW_iff _ _).mpr hbc⟩
  rw [hlen]
  cases hF : C.filter f with
  | nil => rfl
  | cons b rest =>
      have hb : b ∈ C.filter f := hF ▸ List.mem_cons_self ..
      rw [List.mem_filter] at hb
      rw [← hF]
      exact hCthin b hb.1 a ((memW_iff _ _).mp hb.2)

/-- `L-BRUHAT` from the local facts: the natural rows of every typed
    `bruhat(M; w₁, …, w_r; p)` have pairwise even overlap across the sectors. -/
theorem bruhat_naturalOrthogonal_of_localFacts {p : Nat} (hf : LocalFacts M N O)
    (hty : bruhatTyped M words p = true) :
    NaturalOrthogonal (naturalRows (bruhatQubits M words p) (bruhatVectors M words p)) := by
  obtain ⟨_, hw⟩ := bruhatTyped_parts hty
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
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hvx
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hvz
    exact bruhat_cross_L hf hw hcm

theorem bruhat_naturalCommute_of_localCert {p : Nat} {Ls : List (List (List Int))} (hc : bruhatLocalCert M N Ls = true)
    (hty : bruhatTyped M words p = true) :
    naturalCommuteBool (naturalRows (bruhatQubits M words p) (bruhatVectors M words p)) = true :=
  naturalCommuteBool_of_orthogonal
    (bruhat_naturalOrthogonal_of_localFacts (localFacts_of_cert hc) hty)

theorem wf_bruhatState_of_localCert {p : Nat} {Ls : List (List (List Int))} (hc : bruhatLocalCert M N Ls = true)
    (hty : bruhatTyped M words p = true) : EncodingWellFormed (bruhatState M words p) :=
  wf_constructedState _ _ (bruhat_naturalOrthogonal_of_localFacts (localFacts_of_cert hc) hty)

theorem evalExpr_bruhat_of_localCert {p : Nat} {Ls : List (List (List Int))} (hc : bruhatLocalCert M N Ls = true)
    (hty : bruhatTyped M words p = true)
    (hcap : MintsWithinCapacity [] (bruhatState M words p).rows.length) :
    EvalExpr (StateExpr.bruhat M words p) (bruhatState M words p) :=
  EvalExpr.bruhat hty (bruhat_naturalCommute_of_localCert hc hty) hcap

end Elements

/-! ## The certified class

Every finite crystallographic Coxeter matrix of rank at most three, in every
labelling of its nodes: `A₁`; `A₁ × A₁`, `A₂`, `B₂`, `G₂`; and the nineteen
rank-three matrices, of types `A₁³`, `A₁ × A₂`, `A₁ × B₂`, `A₁ × G₂`, `A₃`,
`B₃` and `C₃`. Also `A₄`, in one labelling. Each entry is a matrix and the
greatest length in its orbit: the orbit is computed with that many layers and
the descent with one more unit of fuel. The kernel checks each group
(`decide +kernel`, no axiom); the groups are kept small so that each check
stays cheap. -/

/-- Certified group 0. -/
def bruhatLocalGroup0 : List (List (List Nat) × Nat) :=
  [([[1]], 1),
   ([[1, 2], [2, 1]], 2),
   ([[1, 3], [3, 1]], 3),
   ([[1, 4], [4, 1]], 4),
   ([[1, 6], [6, 1]], 6),
   ([[1, 2, 2], [2, 1, 2], [2, 2, 1]], 3),
   ([[1, 2, 2], [2, 1, 3], [2, 3, 1]], 4),
   ([[1, 2, 2], [2, 1, 4], [2, 4, 1]], 5),
   ([[1, 2, 3], [2, 1, 2], [3, 2, 1]], 4),
   ([[1, 2, 4], [2, 1, 2], [4, 2, 1]], 5),
   ([[1, 3, 2], [3, 1, 2], [2, 2, 1]], 4),
   ([[1, 4, 2], [4, 1, 2], [2, 2, 1]], 5)]

theorem bruhatLocalGroup0_cert : bruhatLocalGroup0.all (fun x =>
    bruhatLocalCert x.1 (x.2 + 1) (bruhatLayers x.1 x.2)) = true := by
  decide +kernel

/-- Certified group 1. -/
def bruhatLocalGroup1 : List (List (List Nat) × Nat) :=
  [([[1, 2, 2], [2, 1, 6], [2, 6, 1]], 7),
   ([[1, 2, 3], [2, 1, 3], [3, 3, 1]], 6),
   ([[1, 2, 6], [2, 1, 2], [6, 2, 1]], 7)]

theorem bruhatLocalGroup1_cert : bruhatLocalGroup1.all (fun x =>
    bruhatLocalCert x.1 (x.2 + 1) (bruhatLayers x.1 x.2)) = true := by
  decide +kernel

/-- Certified group 2. -/
def bruhatLocalGroup2 : List (List (List Nat) × Nat) :=
  [([[1, 3, 2], [3, 1, 3], [2, 3, 1]], 6),
   ([[1, 3, 3], [3, 1, 2], [3, 2, 1]], 6),
   ([[1, 6, 2], [6, 1, 2], [2, 2, 1]], 7)]

theorem bruhatLocalGroup2_cert : bruhatLocalGroup2.all (fun x =>
    bruhatLocalCert x.1 (x.2 + 1) (bruhatLayers x.1 x.2)) = true := by
  decide +kernel

/-- Certified group 3. -/
def bruhatLocalGroup3 : List (List (List Nat) × Nat) :=
  [([[1, 2, 3], [2, 1, 4], [3, 4, 1]], 9)]

theorem bruhatLocalGroup3_cert : bruhatLocalGroup3.all (fun x =>
    bruhatLocalCert x.1 (x.2 + 1) (bruhatLayers x.1 x.2)) = true := by
  decide +kernel

/-- Certified group 4. -/
def bruhatLocalGroup4 : List (List (List Nat) × Nat) :=
  [([[1, 2, 4], [2, 1, 3], [4, 3, 1]], 9)]

theorem bruhatLocalGroup4_cert : bruhatLocalGroup4.all (fun x =>
    bruhatLocalCert x.1 (x.2 + 1) (bruhatLayers x.1 x.2)) = true := by
  decide +kernel

/-- Certified group 5. -/
def bruhatLocalGroup5 : List (List (List Nat) × Nat) :=
  [([[1, 3, 2], [3, 1, 4], [2, 4, 1]], 9)]

theorem bruhatLocalGroup5_cert : bruhatLocalGroup5.all (fun x =>
    bruhatLocalCert x.1 (x.2 + 1) (bruhatLayers x.1 x.2)) = true := by
  decide +kernel

/-- Certified group 6. -/
def bruhatLocalGroup6 : List (List (List Nat) × Nat) :=
  [([[1, 3, 4], [3, 1, 2], [4, 2, 1]], 9)]

theorem bruhatLocalGroup6_cert : bruhatLocalGroup6.all (fun x =>
    bruhatLocalCert x.1 (x.2 + 1) (bruhatLayers x.1 x.2)) = true := by
  decide +kernel

/-- Certified group 7. -/
def bruhatLocalGroup7 : List (List (List Nat) × Nat) :=
  [([[1, 4, 2], [4, 1, 3], [2, 3, 1]], 9)]

theorem bruhatLocalGroup7_cert : bruhatLocalGroup7.all (fun x =>
    bruhatLocalCert x.1 (x.2 + 1) (bruhatLayers x.1 x.2)) = true := by
  decide +kernel

/-- Certified group 8. -/
def bruhatLocalGroup8 : List (List (List Nat) × Nat) :=
  [([[1, 4, 3], [4, 1, 2], [3, 2, 1]], 9)]

theorem bruhatLocalGroup8_cert : bruhatLocalGroup8.all (fun x =>
    bruhatLocalCert x.1 (x.2 + 1) (bruhatLayers x.1 x.2)) = true := by
  decide +kernel

/-- Certified group 9: `A₄`, with its nodes labelled along the path. -/
def bruhatLocalGroup9 : List (List (List Nat) × Nat) :=
  [([[1, 3, 2, 2], [3, 1, 3, 2], [2, 3, 1, 3], [2, 2, 3, 1]], 10)]

theorem bruhatLocalGroup9_cert : bruhatLocalGroup9.all (fun x =>
    bruhatLocalCert x.1 (x.2 + 1) (bruhatLayers x.1 x.2)) = true := by
  decide +kernel

/-- The certified matrices with their greatest lengths. -/
def bruhatLocalCertified : List (List (List Nat) × Nat) :=
  [bruhatLocalGroup0, bruhatLocalGroup1, bruhatLocalGroup2, bruhatLocalGroup3, bruhatLocalGroup4, bruhatLocalGroup5, bruhatLocalGroup6, bruhatLocalGroup7, bruhatLocalGroup8, bruhatLocalGroup9].flatten

theorem bruhatLocalCertified_cert :
    ∀ x ∈ bruhatLocalCertified, bruhatLocalCert x.1 (x.2 + 1) (bruhatLayers x.1 x.2) = true := by
  intro x hx
  obtain ⟨g, hg, hx⟩ := List.mem_flatten.mp hx
  rcases List.mem_cons.mp hg with rfl | hg
  · exact List.all_eq_true.mp bruhatLocalGroup0_cert x hx
  rcases List.mem_cons.mp hg with rfl | hg
  · exact List.all_eq_true.mp bruhatLocalGroup1_cert x hx
  rcases List.mem_cons.mp hg with rfl | hg
  · exact List.all_eq_true.mp bruhatLocalGroup2_cert x hx
  rcases List.mem_cons.mp hg with rfl | hg
  · exact List.all_eq_true.mp bruhatLocalGroup3_cert x hx
  rcases List.mem_cons.mp hg with rfl | hg
  · exact List.all_eq_true.mp bruhatLocalGroup4_cert x hx
  rcases List.mem_cons.mp hg with rfl | hg
  · exact List.all_eq_true.mp bruhatLocalGroup5_cert x hx
  rcases List.mem_cons.mp hg with rfl | hg
  · exact List.all_eq_true.mp bruhatLocalGroup6_cert x hx
  rcases List.mem_cons.mp hg with rfl | hg
  · exact List.all_eq_true.mp bruhatLocalGroup7_cert x hx
  rcases List.mem_cons.mp hg with rfl | hg
  · exact List.all_eq_true.mp bruhatLocalGroup8_cert x hx
  rcases List.mem_cons.mp hg with rfl | hg
  · exact List.all_eq_true.mp bruhatLocalGroup9_cert x hx
  exact absurd hg List.not_mem_nil

/-- The matrices of the certified class. -/
def bruhatLocalCertifiedMatrices : List (List (List Nat)) :=
  bruhatLocalCertified.map Prod.fst

theorem exists_localCert_of_certified {M : List (List Nat)}
    (hM : M ∈ bruhatLocalCertifiedMatrices) : ∃ N Ls, bruhatLocalCert M N Ls = true := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hM
  exact ⟨_, _, bruhatLocalCertified_cert x hx⟩

/-- `L-BRUHAT` on every finite crystallographic Coxeter matrix of rank at most
    three: for every list of words and every `p` with typed input, the natural
    rows commute. -/
theorem bruhat_naturalCommute_localCertified {M : List (List Nat)} {words : List (List Nat)}
    {p : Nat} (hM : M ∈ bruhatLocalCertifiedMatrices) (hty : bruhatTyped M words p = true) :
    naturalCommuteBool (naturalRows (bruhatQubits M words p) (bruhatVectors M words p)) = true := by
  obtain ⟨N, O, hc⟩ := exists_localCert_of_certified hM
  exact bruhat_naturalCommute_of_localCert hc hty

theorem wf_bruhatState_localCertified {M : List (List Nat)} {words : List (List Nat)} {p : Nat}
    (hM : M ∈ bruhatLocalCertifiedMatrices) (hty : bruhatTyped M words p = true) :
    EncodingWellFormed (bruhatState M words p) := by
  obtain ⟨N, O, hc⟩ := exists_localCert_of_certified hM
  exact wf_bruhatState_of_localCert hc hty

theorem evalExpr_bruhat_localCertified {M : List (List Nat)} {words : List (List Nat)} {p : Nat}
    (hM : M ∈ bruhatLocalCertifiedMatrices) (hty : bruhatTyped M words p = true)
    (hcap : MintsWithinCapacity [] (bruhatState M words p).rows.length) :
    EvalExpr (StateExpr.bruhat M words p) (bruhatState M words p) :=
  EvalExpr.bruhat hty (bruhat_naturalCommute_localCertified hM hty) hcap

/-- The certified class contains the matrices that `BruhatCode.lean`'s
    certificate was first evaluated on (§4.79): every finite crystallographic
    type of rank at most two, the reducible finite types of rank three, and
    `A₃`. -/
theorem bruhatLocalCertified_contains_section479 :
    [[[1]], [[1, 2], [2, 1]], [[1, 3], [3, 1]], [[1, 4], [4, 1]], [[1, 6], [6, 1]],
      [[1, 2, 2], [2, 1, 2], [2, 2, 1]], [[1, 2, 2], [2, 1, 3], [2, 3, 1]],
      [[1, 2, 2], [2, 1, 4], [2, 4, 1]], [[1, 2, 2], [2, 1, 6], [2, 6, 1]],
      [[1, 3, 2], [3, 1, 3], [2, 3, 1]]].all (fun M =>
      bruhatLocalCertifiedMatrices.any (fun M' => decide (M = M'))) = true := by
  decide +kernel

/-- The affine `Ã₁` has no local certificate from its computed orbit: the check
    is a test, not a vacuous premise. -/
theorem bruhat_localCert_affine_A1_fails :
    bruhatLocalCert [[1, 0], [0, 1]] 6 (bruhatLayers [[1, 0], [0, 1]] 5) = false := by
  decide +kernel

end CodeCalculus
