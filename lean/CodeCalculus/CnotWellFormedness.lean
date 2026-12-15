import CodeCalculus.ExactPeel

/-!
# Derived output well-formedness for `C-COLUMN-CNOT`

`Eval.cnotSwap` has no output well-formedness premise (decided 2026-12-11).
This module proves the child well formed from the well-formedness of the
parent and the invertibility premise `cnotMatrix_ok`
(`spec/OPERATIONAL_SEMANTICS.md` §4.42): `wf_cnotSwapState`, with the
introduction lemma `eval_cnotSwap_of_wf`. `eval_cnotSwap_k`
(`ExpandedSoundness.lean`) uses `wf_cnotSwapState`.

The proof is linear algebra over `F₂` on lists. A vector of length `n` is
read through its entries, a sum over `i < n` is `xsum`, and the three facts
used are that `vecMulMat` is additive, that it is inverted by the inverse
matrix, and that `(x U⁻¹) · (z Uᵀ) = x · z`. The algebra lives in the
namespace `ColumnMap`.
-/

namespace CodeCalculus

namespace ColumnMap

/-! ## Sums over `F₂` -/

/-- The `F₂` sum of `f i` over `i < n`. -/
def xsum (n : Nat) (f : Nat → Bool) : Bool :=
  (List.range n).foldl (fun acc i => Bool.xor acc (f i)) false

theorem xsum_zero (f : Nat → Bool) : xsum 0 f = false := rfl

theorem xsum_succ (n : Nat) (f : Nat → Bool) : xsum (n + 1) f = Bool.xor (xsum n f) (f n) := by
  unfold xsum
  rw [List.range_succ, List.foldl_append]
  rfl

theorem xsum_congr : ∀ (n : Nat) {f g : Nat → Bool}, (∀ i, i < n → f i = g i) →
    xsum n f = xsum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      rw [xsum_succ, xsum_succ, xsum_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h n (Nat.lt_succ_self n)]

theorem xsum_false : ∀ n : Nat, xsum n (fun _ => false) = false
  | 0 => rfl
  | n + 1 => by rw [xsum_succ, xsum_false n]; rfl

theorem xor_xor_xor_comm (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) = Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xor_and_right (a c b : Bool) : (Bool.xor a c && b) = Bool.xor (a && b) (c && b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem and_xor_left (b a c : Bool) : (b && Bool.xor a c) = Bool.xor (b && a) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xsum_xor : ∀ (n : Nat) (f g : Nat → Bool),
    xsum n (fun i => Bool.xor (f i) (g i)) = Bool.xor (xsum n f) (xsum n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
      rw [xsum_succ, xsum_succ, xsum_succ, xsum_xor n f g, xor_xor_xor_comm]

theorem xsum_and_right : ∀ (n : Nat) (f : Nat → Bool) (b : Bool),
    xsum n (fun i => f i && b) = (xsum n f && b)
  | 0, _, b => by cases b <;> rfl
  | n + 1, f, b => by
      rw [xsum_succ, xsum_succ, xsum_and_right n f b, xor_and_right]

theorem xsum_and_left : ∀ (n : Nat) (b : Bool) (f : Nat → Bool),
    xsum n (fun i => b && f i) = (b && xsum n f)
  | 0, b, _ => by cases b <;> rfl
  | n + 1, b, f => by
      rw [xsum_succ, xsum_succ, xsum_and_left n b f, and_xor_left]

/-- Exchange of two finite sums. -/
theorem xsum_comm : ∀ (n m : Nat) (f : Nat → Nat → Bool),
    xsum n (fun i => xsum m (fun j => f i j)) = xsum m (fun j => xsum n (fun i => f i j))
  | 0, m, _ => by
      rw [xsum_zero]
      exact (xsum_false m).symm
  | n + 1, m, f => by
      rw [xsum_succ, xsum_comm n m f, ← xsum_xor]
      apply xsum_congr
      intro j _
      rw [xsum_succ]

theorem nat_beq_comm (i j : Nat) : (i == j) = (j == i) := by
  rcases Decidable.em (i = j) with h | h
  · rw [h]
  · have h' : ¬ j = i := fun e => h e.symm
    rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']

/-- A sum against the indicator of `j` picks out the `j`th term. -/
theorem xsum_delta : ∀ (n : Nat) (f : Nat → Bool) (j : Nat), j < n →
    xsum n (fun i => f i && (i == j)) = f j
  | 0, _, j, h => absurd h (Nat.not_lt_zero j)
  | n + 1, f, j, h => by
      rw [xsum_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
      · rw [xsum_delta n f j hlt, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hlt), Bool.and_false]
        cases f j <;> rfl
      · rw [heq]
        have hz : xsum n (fun i => f i && (i == n)) = false := by
          rw [← xsum_false n]
          apply xsum_congr
          intro i hi
          rw [beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hi), Bool.and_false]
        have hnn : (n == n) = true := decide_eq_true rfl
        rw [hz, hnn, Bool.and_true]
        cases f n <;> rfl

theorem xsum_delta' (n : Nat) (f : Nat → Bool) (j : Nat) (h : j < n) :
    xsum n (fun i => f i && (j == i)) = f j := by
  rw [← xsum_delta n f j h]
  apply xsum_congr
  intro i _
  rw [nat_beq_comm]

/-! ## Entries of vectors and matrices -/

/-- The `(i, j)` entry of a list-of-lists matrix, `false` outside it. -/
def ent (M : List (List Bool)) (i j : Nat) : Bool := (M.getD i []).getD j false

theorem getD_map_range {α : Type} (n : Nat) (g : Nat → α) (i : Nat) (hi : i < n) (d : α) :
    ((List.range n).map g).getD i d = g i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- A list of length `n` is the list of its entries. -/
theorem map_range_getD (v : List Bool) (n : Nat) (h : v.length = n) :
    (List.range n).map (fun i => v.getD i false) = v := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, h]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2]
    rfl

theorem vecMulMat_eq (n : Nat) (v : List Bool) (M : List (List Bool)) :
    vecMulMat n v M =
      (List.range n).map (fun j => xsum n (fun i => v.getD i false && ent M i j)) := rfl

theorem vecMulMat_length (n : Nat) (v : List Bool) (M : List (List Bool)) :
    (vecMulMat n v M).length = n := by
  rw [vecMulMat_eq, List.length_map, List.length_range]

theorem vecMulMat_getD (n : Nat) (v : List Bool) (M : List (List Bool)) (j : Nat) (hj : j < n) :
    (vecMulMat n v M).getD j false = xsum n (fun i => v.getD i false && ent M i j) := by
  rw [vecMulMat_eq]
  exact getD_map_range n _ j hj false

theorem ent_boolMatMul (n : Nat) (A B : List (List Bool)) (i j : Nat) (hi : i < n) (hj : j < n) :
    ent (boolMatMul n A B) i j = xsum n (fun k => ent A i k && ent B k j) := by
  unfold ent boolMatMul
  rw [getD_map_range n _ i hi, getD_map_range n _ j hj]
  rfl

theorem ent_boolMatId (n i j : Nat) (hi : i < n) (hj : j < n) :
    ent (boolMatId n) i j = (i == j) := by
  unfold ent boolMatId
  rw [getD_map_range n _ i hi, getD_map_range n _ j hj]

theorem ent_boolMatTranspose (n : Nat) (U : List (List Bool)) (i j : Nat) (hi : i < n)
    (hj : j < n) : ent (boolMatTranspose n U) i j = ent U j i := by
  unfold ent boolMatTranspose
  rw [getD_map_range n _ i hi, getD_map_range n _ j hj]

/-! ## `vecMulMat` is additive and invertible -/

theorem bool_xor_eq_bne (a b : Bool) : Bool.xor a b = (a != b) := by
  cases a <;> cases b <;> rfl

theorem xorVec_map_map {α : Type} (f g : α → Bool) : ∀ l : List α,
    xorVec (l.map f) (l.map g) = l.map (fun x => Bool.xor (f x) (g x))
  | [] => rfl
  | x :: l => by
      rw [List.map_cons, List.map_cons, List.map_cons, xorVec_cons, xorVec_map_map f g l,
        bool_xor_eq_bne]

theorem xorVec_eq_map (a b : List Bool) (n : Nat) (ha : a.length = n) (hb : b.length = n) :
    xorVec a b = (List.range n).map (fun i => Bool.xor (a.getD i false) (b.getD i false)) := by
  have h := xorVec_map_map (fun i => a.getD i false) (fun i => b.getD i false) (List.range n)
  rw [map_range_getD a n ha, map_range_getD b n hb] at h
  exact h

theorem xorVec_getD (a b : List Bool) (n : Nat) (ha : a.length = n) (hb : b.length = n)
    (i : Nat) (hi : i < n) :
    (xorVec a b).getD i false = Bool.xor (a.getD i false) (b.getD i false) := by
  rw [xorVec_eq_map a b n ha hb]
  exact getD_map_range n _ i hi false

theorem vecMulMat_xorVec (n : Nat) (a b : List Bool) (M : List (List Bool))
    (ha : a.length = n) (hb : b.length = n) :
    vecMulMat n (xorVec a b) M = xorVec (vecMulMat n a M) (vecMulMat n b M) := by
  rw [vecMulMat_eq n a M, vecMulMat_eq n b M, xorVec_map_map, vecMulMat_eq]
  apply List.map_congr_left
  intro j _
  rw [← xsum_xor]
  apply xsum_congr
  intro i hi
  rw [xorVec_getD a b n ha hb i hi, xor_and_right]

theorem getD_replicate_false : ∀ (n i : Nat), (List.replicate n false).getD i false = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => by
      rw [List.replicate_succ, List.getD_cons_succ]
      exact getD_replicate_false n i

theorem vecMulMat_zero (n : Nat) (M : List (List Bool)) :
    vecMulMat n (List.replicate n false) M = List.replicate n false := by
  have h := map_range_getD (List.replicate n false) n List.length_replicate
  rw [vecMulMat_eq]
  refine Eq.trans ?_ h
  apply List.map_congr_left
  intro j _
  rw [getD_replicate_false]
  refine Eq.trans (xsum_congr n ?_) (xsum_false n)
  intro i _
  rw [getD_replicate_false, Bool.false_and]

/-- `vecMulMat` commutes with `F₂` combinations of vectors of length `n`. -/
theorem combineRows_map_vecMulMat (n : Nat) (M : List (List Bool)) :
    ∀ (vs : List (List Bool)) (cs : List Bool), (∀ v ∈ vs, v.length = n) →
      combineRows n (vs.map (fun v => vecMulMat n v M)) cs =
        vecMulMat n (combineRows n vs cs) M
  | [], _, _ => (vecMulMat_zero n M).symm
  | _ :: _, [], _ => (vecMulMat_zero n M).symm
  | v :: vs, true :: cs, hv => by
      have hrest : ∀ u ∈ vs, u.length = n := fun u hu => hv u (List.mem_cons_of_mem v hu)
      show xorVec (vecMulMat n v M) (combineRows n (vs.map (fun v => vecMulMat n v M)) cs) =
        vecMulMat n (xorVec v (combineRows n vs cs)) M
      rw [combineRows_map_vecMulMat n M vs cs hrest,
        vecMulMat_xorVec n v _ M (hv v (List.mem_cons_self ..))
          (combineRows_length n vs cs hrest)]
  | v :: vs, false :: cs, hv =>
      combineRows_map_vecMulMat n M vs cs (fun u hu => hv u (List.mem_cons_of_mem v hu))

/-- Multiplying by `M` and then by a right inverse of `M` returns the vector. -/
theorem vecMulMat_inv (n : Nat) (v : List Bool) (M M' : List (List Bool)) (hlen : v.length = n)
    (h : ∀ i j, i < n → j < n → xsum n (fun k => ent M i k && ent M' k j) = (i == j)) :
    vecMulMat n (vecMulMat n v M) M' = v := by
  refine Eq.trans ?_ (map_range_getD v n hlen)
  rw [vecMulMat_eq n (vecMulMat n v M) M']
  apply List.map_congr_left
  intro j hj
  have hj' : j < n := List.mem_range.mp hj
  have e1 : xsum n (fun k => (vecMulMat n v M).getD k false && ent M' k j) =
      xsum n (fun k => xsum n (fun i => v.getD i false && (ent M i k && ent M' k j))) := by
    apply xsum_congr
    intro k hk
    rw [vecMulMat_getD n v M k hk, ← xsum_and_right]
    apply xsum_congr
    intro i _
    rw [Bool.and_assoc]
  have e2 : xsum n (fun k => xsum n (fun i => v.getD i false && (ent M i k && ent M' k j))) =
      xsum n (fun i => xsum n (fun k => v.getD i false && (ent M i k && ent M' k j))) :=
    xsum_comm n n (fun k i => v.getD i false && (ent M i k && ent M' k j))
  have e3 : xsum n (fun i => xsum n (fun k => v.getD i false && (ent M i k && ent M' k j))) =
      xsum n (fun i => v.getD i false && (i == j)) := by
    apply xsum_congr
    intro i hi
    rw [xsum_and_left, h i j hi hj']
  exact e1.trans (e2.trans (e3.trans (xsum_delta n (fun i => v.getD i false) j hj')))

/-! ## Overlap parity -/

theorem length_filter_range_parity : ∀ (n : Nat) (p : Nat → Bool),
    ((List.range n).filter p).length % 2 = if xsum n p then 1 else 0
  | 0, _ => rfl
  | n + 1, p => by
      have ih := length_filter_range_parity n p
      rw [List.range_succ, List.filter_append, List.length_append, xsum_succ]
      cases hs : xsum n p <;> cases hp : p n
      · rw [hs] at ih
        have ih' : ((List.range n).filter p).length % 2 = 0 := ih
        rw [List.filter_cons_of_neg (by rw [hp]; exact Bool.false_ne_true)]
        show (_ + 0) % 2 = 0
        omega
      · rw [hs] at ih
        have ih' : ((List.range n).filter p).length % 2 = 0 := ih
        rw [List.filter_cons_of_pos hp]
        show (_ + 1) % 2 = 1
        omega
      · rw [hs] at ih
        have ih' : ((List.range n).filter p).length % 2 = 1 := ih
        rw [List.filter_cons_of_neg (by rw [hp]; exact Bool.false_ne_true)]
        show (_ + 0) % 2 = 1
        omega
      · rw [hs] at ih
        have ih' : ((List.range n).filter p).length % 2 = 1 := ih
        rw [List.filter_cons_of_pos hp]
        show (_ + 1) % 2 = 0
        omega

/-- The overlap parity of two vectors of length `n` is their `F₂` dot
    product. -/
theorem dotPar_parity (n : Nat) (a b : List Bool) (ha : a.length = n) (hb : b.length = n) :
    dotPar a b % 2 = if xsum n (fun i => a.getD i false && b.getD i false) then 1 else 0 := by
  have h := dotPar_map_map (fun i => a.getD i false) (fun i => b.getD i false) (List.range n)
  rw [map_range_getD a n ha, map_range_getD b n hb] at h
  rw [h]
  exact length_filter_range_parity n _

theorem and_and_and_comm (a v b u : Bool) : ((a && v) && (b && u)) = ((a && b) && (v && u)) := by
  cases a <;> cases v <;> cases b <;> cases u <;> rfl

/-- `(a V) · (b Uᵀ) = a · b` when `V U = 1`. -/
theorem xdot_cnot (n : Nat) (a b : List Bool) (U V : List (List Bool))
    (hVU : ∀ i k, i < n → k < n → xsum n (fun j => ent V i j && ent U j k) = (i == k)) :
    xsum n (fun j => (vecMulMat n a V).getD j false &&
        (vecMulMat n b (boolMatTranspose n U)).getD j false) =
      xsum n (fun i => a.getD i false && b.getD i false) := by
  have e1 : xsum n (fun j => (vecMulMat n a V).getD j false &&
        (vecMulMat n b (boolMatTranspose n U)).getD j false) =
      xsum n (fun j => xsum n (fun i => xsum n (fun k =>
        (a.getD i false && b.getD k false) && (ent V i j && ent U j k)))) := by
    apply xsum_congr
    intro j hj
    rw [vecMulMat_getD n a V j hj, vecMulMat_getD n b _ j hj, ← xsum_and_right]
    apply xsum_congr
    intro i _
    rw [← xsum_and_left]
    apply xsum_congr
    intro k hk
    rw [ent_boolMatTranspose n U k j hk hj, and_and_and_comm]
  have e2 : xsum n (fun j => xsum n (fun i => xsum n (fun k =>
        (a.getD i false && b.getD k false) && (ent V i j && ent U j k)))) =
      xsum n (fun i => xsum n (fun j => xsum n (fun k =>
        (a.getD i false && b.getD k false) && (ent V i j && ent U j k)))) :=
    xsum_comm n n (fun j i => xsum n (fun k =>
        (a.getD i false && b.getD k false) && (ent V i j && ent U j k)))
  have e3 : xsum n (fun i => xsum n (fun j => xsum n (fun k =>
        (a.getD i false && b.getD k false) && (ent V i j && ent U j k)))) =
      xsum n (fun i => a.getD i false && b.getD i false) := by
    apply xsum_congr
    intro i hi
    have f1 : xsum n (fun j => xsum n (fun k =>
          (a.getD i false && b.getD k false) && (ent V i j && ent U j k))) =
        xsum n (fun k => xsum n (fun j =>
          (a.getD i false && b.getD k false) && (ent V i j && ent U j k))) :=
      xsum_comm n n (fun j k => (a.getD i false && b.getD k false) && (ent V i j && ent U j k))
    have f2 : xsum n (fun k => xsum n (fun j =>
          (a.getD i false && b.getD k false) && (ent V i j && ent U j k))) =
        xsum n (fun k => (a.getD i false && b.getD k false) && (i == k)) := by
      apply xsum_congr
      intro k hk
      rw [xsum_and_left, hVU i k hi hk]
    exact f1.trans (f2.trans (xsum_delta' n (fun k => a.getD i false && b.getD k false) i hi))
  exact e1.trans (e2.trans e3)

end ColumnMap

open ColumnMap

/-! ## The column map on a display -/

/-- The invertibility premise gives a two-sided inverse, entry by entry. -/
theorem cnot_ok_inverse {U : List (List Bool)} {n : Nat} (h : cnotMatrix_ok U n) :
    ∃ V, gf2InvBool U = some V ∧
      (∀ i j, i < n → j < n → xsum n (fun k => ent U i k && ent V k j) = (i == j)) ∧
      (∀ i j, i < n → j < n → xsum n (fun k => ent V i k && ent U k j) = (i == j)) := by
  unfold cnotMatrix_ok cnotMatrixOkBool at h
  rw [Bool.and_eq_true] at h
  obtain ⟨_, h2⟩ := h
  cases hg : gf2InvBool U with
  | none =>
      rw [hg] at h2
      exact absurd h2 Bool.false_ne_true
  | some V =>
      rw [hg] at h2
      have h3 : (boolMatShape V n && (boolMatMul n U V == boolMatId n) &&
          (boolMatMul n V U == boolMatId n)) = true := h2
      rw [Bool.and_eq_true, Bool.and_eq_true] at h3
      obtain ⟨⟨_, hUV⟩, hVU⟩ := h3
      refine ⟨V, rfl, ?_, ?_⟩
      · intro i j hi hj
        rw [← ent_boolMatMul n U V i j hi hj, eq_of_beq hUV, ent_boolMatId n i j hi hj]
      · intro i j hi hj
        rw [← ent_boolMatMul n V U i j hi hj, eq_of_beq hVU, ent_boolMatId n i j hi hj]

/-- The matrix `C-COLUMN-CNOT` applies to the rows of a sector. -/
def cnotMat (n : Nat) (U : List (List Bool)) : Sector → List (List Bool)
  | Sector.X => (gf2InvBool U).getD (boolMatId n)
  | Sector.Z => boolMatTranspose n U

theorem zip_filterMap_eq_supportOf : ∀ (Q : List Nat) (v : List Bool),
    (Q.zip v).filterMap (fun p : Nat × Bool => if p.2 then some p.1 else none) = supportOf Q v
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: Q, true :: v => by
      show x :: (Q.zip v).filterMap (fun p : Nat × Bool => if p.2 then some p.1 else none) =
        x :: supportOf Q v
      rw [zip_filterMap_eq_supportOf Q v]
  | x :: Q, false :: v => by
      show (Q.zip v).filterMap (fun p : Nat × Bool => if p.2 then some p.1 else none) = supportOf Q v
      exact zip_filterMap_eq_supportOf Q v

theorem cnotSwapRow_support (Q : List Nat) (U : List (List Bool)) (r : Row) :
    (cnotSwapRow Q U r).support =
      sortNat (supportOf Q (vecMulMat Q.length (rowVector Q r) (cnotMat Q.length U r.sector))) := by
  show sortNat ((Q.zip _).filterMap (fun p : Nat × Bool => if p.2 then some p.1 else none)) = _
  rw [zip_filterMap_eq_supportOf]
  cases hs : r.sector <;> rfl

theorem cnotSwapRow_id (Q : List Nat) (U : List (List Bool)) (r : Row) :
    (cnotSwapRow Q U r).id = r.id := rfl

theorem cnotSwapRow_sector (Q : List Nat) (U : List (List Bool)) (r : Row) :
    (cnotSwapRow Q U r).sector = r.sector := rfl

theorem contains_sortNat (L : List Nat) (q : Nat) : (sortNat L).contains q = L.contains q := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  exact (sortNat_perm L).mem_iff

/-- The vector of a transformed row is the parent vector times the sector's
    matrix. -/
theorem rowVector_cnotSwapRow (Q : List Nat) (U : List (List Bool)) (r : Row) (hQ : Q.Nodup) :
    rowVector Q (cnotSwapRow Q U r) =
      vecMulMat Q.length (rowVector Q r) (cnotMat Q.length U r.sector) := by
  unfold rowVector
  rw [cnotSwapRow_support]
  refine Eq.trans ?_ (contains_supportOf Q _ hQ (vecMulMat_length _ _ _))
  apply List.map_congr_left
  intro q _
  exact contains_sortNat _ q

theorem cnotSwapRow_support_mem {Q : List Nat} {U : List (List Bool)} {r : Row} {q : Nat}
    (h : q ∈ (cnotSwapRow Q U r).support) : q ∈ Q := by
  rw [cnotSwapRow_support] at h
  exact supportOf_subset ((sortNat_perm _).mem_iff.mp h)

theorem cnotSwapRow_support_nodup (Q : List Nat) (U : List (List Bool)) (r : Row)
    (hQ : Q.Nodup) : (cnotSwapRow Q U r).support.Nodup := by
  rw [cnotSwapRow_support]
  exact (sortNat_perm _).nodup_iff.mpr (List.Nodup.sublist (supportOf_sublist Q _) hQ)

theorem cnotSwapRow_support_sorted (Q : List Nat) (U : List (List Bool)) (r : Row) :
    (cnotSwapRow Q U r).support.Pairwise (· ≤ ·) := by
  rw [cnotSwapRow_support]
  exact sortNat_sorted _

/-- Each sector's matrix has a right inverse. -/
theorem cnotMat_right_inverse {U : List (List Bool)} {n : Nat} (h : cnotMatrix_ok U n)
    (σ : Sector) : ∃ M', ∀ i j, i < n → j < n →
      xsum n (fun k => ent (cnotMat n U σ) i k && ent M' k j) = (i == j) := by
  obtain ⟨V, hV, _, hVU⟩ := cnot_ok_inverse h
  cases σ with
  | X =>
      refine ⟨U, ?_⟩
      intro i j hi hj
      show xsum n (fun k => ent ((gf2InvBool U).getD (boolMatId n)) i k && ent U k j) = (i == j)
      rw [hV]
      exact hVU i j hi hj
  | Z =>
      refine ⟨boolMatTranspose n V, ?_⟩
      intro i j hi hj
      show xsum n (fun k => ent (boolMatTranspose n U) i k && ent (boolMatTranspose n V) k j) =
        (i == j)
      rw [nat_beq_comm i j, ← hVU j i hj hi]
      apply xsum_congr
      intro k hk
      rw [ent_boolMatTranspose n U i k hi hk, ent_boolMatTranspose n V k j hk hj, Bool.and_comm]

theorem filter_peers_cnot (Q : List Nat) (U : List (List Bool)) (a : Row) (rows : List Row) :
    (rows.map (cnotSwapRow Q U)).filter
        (fun r' => r'.sector = (cnotSwapRow Q U a).sector ∧ r'.id ≠ (cnotSwapRow Q U a).id) =
      (rows.filter (fun r' => r'.sector = a.sector ∧ r'.id ≠ a.id)).map (cnotSwapRow Q U) := by
  rw [List.filter_map]
  rfl

/-- `C-COLUMN-CNOT` preserves well-formedness for an invertible `U` (§4.42). -/
theorem wf_cnotSwapState (s : CodeState) (U : List (List Bool)) (hwf : EncodingWellFormed s)
    (hok : cnotMatrix_ok U s.Q.length) : EncodingWellFormed (cnotSwapState s U) := by
  have hQ : s.Q.Nodup := hwf.1
  have hids : (s.rows.map Row.id).Nodup := hwf.2.1
  have hI2 : I2 s := hwf.2.2.2.2.2.2.2
  have hidmap : (cnotSwapState s U).rows.map Row.id = s.rows.map Row.id := by
    show (s.rows.map (cnotSwapRow s.Q U)).map Row.id = s.rows.map Row.id
    rw [List.map_map]
    rfl
  have hids' : ((cnotSwapState s U).rows.map Row.id).Nodup := by
    rw [hidmap]
    exact hids
  have hmemrow : ∀ row ∈ (cnotSwapState s U).rows, ∃ a, a ∈ s.rows ∧ cnotSwapRow s.Q U a = row :=
    fun row hrow => List.mem_map.mp hrow
  refine ⟨hQ, hids', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hidmap]
    exact hwf.2.2.1
  · rw [List.all_eq_true]
    intro row hrow
    obtain ⟨a, _, rfl⟩ := hmemrow row hrow
    rw [List.all_eq_true]
    intro x hx
    exact List.contains_iff_mem.mpr (cnotSwapRow_support_mem hx)
  · rw [List.all_eq_true]
    intro row hrow
    obtain ⟨a, _, rfl⟩ := hmemrow row hrow
    exact decide_eq_true (cnotSwapRow_support_nodup s.Q U a hQ)
  · rw [List.all_eq_true]
    intro row hrow
    obtain ⟨a, _, rfl⟩ := hmemrow row hrow
    exact decide_eq_true (cnotSwapRow_support_sorted s.Q U a)
  · intro rX rZ hX hZ hsX hsZ
    obtain ⟨a, ha, rfl⟩ := hmemrow rX hX
    obtain ⟨b, hb, rfl⟩ := hmemrow rZ hZ
    have haX : a.sector = Sector.X := hsX
    have hbZ : b.sector = Sector.Z := hsZ
    obtain ⟨V, hV, _, hVU⟩ := cnot_ok_inverse hok
    rw [supportIntersectionSize_eq_dotPar_rowVector s.Q _ _ hQ
        (cnotSwapRow_support_nodup s.Q U a hQ) (fun x hx => cnotSwapRow_support_mem hx),
      rowVector_cnotSwapRow s.Q U a hQ, rowVector_cnotSwapRow s.Q U b hQ, haX, hbZ,
      dotPar_parity s.Q.length _ _ (vecMulMat_length _ _ _) (vecMulMat_length _ _ _)]
    show (if xsum s.Q.length (fun j =>
        (vecMulMat s.Q.length (rowVector s.Q a) ((gf2InvBool U).getD (boolMatId s.Q.length))).getD
            j false &&
          (vecMulMat s.Q.length (rowVector s.Q b) (boolMatTranspose s.Q.length U)).getD j false)
      then 1 else 0) = 0
    rw [hV]
    show (if xsum s.Q.length (fun j =>
        (vecMulMat s.Q.length (rowVector s.Q a) V).getD j false &&
          (vecMulMat s.Q.length (rowVector s.Q b) (boolMatTranspose s.Q.length U)).getD j false)
      then 1 else 0) = 0
    rw [xdot_cnot s.Q.length (rowVector s.Q a) (rowVector s.Q b) U V hVU,
      ← dotPar_parity s.Q.length _ _ (rowVector_length s.Q a) (rowVector_length s.Q b)]
    exact dotPar_rowVector_even_of_wf hwf ha hb (by rw [haX, hbZ]; rfl)
  · intro row hrow
    obtain ⟨a, ha, rfl⟩ := hmemrow row hrow
    rw [independentGenerator_iff (cnotSwapState s U) hids' (cnotSwapRow s.Q U a) hrow]
    show ¬ inSpanRows s.Q ((s.rows.map (cnotSwapRow s.Q U)).filter
        (fun r' => r'.sector = (cnotSwapRow s.Q U a).sector ∧ r'.id ≠ (cnotSwapRow s.Q U a).id))
      (rowVector s.Q (cnotSwapRow s.Q U a))
    rw [filter_peers_cnot, rowVector_cnotSwapRow s.Q U a hQ]
    intro hspan
    apply (independentGenerator_iff s hids a ha).mp (hI2 a ha)
    obtain ⟨M', hM'⟩ := cnotMat_right_inverse hok a.sector
    obtain ⟨cs, hcs, hcomb⟩ := hspan
    rw [List.length_map] at hcs
    have hvecs : ((s.rows.filter (fun r' => r'.sector = a.sector ∧ r'.id ≠ a.id)).map
          (cnotSwapRow s.Q U)).map (rowVector s.Q) =
        ((s.rows.filter (fun r' => r'.sector = a.sector ∧ r'.id ≠ a.id)).map (rowVector s.Q)).map
          (fun v => vecMulMat s.Q.length v (cnotMat s.Q.length U a.sector)) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro p hp
      have hps : p.sector = a.sector := (of_decide_eq_true (List.mem_filter.mp hp).2).1
      show rowVector s.Q (cnotSwapRow s.Q U p) = _
      rw [rowVector_cnotSwapRow s.Q U p hQ, hps]
      rfl
    rw [hvecs, combineRows_map_vecMulMat s.Q.length _ _ cs (rowVectors_length s.Q _)] at hcomb
    refine ⟨cs, hcs, ?_⟩
    have hinv := congrArg (fun v => vecMulMat s.Q.length v M') hcomb
    have hinv' : vecMulMat s.Q.length (vecMulMat s.Q.length (combineRows s.Q.length
          ((s.rows.filter (fun r' => r'.sector = a.sector ∧ r'.id ≠ a.id)).map (rowVector s.Q)) cs)
          (cnotMat s.Q.length U a.sector)) M' =
        vecMulMat s.Q.length (vecMulMat s.Q.length (rowVector s.Q a)
          (cnotMat s.Q.length U a.sector)) M' := hinv
    rw [vecMulMat_inv s.Q.length _ _ M'
        (combineRows_length s.Q.length _ cs (rowVectors_length s.Q _)) hM',
      vecMulMat_inv s.Q.length _ _ M' (rowVector_length s.Q a) hM'] at hinv'
    exact hinv'

/-- An invertible matrix evaluates. `Eval.cnotSwap` has no output
    well-formedness premise (2026-12-11); the child's well-formedness is
    `wf_cnotSwapState`. The parent hypothesis is kept so the statement is
    unchanged for its callers. -/
theorem eval_cnotSwap_of_wf (s : CodeState) (U : List (List Bool)) (_hwf : EncodingWellFormed s)
    (hok : cnotMatrix_ok U s.Q.length) : Eval (Command.cnotSwap U) s (cnotSwapState s U) :=
  Eval.cnotSwap hok rfl

/-- What this gives for `E-DECOUPLE`, which evaluates through
    `extend ; cnotSwap`: once the extension step has a derivation, the column
    step needs only the invertibility premise. -/
theorem eval_extend_cnotSwap_of_extend {delta : List Nat} {adds : List (Sector × List Nat)}
    {U : List (List Bool)} {s t : CodeState} (hext : Eval (Command.extend delta adds) s t)
    (hok : cnotMatrix_ok U t.Q.length) :
    Eval (Command.seq (Command.extend delta adds) (Command.cnotSwap U)) s (cnotSwapState t U) :=
  Eval.seq hext (Eval.cnotSwap hok rfl)

end CodeCalculus
