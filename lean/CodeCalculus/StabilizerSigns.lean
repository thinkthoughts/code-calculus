import CodeCalculus.StabilizerSort
import CodeCalculus.ExactPeel
import CodeCalculus.WellFormedness
import CodeCalculus.KernelObligations
import CodeCalculus.ExactGlueDistance

/-!
# Sign independence of the signless stabilizer sort

The stabilizer sort of `StabilizerSort.lean` is signless: a display of `m`
Pauli pairs denotes every one of the `2 ^ m` signed groups with those pairs.
`StabState.signs_consistent` there shows that no signed subset product of the
rows is `-I`. This module mechanizes the three remaining sign facts of the
hand derivation (`spec/OPERATIONAL_SEMANTICS.md` §4.83, item (8)):

* **Group elements are subset products.** `InGroup n gens` is the set of
  products of signed generators (the monoid they generate; under pairwise
  commutation every element is its own inverse, `inGroup_sq`, so it is the
  group). Under pairwise commutation every element is a subset product in
  display order (`inGroup_subsetProduct`), and every subset product is an
  element (`subsetProduct_inGroup`). With independent vectors the group
  contains no `-I` (`inGroup_ne_minusI`), for every sign assignment; at the
  state level `StabState.signedGroup_consistent`.
* **Conjugacy between sign assignments.** For independent vectors the map
  `p ↦ (ω(p, g_i))_i` is onto (`exists_dual`, by elimination on a pivot
  coordinate), so for any two sign assignments there is a Pauli operator `p`
  with `p · P = P' · p` for every subset product, where `P'` takes the same
  generators with the other signs (`signs_conjugate`); every element of one
  signed group is conjugate to an element of the other
  (`inGroup_conjugate`).
* **Sign independence of `n`, `k`, `w`, `d`.** The vector set of every signed
  group is the span of the rows (`inGroup_vec_iff`), so `k` does not depend on
  the signs; a Pauli operator commutes with every element exactly when it is
  symplectically orthogonal to every row (`commutes_inGroup_iff`); the signed
  logicals are exactly the Pauli logicals (`signedLogical_iff`), so the
  signed distance is the Pauli distance for every sign assignment
  (`StabState.signedDistance_iff`, `StabState.sign_independence`). `n` is the
  length of `Q` and `w` reads the row vectors, which a sign does not change
  (`signedGen` keeps the vector).

The phase model is that of `StabilizerSort.lean`: `i ^ ph · X^x Z^z` with
`ph` read modulo `4`. Nothing here edits a definition of the CSS line.
-/

namespace CodeCalculus

open Symplectic

namespace StabilizerSigns

/-! ## The phase model as a group -/

/-- A phased Pauli operator on `n` qubits in normal form. -/
def PWF (n : Nat) (a : PhasedPauli) : Prop := a.ph < 4 ∧ a.vec.length = 2 * n

theorem pp_ext {a b : PhasedPauli} (h1 : a.ph = b.ph) (h2 : a.vec = b.vec) : a = b := by
  cases a
  cases b
  cases h1
  cases h2
  rfl

theorem pmul_ph (n : Nat) (a b : PhasedPauli) :
    (pmul n a b).ph = (a.ph + b.ph + 2 * dotPar (a.vec.drop n) (b.vec.take n)) % 4 := rfl

theorem pmul_vec (n : Nat) (a b : PhasedPauli) : (pmul n a b).vec = xorVec a.vec b.vec := rfl

theorem pmul_vec_length (n : Nat) (a b : PhasedPauli) (ha : a.vec.length = 2 * n)
    (hb : b.vec.length = 2 * n) : (pmul n a b).vec.length = 2 * n := by
  rw [pmul_vec, xorVec_length _ _ (by rw [ha, hb]), ha]

theorem pmul_wf (n : Nat) (a b : PhasedPauli) (ha : a.vec.length = 2 * n)
    (hb : b.vec.length = 2 * n) : PWF n (pmul n a b) :=
  ⟨Nat.mod_lt _ (by decide), pmul_vec_length n a b ha hb⟩

theorem signedGen_wf (n : Nat) (g : List Bool) (e : Bool) (hg : g.length = 2 * n) :
    PWF n (signedGen n g e) :=
  ⟨Nat.mod_lt _ (by decide), hg⟩

theorem pauliId_wf (n : Nat) : PWF n (pauliId n) :=
  ⟨(by decide : (0 : Nat) < 4), List.length_replicate ..⟩

/-- The symplectic form, split into its two halves. -/
theorem omega_split (n : Nat) (u v : List Bool) (hu : u.length = 2 * n)
    (hv : v.length = 2 * n) :
    dotPar u (swapHalves n v) = dotPar (u.take n) (v.drop n) + dotPar (u.drop n) (v.take n) := by
  have h := dotPar_append (u.take n) (v.drop n) (u.drop n) (v.take n)
    (by rw [length_take_half n u hu, length_drop_half n v hv])
  rw [List.take_append_drop] at h
  unfold swapHalves
  exact h

theorem dotPar_xorVec_left (u v w : List Bool) (h : u.length = v.length) :
    dotPar (xorVec u v) w % 2 = (dotPar u w + dotPar v w) % 2 := by
  rw [dotPar_comm _ w, dotPar_comm u w, dotPar_comm v w]
  exact dotPar_xorVec w u v h

theorem dotPar_replicate_false_left (v : List Bool) (m : Nat) :
    dotPar (List.replicate m false) v = 0 := by
  rw [dotPar_comm]
  exact dotPar_replicate_false v m

/-- Associativity of the product. -/
theorem pmul_assoc (n : Nat) (a b c : PhasedPauli) (ha : a.vec.length = 2 * n)
    (hb : b.vec.length = 2 * n) (hc : c.vec.length = 2 * n) :
    pmul n (pmul n a b) c = pmul n a (pmul n b c) := by
  apply pp_ext
  · rw [pmul_ph, pmul_ph, pmul_ph, pmul_ph, pmul_vec, pmul_vec,
      xorVec_drop n _ _ (by rw [ha, hb]), xorVec_take n _ _ (by rw [hb, hc])]
    have h1 := dotPar_xorVec_left (a.vec.drop n) (b.vec.drop n) (c.vec.take n)
      (by rw [length_drop_half n _ ha, length_drop_half n _ hb])
    have h2 := dotPar_xorVec (a.vec.drop n) (b.vec.take n) (c.vec.take n)
      (by rw [length_take_half n _ hb, length_take_half n _ hc])
    omega
  · rw [pmul_vec, pmul_vec, pmul_vec, pmul_vec]
    exact xorVec_assoc _ _ _ (by rw [ha, hb]) (by rw [hb, hc])

/-- Two operators commute exactly when their vectors are symplectically
    orthogonal. -/
theorem pmul_comm_iff (n : Nat) (a b : PhasedPauli) (ha : a.vec.length = 2 * n)
    (hb : b.vec.length = 2 * n) :
    pmul n a b = pmul n b a ↔ dotPar a.vec (swapHalves n b.vec) % 2 = 0 := by
  rw [omega_split n _ _ ha hb]
  have hc : dotPar (a.vec.take n) (b.vec.drop n) = dotPar (b.vec.drop n) (a.vec.take n) :=
    dotPar_comm _ _
  constructor
  · intro h
    have hph := congrArg PhasedPauli.ph h
    rw [pmul_ph, pmul_ph] at hph
    omega
  · intro h
    apply pp_ext
    · rw [pmul_ph, pmul_ph]
      omega
    · rw [pmul_vec, pmul_vec]
      exact xorVec_comm _ _

theorem pmul_id_left (n : Nat) (a : PhasedPauli) (ha : PWF n a) : pmul n (pauliId n) a = a := by
  apply pp_ext
  · rw [pmul_ph]
    show (0 + a.ph + 2 * dotPar ((List.replicate (2 * n) false).drop n) (a.vec.take n)) % 4 = a.ph
    rw [List.drop_replicate, dotPar_replicate_false_left]
    have := ha.1
    omega
  · rw [pmul_vec]
    exact xorVec_replicate_false_left _ _ ha.2

theorem pmul_id_right (n : Nat) (a : PhasedPauli) (ha : PWF n a) : pmul n a (pauliId n) = a := by
  apply pp_ext
  · rw [pmul_ph]
    show (a.ph + 0 + 2 * dotPar (a.vec.drop n) ((List.replicate (2 * n) false).take n)) % 4 = a.ph
    rw [List.take_replicate, dotPar_replicate_false]
    have := ha.1
    omega
  · rw [pmul_vec]
    show xorVec a.vec (List.replicate (2 * n) false) = a.vec
    rw [xorVec_comm]
    exact xorVec_replicate_false_left _ _ ha.2

/-- A signed Hermitian generator squares to the identity. -/
theorem signedGen_sq (n : Nat) (g : List Bool) (e : Bool) (hg : g.length = 2 * n) :
    pmul n (signedGen n g e) (signedGen n g e) = pauliId n := by
  have hc : dotPar (g.drop n) (g.take n) = dotPar (g.take n) (g.drop n) := dotPar_comm _ _
  have hs : (if e then 2 else 0) = 0 ∨ (if e then 2 else 0) = 2 := by cases e <;> first | exact Or.inl rfl | exact Or.inr rfl
  apply pp_ext
  · rw [pmul_ph]
    show ((dotPar (g.take n) (g.drop n) + (if e then 2 else 0)) % 4 +
        (dotPar (g.take n) (g.drop n) + (if e then 2 else 0)) % 4 +
        2 * dotPar (g.drop n) (g.take n)) % 4 = 0
    omega
  · rw [pmul_vec]
    show xorVec g g = List.replicate (2 * n) false
    rw [xorVec_self_eq, hg]

/-! ## Subset products -/

theorem subsetProduct_wf (n : Nat) :
    ∀ (gens : List (List Bool × Bool)) (cs : List Bool), (∀ g ∈ gens, g.1.length = 2 * n) →
      PWF n (subsetProduct n gens cs)
  | [], _, _ => pauliId_wf n
  | g :: gs, true :: cs, h =>
      pmul_wf n _ _ (h g (List.mem_cons_self ..))
        (subsetProduct_wf n gs cs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))).2
  | _ :: gs, false :: cs, h => subsetProduct_wf n gs cs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
  | _ :: _, [], _ => pauliId_wf n

/-- Multiplying a subset product by a generator on the left is again a subset
    product: the generator is commuted to its place and cancels when it is
    already taken. -/
theorem pmul_gen_subsetProduct (n : Nat) :
    ∀ (gens : List (List Bool × Bool)), (∀ g ∈ gens, g.1.length = 2 * n) →
      (∀ a ∈ gens, ∀ b ∈ gens, dotPar a.1 (swapHalves n b.1) % 2 = 0) →
      ∀ g ∈ gens, ∀ cs : List Bool, cs.length = gens.length →
        ∃ cs' : List Bool, cs'.length = gens.length ∧
          pmul n (signedGen n g.1 g.2) (subsetProduct n gens cs) = subsetProduct n gens cs'
  | [], _, _, g, hg, _, _ => absurd hg (List.not_mem_nil)
  | h :: hs, hlen, hcomm, g, hg, cs, hcs => by
      have hlen' : ∀ g ∈ hs, g.1.length = 2 * n := fun g' hg' => hlen g' (List.mem_cons_of_mem _ hg')
      have hcomm' : ∀ a ∈ hs, ∀ b ∈ hs, dotPar a.1 (swapHalves n b.1) % 2 = 0 :=
        fun a ha b hb => hcomm a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
      have hh : h.1.length = 2 * n := hlen h (List.mem_cons_self ..)
      have hgl : g.1.length = 2 * n := hlen g hg
      cases cs with
      | nil => exact absurd hcs.symm (Nat.succ_ne_zero _)
      | cons c cs =>
          have hcs' : cs.length = hs.length := Nat.succ.inj hcs
          have hR := subsetProduct_wf n hs cs hlen'
          rcases List.mem_cons.mp hg with rfl | hg'
          · cases c with
            | false => exact ⟨true :: cs, congrArg Nat.succ hcs', rfl⟩
            | true =>
                refine ⟨false :: cs, congrArg Nat.succ hcs', ?_⟩
                show pmul n (signedGen n g.1 g.2) (pmul n (signedGen n g.1 g.2) (subsetProduct n hs cs)) =
                  subsetProduct n hs cs
                rw [← pmul_assoc n _ _ _ hgl hgl hR.2, signedGen_sq n _ _ hgl, pmul_id_left n _ hR]
          · obtain ⟨cs'', hlen'', heq⟩ := pmul_gen_subsetProduct n hs hlen' hcomm' g hg' cs hcs'
            cases c with
            | false => exact ⟨false :: cs'', congrArg Nat.succ hlen'', heq⟩
            | true =>
                refine ⟨true :: cs'', congrArg Nat.succ hlen'', ?_⟩
                show pmul n (signedGen n g.1 g.2) (pmul n (signedGen n h.1 h.2) (subsetProduct n hs cs)) =
                  pmul n (signedGen n h.1 h.2) (subsetProduct n hs cs'')
                have hgh : pmul n (signedGen n g.1 g.2) (signedGen n h.1 h.2) =
                    pmul n (signedGen n h.1 h.2) (signedGen n g.1 g.2) :=
                  (pmul_comm_iff n _ _ hgl hh).mpr (hcomm g hg h (List.mem_cons_self ..))
                rw [← pmul_assoc n _ _ _ hgl hh hR.2, hgh, pmul_assoc n _ _ _ hh hgl hR.2, heq]

/-! ## The signed group -/

/-- The products of signed generators: the identity, and a generator times an
    element. Under pairwise commutation every element is its own inverse
    (`inGroup_sq`), so this is the group the signed generators generate. -/
inductive InGroup (n : Nat) (gens : List (List Bool × Bool)) : PhasedPauli → Prop where
  | one : InGroup n gens (pauliId n)
  | mul {g : List Bool × Bool} {P : PhasedPauli} :
      g ∈ gens → InGroup n gens P → InGroup n gens (pmul n (signedGen n g.1 g.2) P)

theorem inGroup_wf {n : Nat} {gens : List (List Bool × Bool)}
    (hlen : ∀ g ∈ gens, g.1.length = 2 * n) {P : PhasedPauli} (h : InGroup n gens P) :
    PWF n P := by
  induction h with
  | one => exact pauliId_wf n
  | mul hg _ ih => exact pmul_wf n _ _ (hlen _ hg) ih.2

/-- **Every element of the signed group is a subset product** of the
    generators in display order. -/
theorem inGroup_subsetProduct {n : Nat} {gens : List (List Bool × Bool)}
    (hlen : ∀ g ∈ gens, g.1.length = 2 * n)
    (hcomm : ∀ a ∈ gens, ∀ b ∈ gens, dotPar a.1 (swapHalves n b.1) % 2 = 0)
    {P : PhasedPauli} (h : InGroup n gens P) :
    ∃ cs : List Bool, cs.length = gens.length ∧ P = subsetProduct n gens cs := by
  induction h with
  | one =>
      refine ⟨List.replicate gens.length false, List.length_replicate .., ?_⟩
      exact (subsetProduct_none n gens _ (fun c hc => (List.mem_replicate.mp hc).2)).symm
  | mul hg _ ih =>
      obtain ⟨cs, hcs, rfl⟩ := ih
      obtain ⟨cs', hcs', heq⟩ := pmul_gen_subsetProduct n gens hlen hcomm _ hg cs hcs
      exact ⟨cs', hcs', heq⟩

theorem subsetProduct_inGroup_aux (n : Nat) (gens : List (List Bool × Bool)) :
    ∀ (hs : List (List Bool × Bool)), (∀ g ∈ hs, g ∈ gens) → ∀ cs : List Bool,
      InGroup n gens (subsetProduct n hs cs)
  | [], _, _ => InGroup.one
  | g :: gs, h, true :: cs =>
      InGroup.mul (h g (List.mem_cons_self ..))
        (subsetProduct_inGroup_aux n gens gs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) cs)
  | _ :: gs, h, false :: cs =>
      subsetProduct_inGroup_aux n gens gs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) cs
  | _ :: _, _, [] => InGroup.one

/-- Every subset product is an element of the signed group. -/
theorem subsetProduct_inGroup (n : Nat) (gens : List (List Bool × Bool)) (cs : List Bool) :
    InGroup n gens (subsetProduct n gens cs) :=
  subsetProduct_inGroup_aux n gens gens (fun _ h => h) cs

/-- The group is closed under products. -/
theorem inGroup_mul {n : Nat} {gens : List (List Bool × Bool)}
    (hlen : ∀ g ∈ gens, g.1.length = 2 * n) {P R : PhasedPauli}
    (hP : InGroup n gens P) (hR : InGroup n gens R) : InGroup n gens (pmul n P R) := by
  induction hP with
  | one => rw [pmul_id_left n R (inGroup_wf hlen hR)]; exact hR
  | mul hg hP' ih =>
      rw [pmul_assoc n _ _ _ (hlen _ hg) (inGroup_wf hlen hP').2 (inGroup_wf hlen hR).2]
      exact InGroup.mul hg ih

/-- The vector of a group element is in the span of the generators' vectors. -/
theorem inGroup_vec_inSpan {n : Nat} {gens : List (List Bool × Bool)}
    (hlen : ∀ g ∈ gens, g.1.length = 2 * n)
    (hcomm : ∀ a ∈ gens, ∀ b ∈ gens, dotPar a.1 (swapHalves n b.1) % 2 = 0)
    {P : PhasedPauli} (h : InGroup n gens P) : InSpan (2 * n) (gens.map Prod.fst) P.vec := by
  obtain ⟨cs, hcs, rfl⟩ := inGroup_subsetProduct hlen hcomm h
  exact ⟨cs, by rw [List.length_map, hcs], (subsetProduct_vec n gens cs).symm⟩

/-- A generator commutes with every element of the group. -/
theorem gen_comm_inGroup {n : Nat} {gens : List (List Bool × Bool)}
    (hlen : ∀ g ∈ gens, g.1.length = 2 * n)
    (hcomm : ∀ a ∈ gens, ∀ b ∈ gens, dotPar a.1 (swapHalves n b.1) % 2 = 0)
    {g : List Bool × Bool} (hg : g ∈ gens) {P : PhasedPauli} (hP : InGroup n gens P) :
    pmul n (signedGen n g.1 g.2) P = pmul n P (signedGen n g.1 g.2) := by
  have hwf := inGroup_wf hlen hP
  apply (pmul_comm_iff n _ _ (hlen g hg) hwf.2).mpr
  obtain ⟨cs, hcs, hv⟩ := inGroup_vec_inSpan hlen hcomm hP
  have hgl := hlen g hg
  have hsl : ∀ u ∈ gens.map Prod.fst, u.length = 2 * n := by
    intro u hu
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hu
    exact hlen g' hg'
  show dotPar g.1 (swapHalves n P.vec) % 2 = 0
  rw [← hv, swapHalves_combineRows n _ cs hsl]
  apply dotPar_combineRows_even (2 * n) g.1 _ cs
  · intro u hu
    obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
    exact length_swapHalves n u' (hsl u' hu')
  · intro u hu
    obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hu'
    exact hcomm g hg g' hg'

/-- Every element of the group is its own inverse. -/
theorem inGroup_sq {n : Nat} {gens : List (List Bool × Bool)}
    (hlen : ∀ g ∈ gens, g.1.length = 2 * n)
    (hcomm : ∀ a ∈ gens, ∀ b ∈ gens, dotPar a.1 (swapHalves n b.1) % 2 = 0)
    {P : PhasedPauli} (h : InGroup n gens P) : pmul n P P = pauliId n := by
  induction h with
  | one => exact pmul_id_left n _ (pauliId_wf n)
  | @mul g P' hg hP' ih =>
      have hgl := hlen g hg
      have hw := (inGroup_wf hlen hP').2
      rw [pmul_assoc n _ _ _ hgl hw (pmul_vec_length n _ _ hgl hw),
        ← pmul_assoc n P' _ _ hw hgl hw, ← gen_comm_inGroup hlen hcomm hg hP',
        pmul_assoc n _ _ _ hgl hw hw, ih, pmul_id_right n _ (signedGen_wf n _ _ hgl),
        signedGen_sq n _ _ hgl]

/-- **Sign consistency, §(8)(a).** With independent generator vectors, no
    element of the signed group is `-I`, for every choice of signs. -/
theorem inGroup_ne_minusI {n : Nat} {gens : List (List Bool × Bool)}
    (hlen : ∀ g ∈ gens, g.1.length = 2 * n)
    (hcomm : ∀ a ∈ gens, ∀ b ∈ gens, dotPar a.1 (swapHalves n b.1) % 2 = 0)
    (hind : VecIndep (2 * n) (gens.map Prod.fst)) {P : PhasedPauli} (h : InGroup n gens P) :
    P ≠ pauliMinusId n := by
  obtain ⟨cs, hcs, rfl⟩ := inGroup_subsetProduct hlen hcomm h
  exact subsetProduct_ne_minusI n gens hind cs hcs

/-! ## The dual vectors: the syndrome map is onto -/

/-- The unit vector of length `N` at position `j`. -/
def unitVec : Nat → Nat → List Bool
  | 0, _ => []
  | N + 1, 0 => true :: List.replicate N false
  | N + 1, j + 1 => false :: unitVec N j

theorem unitVec_length : ∀ (N j : Nat), (unitVec N j).length = N
  | 0, _ => rfl
  | N + 1, 0 => congrArg Nat.succ (List.length_replicate ..)
  | N + 1, j + 1 => congrArg Nat.succ (unitVec_length N j)

theorem dotPar_unitVec : ∀ (N j : Nat) (h : List Bool), h.length = N → j < N →
    dotPar (unitVec N j) h = (h.getD j false).toNat
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | N + 1, 0, [], hl, _ => absurd hl.symm (Nat.succ_ne_zero _)
  | N + 1, 0, b :: h, _, _ => by
      show (if true && b then 1 else 0) + dotPar (List.replicate N false) h = b.toNat
      rw [dotPar_replicate_false_left]
      cases b <;> rfl
  | N + 1, j + 1, [], hl, _ => absurd hl.symm (Nat.succ_ne_zero _)
  | N + 1, j + 1, b :: h, hl, hj => by
      show (if false && b then 1 else 0) + dotPar (unitVec N j) h = ((b :: h).getD (j + 1) false).toNat
      rw [dotPar_unitVec N j h (Nat.succ.inj hl) (by omega)]
      exact Nat.zero_add _

/-- A list that is not all `false` has a `true` entry. -/
theorem exists_true_of_ne_replicate : ∀ (g : List Bool),
    g ≠ List.replicate g.length false → ∃ j, j < g.length ∧ g.getD j false = true
  | [], h => absurd rfl h
  | true :: _, _ => ⟨0, Nat.succ_pos _, rfl⟩
  | false :: g, h => by
      have h' : g ≠ List.replicate g.length false := by
        intro heq
        apply h
        rw [List.length_cons, List.replicate_succ, ← heq]
      obtain ⟨j, hj, hv⟩ := exists_true_of_ne_replicate g h'
      exact ⟨j + 1, Nat.succ_lt_succ hj, hv⟩

/-- `v` when `b`, zero otherwise. -/
def selVec (N : Nat) (b : Bool) (v : List Bool) : List Bool :=
  if b then v else List.replicate N false

theorem selVec_length (N : Nat) (b : Bool) (v : List Bool) (hv : v.length = N) :
    (selVec N b v).length = N := by
  cases b
  · exact List.length_replicate ..
  · exact hv

theorem xorVec_selVec (N : Nat) (a b : Bool) (v : List Bool) (hv : v.length = N) :
    xorVec (selVec N a v) (selVec N b v) = selVec N (a ^^ b) v := by
  cases a <;> cases b
  · exact xorVec_replicate_false_left N _ (List.length_replicate ..)
  · exact xorVec_replicate_false_left N _ hv
  · show xorVec v (List.replicate N false) = v
    rw [xorVec_comm]
    exact xorVec_replicate_false_left N _ hv
  · show xorVec v v = List.replicate N false
    rw [xorVec_self_eq, hv]

theorem xorVec_selVec_false (N : Nat) (u v : List Bool) (hu : u.length = N) :
    xorVec u (selVec N false v) = u := by
  show xorVec u (List.replicate N false) = u
  rw [xorVec_comm]
  exact xorVec_replicate_false_left N _ hu

/-- Interchange of four summands. -/
theorem xorVec_interchange (N : Nat) (a b c d : List Bool) (ha : a.length = N)
    (hb : b.length = N) (hc : c.length = N) (hd : d.length = N) :
    xorVec (xorVec a b) (xorVec c d) = xorVec (xorVec a c) (xorVec b d) := by
  have hbd : (xorVec b d).length = N := by rw [xorVec_length _ _ (by rw [hb, hd]), hb]
  have hcd : (xorVec c d).length = N := by rw [xorVec_length _ _ (by rw [hc, hd]), hc]
  rw [xorVec_assoc _ _ _ (by rw [ha, hb]) (by rw [hb, hcd]),
    ← xorVec_assoc b c d (by rw [hb, hc]) (by rw [hc, hd]), xorVec_comm b c,
    xorVec_assoc c b d (by rw [hc, hb]) (by rw [hb, hd]),
    ← xorVec_assoc a c _ (by rw [ha, hc]) (by rw [hc, hbd])]

/-- The elimination step on the pivot `(g, j)`. -/
def elimVec (j : Nat) (g h : List Bool) : List Bool := if h.getD j false then xorVec h g else h

/-- The parity of the selected pivot entries. -/
def selPar (j : Nat) : List (List Bool) → List Bool → Bool
  | [], _ => false
  | h :: hs, true :: cs => (h.getD j false) ^^ selPar j hs cs
  | _ :: hs, false :: cs => selPar j hs cs
  | _ :: _, [] => false

theorem elimVec_eq (N j : Nat) (g h : List Bool) (_hg : g.length = N) (hh : h.length = N) :
    elimVec j g h = xorVec h (selVec N (h.getD j false) g) := by
  unfold elimVec selVec
  cases h.getD j false
  · show h = xorVec h (List.replicate N false)
    exact (xorVec_selVec_false N h g hh).symm
  · rfl

theorem combineRows_elim (N j : Nat) (g : List Bool) (hg : g.length = N) :
    ∀ (hs : List (List Bool)) (cs : List Bool), (∀ h ∈ hs, h.length = N) →
      combineRows N (hs.map (elimVec j g)) cs =
        xorVec (combineRows N hs cs) (selVec N (selPar j hs cs) g)
  | [], cs, _ => by
      show List.replicate N false = xorVec (List.replicate N false) (List.replicate N false)
      rw [xorVec_self_eq, List.length_replicate]
  | h :: hs, true :: cs, hl => by
      have hh := hl h (List.mem_cons_self ..)
      have hl' : ∀ h ∈ hs, h.length = N := fun h' hh' => hl h' (List.mem_cons_of_mem _ hh')
      show xorVec (elimVec j g h) (combineRows N (hs.map (elimVec j g)) cs) =
        xorVec (xorVec h (combineRows N hs cs)) (selVec N ((h.getD j false) ^^ selPar j hs cs) g)
      rw [combineRows_elim N j g hg hs cs hl', elimVec_eq N j g h hg hh,
        ← xorVec_selVec N _ _ g hg,
        xorVec_interchange N _ _ _ _ hh (selVec_length N _ g hg) (combineRows_length N hs cs hl')
          (selVec_length N _ g hg)]
  | _ :: hs, false :: cs, hl =>
      combineRows_elim N j g hg hs cs (fun h' hh' => hl h' (List.mem_cons_of_mem _ hh'))
  | _ :: _, [], _ => by
      show List.replicate N false = xorVec (List.replicate N false) (List.replicate N false)
      rw [xorVec_self_eq, List.length_replicate]

theorem eq_of_xorVec_eq_zero (N : Nat) (u v : List Bool) (hu : u.length = N) (hv : v.length = N)
    (h : xorVec u v = List.replicate N false) : u = v := by
  have h1 : xorVec (xorVec u v) v = u := by
    rw [xorVec_assoc _ _ _ (by rw [hu, hv]) rfl, xorVec_self_eq, hv, xorVec_comm]
    exact xorVec_replicate_false_left N _ hu
  rw [h, xorVec_replicate_false_left N _ hv] at h1
  exact h1.symm

/-- Elimination keeps the remaining vectors independent. -/
theorem vecIndep_elim (N j : Nat) (g : List Bool) (hs : List (List Bool)) (hg : g.length = N)
    (hl : ∀ h ∈ hs, h.length = N) (hind : VecIndep N (g :: hs)) :
    VecIndep N (hs.map (elimVec j g)) := by
  intro cs hcs hzero
  rw [List.length_map] at hcs
  rw [combineRows_elim N j g hg hs cs hl] at hzero
  have heq := eq_of_xorVec_eq_zero N _ _ (combineRows_length N hs cs hl)
    (selVec_length N _ g hg) hzero
  have hall := hind (selPar j hs cs :: cs) (congrArg Nat.succ hcs) (by
    cases hp : selPar j hs cs
    · show combineRows N hs cs = List.replicate N false
      rw [heq, hp]
      rfl
    · show xorVec g (combineRows N hs cs) = List.replicate N false
      rw [heq, hp]
      show xorVec g g = List.replicate N false
      rw [xorVec_self_eq, hg])
  intro c hc
  exact hall c (List.mem_cons_of_mem _ hc)

/-- Two lists related entrywise. -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Forall2 R [] []
  | cons {a : α} {b : β} {l : List α} {m : List β} : R a b → Forall2 R l m → Forall2 R (a :: l) (b :: m)

theorem forall₂_map_zipWith {α β γ δ : Type} (R : γ → δ → Prop) (e : α → γ) (f : α → β → δ) :
    ∀ (l : List α) (m : List β), l.length = m.length →
      Forall2 R (l.map e) (List.zipWith f l m) → Forall2 (fun a b => R (e a) (f a b)) l m
  | [], [], _, _ => Forall2.nil
  | [], _ :: _, h, _ => absurd h (fun e => Nat.succ_ne_zero _ e.symm)
  | _ :: _, [], h, _ => absurd h (Nat.succ_ne_zero _)
  | a :: l, b :: m, h, hf => by
      cases hf with
      | cons hr ht =>
          exact Forall2.cons hr (forall₂_map_zipWith R e f l m (Nat.succ.inj h) ht)

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} {P : α → Prop} :
    ∀ {l : List α} {m : List β}, Forall2 R l m → (∀ a ∈ l, P a) →
      (∀ a b, P a → R a b → S a b) → Forall2 S l m
  | [], [], _, _, _ => Forall2.nil
  | _ :: _, _ :: _, Forall2.cons hr ht, hP, hS =>
      Forall2.cons (hS _ _ (hP _ (List.mem_cons_self ..)) hr)
        (forall₂_imp_mem ht (fun a ha => hP a (List.mem_cons_of_mem _ ha)) hS)

/-- **The syndrome map of independent vectors is onto.** For independent
    vectors `gs` of length `N` and any targets `ts`, some vector `p` of
    length `N` has `p · g_i ≡ t_i (mod 2)` for every `i`. -/
theorem exists_dual_aux (N : Nat) :
    ∀ (m : Nat) (gs : List (List Bool)) (ts : List Bool), gs.length = m →
      (∀ g ∈ gs, g.length = N) → VecIndep N gs → ts.length = gs.length →
      ∃ p : List Bool, p.length = N ∧ Forall2 (fun g t => dotPar p g % 2 = t.toNat) gs ts
  | _, [], ts, _, _, _, hts => by
      cases ts with
      | nil => exact ⟨List.replicate N false, List.length_replicate .., Forall2.nil⟩
      | cons _ _ => exact absurd hts (Nat.succ_ne_zero _)
  | 0, _ :: _, _, hm, _, _, _ => absurd hm (Nat.succ_ne_zero _)
  | m + 1, g :: hs, ts, hm, hl, hind, hts => by
      cases ts with
      | nil => exact absurd hts.symm (Nat.succ_ne_zero _)
      | cons t ts =>
          have hg : g.length = N := hl g (List.mem_cons_self ..)
          have hl' : ∀ h ∈ hs, h.length = N := fun h' hh' => hl h' (List.mem_cons_of_mem _ hh')
          have hts' : ts.length = hs.length := Nat.succ.inj hts
          -- a pivot coordinate of `g`
          have hne : g ≠ List.replicate g.length false := by
            intro heq
            have := hind (true :: List.replicate hs.length false) (congrArg Nat.succ (List.length_replicate ..)) (by
              show xorVec g (combineRows N hs (List.replicate hs.length false)) = _
              rw [combineRows_all_false N hs _ (fun c hc => (List.mem_replicate.mp hc).2),
                xorVec_comm, xorVec_replicate_false_left N g hg]
              rw [hg] at heq
              exact heq)
            exact absurd (this true (List.mem_cons_self ..)) (by decide)
          obtain ⟨j, hj, hgj⟩ := exists_true_of_ne_replicate g hne
          rw [hg] at hj
          -- eliminate the pivot from the other vectors and recurse
          have hel : ∀ h ∈ hs.map (elimVec j g), h.length = N := by
            intro h hh
            obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hh
            rw [elimVec_eq N j g h' hg (hl' h' hh'),
              xorVec_length _ _ (by rw [hl' h' hh', selVec_length N _ g hg])]
            exact hl' h' hh'
          obtain ⟨p', hp'l, hp'⟩ := exists_dual_aux N m (hs.map (elimVec j g))
            (List.zipWith (fun h th => th ^^ (h.getD j false && t)) hs ts)
            (by rw [List.length_map]; exact Nat.succ.inj hm) hel
            (vecIndep_elim N j g hs hg hl' hind) (by rw [List.length_zipWith, List.length_map, hts', Nat.min_self])
          have hR := forall₂_map_zipWith _ _ (fun h th => th ^^ (h.getD j false && t)) hs ts
            hts'.symm hp'
          -- correct the pivot coordinate
          obtain ⟨c, hcdef⟩ : ∃ c : Bool, c = decide (dotPar p' g % 2 ≠ t.toNat) := ⟨_, rfl⟩
          obtain ⟨p, hpdef⟩ : ∃ p : List Bool, p = xorVec p' (selVec N c (unitVec N j)) :=
            ⟨_, rfl⟩
          have hu : (unitVec N j).length = N := unitVec_length N j
          have hpl : p.length = N := by
            rw [hpdef, xorVec_length _ _ (by rw [hp'l, selVec_length N _ _ hu]), hp'l]
          have hsel : ∀ h : List Bool, h.length = N →
              dotPar (selVec N c (unitVec N j)) h = (c && h.getD j false).toNat := by
            intro h hh
            cases c
            · show dotPar (List.replicate N false) h = 0
              exact dotPar_replicate_false_left h N
            · exact dotPar_unitVec N j h hh hj
          have hpdot : ∀ h : List Bool, h.length = N →
              dotPar p h % 2 = (dotPar p' h + (c && h.getD j false).toNat) % 2 := by
            intro h hh
            rw [hpdef, ← hsel h hh]
            exact dotPar_xorVec_left _ _ _ (by rw [hp'l, selVec_length N _ _ hu])
          have hxor : ∀ a b : Bool, (a ^^ b).toNat = (a.toNat + b.toNat) % 2 := by decide
          have ht : t.toNat < 2 := by cases t <;> decide
          refine ⟨p, hpl, Forall2.cons ?_ ?_⟩
          · rw [hpdot g hg, hgj, Bool.and_true]
            cases c
            · have : dotPar p' g % 2 = t.toNat := Decidable.of_not_not (of_decide_eq_false hcdef.symm)
              show (dotPar p' g + 0) % 2 = t.toNat
              omega
            · have : dotPar p' g % 2 ≠ t.toNat := of_decide_eq_true hcdef.symm
              show (dotPar p' g + 1) % 2 = t.toNat
              omega
          · apply forall₂_imp_mem hR hl'
            intro h th hh hrel
            have hrel' : dotPar p' (elimVec j g h) % 2 = (th ^^ (h.getD j false && t)).toNat :=
              hrel
            rw [hpdot h hh]
            have hth : th.toNat < 2 := by cases th <;> decide
            unfold elimVec at hrel'
            cases hb : h.getD j false
            · rw [hb, if_neg Bool.false_ne_true, Bool.false_and, Bool.xor_false] at hrel'
              rw [Bool.and_false]
              show (dotPar p' h + 0) % 2 = th.toNat
              omega
            · rw [hb, if_pos rfl, Bool.true_and, hxor,
                dotPar_xorVec p' h g (by rw [hh, hg])] at hrel'
              rw [Bool.and_true]
              cases c
              · have : dotPar p' g % 2 = t.toNat := Decidable.of_not_not (of_decide_eq_false hcdef.symm)
                show (dotPar p' h + 0) % 2 = th.toNat
                omega
              · have : dotPar p' g % 2 ≠ t.toNat := of_decide_eq_true hcdef.symm
                show (dotPar p' h + 1) % 2 = th.toNat
                omega

theorem exists_dual (N : Nat) (gs : List (List Bool)) (ts : List Bool)
    (hl : ∀ g ∈ gs, g.length = N) (hind : VecIndep N gs) (hts : ts.length = gs.length) :
    ∃ p : List Bool, p.length = N ∧ Forall2 (fun g t => dotPar p g % 2 = t.toNat) gs ts :=
  exists_dual_aux N gs.length gs ts rfl hl hind hts

/-! ## Conjugacy between sign assignments (§(8)(b)) -/

/-- A Pauli operator `p` (phase `0`) with `ω(p, g) ≡ [e ≠ e']` conjugates the
    generator with sign `e` to the generator with sign `e'`. -/
theorem conj_signedGen (n : Nat) (v g : List Bool) (e e' : Bool) (hv : v.length = 2 * n)
    (hg : g.length = 2 * n) (hw : dotPar v (swapHalves n g) % 2 = (e != e').toNat) :
    pmul n ⟨0, v⟩ (signedGen n g e) = pmul n (signedGen n g e') ⟨0, v⟩ := by
  rw [omega_split n v g hv hg] at hw
  have hc : dotPar (v.take n) (g.drop n) = dotPar (g.drop n) (v.take n) := dotPar_comm _ _
  have hb : ∀ a b : Bool,
      (a != b).toNat = ((if a then 2 else 0) + (if b then 2 else 0)) / 2 % 2 := by
    decide
  have hs : ∀ a : Bool, (if a then 2 else 0) = 0 ∨ (if a then 2 else 0) = 2 := by
    intro a; cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
  have h1 := hs e
  have h2 := hs e'
  rw [hb] at hw
  apply pp_ext
  · rw [pmul_ph, pmul_ph]
    show (0 + (dotPar (g.take n) (g.drop n) + (if e then 2 else 0)) % 4 +
        2 * dotPar (v.drop n) (g.take n)) % 4 =
      ((dotPar (g.take n) (g.drop n) + (if e' then 2 else 0)) % 4 + 0 +
        2 * dotPar (g.drop n) (v.take n)) % 4
    omega
  · rw [pmul_vec, pmul_vec]
    exact xorVec_comm _ _

theorem conj_subsetProduct (n : Nat) (v : List Bool) (hv : v.length = 2 * n) :
    ∀ (gs : List (List Bool)) (ε ε' : List Bool), (∀ g ∈ gs, g.length = 2 * n) →
      Forall2 (fun g t => dotPar v (swapHalves n g) % 2 = t.toNat) gs
        (List.zipWith (· != ·) ε ε') →
      ∀ cs : List Bool,
        pmul n ⟨0, v⟩ (subsetProduct n (gs.zip ε) cs) =
          pmul n (subsetProduct n (gs.zip ε') cs) ⟨0, v⟩
  | [], ε, ε', _, _, cs => by
      have hv0 : PWF n ⟨0, v⟩ := ⟨Nat.zero_lt_succ 3, hv⟩
      show pmul n ⟨0, v⟩ (pauliId n) = pmul n (pauliId n) ⟨0, v⟩
      rw [pmul_id_right n _ hv0, pmul_id_left n _ hv0]
  | _ :: _, [], _, _, hF, _ => by cases hF
  | _ :: _, _ :: _, [], _, hF, _ => by cases hF
  | g :: gs, e :: ε, e' :: ε', hl, hF, cs => by
      have hv0 : PWF n ⟨0, v⟩ := ⟨Nat.zero_lt_succ 3, hv⟩
      have hg : g.length = 2 * n := hl g (List.mem_cons_self ..)
      have hl' : ∀ g ∈ gs, g.length = 2 * n := fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
      have hlz : ∀ (δ : List Bool), ∀ x ∈ gs.zip δ, x.1.length = 2 * n :=
        fun δ x hx => hl' x.1 (List.of_mem_zip hx).1
      cases hF with
      | cons hr ht =>
          cases cs with
          | nil =>
              show pmul n ⟨0, v⟩ (pauliId n) = pmul n (pauliId n) ⟨0, v⟩
              rw [pmul_id_right n _ hv0, pmul_id_left n _ hv0]
          | cons c cs =>
              have ih := conj_subsetProduct n v hv gs ε ε' hl' ht cs
              cases c with
              | false => exact ih
              | true =>
                  show pmul n ⟨0, v⟩ (pmul n (signedGen n g e) (subsetProduct n (gs.zip ε) cs)) =
                    pmul n (pmul n (signedGen n g e') (subsetProduct n (gs.zip ε') cs)) ⟨0, v⟩
                  have hR := (subsetProduct_wf n (gs.zip ε) cs (hlz ε)).2
                  have hR' := (subsetProduct_wf n (gs.zip ε') cs (hlz ε')).2
                  rw [← pmul_assoc n _ _ _ hv hg hR, conj_signedGen n v g e e' hv hg hr,
                    pmul_assoc n _ _ _ hg hv hR, ih, ← pmul_assoc n _ _ _ hg hR' hv]

/-- **Conjugacy between sign assignments.** For independent row vectors and
    any two sign assignments, one Pauli operator `p` satisfies
    `p · P_ε(cs) = P_ε'(cs) · p` for every subset product. -/
theorem signs_conjugate (n : Nat) (gs : List (List Bool)) (hl : ∀ g ∈ gs, g.length = 2 * n)
    (hind : VecIndep (2 * n) gs) (ε ε' : List Bool) (hε : ε.length = gs.length)
    (hε' : ε'.length = gs.length) :
    ∃ p : PhasedPauli, PWF n p ∧ ∀ cs : List Bool,
      pmul n p (subsetProduct n (gs.zip ε) cs) = pmul n (subsetProduct n (gs.zip ε') cs) p := by
  have hls : ∀ g ∈ gs.map (swapHalves n), g.length = 2 * n := by
    intro u hu
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
    exact length_swapHalves n g (hl g hg)
  have hinds : VecIndep (2 * n) (gs.map (swapHalves n)) := by
    intro cs hcs hzero
    apply hind cs (by rw [hcs, List.length_map])
    rw [← swapHalves_combineRows n gs cs hl] at hzero
    have h2 := congrArg (swapHalves n) hzero
    rw [swapHalves_swapHalves n _ (combineRows_length _ gs cs hl),
      swapHalves_replicate_false] at h2
    exact h2
  obtain ⟨v, hv, hF⟩ := exists_dual (2 * n) (gs.map (swapHalves n))
    (List.zipWith (· != ·) ε ε') hls hinds (by rw [List.length_zipWith, List.length_map, hε, hε', Nat.min_self])
  have key : ∀ (l : List (List Bool)) (m : List Bool),
      Forall2 (fun g t => dotPar v g % 2 = t.toNat) (l.map (swapHalves n)) m →
      Forall2 (fun g t => dotPar v (swapHalves n g) % 2 = t.toNat) l m := by
    intro l
    induction l with
    | nil => intro m h; cases h; exact Forall2.nil
    | cons a l ih => intro m h; cases h with | cons hr ht => exact Forall2.cons hr (ih _ ht)
  exact ⟨⟨0, v⟩, ⟨Nat.zero_lt_succ 3, hv⟩, conj_subsetProduct n v hv gs ε ε' hl (key gs _ hF)⟩

/-- Every element of one signed group is conjugate, by one fixed Pauli
    operator, to an element of the other. -/
theorem inGroup_conjugate (n : Nat) (gs : List (List Bool)) (hl : ∀ g ∈ gs, g.length = 2 * n)
    (hcomm : ∀ a ∈ gs, ∀ b ∈ gs, dotPar a (swapHalves n b) % 2 = 0)
    (hind : VecIndep (2 * n) gs) (ε ε' : List Bool) (hε : ε.length = gs.length)
    (hε' : ε'.length = gs.length) :
    ∃ p : PhasedPauli, PWF n p ∧ ∀ P, InGroup n (gs.zip ε) P →
      ∃ P', InGroup n (gs.zip ε') P' ∧ pmul n p P = pmul n P' p := by
  obtain ⟨p, hp, hconj⟩ := signs_conjugate n gs hl hind ε ε' hε hε'
  have hlz : ∀ x ∈ gs.zip ε, x.1.length = 2 * n := fun x hx => hl x.1 (List.of_mem_zip hx).1
  have hcz : ∀ a ∈ gs.zip ε, ∀ b ∈ gs.zip ε, dotPar a.1 (swapHalves n b.1) % 2 = 0 :=
    fun a ha b hb => hcomm a.1 (List.of_mem_zip ha).1 b.1 (List.of_mem_zip hb).1
  refine ⟨p, hp, ?_⟩
  intro P hP
  obtain ⟨cs, _, rfl⟩ := inGroup_subsetProduct hlz hcz hP
  exact ⟨_, subsetProduct_inGroup n _ cs, hconj cs⟩

/-! ## Sign independence of the properties (§(8)(c)) -/

theorem map_fst_zip_eq {α β : Type} (l : List α) (m : List β) (h : m.length = l.length) :
    (l.zip m).map Prod.fst = l :=
  List.map_fst_zip (by rw [h]; exact Nat.le_refl _)

/-- The vectors of the elements of the signed group are exactly the span of
    the rows, whatever the signs: so `k` does not depend on the signs. -/
theorem inGroup_vec_iff (n : Nat) (gs : List (List Bool)) (hl : ∀ g ∈ gs, g.length = 2 * n)
    (hcomm : ∀ a ∈ gs, ∀ b ∈ gs, dotPar a (swapHalves n b) % 2 = 0)
    (ε : List Bool) (hε : ε.length = gs.length) (v : List Bool) :
    (∃ P, InGroup n (gs.zip ε) P ∧ P.vec = v) ↔ InSpan (2 * n) gs v := by
  have hlz : ∀ x ∈ gs.zip ε, x.1.length = 2 * n := fun x hx => hl x.1 (List.of_mem_zip hx).1
  have hcz : ∀ a ∈ gs.zip ε, ∀ b ∈ gs.zip ε, dotPar a.1 (swapHalves n b.1) % 2 = 0 :=
    fun a ha b hb => hcomm a.1 (List.of_mem_zip ha).1 b.1 (List.of_mem_zip hb).1
  have hfst := map_fst_zip_eq gs ε hε
  constructor
  · rintro ⟨P, hP, rfl⟩
    have h := inGroup_vec_inSpan hlz hcz hP
    rw [hfst] at h
    exact h
  · rintro ⟨cs, hcs, rfl⟩
    refine ⟨subsetProduct n (gs.zip ε) cs, subsetProduct_inGroup n _ cs, ?_⟩
    rw [subsetProduct_vec, hfst]

theorem mem_zip_of_mem {α β : Type} : ∀ (l : List α) (m : List β), m.length = l.length →
    ∀ a ∈ l, ∃ b, (a, b) ∈ l.zip m
  | [], _, _, a, ha => absurd ha List.not_mem_nil
  | _ :: _, [], h, _, _ => absurd h (fun e => Nat.succ_ne_zero _ e.symm)
  | x :: l, y :: m, h, a, ha => by
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨y, List.mem_cons_self ..⟩
      · obtain ⟨b, hb⟩ := mem_zip_of_mem l m (Nat.succ.inj h) a ha'
        exact ⟨b, List.mem_cons_of_mem _ hb⟩

/-- A Pauli operator commutes with every element of the signed group exactly
    when its vector is symplectically orthogonal to every row: a condition
    that does not read the signs. -/
theorem commutes_inGroup_iff (n : Nat) (gs : List (List Bool)) (hl : ∀ g ∈ gs, g.length = 2 * n)
    (hcomm : ∀ a ∈ gs, ∀ b ∈ gs, dotPar a (swapHalves n b) % 2 = 0)
    (ε : List Bool) (hε : ε.length = gs.length) (q : PhasedPauli) (hq : q.vec.length = 2 * n) :
    (∀ P, InGroup n (gs.zip ε) P → pmul n q P = pmul n P q) ↔
      ∀ g ∈ gs, dotPar q.vec (swapHalves n g) % 2 = 0 := by
  have hlz : ∀ x ∈ gs.zip ε, x.1.length = 2 * n := fun x hx => hl x.1 (List.of_mem_zip hx).1
  constructor
  · intro h g hg
    obtain ⟨e, he⟩ := mem_zip_of_mem gs ε hε g hg
    have hin : InGroup n (gs.zip ε) (signedGen n g e) := by
      have := InGroup.mul (P := pauliId n) he InGroup.one
      rw [pmul_id_right n _ (signedGen_wf n g e (hl g hg))] at this
      exact this
    exact (pmul_comm_iff n q _ hq (hl g hg)).mp (h _ hin)
  · intro h P hP
    have hwf := inGroup_wf hlz hP
    apply (pmul_comm_iff n q P hq hwf.2).mpr
    obtain ⟨cs, _, hv⟩ := (inGroup_vec_iff n gs hl hcomm ε hε P.vec).mp ⟨P, hP, rfl⟩
    rw [← hv, swapHalves_combineRows n gs cs hl]
    apply dotPar_combineRows_even (2 * n) q.vec _ cs
    · intro u hu
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
      exact length_swapHalves n u' (hl u' hu')
    · intro u hu
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
      exact h u' hu'

/-- A logical of the signed group: a Pauli operator in normal form that
    commutes with every element and whose vector is not the vector of an
    element. -/
def SignedLogical (n : Nat) (gens : List (List Bool × Bool)) (q : PhasedPauli) : Prop :=
  PWF n q ∧ (∀ P, InGroup n gens P → pmul n q P = pmul n P q) ∧
    ¬ ∃ P, InGroup n gens P ∧ P.vec = q.vec

/-- The signed logicals are the Pauli logicals of the rows, whatever the signs. -/
theorem signedLogical_iff (n : Nat) (gs : List (List Bool)) (hl : ∀ g ∈ gs, g.length = 2 * n)
    (hcomm : ∀ a ∈ gs, ∀ b ∈ gs, dotPar a (swapHalves n b) % 2 = 0)
    (ε : List Bool) (hε : ε.length = gs.length) (q : PhasedPauli) (hq : q.ph < 4) :
    SignedLogical n (gs.zip ε) q ↔ PauliLogical n gs q.vec := by
  constructor
  · rintro ⟨hwf, hc, hnot⟩
    refine ⟨hwf.2, (commutes_inGroup_iff n gs hl hcomm ε hε q hwf.2).mp hc, ?_⟩
    intro hs
    exact hnot ((inGroup_vec_iff n gs hl hcomm ε hε q.vec).mpr hs)
  · rintro ⟨hlen, hc, hs⟩
    refine ⟨⟨hq, hlen⟩, (commutes_inGroup_iff n gs hl hcomm ε hε q hlen).mpr hc, ?_⟩
    intro hex
    exact hs ((inGroup_vec_iff n gs hl hcomm ε hε q.vec).mp hex)

/-- The distance of the signed group: the least Pauli weight of the vector of
    a signed logical. -/
def SignedDistance (n : Nat) (gens : List (List Bool × Bool)) (d : Nat) : Prop :=
  IsMinWeight (fun v => ∃ q, SignedLogical n gens q ∧ q.vec = v) (pauliWeight n) d

theorem signedDistance_iff (n : Nat) (gs : List (List Bool)) (hl : ∀ g ∈ gs, g.length = 2 * n)
    (hcomm : ∀ a ∈ gs, ∀ b ∈ gs, dotPar a (swapHalves n b) % 2 = 0)
    (ε : List Bool) (hε : ε.length = gs.length) (d : Nat) :
    SignedDistance n (gs.zip ε) d ↔ IsMinWeight (PauliLogical n gs) (pauliWeight n) d := by
  have hP : ∀ v, (∃ q, SignedLogical n (gs.zip ε) q ∧ q.vec = v) ↔ PauliLogical n gs v := by
    intro v
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (signedLogical_iff n gs hl hcomm ε hε q hq.1.1).mp hq
    · intro hv
      exact ⟨⟨0, v⟩, (signedLogical_iff n gs hl hcomm ε hε ⟨0, v⟩ (Nat.zero_lt_succ 3)).mpr hv, rfl⟩
  exact ⟨isMinWeight_congr hP, isMinWeight_congr (fun v => (hP v).symm)⟩

end StabilizerSigns

open StabilizerSigns

/-! ## At the level of a stabilizer-sort state -/

theorem StabState.vecs_comm (t : StabState) (h : t.J1) :
    ∀ a ∈ t.vecs, ∀ b ∈ t.vecs, dotPar a (swapHalves t.Q.length b) % 2 = 0 := by
  intro a ha b hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hb
  exact h r hr r' hr'

/-- **§(8)(a) at the state level.** For a J1, J2 display with repeat-free
    identifiers and every sign assignment, the signed group contains no `-I`:
    every sign assignment gives a stabilizer group. -/
theorem StabState.signedGroup_consistent (t : StabState) (hJ1 : t.J1) (hJ2 : t.J2)
    (hids : (t.rows.map PauliRow.id).Nodup) (signs : List Bool)
    (hs : signs.length = t.rows.length) {P : PhasedPauli}
    (hP : StabilizerSigns.InGroup t.Q.length (t.vecs.zip signs) P) : P ≠ pauliMinusId t.Q.length := by
  have hlen : t.vecs.length = t.rows.length := List.length_map ..
  have hfst := map_fst_zip_eq t.vecs signs (by rw [hs, hlen])
  apply inGroup_ne_minusI _ _ _ hP
  · exact fun x hx => t.length_vecs x.1 (List.of_mem_zip hx).1
  · exact fun a ha b hb => t.vecs_comm hJ1 a.1 (List.of_mem_zip ha).1 b.1 (List.of_mem_zip hb).1
  · rw [hfst]; exact t.vecIndep_of_J2 hids hJ2

/-- **§(8)(c) at the state level.** For every sign assignment, the signed
    distance is the Pauli distance of the signless state. -/
theorem StabState.signedDistance_iff (t : StabState) (hJ1 : t.J1) (signs : List Bool)
    (hs : signs.length = t.rows.length) (d : Nat) :
    SignedDistance t.Q.length (t.vecs.zip signs) d ↔ t.PauliDistance d :=
  StabilizerSigns.signedDistance_iff t.Q.length t.vecs t.length_vecs (t.vecs_comm hJ1) signs
    (by rw [hs]; exact (List.length_map ..).symm) d

/-- **Sign independence.** For a J1, J2 display with repeat-free identifiers
    and any two sign assignments `ε`, `ε'`: the two signed groups are conjugate
    by one Pauli operator; they have the same vector set (so the same `k`); a
    Pauli operator commutes with one exactly when it commutes with the other;
    they have the same logicals; and the same distance. `n` is `t.Q.length`
    and `w` reads the row vectors, which no sign changes. -/
theorem StabState.sign_independence (t : StabState) (hJ1 : t.J1) (hJ2 : t.J2)
    (hids : (t.rows.map PauliRow.id).Nodup) (ε ε' : List Bool)
    (hε : ε.length = t.rows.length) (hε' : ε'.length = t.rows.length) :
    (∃ p : PhasedPauli, PWF t.Q.length p ∧ ∀ P, StabilizerSigns.InGroup t.Q.length (t.vecs.zip ε) P →
      ∃ P', StabilizerSigns.InGroup t.Q.length (t.vecs.zip ε') P' ∧
        pmul t.Q.length p P = pmul t.Q.length P' p) ∧
    (∀ v, (∃ P, StabilizerSigns.InGroup t.Q.length (t.vecs.zip ε) P ∧ P.vec = v) ↔
      (∃ P, StabilizerSigns.InGroup t.Q.length (t.vecs.zip ε') P ∧ P.vec = v)) ∧
    (∀ q : PhasedPauli, q.vec.length = 2 * t.Q.length →
      ((∀ P, StabilizerSigns.InGroup t.Q.length (t.vecs.zip ε) P →
          pmul t.Q.length q P = pmul t.Q.length P q) ↔
        (∀ P, StabilizerSigns.InGroup t.Q.length (t.vecs.zip ε') P →
          pmul t.Q.length q P = pmul t.Q.length P q))) ∧
    (∀ q : PhasedPauli, q.ph < 4 →
      (SignedLogical t.Q.length (t.vecs.zip ε) q ↔ SignedLogical t.Q.length (t.vecs.zip ε') q)) ∧
    (∀ d, SignedDistance t.Q.length (t.vecs.zip ε) d ↔
      SignedDistance t.Q.length (t.vecs.zip ε') d) := by
  have hlen : t.rows.length = t.vecs.length := (List.length_map ..).symm
  have he : ε.length = t.vecs.length := by rw [hε, hlen]
  have he' : ε'.length = t.vecs.length := by rw [hε', hlen]
  have hl := t.length_vecs
  have hc := t.vecs_comm hJ1
  have hind := t.vecIndep_of_J2 hids hJ2
  refine ⟨inGroup_conjugate _ _ hl hc hind ε ε' he he', ?_, ?_, ?_, ?_⟩
  · intro v
    rw [inGroup_vec_iff _ _ hl hc ε he, inGroup_vec_iff _ _ hl hc ε' he']
  · intro q hq
    rw [commutes_inGroup_iff _ _ hl hc ε he q hq, commutes_inGroup_iff _ _ hl hc ε' he' q hq]
  · intro q hq
    rw [signedLogical_iff _ _ hl hc ε he q hq, signedLogical_iff _ _ hl hc ε' he' q hq]
  · intro d
    rw [StabilizerSigns.signedDistance_iff _ _ hl hc ε he,
      StabilizerSigns.signedDistance_iff _ _ hl hc ε' he']

end CodeCalculus
