import CodeCalculus.StabilizerSigns
import CodeCalculus.PauliModelConverse
import CodeCalculus.ConcatRetention

/-!
# The phase model of the stabilizer sort as Pauli operators

`StabilizerSort.lean` and `StabilizerSigns.lean` reason about the signless
stabilizer sort in a *phase model*: a `PhasedPauli` is a pair
`(ph, x ++ z)` read as `i ^ ph · X^x Z^z`, and `pmul` is the product rule
`X^{x₁} Z^{z₁} X^{x₂} Z^{z₂} = (-1)^{z₁ · x₂} X^{x₁ + x₂} Z^{z₁ + z₂}`
written out on the data. This module is the bridge from that phase model to
the finite operator model of `PauliModel.lean`
(`spec/OPERATIONAL_SEMANTICS.md` §4.93): states are functions `F₂ⁿ → R`,
over any ring of `Scalars` (a commutative ring with `i`, `i * i = -1`, and no
`2`-torsion), and a Pauli operator acts by a permutation with a phase.

What is proved (`spec/OPERATIONAL_SEMANTICS.md` §4.101.1):

* The reading `toPauli` sends the phase-model product to the operator product
  (`toPauli_pmul`), so the action is a homomorphism from the phase model
  (`act_pmul`), with the identity acting as the identity (`act_pauliId`) and
  `-I` as negation (`act_pauliMinusId`).
* The representation is faithful on normal forms when `1 ≠ 0`: two normal
  forms that act alike on every state are equal (`eq_of_act_eq`).
* Commutation in the phase model is commutation of operators: the operator
  commutation sign of `toPauli a`, `toPauli b` is the parity of
  `ω(a, b)` (`anticommutes_toPauli`).
* So the sign facts of `StabilizerSigns.lean` read on operators: for a
  well-formed state and every sign assignment, no element of the signed
  group acts as `-1` (`StabState.signedGroup_act_ne_neg`), and any two sign
  assignments are conjugate by one operator (`signs_conjugate_act`).

No phase map `ζ` and no exact-order hypothesis enters: those are data of the
gate rotations of §4.93, not of the Pauli group. The instance `R = ℂ`, which
identifies these operators with Pauli matrices on `ℂ^{2^n}`, is the hand step
of §4.93, Proposition 1. Nothing here edits a definition of either sort.
-/

namespace CodeCalculus.StabilizerPauliBridge

open Lean.Grind
open CodeCalculus CodeCalculus.Symplectic CodeCalculus.GateRows CodeCalculus.PauliModel
open CodeCalculus.StabilizerSigns

/-- The operator read off a phase-model element on `n` qubits:
    `i ^ ph · X^x Z^z` with `x` the first and `z` the second half. -/
def toPauli (n : Nat) (a : PhasedPauli) : Pauli := ⟨a.ph, a.vec.take n, a.vec.drop n⟩

theorem toPauli_len (n : Nat) (a : PhasedPauli) (h : a.vec.length = 2 * n) :
    Pauli.Len n (toPauli n a) :=
  ⟨length_take_half n a.vec h, length_drop_half n a.vec h⟩

/-- The phase-model product is the operator product. -/
theorem toPauli_pmul (n : Nat) (a b : PhasedPauli) (ha : a.vec.length = 2 * n)
    (hb : b.vec.length = 2 * n) :
    Pauli.Eqv (toPauli n (pmul n a b)) (Pauli.mul (toPauli n a) (toPauli n b)) := by
  have hab : a.vec.length = b.vec.length := by rw [ha, hb]
  refine ⟨?_, ?_, ?_⟩
  · show (a.ph + b.ph + 2 * dotPar (a.vec.drop n) (b.vec.take n)) % 4 % 4 =
      (a.ph + b.ph + 2 * dotPar (a.vec.drop n) (b.vec.take n)) % 4
    exact Nat.mod_mod _ _
  · exact xorVec_take n a.vec b.vec hab
  · exact xorVec_drop n a.vec b.vec hab

section Action

variable {R : Type} [CommRing R]

/-- The action is a homomorphism from the phase model. -/
theorem act_pmul (S : Scalars R) {n : Nat} {a b : PhasedPauli} (ha : a.vec.length = 2 * n)
    (hb : b.vec.length = 2 * n) (ψ : Vec R n) :
    act S (toPauli n (pmul n a b)) ψ = act S (toPauli n a) (act S (toPauli n b) ψ) := by
  rw [act_congr S (toPauli_pmul n a b ha hb), act_mul S (toPauli_len n a ha) (toPauli_len n b hb)]

theorem toPauli_pauliId (n : Nat) : toPauli n (pauliId n) = Pauli.one n := by
  show (⟨0, (List.replicate (2 * n) false).take n, (List.replicate (2 * n) false).drop n⟩ : Pauli) =
    ⟨0, List.replicate n false, List.replicate n false⟩
  rw [List.take_replicate, List.drop_replicate, show min n (2 * n) = n by omega,
    show 2 * n - n = n by omega]

/-- The identity of the phase model acts as the identity. -/
theorem act_pauliId (S : Scalars R) {n : Nat} (ψ : Vec R n) :
    act S (toPauli n (pauliId n)) ψ = ψ := by
  rw [toPauli_pauliId]
  exact act_one S ψ

/-- `-I` of the phase model acts as negation. -/
theorem act_pauliMinusId (S : Scalars R) {n : Nat} (ψ : Vec R n) :
    act S (toPauli n (pauliMinusId n)) ψ = fun y => -(ψ y) := by
  have h1 : toPauli n (pauliMinusId n) = ⟨2, List.replicate n false, List.replicate n false⟩ := by
    show (⟨2, (List.replicate (2 * n) false).take n, (List.replicate (2 * n) false).drop n⟩ :
      Pauli) = ⟨2, List.replicate n false, List.replicate n false⟩
    rw [List.take_replicate, List.drop_replicate, show min n (2 * n) = n by omega,
      show 2 * n - n = n by omega]
  rw [h1]
  funext y
  show S.i ^ (2 * 1) * ((-1 : R) ^ dotPar (List.replicate n false) (xr y.1 (List.replicate n false)) *
    ψ (y.shift (List.replicate n false))) = -(ψ y)
  rw [Pt.shift_replicate, dotPar_replicate_false_left, S.i_pow_two_mul, Semiring.pow_one,
    Semiring.pow_zero, Semiring.one_mul, Ring.neg_mul, Semiring.one_mul]

/-! ## Faithfulness -/

theorem i_pow_cancel (S : Scalars R) (k : Nat) {u v : R}
    (h : S.i ^ k * u = S.i ^ k * v) : u = v := by
  have h4 : S.i ^ (3 * k) * S.i ^ k = 1 := by
    rw [← Semiring.pow_add, S.i_pow_mod, show (3 * k + k) % 4 = 0 by omega, Semiring.pow_zero]
  calc u = (S.i ^ (3 * k) * S.i ^ k) * u := by rw [h4, Semiring.one_mul]
    _ = S.i ^ (3 * k) * (S.i ^ k * u) := Semiring.mul_assoc _ _ _
    _ = S.i ^ (3 * k) * (S.i ^ k * v) := by rw [h]
    _ = v := by rw [← Semiring.mul_assoc, h4, Semiring.one_mul]

theorem i_pow_eq_mod (S : Scalars R) (h10 : (1 : R) ≠ 0) {a b : Nat}
    (h : S.i ^ a = S.i ^ b) : a % 4 = b % 4 := by
  have h4 : S.i ^ (a + 3 * b) = 1 := by
    rw [Semiring.pow_add, h, ← Semiring.pow_add, S.i_pow_mod,
      show (b + 3 * b) % 4 = 0 by omega, Semiring.pow_zero]
  have := S.i_pow_eq_one h10 h4
  omega

theorem sg_pow_mod (S : Scalars R) (h10 : (1 : R) ≠ 0) {a b : Nat}
    (h : (-1 : R) ^ a = (-1 : R) ^ b) : a % 2 = b % 2 := by
  rw [neg_one_pow_mod a, neg_one_pow_mod b] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> rw [ha, hb] at h ⊢
  · rw [Semiring.pow_zero, Semiring.pow_one] at h
    exact absurd h.symm (S.neg_one_ne_one h10)
  · rw [Semiring.pow_zero, Semiring.pow_one] at h
    exact absurd h (S.neg_one_ne_one h10)

theorem list_ext_of_getD : ∀ (u v : List Bool), u.length = v.length →
    (∀ j, j < u.length → u.getD j false = v.getD j false) → u = v
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | a :: u, b :: v, h, hj => by
      have h0 := hj 0 (Nat.succ_pos _)
      simp only [List.getD_cons_zero] at h0
      rw [h0, list_ext_of_getD u v (Nat.succ.inj h) (fun j hjl => by
        have := hj (j + 1) (by simp only [List.length_cons]; omega)
        simpa only [List.getD_cons_succ] using this)]

/-- A Pauli operator is determined by its action, up to its phase read
    modulo `4`, when `1 ≠ 0`. -/
theorem eqv_of_act_eq (S : Scalars R) (h10 : (1 : R) ≠ 0) {n : Nat} {p q : Pauli}
    (hp : Pauli.Len n p) (hq : Pauli.Len n q) (h : ∀ ψ : Vec R n, act S p ψ = act S q ψ) :
    Pauli.Eqv p q := by
  -- the `X` part and the phase, at the basis state `|0⟩` and the point `p.x`
  have h0 : S.i ^ p.k * ((-1 : R) ^ dotPar p.z (xr p.x p.x) *
        (if xr p.x p.x = List.replicate n false then 1 else 0)) =
      S.i ^ q.k * ((-1 : R) ^ dotPar q.z (xr p.x q.x) *
        (if xr p.x q.x = List.replicate n false then 1 else 0)) :=
    congrFun (h (bas (List.replicate n false))) ⟨p.x, hp.1⟩
  have hpp : xr p.x p.x = List.replicate n false := by
    rw [xr_eq_xorVec _ _ rfl, xorVec_self_eq, hp.1]
  rw [hpp, if_pos rfl, dotPar_replicate_false, Semiring.pow_zero, Semiring.one_mul,
    Semiring.mul_one] at h0
  have hx : p.x = q.x := by
    rcases Decidable.em (xr p.x q.x = List.replicate n false) with he | he
    · have hl : p.x.length = q.x.length := hp.1.trans hq.1.symm
      exact eq_of_xorVec_eq_zero n p.x q.x hp.1 hq.1 (by rw [← xr_eq_xorVec _ _ hl]; exact he)
    · rw [if_neg he, Semiring.mul_zero, Semiring.mul_zero] at h0
      exact absurd h0 (S.i_pow_ne_zero h10 p.k)
  rw [← hx, hpp, if_pos rfl, dotPar_replicate_false, Semiring.pow_zero, Semiring.one_mul,
    Semiring.mul_one] at h0
  have hk := i_pow_eq_mod S h10 h0
  refine ⟨hk, hx, ?_⟩
  -- the `Z` part, at the constant state `1` and the points `p.x ⊕ e_j`
  have hz : ∀ w : List Bool, w.length = n → dotPar p.z w % 2 = dotPar q.z w % 2 := by
    intro w hw
    have hy : (xr w p.x).length = n := by rw [xr_length]; exact hw
    have h1 : S.i ^ p.k * ((-1 : R) ^ dotPar p.z (xr (xr w p.x) p.x) * 1) =
        S.i ^ q.k * ((-1 : R) ^ dotPar q.z (xr (xr w p.x) q.x) * 1) :=
      congrFun (h (fun _ => 1)) ⟨xr w p.x, hy⟩
    simp only [Semiring.mul_one] at h1
    have hxx : xr (xr w p.x) p.x = w := by
      rw [xr_xr _ _ _ rfl, xorVec_self_eq, xr_replicate]
    rw [← hx, hxx, S.i_pow_congr hk] at h1
    exact sg_pow_mod S h10 (i_pow_cancel S q.k h1)
  apply list_ext_of_getD p.z q.z (hp.2.trans hq.2.symm)
  intro j hj
  have hjn : j < n := hp.2 ▸ hj
  have := hz (StabilizerSigns.unitVec n j) (StabilizerSigns.unitVec_length n j)
  rw [dotPar_comm, dotPar_comm q.z, dotPar_unitVec n j p.z hp.2 hjn,
    dotPar_unitVec n j q.z hq.2 hjn] at this
  revert this
  cases p.z.getD j false <;> cases q.z.getD j false <;> decide

/-- **Faithfulness.** Two normal forms of the phase model that act alike on
    every state are equal, when `1 ≠ 0`. -/
theorem eq_of_act_eq (S : Scalars R) (h10 : (1 : R) ≠ 0) {n : Nat} {a b : PhasedPauli}
    (ha : PWF n a) (hb : PWF n b) (h : ∀ ψ : Vec R n, act S (toPauli n a) ψ = act S (toPauli n b) ψ) :
    a = b := by
  obtain ⟨hk, hx, hz⟩ := eqv_of_act_eq S h10 (toPauli_len n a ha.2) (toPauli_len n b hb.2) h
  apply pp_ext
  · have : a.ph % 4 = b.ph % 4 := hk
    rw [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
    exact this
  · have h1 : a.vec.take n = b.vec.take n := hx
    have h2 : a.vec.drop n = b.vec.drop n := hz
    rw [← List.take_append_drop n a.vec, ← List.take_append_drop n b.vec, h1, h2]

/-! ## Commutation -/

/-- The operator commutation sign is the parity of the symplectic form. -/
theorem anticommutes_toPauli (n : Nat) (a b : PhasedPauli) (ha : a.vec.length = 2 * n)
    (hb : b.vec.length = 2 * n) :
    anticommutes (toPauli n a) (toPauli n b) = (dotPar a.vec (swapHalves n b.vec) % 2 == 1) := by
  rw [omega_split n _ _ ha hb]
  rfl

/-- Two phase-model elements commute in the phase model iff their operators
    commute. -/
theorem pmul_comm_iff_act (S : Scalars R) (h10 : (1 : R) ≠ 0) {n : Nat} {a b : PhasedPauli}
    (ha : PWF n a) (hb : PWF n b) :
    pmul n a b = pmul n b a ↔
      ∀ ψ : Vec R n, act S (toPauli n a) (act S (toPauli n b) ψ) =
        act S (toPauli n b) (act S (toPauli n a) ψ) := by
  constructor
  · intro h ψ
    rw [← act_pmul S ha.2 hb.2, ← act_pmul S hb.2 ha.2, h]
  · intro h
    apply eq_of_act_eq S h10 (pmul_wf n a b ha.2 hb.2) (pmul_wf n b a hb.2 ha.2)
    intro ψ
    rw [act_pmul S ha.2 hb.2, act_pmul S hb.2 ha.2]
    exact h ψ

/-! ## The sign facts on operators -/

/-- A normal form other than `-I` does not act as `-1`, when `1 ≠ 0`. -/
theorem act_ne_neg_of_ne_minusI (S : Scalars R) (h10 : (1 : R) ≠ 0) {n : Nat} {P : PhasedPauli}
    (hP : PWF n P) (hne : P ≠ pauliMinusId n) :
    ¬ ∀ ψ : Vec R n, act S (toPauli n P) ψ = fun y => -(ψ y) := by
  intro h
  apply hne
  apply eq_of_act_eq S h10 hP ⟨(show 2 < 4 by decide), List.length_replicate ..⟩
  intro ψ
  rw [h ψ, act_pauliMinusId]

/-- **No `-I` on operators.** For a state satisfying J1 and J2 with
    repeat-free identifiers, and every sign assignment, no element of the
    signed group acts as `-1` on the states of the operator model. -/
theorem _root_.CodeCalculus.StabState.signedGroup_act_ne_neg (S : Scalars R) (h10 : (1 : R) ≠ 0)
    (t : StabState) (hJ1 : t.J1) (hJ2 : t.J2) (hids : (t.rows.map PauliRow.id).Nodup)
    (signs : List Bool) (hs : signs.length = t.rows.length) {P : PhasedPauli}
    (hP : StabilizerSigns.InGroup t.Q.length (t.vecs.zip signs) P) :
    ¬ ∀ ψ : Vec R t.Q.length, act S (toPauli t.Q.length P) ψ = fun y => -(ψ y) :=
  act_ne_neg_of_ne_minusI S h10
    (inGroup_wf (fun x hx => t.length_vecs x.1 (List.of_mem_zip hx).1) hP)
    (t.signedGroup_consistent hJ1 hJ2 hids signs hs hP)

/-- **Conjugacy on operators.** Any two sign assignments of independent rows
    are conjugate by one operator: `p · P = P' · p` as operators, for every
    subset product. -/
theorem signs_conjugate_act (S : Scalars R) (n : Nat) (gs : List (List Bool))
    (hl : ∀ g ∈ gs, g.length = 2 * n) (hind : VecIndep (2 * n) gs) (ε ε' : List Bool)
    (hε : ε.length = gs.length) (hε' : ε'.length = gs.length) :
    ∃ p : PhasedPauli, PWF n p ∧ ∀ (cs : List Bool) (ψ : Vec R n),
      act S (toPauli n p) (act S (toPauli n (subsetProduct n (gs.zip ε) cs)) ψ) =
        act S (toPauli n (subsetProduct n (gs.zip ε') cs)) (act S (toPauli n p) ψ) := by
  obtain ⟨p, hp, hc⟩ := signs_conjugate n gs hl hind ε ε' hε hε'
  have hz : ∀ (e : List Bool), ∀ g ∈ gs.zip e, g.1.length = 2 * n :=
    fun _ g hg => hl g.1 (List.of_mem_zip hg).1
  refine ⟨p, hp, fun cs ψ => ?_⟩
  rw [← act_pmul S hp.2 (subsetProduct_wf n _ cs (hz ε)).2,
    ← act_pmul S (subsetProduct_wf n _ cs (hz ε')).2 hp.2, hc cs]

end Action

end CodeCalculus.StabilizerPauliBridge
