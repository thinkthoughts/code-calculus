import CodeCalculus.GateFrameGroup
import CodeCalculus.DeleteQuotient

/-!
# A finite operator model for the gate-realization rows (link 1)

`spec/OPERATIONAL_SEMANTICS.md` §4.74 factors each at-state rule of the
gate-realization rows (Rows A and C–F of `spec/JUDGMENT_LAYER.md` §2h) into
two links: (1) predicate ↔ condition over the generated group, and (2)
condition over the group ↔ test. Link 2 is `GateFrameGroup.lean`. This module
states the predicates in a finite, choice-free operator model (§4.93) and
proves the parts of link 1 listed below.

The model (§4.93).

* Scalars: any commutative ring `R` (`Lean.Grind.CommRing`) with an element
  `i`, `i * i = -1`, in which `a + a = 0` forces `a = 0` (`Scalars`). The
  complex numbers are one such ring; `F₁₇` with `i = 13` is a finite one
  (`scalars17`).
* Angles: for a gate with denominator `den`, a map `ζ : ℤ → R` with
  `ζ 0 = 1`, `ζ (a + b) = ζ a * ζ b`, and `ζ den = -1` (`Phases`), read as
  `ζ m = exp(i π m / den)`. Over `F₁₇`, `ζ m = 3^m` for `den = 8`
  (`phases17`).
* States: functions from `F₂ⁿ` (Boolean lists of length `n`) to `R` (`Vec`).
* Pauli operators act by permutation with phase:
  `(i^k X(x) Z(z) ψ)(y) = i^k (-1)^{z·(y ⊕ x)} ψ(y ⊕ x)` (`act`).
* The codespace `V(C)` is the joint `+1` eigenspace of the displayed rows
  (`InCode`); the frame sector `V_F(C)` adds `f_e ψ = ε_e ψ` for every entry
  (`InSector`).
* The rotation `exp(i ε θ G)`, `θ = num π / den`, is represented by
  `ζ(a)(I + G) + ζ(-a)(I - G)` with `a = ε num`, which is `2 exp(i ε θ G)`
  (`gexp`), and the gate by `2^q U` (`gateOp`). Every predicate is unchanged
  when `U` is scaled by `2^q`, so the predicates are those of §4.37.

What is proved:

* The action is a homomorphism (`act_mul`), and two Pauli operators commute
  or anticommute (`act_comm`).
* Lemma 5: `P U = U' P`, with `U'` the gate whose generators anticommuting
  with `P` have their signs negated (`act_gateOp`); at angle `π/4`,
  `U = U' V_P` (`gateOp_quarter`).
* The gate on the joint eigenspaces of its generators: `U E_l = 2^q ζ(Φ(l)) E_l`
  (`gateOp_proj`), the `E_l` separate vectors (`eq_of_proj`), and the gate
  is injective (`gateOp_injective`).
* Lemma 6, step 1: a pattern outside `Λ(S*, J)` has no component on the
  code space (`proj_eq_zero_of_not_realized`).
* Lemma 2, `→`: every element of the generated frame group fixes the frame
  sector (`act_of_inFrameGroup`), so `frameSign` gives the eigenvalue of an
  operator on it (`act_of_frameSign`). `←` on a well-formed CSS display:
  `stabSign_of_fixes`, and both directions `fixesCode_iff`.
* Link 1, condition ⇒ predicate, composed with link 2 into test ⇒ predicate:
  Row A `preserves_of_test`, Row C `preservesFrame_of_test`, Row D
  `phaseFrame_of_test`, Row E (case 2 of Lemma 11) `imageSign_of_test`, Row F
  `addresses_of_test`; stated from the condition over the generated group:
  `preservesFrame_of_lambda`, `phaseFrame_of_lambda`.
* Lemma 3, end to end in both directions, at angle `π/4`, against the
  Lemma 3 test `quarterPreservesTest` (not the any-angle `preservesTest`):
  `preserves_quarter_iff`.

The direction predicate ⇒ condition at general rational angles, Lemma 2
(`←`) for a frame group, and Row E, case 1 of Lemma 11, are in
`PauliModelConverse.lean`.
-/

namespace CodeCalculus.PauliModel

open Lean.Grind
open CodeCalculus CodeCalculus.GateRows

/-! ## Scalars -/

section Scalars

variable {R : Type} [CommRing R]

local instance instMulAssoc : Std.Associative (α := R) (· * ·) := ⟨Semiring.mul_assoc⟩
local instance instMulComm : Std.Commutative (α := R) (· * ·) := ⟨CommRing.mul_comm⟩
local instance instAddAssoc : Std.Associative (α := R) (· + ·) := ⟨Semiring.add_assoc⟩
local instance instAddComm : Std.Commutative (α := R) (· + ·) := ⟨Semiring.add_comm⟩

theorem neg_one_mul_self : (-1 : R) * (-1) = 1 := by
  rw [Ring.neg_mul, Ring.mul_neg, Semiring.mul_one, AddCommGroup.neg_neg]

theorem neg_one_pow_two_mul (m : Nat) : (-1 : R) ^ (2 * m) = 1 := by
  induction m with
  | zero => exact Semiring.pow_zero _
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Semiring.pow_add, ih, Semiring.pow_two,
        neg_one_mul_self, Semiring.mul_one]

theorem neg_one_pow_mod (m : Nat) : (-1 : R) ^ m = (-1 : R) ^ (m % 2) := by
  conv => lhs; rw [← Nat.div_add_mod m 2]
  rw [Semiring.pow_add, neg_one_pow_two_mul, Semiring.one_mul]

theorem neg_one_pow_congr {a b : Nat} (h : a % 2 = b % 2) : (-1 : R) ^ a = (-1 : R) ^ b := by
  rw [neg_one_pow_mod a, neg_one_pow_mod b, h]

theorem neg_one_pow_mul_self (m : Nat) : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
  rw [← Semiring.pow_add, show m + m = 2 * m by omega, neg_one_pow_two_mul]

/-- The scalars of the model: a commutative ring with a square root `i` of
    `-1` and no `2`-torsion. -/
structure Scalars (R : Type) [CommRing R] where
  i : R
  i_mul_i : i * i = -1
  cancel2 : ∀ a : R, a + a = 0 → a = 0

/-- The phases of a gate with denominator `den`: `ζ m = exp(i π m / den)`. -/
structure Phases (R : Type) [CommRing R] (den : Nat) where
  ζ : Int → R
  ζ_zero : ζ 0 = 1
  ζ_add : ∀ a b : Int, ζ (a + b) = ζ a * ζ b
  ζ_den : ζ den = -1

theorem Scalars.i_pow_four (S : Scalars R) : S.i ^ 4 = 1 := by
  rw [show 4 = 2 + 2 from rfl, Semiring.pow_add, Semiring.pow_two, S.i_mul_i, neg_one_mul_self]

theorem Scalars.i_pow_mod (S : Scalars R) (k : Nat) : S.i ^ k = S.i ^ (k % 4) := by
  conv => lhs; rw [← Nat.div_add_mod k 4]
  rw [Semiring.pow_add]
  have h4 : ∀ q : Nat, S.i ^ (4 * q) = 1 := by
    intro q
    induction q with
    | zero => exact Semiring.pow_zero _
    | succ q ih =>
        rw [show 4 * (q + 1) = 4 * q + 4 by omega, Semiring.pow_add, ih, S.i_pow_four,
          Semiring.mul_one]
  rw [h4, Semiring.one_mul]

theorem Scalars.i_pow_congr (S : Scalars R) {a b : Nat} (h : a % 4 = b % 4) :
    S.i ^ a = S.i ^ b := by
  rw [S.i_pow_mod a, S.i_pow_mod b, h]

theorem Scalars.i_pow_two_mul (S : Scalars R) (m : Nat) : S.i ^ (2 * m) = (-1 : R) ^ m := by
  induction m with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Semiring.pow_add, ih, Semiring.pow_two,
        S.i_mul_i, Semiring.pow_succ]

theorem Scalars.eq_of_add_self (S : Scalars R) {a b : R} (h : a + a = b + b) : a = b := by
  have h1 : (a - b) + (a - b) = 0 := by
    rw [Ring.sub_eq_add_neg]
    have e : a + -b + (a + -b) = (a + a) + -(b + b) := by
      rw [AddCommGroup.neg_add]; ac_rfl
    rw [e, h, AddCommGroup.add_neg_cancel]
  exact AddCommGroup.sub_eq_zero_iff.mp (S.cancel2 _ h1)

/-- `x = -x` forces `x = 0`. -/
theorem Scalars.eq_zero_of_eq_neg (S : Scalars R) {a : R} (h : a = -a) : a = 0 := by
  apply S.cancel2
  conv => lhs; rhs; rw [h]
  exact AddCommGroup.add_neg_cancel a

end Scalars

/-! ## States and the Pauli action -/

/-- `a ⊕ b`, keeping the length of `a`. -/
def xr : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a != b) :: xr as bs
  | as, _ => as

theorem xr_length : ∀ (a b : List Bool), (xr a b).length = a.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: as, _ :: bs => by simp only [xr, List.length_cons, xr_length as bs]

theorem xr_eq_xorVec : ∀ (a b : List Bool), a.length = b.length → xr a b = xorVec a b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: as, y :: bs, h => by
      simp only [xr, xorVec]
      rw [xr_eq_xorVec as bs (by simpa using h)]

theorem xr_xr : ∀ (a b c : List Bool), b.length = c.length → xr (xr a b) c = xr a (xorVec b c)
  | [], b, c, _ => by cases b <;> cases c <;> rfl
  | _ :: _, [], [], _ => rfl
  | _ :: _, [], _ :: _, h => by cases h
  | _ :: _, _ :: _, [], h => by cases h
  | x :: as, y :: bs, z :: cs, h => by
      simp only [xr, xorVec]
      rw [xr_xr as bs cs (by simpa using h)]
      cases x <;> cases y <;> cases z <;> rfl

theorem xr_replicate : ∀ (a : List Bool) (m : Nat), xr a (List.replicate m false) = a
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | x :: as, m + 1 => by
      simp only [List.replicate_succ, xr]
      rw [xr_replicate as m]
      cases x <;> rfl

theorem dotPar_xr (z y x : List Bool) (h : y.length = x.length) :
    dotPar z (xr y x) % 2 = (dotPar z y + dotPar z x) % 2 := by
  rw [xr_eq_xorVec y x h]
  exact dotPar_xorVec z y x h

/-- The computational basis `F₂ⁿ`. -/
def Pt (n : Nat) : Type := {y : List Bool // y.length = n}

/-- `y ⊕ x`. -/
def Pt.shift {n : Nat} (y : Pt n) (x : List Bool) : Pt n :=
  ⟨xr y.1 x, by rw [xr_length]; exact y.2⟩

/-- A state vector on `n` qubits with coefficients in `R`. -/
abbrev Vec (R : Type) (n : Nat) : Type := Pt n → R

/-- An operator of the Pauli group on `n` qubits: both vectors have length `n`. -/
def Pauli.Len (n : Nat) (p : Pauli) : Prop := p.x.length = n ∧ p.z.length = n

section Action

variable {R : Type} [CommRing R]

local instance instMulAssoc' : Std.Associative (α := R) (· * ·) := ⟨Semiring.mul_assoc⟩
local instance instMulComm' : Std.Commutative (α := R) (· * ·) := ⟨CommRing.mul_comm⟩
local instance instAddAssoc' : Std.Associative (α := R) (· + ·) := ⟨Semiring.add_assoc⟩
local instance instAddComm' : Std.Commutative (α := R) (· + ·) := ⟨Semiring.add_comm⟩

/-- The action of `i^k X(x) Z(z)`: `(P ψ)(y) = i^k (-1)^{z·(y ⊕ x)} ψ(y ⊕ x)`. -/
def act (S : Scalars R) {n : Nat} (p : Pauli) (ψ : Vec R n) : Vec R n := fun y =>
  S.i ^ p.k * ((-1 : R) ^ dotPar p.z (xr y.1 p.x) * ψ (y.shift p.x))

theorem Pt.shift_shift {n : Nat} (y : Pt n) {a b : List Bool} (h : a.length = b.length) :
    (y.shift a).shift b = y.shift (xorVec a b) :=
  Subtype.ext (xr_xr y.1 a b h)

theorem Pt.shift_replicate {n : Nat} (y : Pt n) (m : Nat) :
    y.shift (List.replicate m false) = y :=
  Subtype.ext (xr_replicate y.1 m)

theorem act_one (S : Scalars R) {n : Nat} (ψ : Vec R n) : act S (Pauli.one n) ψ = ψ := by
  funext y
  unfold act Pauli.one
  simp only
  rw [Pt.shift_replicate, dotPar_comm, dotPar_replicate_false, Semiring.pow_zero, Semiring.pow_zero,
    Semiring.one_mul, Semiring.one_mul]

/-- Pauli operators that are equal as operators act alike. -/
theorem act_congr (S : Scalars R) {n : Nat} {p q : Pauli} (h : Pauli.Eqv p q) (ψ : Vec R n) :
    act S p ψ = act S q ψ := by
  obtain ⟨hk, hx, hz⟩ := h
  funext y
  unfold act
  rw [S.i_pow_congr hk, hx, hz]

/-- The action is a homomorphism: `(P Q) ψ = P (Q ψ)`. -/
theorem act_mul (S : Scalars R) {n : Nat} {p q : Pauli} (hp : Pauli.Len n p) (hq : Pauli.Len n q)
    (ψ : Vec R n) : act S (Pauli.mul p q) ψ = act S p (act S q ψ) := by
  funext y
  have hy : y.1.length = n := y.2
  have hpq : p.x.length = q.x.length := by rw [hp.1, hq.1]
  have hY : (y.shift (xorVec p.x q.x)).1.length = n := (y.shift _).2
  have hxx : (xorVec p.x q.x).length = n := by rw [xorVec_length _ _ hpq, hp.1]
  -- the point
  have hpt : (y.shift p.x).shift q.x = y.shift (xorVec p.x q.x) := Pt.shift_shift y hpq
  -- `y ⊕ x_p = Y ⊕ x_q` with `Y = y ⊕ x_p ⊕ x_q`
  have hyp : (y.shift p.x).1 = xr (y.shift (xorVec p.x q.x)).1 q.x := by
    show xr y.1 p.x = xr (xr y.1 (xorVec p.x q.x)) q.x
    rw [xr_xr _ _ _ (by rw [hxx, hq.1]), xorVec_assoc _ _ _ hpq (by rw [hq.1]),
      xorVec_self_eq, xorVec_replicate_false_right _ _ hpq]
  unfold act Pauli.mul
  simp only
  rw [hpt]
  -- the sign exponents
  have e1 : dotPar (xorVec p.z q.z) (xr y.1 (xorVec p.x q.x)) % 2 =
      (dotPar p.z (xr y.1 (xorVec p.x q.x)) + dotPar q.z (xr y.1 (xorVec p.x q.x))) % 2 := by
    rw [dotPar_comm, dotPar_xorVec _ _ _ (by rw [hp.2, hq.2]), dotPar_comm, dotPar_comm _ q.z]
  have e2 : dotPar p.z (xr y.1 p.x) % 2 =
      (dotPar p.z (xr y.1 (xorVec p.x q.x)) + dotPar p.z q.x) % 2 := by
    have : xr y.1 p.x = xr (xr y.1 (xorVec p.x q.x)) q.x := hyp
    rw [this, dotPar_xr _ _ _ (by rw [xr_length]; exact hy.trans hq.1.symm)]
  have e3 : dotPar q.z (xr (y.shift p.x).1 q.x) = dotPar q.z (xr y.1 (xorVec p.x q.x)) :=
    congrArg (dotPar q.z) (congrArg Subtype.val hpt)
  rw [e3, neg_one_pow_congr e1, neg_one_pow_congr e2, Semiring.pow_add, Semiring.pow_add,
    Semiring.pow_add, Semiring.pow_add, S.i_pow_two_mul]
  ac_rfl

/-- The sign `(-1)^b`. -/
def sg (b : Bool) : R := (-1 : R) ^ b.toNat

theorem sg_false : (sg false : R) = 1 := Semiring.pow_zero _

theorem sg_true : (sg true : R) = -1 := Semiring.pow_one _

theorem sg_xor (a b : Bool) : (sg (Bool.xor a b) : R) = sg a * sg b := by
  cases a <;> cases b
  · show sg false = sg false * sg false
    rw [sg_false, Semiring.mul_one]
  · show sg true = sg false * sg true
    rw [sg_false, Semiring.one_mul]
  · show sg true = sg true * sg false
    rw [sg_false, Semiring.mul_one]
  · show sg false = sg true * sg true
    rw [sg_false, sg_true, neg_one_mul_self]

theorem sg_mul_self (b : Bool) : (sg b : R) * sg b = 1 := by
  cases b
  · rw [sg_false, Semiring.mul_one]
  · rw [sg_true, neg_one_mul_self]

theorem act_add (S : Scalars R) {n : Nat} (p : Pauli) (φ ψ : Vec R n) :
    act S p (fun y => φ y + ψ y) = fun y => act S p φ y + act S p ψ y := by
  funext y
  unfold act
  rw [Semiring.left_distrib, Semiring.left_distrib]

theorem act_smul (S : Scalars R) {n : Nat} (p : Pauli) (c : R) (φ : Vec R n) :
    act S p (fun y => c * φ y) = fun y => c * act S p φ y := by
  funext y
  unfold act
  try dsimp only
  ac_rfl

theorem anticommutes_comm (p q : Pauli) : anticommutes p q = anticommutes q p := by
  unfold anticommutes
  rw [dotPar_comm p.x q.z, dotPar_comm p.z q.x, Nat.add_comm]

/-- Two Pauli operators commute or anticommute: `P Q = ± Q P`. -/
theorem act_comm (S : Scalars R) {n : Nat} {p q : Pauli} (hp : Pauli.Len n p)
    (hq : Pauli.Len n q) (ψ : Vec R n) :
    act S p (act S q ψ) = fun y => sg (anticommutes p q) * act S q (act S p ψ) y := by
  rw [← act_mul S hp hq, ← act_mul S hq hp]
  funext y
  unfold act Pauli.mul
  simp only
  rw [xorVec_comm q.x p.x, xorVec_comm q.z p.z, Semiring.pow_add, Semiring.pow_add,
    S.i_pow_two_mul, Semiring.pow_add, Semiring.pow_add, S.i_pow_two_mul]
  have hpar : dotPar p.z q.x % 2 =
      ((anticommutes p q).toNat + dotPar q.z p.x) % 2 := by
    unfold anticommutes
    rw [dotPar_comm p.x q.z]
    generalize dotPar q.z p.x = A
    generalize dotPar p.z q.x = B
    rcases Nat.mod_two_eq_zero_or_one (A + B) with h | h
    · rw [h]
      show B % 2 = (0 + A) % 2
      omega
    · rw [h]
      show B % 2 = (1 + A) % 2
      omega
  rw [neg_one_pow_congr hpar, Semiring.pow_add]
  unfold sg
  try dsimp only
  ac_rfl

theorem act_comm_of (S : Scalars R) {n : Nat} {p q : Pauli} (hp : Pauli.Len n p)
    (hq : Pauli.Len n q) (h : anticommutes p q = false) (ψ : Vec R n) :
    act S p (act S q ψ) = act S q (act S p ψ) := by
  rw [act_comm S hp hq, h]
  funext y
  rw [sg_false, Semiring.one_mul]

/-- A Hermitian Pauli operator: `i^k X(x) Z(z)` with `k + x·z` even, so that
    it squares to the identity. -/
def Pauli.Herm (p : Pauli) : Prop := (p.k + dotPar p.z p.x) % 2 = 0

theorem act_self (S : Scalars R) {n : Nat} {p : Pauli} (hp : Pauli.Len n p) (hh : Pauli.Herm p)
    (ψ : Vec R n) : act S p (act S p ψ) = ψ := by
  rw [← act_mul S hp hp]
  have he : Pauli.Eqv (Pauli.mul p p) (Pauli.one n) := by
    refine ⟨?_, ?_, ?_⟩
    · show (p.k + p.k + 2 * dotPar p.z p.x) % 4 = 0 % 4
      unfold Pauli.Herm at hh
      omega
    · show xorVec p.x p.x = List.replicate n false
      rw [xorVec_self_eq, hp.1]
    · show xorVec p.z p.z = List.replicate n false
      rw [xorVec_self_eq, hp.2]
  rw [act_congr S he, act_one]

/-! ## Rotations, sign projections, and the gate -/

/-- `(I + (-1)^b G) φ`, twice the projection onto the `(-1)^b` eigenspace of `G`. -/
def idPlus (S : Scalars R) {n : Nat} (b : Bool) (G : Pauli) (φ : Vec R n) : Vec R n :=
  fun y => φ y + sg b * act S G φ y

theorem idPlus_smul (S : Scalars R) {n : Nat} (b : Bool) (G : Pauli) (c : R) (φ : Vec R n) :
    idPlus S b G (fun y => c * φ y) = fun y => c * idPlus S b G φ y := by
  funext y
  unfold idPlus
  rw [act_smul, Semiring.left_distrib]
  try dsimp only
  ac_rfl

theorem idPlus_add (S : Scalars R) {n : Nat} (b : Bool) (G : Pauli) (φ ψ : Vec R n) :
    idPlus S b G (fun y => φ y + ψ y) = fun y => idPlus S b G φ y + idPlus S b G ψ y := by
  funext y
  unfold idPlus
  rw [act_add, Semiring.left_distrib]
  try dsimp only
  ac_rfl

/-- `G (I + l G) φ = l (I + l G) φ`. -/
theorem act_idPlus_self (S : Scalars R) {n : Nat} {G : Pauli} (hG : Pauli.Len n G)
    (hh : Pauli.Herm G) (b : Bool) (φ : Vec R n) :
    act S G (idPlus S b G φ) = fun y => sg b * idPlus S b G φ y := by
  unfold idPlus
  rw [act_add, act_smul, act_self S hG hh]
  funext y
  rw [Semiring.left_distrib, ← Semiring.mul_assoc, sg_mul_self, Semiring.one_mul]
  try dsimp only
  ac_rfl

/-- `P (I + l G) = (I + l' G) P`, with `l' = -l` when `P` and `G` anticommute. -/
theorem act_idPlus (S : Scalars R) {n : Nat} {p G : Pauli} (hp : Pauli.Len n p)
    (hG : Pauli.Len n G) (b : Bool) (φ : Vec R n) :
    act S p (idPlus S b G φ) = idPlus S (Bool.xor b (anticommutes p G)) G (act S p φ) := by
  unfold idPlus
  rw [act_add, act_smul, act_comm S hp hG]
  funext y
  rw [sg_xor]
  try dsimp only
  ac_rfl

theorem act_idPlus_of (S : Scalars R) {n : Nat} {p G : Pauli} (hp : Pauli.Len n p)
    (hG : Pauli.Len n G) (h : anticommutes p G = false) (b : Bool) (φ : Vec R n) :
    act S p (idPlus S b G φ) = idPlus S b G (act S p φ) := by
  rw [act_idPlus S hp hG, h, Bool.xor_false]

theorem idPlus_idPlus_self (S : Scalars R) {n : Nat} {G : Pauli} (hG : Pauli.Len n G)
    (hh : Pauli.Herm G) (b c : Bool) (φ : Vec R n) :
    idPlus S c G (idPlus S b G φ) = fun y => (1 + sg c * sg b) * idPlus S b G φ y := by
  show (fun y => idPlus S b G φ y + sg c * act S G (idPlus S b G φ) y) = _
  rw [act_idPlus_self S hG hh]
  funext y
  try dsimp only
  rw [Semiring.right_distrib, Semiring.one_mul, ← Semiring.mul_assoc]

theorem idPlus_comm (S : Scalars R) {n : Nat} {G H : Pauli} (hG : Pauli.Len n G)
    (hH : Pauli.Len n H) (h : anticommutes G H = false) (b c : Bool) (φ : Vec R n) :
    idPlus S b G (idPlus S c H φ) = idPlus S c H (idPlus S b G φ) := by
  unfold idPlus
  rw [act_add, act_add, act_smul, act_smul, act_comm_of S hG hH h]
  funext y
  try dsimp only
  simp only [Semiring.left_distrib]
  ac_rfl

/-- The signed numerator `ε num` of a generator. -/
def genA (g : Gen) : Int := if g.neg then -(g.num : Int) else (g.num : Int)

/-- One rotation, `2 exp(i ε θ G) = ζ(ε num) (I + G) + ζ(-ε num) (I - G)`. -/
def gexp (S : Scalars R) {den : Nat} (P : Phases R den) {n : Nat} (g : Gen) (φ : Vec R n) :
    Vec R n :=
  fun y => P.ζ (genA g) * idPlus S false g.op φ y + P.ζ (-genA g) * idPlus S true g.op φ y

/-- The gate `2^q U`: the rotations applied right to left. -/
def gateOp (S : Scalars R) {den : Nat} (P : Phases R den) {n : Nat} :
    List Gen → Vec R n → Vec R n
  | [], φ => φ
  | g :: gs, φ => gexp S P g (gateOp S P gs φ)

theorem gexp_smul (S : Scalars R) {den : Nat} (P : Phases R den) {n : Nat} (g : Gen) (c : R)
    (φ : Vec R n) : gexp S P g (fun y => c * φ y) = fun y => c * gexp S P g φ y := by
  funext y
  unfold gexp
  rw [idPlus_smul, idPlus_smul]
  simp only
  rw [Semiring.left_distrib]
  try dsimp only
  ac_rfl

theorem gateOp_smul (S : Scalars R) {den : Nat} (P : Phases R den) {n : Nat} (c : R) :
    ∀ (gs : List Gen) (φ : Vec R n),
      gateOp S P gs (fun y => c * φ y) = fun y => c * gateOp S P gs φ y
  | [], _ => rfl
  | g :: gs, φ => by
      show gexp S P g (gateOp S P gs _) = _
      rw [gateOp_smul S P c gs φ, gexp_smul]
      rfl

/-- The rotation acts on the `(-1)^b` eigenvectors of its generator by the
    scalar `2 ζ(± ε num)`. -/
theorem gexp_idPlus (S : Scalars R) {den : Nat} (P : Phases R den) {n : Nat} {g : Gen}
    (hG : Pauli.Len n g.op) (hh : Pauli.Herm g.op) (b : Bool) (φ : Vec R n) :
    gexp S P g (idPlus S b g.op φ) =
      fun y => ((1 + 1) * P.ζ (if b then -genA g else genA g)) * idPlus S b g.op φ y := by
  unfold gexp
  rw [idPlus_idPlus_self S hG hh, idPlus_idPlus_self S hG hh]
  funext y
  try dsimp only
  have h0 : (1 : R) + -1 * 1 = 0 := by
    rw [Semiring.mul_one]; exact AddCommGroup.add_neg_cancel 1
  have h0' : (1 : R) + 1 * -1 = 0 := by
    rw [Semiring.one_mul]; exact AddCommGroup.add_neg_cancel 1
  cases b
  · rw [sg_false, sg_true, h0, Semiring.mul_one, Semiring.zero_mul, Semiring.mul_zero,
      Semiring.add_zero]
    show _ = (1 + 1) * P.ζ (genA g) * _
    ac_rfl
  · rw [sg_false, sg_true, h0', neg_one_mul_self, Semiring.zero_mul, Semiring.mul_zero,
      Semiring.add_comm, Semiring.add_zero]
    show _ = (1 + 1) * P.ζ (-genA g) * _
    ac_rfl

/-- `P exp(i ε θ G) = exp(i ε' θ G) P`, with `ε' = -ε` when `P` and `G`
    anticommute (the step of Lemma 5). -/
def flipGen (p : Pauli) (g : Gen) : Gen :=
  if anticommutes g.op p then { g with neg := !g.neg } else g

theorem flipGen_op (p : Pauli) (g : Gen) : (flipGen p g).op = g.op := by
  unfold flipGen
  cases anticommutes g.op p <;> rfl

theorem act_gexp (S : Scalars R) {den : Nat} (P : Phases R den) {n : Nat} {p : Pauli} {g : Gen}
    (hp : Pauli.Len n p) (hG : Pauli.Len n g.op) (φ : Vec R n) :
    act S p (gexp S P g φ) = gexp S P (flipGen p g) (act S p φ) := by
  unfold gexp
  rw [act_add, act_smul, act_smul]
  funext y
  rw [act_idPlus S hp hG, act_idPlus S hp hG, flipGen_op]
  rw [anticommutes_comm p g.op]
  unfold flipGen
  cases ha : anticommutes g.op p
  · rfl
  · show _ = P.ζ (genA { g with neg := !g.neg }) * _ + P.ζ (-genA { g with neg := !g.neg }) * _
    have e1 : genA { g with neg := !g.neg } = -genA g := by
      unfold genA
      cases g.neg <;> simp
    rw [e1, AddCommGroup.neg_neg]
    simp only [Bool.true_xor, Bool.not_true]
    exact Semiring.add_comm _ _

/-! ## The gate on the joint eigenspaces of its generators -/

/-- The generators of a gate on `n` qubits are Hermitian and commute pairwise. -/
def GensWF (n : Nat) (gs : List Gen) : Prop :=
  ∀ g ∈ gs, Pauli.Len n g.op ∧ Pauli.Herm g.op ∧ ∀ h ∈ gs, anticommutes g.op h.op = false

theorem GensWF.tail {n : Nat} {g : Gen} {gs : List Gen} (h : GensWF n (g :: gs)) : GensWF n gs :=
  fun a ha => let ⟨h1, h2, h3⟩ := h a (List.mem_cons_of_mem g ha)
    ⟨h1, h2, fun b hb => h3 b (List.mem_cons_of_mem g hb)⟩

/-- The gate with the signs of the generators that anticommute with `p` negated. -/
def flipGens (p : Pauli) (gs : List Gen) : List Gen := gs.map (flipGen p)

/-- Lemma 5 in the model: `P U = U' P`, where `U'` negates the sign of every
    generator that anticommutes with `P`. With `U = U_c U_a` this is
    `U^† P U = P U_a^2 = P W_P`. -/
theorem act_gateOp (S : Scalars R) {den : Nat} (P : Phases R den) {n : Nat} {p : Pauli}
    (hp : Pauli.Len n p) : ∀ (gs : List Gen), (∀ g ∈ gs, Pauli.Len n g.op) → ∀ φ : Vec R n,
      act S p (gateOp S P gs φ) = gateOp S P (flipGens p gs) (act S p φ)
  | [], _, _ => rfl
  | g :: gs, hl, φ => by
      show act S p (gexp S P g (gateOp S P gs φ)) = gexp S P (flipGen p g) _
      rw [act_gexp S P hp (hl g (List.mem_cons_self ..)),
        act_gateOp S P hp gs (fun h hh => hl h (List.mem_cons_of_mem g hh)) φ]
      rfl

theorem flipGens_of_commuting (p : Pauli) : ∀ (gs : List Gen),
    (∀ g ∈ gs, anticommutes g.op p = false) → flipGens p gs = gs
  | [], _ => rfl
  | g :: gs, h => by
      show flipGen p g :: flipGens p gs = g :: gs
      rw [flipGens_of_commuting p gs (fun a ha => h a (List.mem_cons_of_mem g ha))]
      unfold flipGen
      rw [h g (List.mem_cons_self ..)]
      rfl

theorem idPlus_gexp (S : Scalars R) {den : Nat} (P : Phases R den) {n : Nat} {G : Pauli}
    {g : Gen} (hG : Pauli.Len n G) (hg : Pauli.Len n g.op) (h : anticommutes G g.op = false)
    (b : Bool) (φ : Vec R n) :
    idPlus S b G (gexp S P g φ) = gexp S P g (idPlus S b G φ) := by
  unfold gexp
  rw [idPlus_add, idPlus_smul, idPlus_smul, idPlus_comm S hG hg h, idPlus_comm S hG hg h]

theorem idPlus_gateOp (S : Scalars R) {den : Nat} (P : Phases R den) {n : Nat} {G : Pauli}
    (hG : Pauli.Len n G) (b : Bool) : ∀ (gs : List Gen),
    (∀ g ∈ gs, Pauli.Len n g.op ∧ anticommutes G g.op = false) → ∀ φ : Vec R n,
      idPlus S b G (gateOp S P gs φ) = gateOp S P gs (idPlus S b G φ)
  | [], _, _ => rfl
  | g :: gs, h, φ => by
      show idPlus S b G (gexp S P g (gateOp S P gs φ)) = gexp S P g (gateOp S P gs _)
      have hg := h g (List.mem_cons_self ..)
      rw [idPlus_gexp S P hG hg.1 hg.2,
        idPlus_gateOp S P hG b gs (fun a ha => h a (List.mem_cons_of_mem g ha)) φ]

/-- `E_l = ∏_j (I + l_j G_j)`, `2^q` times the projection onto the joint
    eigenspace of the generators with eigenvalues `l`. -/
def proj (S : Scalars R) {n : Nat} : List Gen → List Bool → Vec R n → Vec R n
  | g :: gs, b :: l, φ => idPlus S b g.op (proj S gs l φ)
  | _, _, φ => φ

theorem proj_smul (S : Scalars R) {n : Nat} (c : R) : ∀ (gs : List Gen) (l : List Bool)
    (φ : Vec R n), proj S gs l (fun y => c * φ y) = fun y => c * proj S gs l φ y
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | g :: gs, b :: l, φ => by
      show idPlus S b g.op (proj S gs l _) = _
      rw [proj_smul S c gs l φ, idPlus_smul]
      rfl

theorem proj_flipGens (S : Scalars R) {n : Nat} (p : Pauli) : ∀ (gs : List Gen) (l : List Bool)
    (φ : Vec R n), proj S (flipGens p gs) l φ = proj S gs l φ
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | g :: gs, b :: l, φ => by
      show idPlus S b (flipGen p g).op (proj S (flipGens p gs) l φ) = idPlus S b g.op _
      rw [proj_flipGens S p gs l φ, flipGen_op]

theorem act_proj_of (S : Scalars R) {n : Nat} {p : Pauli} (hp : Pauli.Len n p) :
    ∀ (gs : List Gen), (∀ g ∈ gs, Pauli.Len n g.op ∧ anticommutes p g.op = false) →
    ∀ (l : List Bool) (φ : Vec R n), act S p (proj S gs l φ) = proj S gs l (act S p φ)
  | [], _, _, _ => rfl
  | _ :: _, _, [], _ => rfl
  | g :: gs, h, b :: l, φ => by
      show act S p (idPlus S b g.op (proj S gs l φ)) = idPlus S b g.op (proj S gs l _)
      have hg := h g (List.mem_cons_self ..)
      rw [act_idPlus_of S hp hg.1 hg.2,
        act_proj_of S hp gs (fun a ha => h a (List.mem_cons_of_mem g ha)) l φ]

theorem gateOp_proj_comm (S : Scalars R) {den : Nat} (P : Phases R den) {n : Nat}
    (hs : List Gen) : ∀ (gs : List Gen),
    (∀ g ∈ gs, Pauli.Len n g.op ∧ ∀ h ∈ hs, Pauli.Len n h.op ∧ anticommutes g.op h.op = false) →
    ∀ (l : List Bool) (φ : Vec R n),
      gateOp S P hs (proj S gs l φ) = proj S gs l (gateOp S P hs φ)
  | [], _, _, _ => rfl
  | _ :: _, _, [], _ => rfl
  | g :: gs, h, b :: l, φ => by
      show gateOp S P hs (idPlus S b g.op (proj S gs l φ)) = idPlus S b g.op (proj S gs l _)
      have hg := h g (List.mem_cons_self ..)
      rw [← idPlus_gateOp S P hg.1 b hs hg.2,
        gateOp_proj_comm S P hs gs (fun a ha => h a (List.mem_cons_of_mem g ha)) l φ]

theorem two_pow_succ (m : Nat) : ((1 : R) + 1) ^ (m + 1) = (1 + 1) * (1 + 1) ^ m := by
  rw [Semiring.pow_succ, CommRing.mul_comm]

/-- The gate acts on the joint eigenspace with eigenvalues `l` as the scalar
    `2^q ζ(Σ_j ε_j num_j l_j) = 2^q exp(i Φ(l))`. -/
theorem gateOp_proj (S : Scalars R) {den : Nat} (P : Phases R den) {n : Nat} :
    ∀ (gs : List Gen), GensWF n gs → ∀ (l : List Bool), l.length = gs.length → ∀ φ : Vec R n,
      gateOp S P gs (proj S gs l φ) =
        fun y => (((1 : R) + 1) ^ gs.length * P.ζ (phaseNum gs l)) * proj S gs l φ y
  | [], _, [], _, φ => by
      funext y
      show φ y = (((1 : R) + 1) ^ 0 * P.ζ 0) * φ y
      rw [Semiring.pow_zero, P.ζ_zero, Semiring.mul_one, Semiring.one_mul]
  | [], _, _ :: _, hl, _ => by cases hl
  | _ :: _, _, [], hl, _ => by cases hl
  | g :: gs, hwf, b :: l, hl, φ => by
      have hg := hwf g (List.mem_cons_self ..)
      have hl' : l.length = gs.length := by simpa using hl
      show gexp S P g (gateOp S P gs (idPlus S b g.op (proj S gs l φ))) = _
      rw [← idPlus_gateOp S P hg.1 b gs (fun a ha =>
          ⟨(hwf a (List.mem_cons_of_mem g ha)).1, hg.2.2 a (List.mem_cons_of_mem g ha)⟩),
        gateOp_proj S P gs hwf.tail l hl' φ, idPlus_smul, gexp_smul,
        gexp_idPlus S P hg.1 hg.2.1]
      funext y
      have ht : (if b then -genA g else genA g) =
          (if (g.neg != b) then -(g.num : Int) else (g.num : Int)) := by
        unfold genA
        cases g.neg <;> cases b <;> simp
      have hphase : phaseNum (g :: gs) (b :: l) =
          (if (g.neg != b) then -(g.num : Int) else (g.num : Int)) + phaseNum gs l := rfl
      show _ = (((1 : R) + 1) ^ (gs.length + 1) * P.ζ (phaseNum (g :: gs) (b :: l))) * _
      rw [hphase, P.ζ_add, ← ht, two_pow_succ]
      show _ = _ * idPlus S b g.op (proj S gs l φ) y
      try dsimp only
      ac_rfl

theorem add_add_neg (a b : R) : (a + b) + (a + -1 * b) = a + a := by
  rw [← Ring.neg_eq_neg_one_mul]
  have : a + b + (a + -b) = a + a + (b + -b) := by ac_rfl
  rw [this, AddCommGroup.add_neg_cancel, Semiring.add_zero]

/-- Separation: two vectors with the same components in every joint
    eigenspace of the generators are equal (`Σ_l E_l = 2^q I`). -/
theorem eq_of_proj (S : Scalars R) {n : Nat} : ∀ (gs : List Gen) (v w : Vec R n),
    (∀ l : List Bool, l.length = gs.length → proj S gs l v = proj S gs l w) → v = w
  | [], v, w, h => h [] rfl
  | g :: gs, v, w, h => by
      apply eq_of_proj S gs v w
      intro l hl
      have h0 := h (false :: l) (by simp [hl])
      have h1 := h (true :: l) (by simp [hl])
      change idPlus S false g.op (proj S gs l v) = idPlus S false g.op (proj S gs l w) at h0
      change idPlus S true g.op (proj S gs l v) = idPlus S true g.op (proj S gs l w) at h1
      funext y
      have e0 := congrFun h0 y
      have e1 := congrFun h1 y
      unfold idPlus at e0 e1
      rw [sg_false, Semiring.one_mul, Semiring.one_mul] at e0
      rw [sg_true] at e1
      apply S.eq_of_add_self
      rw [← add_add_neg (proj S gs l v y), ← add_add_neg (proj S gs l w y), e0, e1]

/-! ## Products of generators on the joint eigenspaces -/

theorem Pauli.len_one (n : Nat) : Pauli.Len n (Pauli.one n) :=
  ⟨List.length_replicate .., List.length_replicate ..⟩

theorem Pauli.len_mul {n : Nat} {p q : Pauli} (hp : Pauli.Len n p) (hq : Pauli.Len n q) :
    Pauli.Len n (Pauli.mul p q) :=
  ⟨by show (xorVec p.x q.x).length = n; rw [xorVec_length _ _ (hp.1.trans hq.1.symm), hp.1],
   by show (xorVec p.z q.z).length = n; rw [xorVec_length _ _ (hp.2.trans hq.2.symm), hp.2]⟩

theorem selProd_len {n : Nat} : ∀ (gs : List Gen) (M : List Bool),
    (∀ g ∈ gs, Pauli.Len n g.op) → Pauli.Len n (selProd n gs M)
  | [], _, _ => Pauli.len_one n
  | _ :: _, [], _ => Pauli.len_one n
  | g :: gs, true :: M, h =>
      Pauli.len_mul (h g (List.mem_cons_self ..))
        (selProd_len gs M (fun a ha => h a (List.mem_cons_of_mem g ha)))
  | g :: gs, false :: M, h => selProd_len gs M (fun a ha => h a (List.mem_cons_of_mem g ha))

/-- A product of generators that commute with `G` commutes with `I + l G`. -/
theorem act_selProd_idPlus (S : Scalars R) {n : Nat} {G : Pauli} (hG : Pauli.Len n G)
    (b : Bool) : ∀ (gs : List Gen) (M : List Bool),
    (∀ g ∈ gs, Pauli.Len n g.op ∧ anticommutes g.op G = false) → ∀ φ : Vec R n,
      act S (selProd n gs M) (idPlus S b G φ) = idPlus S b G (act S (selProd n gs M) φ)
  | [], M, _, φ => by
      rw [show selProd n [] M = Pauli.one n by cases M <;> rfl, act_one, act_one]
  | g :: gs, [], _, φ => by
      rw [show selProd n (g :: gs) [] = Pauli.one n from rfl, act_one, act_one]
  | g :: gs, true :: M, h, φ => by
      have hg := h g (List.mem_cons_self ..)
      have h' : ∀ a ∈ gs, Pauli.Len n a.op ∧ anticommutes a.op G = false :=
        fun a ha => h a (List.mem_cons_of_mem g ha)
      have hl := selProd_len (n := n) gs M (fun a ha => (h' a ha).1)
      show act S (Pauli.mul g.op (selProd n gs M)) _ = idPlus S b G (act S (Pauli.mul g.op _) φ)
      rw [act_mul S hg.1 hl, act_mul S hg.1 hl, act_selProd_idPlus S hG b gs M h' φ,
        act_idPlus_of S hg.1 hG hg.2]
  | g :: gs, false :: M, h, φ =>
      act_selProd_idPlus S hG b gs M (fun a ha => h a (List.mem_cons_of_mem g ha)) φ

/-- A product of generators commutes with every `E_l`. -/
theorem act_selProd_proj (S : Scalars R) {n : Nat} (hs : List Gen) (L : List Bool)
    (hcomm : ∀ g ∈ hs, Pauli.Len n g.op ∧ ∀ h ∈ hs, anticommutes g.op h.op = false) :
    ∀ (gs : List Gen) (M : List Bool), (∀ g ∈ gs, g ∈ hs) → ∀ φ : Vec R n,
      act S (selProd n gs M) (proj S hs L φ) = proj S hs L (act S (selProd n gs M) φ)
  | [], M, _, φ => by
      rw [show selProd n [] M = Pauli.one n by cases M <;> rfl, act_one, act_one]
  | g :: gs, [], _, φ => by
      rw [show selProd n (g :: gs) [] = Pauli.one n from rfl, act_one, act_one]
  | g :: gs, true :: M, h, φ => by
      have hg := hcomm g (h g (List.mem_cons_self ..))
      have h' : ∀ a ∈ gs, a ∈ hs := fun a ha => h a (List.mem_cons_of_mem g ha)
      have hl := selProd_len (n := n) gs M (fun a ha => (hcomm a (h' a ha)).1)
      show act S (Pauli.mul g.op (selProd n gs M)) _ = proj S hs L (act S (Pauli.mul g.op _) φ)
      rw [act_mul S hg.1 hl, act_mul S hg.1 hl, act_selProd_proj S hs L hcomm gs M h' φ,
        act_proj_of S hg.1 hs (fun a ha => ⟨(hcomm a ha).1, hg.2 a ha⟩)]
  | g :: gs, false :: M, h, φ =>
      act_selProd_proj S hs L hcomm gs M (fun a ha => h a (List.mem_cons_of_mem g ha)) φ

/-- `P_T E_l = l^T E_l`: on the joint eigenspace with eigenvalues `l`, a
    product of generators acts as the product of their eigenvalues. -/
theorem act_selProd_on_proj (S : Scalars R) {n : Nat} : ∀ (gs : List Gen), GensWF n gs →
    ∀ (M l : List Bool), l.length = gs.length → ∀ φ : Vec R n,
      act S (selProd n gs M) (proj S gs l φ) = fun y => sg (parityOn l M) * proj S gs l φ y
  | [], _, M, [], _, φ => by
      show act S (Pauli.one n) φ = _
      rw [act_one]
      funext y
      show φ y = sg (parityOn [] M) * φ y
      cases M <;> (show φ y = sg false * φ y; rw [sg_false, Semiring.one_mul])
  | [], _, _, _ :: _, hl, _ => by cases hl
  | _ :: _, _, _, [], hl, _ => by cases hl
  | g :: gs, hwf, [], b :: l, _, φ => by
      show act S (Pauli.one n) _ = _
      rw [act_one]
      funext y
      show _ = sg false * _
      rw [sg_false, Semiring.one_mul]
  | g :: gs, hwf, true :: M, b :: l, hl, φ => by
      have hg := hwf g (List.mem_cons_self ..)
      have hl' : l.length = gs.length := by simpa using hl
      have hsel := selProd_len (n := n) gs M (fun a ha => (hwf a (List.mem_cons_of_mem g ha)).1)
      show act S (Pauli.mul g.op (selProd n gs M)) (idPlus S b g.op (proj S gs l φ)) =
        fun y => sg (Bool.xor b (parityOn l M)) * idPlus S b g.op (proj S gs l φ) y
      rw [act_mul S hg.1 hsel,
        act_selProd_idPlus S hg.1 b gs M (fun a ha =>
          ⟨(hwf a (List.mem_cons_of_mem g ha)).1,
           (hwf a (List.mem_cons_of_mem g ha)).2.2 g (List.mem_cons_self ..)⟩),
        act_selProd_on_proj S gs hwf.tail M l hl' φ, idPlus_smul, act_smul,
        act_idPlus_self S hg.1 hg.2.1]
      funext y
      rw [sg_xor]
      try dsimp only
      ac_rfl
  | g :: gs, hwf, false :: M, b :: l, hl, φ => by
      have hg := hwf g (List.mem_cons_self ..)
      have hl' : l.length = gs.length := by simpa using hl
      show act S (selProd n gs M) (idPlus S b g.op (proj S gs l φ)) =
        fun y => sg (parityOn l M) * idPlus S b g.op (proj S gs l φ) y
      rw [act_selProd_idPlus S hg.1 b gs M (fun a ha =>
          ⟨(hwf a (List.mem_cons_of_mem g ha)).1,
           (hwf a (List.mem_cons_of_mem g ha)).2.2 g (List.mem_cons_self ..)⟩),
        act_selProd_on_proj S gs hwf.tail M l hl' φ, idPlus_smul]

/-! ## The generators that anticommute with a row -/

/-- The pattern `l` over `gs`, restricted to the generators that anticommute
    with `p` (the set `J(p)`). -/
def restrictPat (p : Pauli) : List Gen → List Bool → List Bool
  | g :: gs, b :: l => if anticommutes g.op p then b :: restrictPat p gs l else restrictPat p gs l
  | _, _ => []

/-- A mask over `J(p)`, read as a mask over all generators. -/
def liftMask (p : Pauli) : List Gen → List Bool → List Bool
  | [], _ => []
  | g :: gs, T =>
      if anticommutes g.op p then
        (match T with
          | [] => []
          | b :: T' => b :: liftMask p gs T')
      else false :: liftMask p gs T

theorem restrictPat_length (p : Pauli) : ∀ (gs : List Gen) (l : List Bool),
    l.length = gs.length →
      (restrictPat p gs l).length = (gs.filter (fun g => anticommutes g.op p)).length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | g :: gs, b :: l, h => by
      have h' : l.length = gs.length := by simpa using h
      unfold restrictPat
      cases ha : anticommutes g.op p
      · rw [List.filter_cons_of_neg (by rw [ha]; exact Bool.false_ne_true)]
        exact restrictPat_length p gs l h'
      · rw [List.filter_cons_of_pos (p := fun g : Gen => anticommutes g.op p) ha]
        simp only [if_true, List.length_cons]
        rw [restrictPat_length p gs l h']

theorem selProd_liftMask (n : Nat) (p : Pauli) : ∀ (gs : List Gen) (T : List Bool),
    selProd n (gs.filter (fun g => anticommutes g.op p)) T = selProd n gs (liftMask p gs T)
  | [], T => by cases T <;> rfl
  | g :: gs, T => by
      unfold liftMask
      cases ha : anticommutes g.op p
      · rw [List.filter_cons_of_neg (by rw [ha]; exact Bool.false_ne_true)]
        exact selProd_liftMask n p gs T
      · rw [List.filter_cons_of_pos (p := fun g : Gen => anticommutes g.op p) ha]
        cases T with
        | nil => rfl
        | cons b T =>
            cases b
            · exact selProd_liftMask n p gs T
            · show Pauli.mul g.op _ = Pauli.mul g.op _
              rw [selProd_liftMask n p gs T]

theorem parityOn_liftMask (p : Pauli) : ∀ (gs : List Gen) (l T : List Bool),
    l.length = gs.length → parityOn (restrictPat p gs l) T = parityOn l (liftMask p gs T)
  | [], [], T, _ => by cases T <;> rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | g :: gs, b :: l, T, h => by
      have h' : l.length = gs.length := by simpa using h
      unfold restrictPat liftMask
      cases ha : anticommutes g.op p
      · simp only [Bool.false_eq_true, if_false]
        exact parityOn_liftMask p gs l T h'
      · simp only [if_true]
        cases T with
        | nil => rfl
        | cons c T =>
            cases c
            · exact parityOn_liftMask p gs l T h'
            · show Bool.xor b _ = Bool.xor b _
              rw [parityOn_liftMask p gs l T h']

/-- `Φ(l) = Φ'(l) + 2 Φ_{J(p)}(l|_{J(p)})`, with `Φ'` the phase of the
    flipped gate. -/
theorem phaseNum_flipGens (p : Pauli) : ∀ (gs : List Gen) (l : List Bool),
    l.length = gs.length →
      phaseNum gs l = phaseNum (flipGens p gs) l +
        2 * phaseNum (gs.filter (fun g => anticommutes g.op p)) (restrictPat p gs l)
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | g :: gs, b :: l, h => by
      have h' : l.length = gs.length := by simpa using h
      have ih := phaseNum_flipGens p gs l h'
      show (if g.neg != b then -(g.num : Int) else (g.num : Int)) + phaseNum gs l =
        (if (flipGen p g).neg != b then -((flipGen p g).num : Int) else ((flipGen p g).num : Int)) +
          phaseNum (flipGens p gs) l + 2 * phaseNum (List.filter _ (g :: gs)) (restrictPat p (g :: gs) (b :: l))
      unfold restrictPat flipGen
      cases ha : anticommutes g.op p
      · rw [List.filter_cons_of_neg (by rw [ha]; exact Bool.false_ne_true)]
        simp only [Bool.false_eq_true, if_false]
        rw [ih]
        omega
      · rw [List.filter_cons_of_pos (p := fun g : Gen => anticommutes g.op p) ha]
        simp only [if_true]
        show _ = _ + _ + 2 * ((if g.neg != b then -(g.num : Int) else (g.num : Int)) + _)
        rw [ih]
        cases g.neg <;> cases b <;> simp <;> omega

theorem GensWF.flipGens {n : Nat} {gs : List Gen} (h : GensWF n gs) (p : Pauli) :
    GensWF n (flipGens p gs) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
  obtain ⟨h1, h2, h3⟩ := h g0 hg0
  refine ⟨by rw [flipGen_op]; exact h1, by rw [flipGen_op]; exact h2, ?_⟩
  intro b hb
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  rw [flipGen_op, flipGen_op]
  exact h3 b0 hb0

theorem exists_of_all_false {α : Type} (f : α → Bool) :
    ∀ (L : List α), L.all f = false → ∃ a ∈ L, f a = false
  | [], h => by cases h
  | a :: L, h => by
      cases ha : f a
      · exact ⟨a, List.mem_cons_self .., ha⟩
      · have hL : L.all f = false := by
          rw [List.all_cons, ha, Bool.true_and] at h
          exact h
        obtain ⟨b, hb, hfb⟩ := exists_of_all_false f L hL
        exact ⟨b, List.mem_cons_of_mem a hb, hfb⟩

theorem eq_zero_of_sg (S : Scalars R) {a b : Bool} (hab : a ≠ b) {x : R}
    (h : sg a * x = sg b * x) : x = 0 := by
  apply S.eq_zero_of_eq_neg
  cases a <;> cases b
  · exact absurd rfl hab
  · rw [sg_false, sg_true, Semiring.one_mul, ← Ring.neg_eq_neg_one_mul] at h; exact h
  · rw [sg_false, sg_true, Semiring.one_mul, ← Ring.neg_eq_neg_one_mul] at h; exact h.symm
  · exact absurd rfl hab

/-- Lemma 6, step 1, in the model: a sign pattern that is not realized has
    no component on the code space. If `c P_T` lies in the group (read
    through its sign function `G`) and `l^T ≠ c`, then `E_l ψ = 0` for every
    `ψ` on which the group's elements act by their signs. -/
theorem proj_eq_zero_of_not_realized (S : Scalars R) {n : Nat} {gs : List Gen}
    (hwf : GensWF n gs) (G : SignFn) {V : Vec R n → Prop}
    (hV : ∀ p c, Pauli.Len n p → G p = some c → ∀ ψ, V ψ → act S p ψ = fun y => sg c * ψ y)
    {l M : List Bool} (hl : l.length = gs.length) {c : Bool} (hG : G (selProd n gs M) = some c)
    (hpar : parityOn l M ≠ c) {ψ : Vec R n} (hψ : V ψ) : proj S gs l ψ = fun _ => 0 := by
  have hsel := selProd_len (n := n) gs M (fun a ha => (hwf a ha).1)
  have h1 := act_selProd_on_proj S gs hwf M l hl ψ
  rw [act_selProd_proj S gs l (fun a ha => ⟨(hwf a ha).1, (hwf a ha).2.2⟩) gs M (fun _ h => h),
    hV _ c hsel hG ψ hψ, proj_smul] at h1
  funext y
  exact eq_zero_of_sg S (Ne.symm hpar) (congrFun h1 y)

theorem ζ_two_mul_den (P : Phases R den) : ∀ t : Nat, P.ζ (2 * (den : Int) * (t : Int)) = 1
  | 0 => by show P.ζ (2 * (den : Int) * 0) = 1; rw [Int.mul_zero]; exact P.ζ_zero
  | t + 1 => by
      rw [show 2 * (den : Int) * ((t + 1 : Nat) : Int) = 2 * (den : Int) * (t : Int) + (den + den) by
          push_cast; rw [Int.mul_add, Int.mul_one, Int.two_mul],
        P.ζ_add, P.ζ_add, P.ζ_den, ζ_two_mul_den P t, neg_one_mul_self, Semiring.mul_one]

/-- `ζ` is periodic with period `2 den`. -/
theorem ζ_of_dvd (P : Phases R den) {m : Int} (h : (2 * (den : Int)) ∣ m) : P.ζ m = 1 := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | ofNat t => exact ζ_two_mul_den P t
  | negSucc t =>
      have h0 := P.ζ_add (2 * (den : Int) * Int.negSucc t) (2 * (den : Int) * ((t + 1 : Nat) : Int))
      rw [show 2 * (den : Int) * Int.negSucc t + 2 * (den : Int) * ((t + 1 : Nat) : Int) = 0 by
          rw [← Int.mul_add, Int.negSucc_eq]; push_cast; omega,
        P.ζ_zero, ζ_two_mul_den P (t + 1), Semiring.mul_one] at h0
      exact h0.symm

theorem ζ_congr (P : Phases R den) {a b : Int} (h : (a - b) % (2 * (den : Int)) = 0) :
    P.ζ a = P.ζ b := by
  have hd := ζ_of_dvd P (Int.dvd_of_emod_eq_zero h)
  rw [show a = (a - b) + b by omega, P.ζ_add, hd, Semiring.one_mul]

theorem not_realized_witness {G : SignFn} {n : Nat} {gs : List Gen} {l : List Bool}
    (hr : realized G n gs l = false) :
    ∃ T : List Bool, ∃ c : Bool, G (selProd n gs T) = some c ∧ parityOn l T ≠ c := by
  obtain ⟨T, _, hT⟩ := exists_of_all_false _ _ hr
  cases hG : G (selProd n gs T) with
  | none => rw [hG] at hT; cases hT
  | some c =>
      rw [hG] at hT
      refine ⟨T, c, hG, fun h => ?_⟩
      have : (parityOn l T == c) = true := by rw [h]; exact beq_self_eq_true c
      have hT' : (parityOn l T == c) = false := hT
      rw [this] at hT'
      cases hT'

theorem flipGen_flipGen (p : Pauli) (g : Gen) : flipGen p (flipGen p g) = g := by
  cases g with
  | mk neg num op =>
      unfold flipGen
      cases ha : anticommutes op p <;> simp [ha]

theorem flipGens_flipGens (p : Pauli) (gs : List Gen) : flipGens p (flipGens p gs) = gs := by
  unfold flipGens
  rw [List.map_map]
  conv => rhs; rw [← List.map_id gs]
  apply List.map_congr_left
  intro g _
  exact flipGen_flipGen p g

/-! ## Link 1, condition ⇒ predicate, against a sign function -/

/-- The row step of Lemmas 7 and 9 (condition ⇒ predicate): if `V` is a set of
    vectors on which every operator with a sign in `G` acts by that sign
    (Lemma 2, `→`), `g ψ = ψ`, and the test at `g` passes, then `g U ψ = U ψ`. -/
theorem row_core (S : Scalars R) {den : Nat} (P : Phases R den) {n : Nat} {gs : List Gen}
    (hwf : GensWF n gs) {g : Pauli} (hg : Pauli.Len n g) (G : SignFn) {V : Vec R n → Prop}
    (hV : ∀ p c, Pauli.Len n p → G p = some c → ∀ ψ, V ψ → act S p ψ = fun y => sg c * ψ y)
    (htest : fixes G n den (gs.filter (fun h => anticommutes h.op g)) = true)
    {ψ : Vec R n} (hψ : V ψ) (hgψ : act S g ψ = ψ) :
    act S g (gateOp S P gs ψ) = gateOp S P gs ψ := by
  rw [act_gateOp S P hg gs (fun a ha => (hwf a ha).1), hgψ]
  apply eq_of_proj S gs
  intro l hl
  have hc : ∀ hs : List Gen, (∀ h ∈ hs, Pauli.Len n h.op ∧ ∀ a ∈ gs, anticommutes h.op a.op = false) →
      ∀ a ∈ gs, Pauli.Len n a.op ∧ ∀ h ∈ hs, Pauli.Len n h.op ∧ anticommutes a.op h.op = false :=
    fun hs hh a ha => ⟨(hwf a ha).1, fun h hm =>
      ⟨(hh h hm).1, by rw [anticommutes_comm]; exact (hh h hm).2 a ha⟩⟩
  have hflip : ∀ h ∈ flipGens g gs, Pauli.Len n h.op ∧ ∀ a ∈ gs, anticommutes h.op a.op = false := by
    intro h hm
    obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hm
    rw [flipGen_op]
    exact ⟨(hwf h0 hh0).1, (hwf h0 hh0).2.2⟩
  rw [← gateOp_proj_comm S P (flipGens g gs) gs (hc _ hflip) l ψ,
    ← gateOp_proj_comm S P gs gs (hc gs (fun h hm => ⟨(hwf h hm).1, (hwf h hm).2.2⟩)) l ψ]
  have hlf : l.length = (flipGens g gs).length := by rw [hl]; unfold flipGens; rw [List.length_map]
  conv => lhs; rw [← proj_flipGens S g gs l ψ]
  rw [gateOp_proj S P _ (hwf.flipGens g) l hlf ψ, gateOp_proj S P gs hwf l hl ψ, proj_flipGens]
  have hlen : (flipGens g gs).length = gs.length := by unfold flipGens; rw [List.length_map]
  rw [hlen]
  cases hr : realized G n (gs.filter (fun h => anticommutes h.op g)) (restrictPat g gs l)
  · obtain ⟨T, c, hG, hpar⟩ := not_realized_witness hr
    rw [selProd_liftMask] at hG
    rw [parityOn_liftMask g gs l T hl] at hpar
    rw [proj_eq_zero_of_not_realized S hwf G hV hl hG hpar hψ]
    funext y
    rw [Semiring.mul_zero, Semiring.mul_zero]
  · have h0 := (fixes_iff G n den _).mp htest _ (restrictPat_length g gs l hl) hr
    have hd : (2 * (den : Int)) ∣ 2 * phaseNum (gs.filter (fun h => anticommutes h.op g))
        (restrictPat g gs l) := Int.mul_dvd_mul_left 2 (Int.dvd_of_emod_eq_zero h0)
    rw [phaseNum_flipGens g gs l hl, P.ζ_add, ζ_of_dvd P hd, Semiring.mul_one]

/-- Row D's step (Lemma 10, condition ⇒ predicate). -/
theorem phase_core (S : Scalars R) {gate : Gate} (P : Phases R gate.den) {n : Nat}
    (hwf : GensWF n gate.gens) (G : SignFn) {V : Vec R n → Prop}
    (hV : ∀ p c, Pauli.Len n p → G p = some c → ∀ ψ, V ψ → act S p ψ = fun y => sg c * ψ y)
    {r : Int} (htest : phaseTest G n gate r = true) {ψ : Vec R n} (hψ : V ψ) :
    gateOp S P gate.gens ψ =
      fun y => (((1 : R) + 1) ^ gate.gens.length * P.ζ r) * ψ y := by
  apply eq_of_proj S gate.gens
  intro l hl
  rw [← gateOp_proj_comm S P gate.gens gate.gens (fun a ha => ⟨(hwf a ha).1, fun h hm =>
      ⟨(hwf h hm).1, (hwf a ha).2.2 h hm⟩⟩) l ψ,
    gateOp_proj S P gate.gens hwf l hl ψ, proj_smul]
  cases hr : realized G n gate.gens l
  · obtain ⟨T, c, hG, hpar⟩ := not_realized_witness hr
    rw [proj_eq_zero_of_not_realized S hwf G hV hl hG hpar hψ]
    funext y
    rw [Semiring.mul_zero, Semiring.mul_zero]
  · have h0 : (phaseNum gate.gens l - r) % (2 * (gate.den : Int)) = 0 := by
      unfold phaseTest at htest
      exact of_decide_eq_true (impB_eq_true.mp
        ((List.all_eq_true.mp htest) l ((mem_allBoolLists _ _).mpr hl)) hr)
    rw [ζ_congr P h0]

/-- Row E's step, case 2 of Lemma 11 (condition ⇒ predicate):
    `U ψ = η U' ψ` on `V`, with `U'` the gate flipped at `p`. -/
theorem image_core (S : Scalars R) {gate : Gate} (P : Phases R gate.den) {n : Nat}
    (hwf : GensWF n gate.gens) {p : Pauli} (hp : Pauli.Len n p) (G : SignFn)
    {V : Vec R n → Prop}
    (hV : ∀ q c, Pauli.Len n q → G q = some c → ∀ ψ, V ψ → act S q ψ = fun y => sg c * ψ y)
    {neg : Bool} (htest : imageScalarTest G n gate p neg = true) {ψ : Vec R n} (hψ : V ψ) :
    act S p (gateOp S P gate.gens ψ) =
      fun y => sg neg * gateOp S P gate.gens (act S p ψ) y := by
  have hlens : ∀ a ∈ gate.gens, Pauli.Len n a.op := fun a ha => (hwf a ha).1
  -- `U ψ = η U' ψ`
  have key : gateOp S P gate.gens ψ = fun y => sg neg * gateOp S P (flipGens p gate.gens) ψ y := by
    apply eq_of_proj S gate.gens
    intro l hl
    have hc : ∀ hs : List Gen, (∀ h ∈ hs, Pauli.Len n h.op ∧ ∀ a ∈ gate.gens,
        anticommutes h.op a.op = false) → ∀ a ∈ gate.gens, Pauli.Len n a.op ∧
          ∀ h ∈ hs, Pauli.Len n h.op ∧ anticommutes a.op h.op = false :=
      fun hs hh a ha => ⟨(hwf a ha).1, fun h hm =>
        ⟨(hh h hm).1, by rw [anticommutes_comm]; exact (hh h hm).2 a ha⟩⟩
    have hflip : ∀ h ∈ flipGens p gate.gens, Pauli.Len n h.op ∧
        ∀ a ∈ gate.gens, anticommutes h.op a.op = false := by
      intro h hm
      obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hm
      rw [flipGen_op]
      exact ⟨(hwf h0 hh0).1, (hwf h0 hh0).2.2⟩
    rw [proj_smul, ← gateOp_proj_comm S P (flipGens p gate.gens) gate.gens (hc _ hflip) l ψ,
      ← gateOp_proj_comm S P gate.gens gate.gens
        (hc gate.gens (fun h hm => ⟨(hwf h hm).1, (hwf h hm).2.2⟩)) l ψ]
    have hlf : l.length = (flipGens p gate.gens).length := by
      rw [hl]; unfold flipGens; rw [List.length_map]
    conv => rhs; rw [← proj_flipGens S p gate.gens l ψ]
    rw [gateOp_proj S P _ (hwf.flipGens p) l hlf ψ, gateOp_proj S P gate.gens hwf l hl ψ,
      proj_flipGens]
    have hlen : (flipGens p gate.gens).length = gate.gens.length := by
      unfold flipGens; rw [List.length_map]
    rw [hlen]
    cases hr : realized G n (gate.gens.filter (fun h => anticommutes h.op p))
        (restrictPat p gate.gens l)
    · obtain ⟨T, c, hG, hpar⟩ := not_realized_witness hr
      rw [selProd_liftMask] at hG
      rw [parityOn_liftMask p gate.gens l T hl] at hpar
      rw [proj_eq_zero_of_not_realized S hwf G hV hl hG hpar hψ]
      funext y
      simp only [Semiring.mul_zero]
    · have h0 : (2 * phaseNum (anticommutingGens gate p) (restrictPat p gate.gens l) -
          (if neg then (gate.den : Int) else 0)) % (2 * (gate.den : Int)) = 0 := by
        unfold imageScalarTest at htest
        exact of_decide_eq_true (impB_eq_true.mp
          ((List.all_eq_true.mp htest) _ ((mem_allBoolLists _ _).mpr
            (restrictPat_length p gate.gens l hl))) hr)
      have hz := ζ_congr P h0
      rw [phaseNum_flipGens p gate.gens l hl, P.ζ_add]
      unfold anticommutingGens at hz
      rw [hz]
      funext y
      cases neg
      · show _ = sg false * _
        rw [if_neg Bool.false_ne_true, P.ζ_zero, sg_false]
        try dsimp only
        ac_rfl
      · show _ = sg true * _
        rw [if_pos rfl, P.ζ_den, sg_true]
        try dsimp only
        ac_rfl
  rw [key, act_smul, act_gateOp S P hp _ (fun a ha => by
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
      rw [flipGen_op]; exact hlens a0 ha0) ψ, flipGens_flipGens]

/-! ## The codespace, the frame sector, and Lemma 2 (`→`) -/

/-- `V(C)`: the joint `+1` eigenspace of the displayed rows. -/
def InCode (S : Scalars R) (s : CodeState) (ψ : Vec R s.Q.length) : Prop :=
  ∀ r ∈ s.rows, act S (rowPauli s.Q r) ψ = ψ

/-- `V_F(C)`: the vectors of `V(C)` with `f_e ψ = ε_e ψ` for every entry. -/
def InSector (S : Scalars R) (s : CodeState) (F : Frame) (ψ : Vec R s.Q.length) : Prop :=
  InCode S s ψ ∧ ∀ e ∈ F, act S (entryPauli s.Q.length e) ψ = fun y => sg e.sign * ψ y

theorem inSector_nil (S : Scalars R) (s : CodeState) (ψ : Vec R s.Q.length) :
    InSector S s [] ψ ↔ InCode S s ψ :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ he => absurd he List.not_mem_nil⟩⟩

theorem act_signP (S : Scalars R) {n : Nat} (c : Bool) (p : Pauli) (ψ : Vec R n) :
    act S (signP c p) ψ = fun y => sg c * act S p ψ y := by
  funext y
  unfold act signP
  simp only
  rw [Semiring.pow_add]
  cases c
  · show S.i ^ p.k * S.i ^ 0 * _ = sg false * _
    rw [Semiring.pow_zero, sg_false, Semiring.mul_one, Semiring.one_mul]
  · show S.i ^ p.k * S.i ^ 2 * _ = sg true * _
    rw [Semiring.pow_two, S.i_mul_i, sg_true]
    try dsimp only
    ac_rfl

theorem signedPauli_eqv (n : Nat) (σ : Sector) (v : List Bool) (b : Bool) :
    Pauli.Eqv (signedPauli n σ (v, b)) (signP b (sectorPauli n σ v)) := by
  cases σ <;> cases b <;> exact ⟨rfl, rfl, rfl⟩

theorem sectorPauli_len {n : Nat} (σ : Sector) {v : List Bool} (hv : v.length = n) :
    Pauli.Len n (sectorPauli n σ v) := by
  cases σ
  · exact ⟨hv, List.length_replicate ..⟩
  · exact ⟨List.length_replicate .., hv⟩

/-- Every generator of `S_F(C)` fixes the frame sector. -/
theorem act_frameGen (S : Scalars R) {s : CodeState} {F : Frame} (hF : LogField.LenOK s F)
    {ψ : Vec R s.Q.length} (hψ : InSector S s F ψ) {g : Pauli} (hg : g ∈ frameGens s F) :
    Pauli.Len s.Q.length g ∧ act S g ψ = ψ := by
  have key : ∀ σ : Sector, ∀ vb ∈ sectorGens s F σ,
      Pauli.Len s.Q.length (signedPauli s.Q.length σ vb) ∧
        act S (signedPauli s.Q.length σ vb) ψ = ψ := by
    intro σ vb hvb
    have hlen : vb.1.length = s.Q.length := sectorGens_len hF σ vb hvb
    obtain ⟨v, b⟩ := vb
    have he := signedPauli_eqv s.Q.length σ v b
    have hL : Pauli.Len s.Q.length (signedPauli s.Q.length σ (v, b)) := by
      have h0 := sectorPauli_len (n := s.Q.length) σ hlen
      exact ⟨(congrArg List.length he.2.1).trans h0.1, (congrArg List.length he.2.2).trans h0.2⟩
    refine ⟨hL, ?_⟩
    rw [act_congr S he, act_signP]
    rcases List.mem_append.mp hvb with h | h
    · obtain ⟨r, hr, hrv⟩ := List.mem_map.mp h
      have hr' := List.mem_filter.mp hr
      have hs : r.sector = σ := of_decide_eq_true hr'.2
      cases hrv
      have hrow := hψ.1 r hr'.1
      unfold rowPauli at hrow
      rw [hs] at hrow
      rw [hrow]
      funext y
      rw [sg_false, Semiring.one_mul]
    · obtain ⟨e, he', hev⟩ := List.mem_map.mp h
      have he'' := List.mem_filter.mp he'
      have hs : e.sector = σ := of_decide_eq_true he''.2
      cases hev
      have hent := hψ.2 e he''.1
      unfold entryPauli at hent
      rw [hs] at hent
      rw [hent]
      funext y
      dsimp only
      rw [← Semiring.mul_assoc, sg_mul_self, Semiring.one_mul]
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp h
    exact key Sector.X vb hvb
  · obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp h
    exact key Sector.Z vb hvb

theorem genBy_fixes (S : Scalars R) {n : Nat} {gens : List Pauli} {ψ : Vec R n}
    (hgen : ∀ g ∈ gens, Pauli.Len n g ∧ act S g ψ = ψ) {q : Pauli} (hq : GenBy n gens q) :
    Pauli.Len n q ∧ act S q ψ = ψ := by
  induction hq with
  | one => exact ⟨Pauli.len_one n, act_one S ψ⟩
  | mul hg _ ih =>
      exact ⟨Pauli.len_mul (hgen _ hg).1 ih.1,
        by rw [act_mul S (hgen _ hg).1 ih.1, ih.2, (hgen _ hg).2]⟩

/-- Lemma 2 (`→`) in the model: every element of the generated frame group
    `S_F(C)` fixes the frame sector `V_F(C)`. With `F = []` it is every element
    of `S(C)` fixing `V(C)`. -/
theorem act_of_inFrameGroup (S : Scalars R) {s : CodeState} {F : Frame}
    (hF : LogField.LenOK s F) {ψ : Vec R s.Q.length} (hψ : InSector S s F ψ) {p : Pauli}
    (hp : InFrameGroup s F p) : act S p ψ = ψ := by
  obtain ⟨q, hq, he⟩ := hp
  rw [← act_congr S he]
  exact (genBy_fixes S (fun g hg => act_frameGen S hF hψ hg) hq).2

theorem act_of_inStabGroup (S : Scalars R) {s : CodeState} {ψ : Vec R s.Q.length}
    (hψ : InCode S s ψ) {p : Pauli} (hp : InStabGroup s p) : act S p ψ = ψ :=
  act_of_inFrameGroup S (lenOK_nil s) ((inSector_nil S s ψ).mpr hψ)
    ((inStabGroup_iff_frame s p).mp hp)

/-- Composed with link 2 (`inFrameGroup_iff`): an operator with sign `c`
    under `frameSign` acts on the frame sector as `c`. -/
theorem act_of_frameSign (S : Scalars R) {s : CodeState} {F : Frame} (hF : LogField.LenOK s F)
    (hcons : ∀ σ, SectorConsistent s F σ) (hcomm : GensCommute s F) {p : Pauli} {c : Bool}
    (h : frameSign s F p = some c) {ψ : Vec R s.Q.length} (hψ : InSector S s F ψ) :
    act S p ψ = fun y => sg c * ψ y := by
  have h1 := act_of_inFrameGroup S hF hψ
    ((inFrameGroup_iff hF hcons hcomm _).mpr ((frameSign_signP s F c p).mpr h))
  rw [act_signP] at h1
  funext y
  have h2 := congrFun h1 y
  try dsimp only at h2
  rw [← h2, ← Semiring.mul_assoc, sg_mul_self, Semiring.one_mul]

/-! ## The predicates of Rows A and C–F, and the at-state rules (test ⇒ predicate) -/

/-- Row A, `preserves_U(C)`: `U` maps `V(C)` into itself. -/
def Preserves (S : Scalars R) (s : CodeState) (gate : Gate) (P : Phases R gate.den) : Prop :=
  ∀ ψ, InCode S s ψ → InCode S s (gateOp S P gate.gens ψ)

/-- Row C, `preserves_U(C | F)`: `U` maps `V_F(C)` into `V(C)`. -/
def PreservesFrame (S : Scalars R) (s : CodeState) (F : Frame) (gate : Gate)
    (P : Phases R gate.den) : Prop :=
  ∀ ψ, InSector S s F ψ → InCode S s (gateOp S P gate.gens ψ)

/-- Row D, `phase_U(C | F) = exp(i π r / den)`: `U ψ = ζ(r) ψ` on `V_F(C)`
    (the represented operator is `2^q U`). -/
def PhaseFrame (S : Scalars R) (s : CodeState) (F : Frame) (gate : Gate)
    (P : Phases R gate.den) (r : Int) : Prop :=
  ∀ ψ, InSector S s F ψ →
    gateOp S P gate.gens ψ = fun y => (((1 : R) + 1) ^ gate.gens.length * P.ζ r) * ψ y

/-- Row E, `image_U(C; e) ≡ η f_e` with `η = (-1)^neg`: `f_e U ψ = η U f_e ψ`
    on `V(C)`, that is `U^† f_e U ψ = η f_e ψ`. -/
def ImageSign (S : Scalars R) (s : CodeState) (gate : Gate) (P : Phases R gate.den)
    (e : LogRep) (neg : Bool) : Prop :=
  ∀ ψ, InCode S s ψ →
    act S (entryPauli s.Q.length e) (gateOp S P gate.gens ψ) =
      fun y => sg neg * gateOp S P gate.gens (act S (entryPauli s.Q.length e) ψ) y

/-- Row F, `addresses_U(C; F, A)`. -/
def Addresses (S : Scalars R) (s : CodeState) (gate : Gate) (P : Phases R gate.den)
    (F A : Frame) : Prop :=
  Preserves S s gate P ∧ ∀ e ∈ F, e ∉ A → ImageSign S s gate P e false

theorem rowPauli_len (Q : List Nat) (r : Row) : Pauli.Len Q.length (rowPauli Q r) :=
  sectorPauli_len r.sector (rowVector_length Q r)

/-- Row C, end to end: the test implies `preserves_U(C | F)` for a frame
    consistent on the state (F1 and F2, with W1 on the generators). -/
theorem preservesFrame_of_test (S : Scalars R) {s : CodeState} {F : Frame} {gate : Gate}
    (P : Phases R gate.den) (hwf : GensWF s.Q.length gate.gens) (hF : LogField.LenOK s F)
    (hcons : ∀ σ, SectorConsistent s F σ) (hcomm : GensCommute s F)
    (htest : preservesFrameTest s F gate = true) : PreservesFrame S s F gate P := by
  intro ψ hψ r hr
  have hrow : rowTest (frameSign s F) s.Q.length gate (rowPauli s.Q r) = true :=
    List.all_eq_true.mp htest r hr
  exact row_core S P hwf (rowPauli_len s.Q r) (frameSign s F)
    (V := InSector S s F) (fun _ _ _ h _ hψ' => act_of_frameSign S hF hcons hcomm h hψ')
    hrow hψ (hψ.1 r hr)

/-- Row A, end to end: on a well-formed state, the test implies `preserves_U(C)`. -/
theorem preserves_of_test (S : Scalars R) {s : CodeState} {gate : Gate} (P : Phases R gate.den)
    (hwf : GensWF s.Q.length gate.gens) (hs : EncodingWellFormed s)
    (htest : preservesTest s gate = true) : Preserves S s gate P := by
  intro ψ hψ
  rw [← preservesFrameTest_nil] at htest
  exact preservesFrame_of_test S P hwf (lenOK_nil s) (consistent_nil s) (gensCommute_nil hs)
    htest ψ ((inSector_nil S s ψ).mpr hψ)

/-- Row D, end to end: the test implies `phase_U(C | F) = exp(i π r / den)`. -/
theorem phaseFrame_of_test (S : Scalars R) {s : CodeState} {F : Frame} {gate : Gate}
    (P : Phases R gate.den) (hwf : GensWF s.Q.length gate.gens) (hF : LogField.LenOK s F)
    (hcons : ∀ σ, SectorConsistent s F σ) (hcomm : GensCommute s F) {r : Int}
    (htest : phaseFrameTest s F gate r = true) : PhaseFrame S s F gate P r := by
  intro ψ hψ
  exact phase_core S P hwf (frameSign s F) (V := InSector S s F)
    (fun _ _ _ h _ hψ' => act_of_frameSign S hF hcons hcomm h hψ') htest hψ

/-- Row E (case 2 of Lemma 11), end to end: the test implies
    `image_U(C; e) ≡ η f_e`. -/
theorem imageSign_of_test (S : Scalars R) {s : CodeState} {gate : Gate} (P : Phases R gate.den)
    (hwf : GensWF s.Q.length gate.gens) (hs : EncodingWellFormed s) {e : LogRep}
    (he : e.vec.length = s.Q.length) {neg : Bool} (htest : imageSignTest s gate e neg = true) :
    ImageSign S s gate P e neg := by
  intro ψ hψ
  exact image_core S P hwf (sectorPauli_len e.sector he) (stabSign s) (V := InCode S s)
    (fun _ _ _ h _ hψ' => by
      rw [← frameSign_nil] at h
      exact act_of_frameSign S (lenOK_nil s) (consistent_nil s) (gensCommute_nil hs) h
        ((inSector_nil S s _).mpr hψ')) htest hψ

/-- Row F, end to end: the test implies `addresses_U(C; F, A)`. -/
theorem addresses_of_test (S : Scalars R) {s : CodeState} {gate : Gate} (P : Phases R gate.den)
    (hwf : GensWF s.Q.length gate.gens) (hs : EncodingWellFormed s) {F A : Frame}
    (hF : LogField.LenOK s F) (htest : addressesTest s gate F A = true) :
    Addresses S s gate P F A := by
  unfold addressesTest at htest
  rw [Bool.and_eq_true] at htest
  refine ⟨preserves_of_test S P hwf hs htest.1, fun e he hA => ?_⟩
  have h1 := List.all_eq_true.mp htest.2 e he
  rw [Bool.or_eq_true] at h1
  rcases h1 with h | h
  · exact absurd (List.mem_of_elem_eq_true h) hA
  · exact imageSign_of_test S P hwf hs (hF e he) h

/-! ## Link 1 from the condition over the generated group -/

/-- Lemma 9 (condition ⇒ predicate) stated over the generated frame group:
    if `Φ_{J(g)}(l) ∈ π ℤ` for every displayed row `g` and every
    `l ∈ Λ(S_F(C), J(g))`, then `preserves_U(C | F)`. -/
theorem preservesFrame_of_lambda (S : Scalars R) {s : CodeState} {F : Frame} {gate : Gate}
    (P : Phases R gate.den) (hwf : GensWF s.Q.length gate.gens) (hF : LogField.LenOK s F)
    (hcons : ∀ σ, SectorConsistent s F σ) (hcomm : GensCommute s F)
    (h : ∀ g ∈ s.rows, ∀ l : List Bool,
      l.length = (anticommutingGens gate (rowPauli s.Q g)).length →
      InLambda s F (anticommutingGens gate (rowPauli s.Q g)) l →
      phaseNum (anticommutingGens gate (rowPauli s.Q g)) l % (gate.den : Int) = 0) :
    PreservesFrame S s F gate P :=
  preservesFrame_of_test S P hwf hF hcons hcomm
    ((preservesFrameTest_iff_lambda hF hcons hcomm gate).mpr h)

/-- Lemma 10 (condition ⇒ predicate) over the generated frame group. -/
theorem phaseFrame_of_lambda (S : Scalars R) {s : CodeState} {F : Frame} {gate : Gate}
    (P : Phases R gate.den) (hwf : GensWF s.Q.length gate.gens) (hF : LogField.LenOK s F)
    (hcons : ∀ σ, SectorConsistent s F σ) (hcomm : GensCommute s F) {r : Int}
    (h : ∀ l : List Bool, l.length = gate.gens.length → InLambda s F gate.gens l →
      (phaseNum gate.gens l - r) % (2 * (gate.den : Int)) = 0) :
    PhaseFrame S s F gate P r :=
  phaseFrame_of_test S P hwf hF hcons hcomm
    ((phaseFrameTest_iff_lambda hF hcons hcomm gate r).mpr h)

/-! ## Lemma 2 (`←`) on a CSS display: an operator that fixes `V(C)` lies in `S(C)` -/

/-- The coset state `Σ_{w ∈ span X} |x ⊕ w⟩` as an indicator function. -/
def coset (s : CodeState) (x : List Bool) : Vec R s.Q.length := fun y =>
  if inSpanRowsBool s.Q (sectorRows s Sector.X) (xorVec y.1 x) then 1 else 0

theorem inSpan_xorVec_iff {Q : List Nat} {rows : List Row} {w v : List Bool}
    (hw : w.length = Q.length) (hv : inSpanRows Q rows v) (hvl : v.length = Q.length) :
    inSpanRows Q rows (xorVec w v) ↔ inSpanRows Q rows w := by
  constructor
  · intro h
    have h2 := inSpanRows_xor Q rows h hv
    rwa [xorVec_assoc _ _ _ (hw.trans hvl.symm) rfl,
      xorVec_self_eq, xorVec_replicate_false_right _ _ (hw.trans hvl.symm)] at h2
  · intro h
    exact inSpanRows_xor Q rows h hv

theorem sectorRows_mem {s : CodeState} {σ : Sector} {r : Row} (h : r ∈ sectorRows s σ) :
    r ∈ s.rows ∧ r.sector = σ :=
  let h' := List.mem_filter.mp h
  ⟨h'.1, of_decide_eq_true h'.2⟩

/-- A coset state at a vector orthogonal to every `Z`-row lies in `V(C)`. -/
theorem coset_inCode (S : Scalars R) {s : CodeState} (hwf : EncodingWellFormed s)
    {x : List Bool} (hx : x.length = s.Q.length)
    (hperp : ∀ r ∈ sectorRows s Sector.Z, dotPar (rowVector s.Q r) x % 2 = 0) :
    InCode S s (coset s x) := by
  intro r hr
  funext y
  have hy : y.1.length = s.Q.length := y.2
  have hv : (rowVector s.Q r).length = s.Q.length := rowVector_length s.Q r
  unfold rowPauli
  cases hs : r.sector
  · -- an `X`-row permutes the coset
    show S.i ^ 0 * ((-1 : R) ^ dotPar (List.replicate s.Q.length false)
      (xr y.1 (rowVector s.Q r)) * coset s x (y.shift (rowVector s.Q r))) = coset s x y
    rw [dotPar_comm, dotPar_replicate_false, Semiring.pow_zero, Semiring.pow_zero,
      Semiring.one_mul, Semiring.one_mul]
    unfold coset
    have hmem : r ∈ sectorRows s Sector.X := List.mem_filter.mpr ⟨hr, decide_eq_true hs⟩
    have hspan := inSpanRows_of_mem s.Q hmem
    have e : xorVec (Pt.shift y (rowVector s.Q r)).1 x = xorVec (xorVec y.1 x) (rowVector s.Q r) := by
      show xorVec (xr y.1 (rowVector s.Q r)) x = _
      rw [xr_eq_xorVec _ _ (hy.trans hv.symm), xorVec_assoc _ _ _ (hy.trans hv.symm)
        (hv.trans hx.symm), xorVec_comm (rowVector s.Q r) x,
        ← xorVec_assoc _ _ _ (hy.trans hx.symm) (hx.trans hv.symm)]
    have hb : inSpanRowsBool s.Q (sectorRows s Sector.X) (xorVec (Pt.shift y (rowVector s.Q r)).1 x) =
        inSpanRowsBool s.Q (sectorRows s Sector.X) (xorVec y.1 x) := by
      rw [e]
      apply Bool.eq_iff_iff.mpr
      rw [inSpanRowsBool_iff, inSpanRowsBool_iff]
      exact inSpan_xorVec_iff (by rw [xorVec_length _ _ (hy.trans hx.symm), hy]) hspan hv
    rw [hb]
  · -- a `Z`-row has eigenvalue `+1` on the coset
    show S.i ^ 0 * ((-1 : R) ^ dotPar (rowVector s.Q r)
      (xr y.1 (List.replicate s.Q.length false)) *
        coset s x (y.shift (List.replicate s.Q.length false))) = coset s x y
    rw [xr_replicate, Pt.shift_replicate, Semiring.pow_zero, Semiring.one_mul]
    unfold coset
    cases hb : inSpanRowsBool s.Q (sectorRows s Sector.X) (xorVec y.1 x)
    · rw [if_neg Bool.false_ne_true, Semiring.mul_zero]
    · rw [if_pos rfl, Semiring.mul_one]
      have hin := (inSpanRowsBool_iff _ _ _).mp hb
      have hmem : r ∈ sectorRows s Sector.Z := List.mem_filter.mpr ⟨hr, decide_eq_true hs⟩
      have h1 : dotPar (rowVector s.Q r) (xorVec y.1 x) % 2 = 0 := by
        apply dotPar_even_of_inSpanRows s.Q (sectorRows s Sector.X) _ _ hin
        intro a ha
        have ha' := sectorRows_mem ha
        have := dotPar_rowVector_even_of_wf hwf ha'.1 hr (by rw [hs, ha'.2]; rfl)
        rwa [dotPar_comm] at this
      have h2 := hperp r hmem
      rw [dotPar_xorVec _ _ _ (hy.trans hx.symm)] at h1
      have h3 : dotPar (rowVector s.Q r) y.1 % 2 = 0 % 2 := by omega
      rw [neg_one_pow_congr h3, Semiring.pow_zero]

theorem Scalars.neg_one_ne_one (S : Scalars R) (h10 : (1 : R) ≠ 0) : (-1 : R) ≠ 1 := by
  intro h
  apply h10
  apply S.cancel2
  conv => lhs; lhs; rw [← h]
  exact Ring.neg_add_cancel 1

theorem Scalars.i_ne_one (S : Scalars R) (h10 : (1 : R) ≠ 0) : S.i ≠ 1 := by
  intro h
  apply S.neg_one_ne_one h10
  rw [← S.i_mul_i, h, Semiring.mul_one]

theorem Scalars.i_pow_eq_one (S : Scalars R) (h10 : (1 : R) ≠ 0) {k : Nat}
    (h : S.i ^ k = 1) : k % 4 = 0 := by
  rw [S.i_pow_mod] at h
  have hk : k % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize k % 4 = m at h hk ⊢
  match m, hk with
  | 0, _ => rfl
  | 1, _ =>
      have h1 : S.i = 1 := by rw [← Semiring.pow_one S.i]; exact h
      exact absurd h1 (S.i_ne_one h10)
  | 2, _ =>
      have h1 : (-1 : R) = 1 := by rw [← S.i_mul_i, ← Semiring.pow_two]; exact h
      exact absurd h1 (S.neg_one_ne_one h10)
  | 3, _ =>
      exfalso
      apply S.neg_one_ne_one h10
      have h3 : S.i ^ 3 = -S.i := by
        rw [Semiring.pow_succ, Semiring.pow_two, S.i_mul_i, Ring.neg_mul, Semiring.one_mul]
      rw [h3] at h
      have hi : S.i = -1 := by rw [← AddCommGroup.neg_neg S.i, h]
      rw [← S.i_mul_i, hi, neg_one_mul_self]

theorem Scalars.i_pow_ne_zero (S : Scalars R) (h10 : (1 : R) ≠ 0) (k : Nat) : S.i ^ k ≠ 0 := by
  intro h
  apply h10
  have h4 : S.i ^ (4 * k) = 1 := by
    rw [S.i_pow_mod, show 4 * k % 4 = 0 by omega, Semiring.pow_zero]
  rw [← h4, show 4 * k = k + 3 * k by omega, Semiring.pow_add, h, Semiring.zero_mul]

/-- Lemma 2 (`←`) in the model, on a well-formed CSS display: a Pauli operator
    with a phase that fixes every vector of `V(C)` lies in `S(C)`. -/
theorem stabSign_of_fixes (S : Scalars R) (h10 : (1 : R) ≠ 0) {s : CodeState}
    (hwf : EncodingWellFormed s) {p : Pauli} (hp : Pauli.Len s.Q.length p)
    (h : ∀ ψ, InCode S s ψ → act S p ψ = ψ) : stabSign s p = some false := by
  have hn := hp
  obtain ⟨hpx, hpz⟩ := hp
  have hc0 : InCode S s (coset s (List.replicate s.Q.length false)) :=
    coset_inCode S hwf (List.length_replicate ..) (fun r _ => by
    show dotPar (rowVector s.Q r) (List.replicate s.Q.length false) % 2 = 0
    rw [dotPar_replicate_false])
  have hzero : inSpanRowsBool s.Q (sectorRows s Sector.X) (List.replicate s.Q.length false) = true :=
    (inSpanRowsBool_iff _ _ _).mpr (inSpanRows_zero _ _)
  -- evaluate at `y = x_P`
  have e1 := congrFun (h _ hc0) ⟨p.x, hpx⟩
  unfold act coset at e1
  have hxx : xr p.x p.x = List.replicate s.Q.length false := by
    rw [xr_eq_xorVec _ _ rfl, xorVec_self_eq, hpx]
  have hsh : (Pt.shift (n := s.Q.length) ⟨p.x, hpx⟩ p.x).1 = List.replicate s.Q.length false := hxx
  simp only at e1
  rw [hsh, hxx, dotPar_replicate_false, Semiring.pow_zero, Semiring.one_mul,
    xorVec_replicate_false_right s.Q.length (List.replicate s.Q.length false) (List.length_replicate ..), hzero, if_pos rfl, Semiring.mul_one,
    xorVec_replicate_false_right _ _ hpx] at e1
  have hX : inSpanRowsBool s.Q (sectorRows s Sector.X) p.x = true := by
    cases hb : inSpanRowsBool s.Q (sectorRows s Sector.X) p.x
    · rw [hb, if_neg Bool.false_ne_true] at e1
      exact absurd e1 (S.i_pow_ne_zero h10 p.k)
    · rfl
  rw [hX, if_pos rfl] at e1
  have hk : p.k % 4 = 0 := S.i_pow_eq_one h10 e1
  have hXin := (inSpanRowsBool_iff _ _ _).mp hX
  -- `b · a` is even: evaluate at `y = 0`
  have e2 := congrFun (h _ hc0) ⟨List.replicate s.Q.length false, List.length_replicate ..⟩
  unfold act coset at e2
  simp only at e2
  have hra : xr (List.replicate s.Q.length false) p.x = p.x := by
    rw [xr_eq_xorVec _ _ (by rw [List.length_replicate, hpx]),
      xorVec_replicate_false_left _ _ hpx]
  have hsh2 : (Pt.shift (n := s.Q.length) ⟨List.replicate s.Q.length false,
      List.length_replicate ..⟩ p.x).1 = p.x := hra
  rw [hsh2, hra, e1, Semiring.one_mul, xorVec_replicate_false_right _ _ hpx, hX, if_pos rfl,
    Semiring.mul_one, xorVec_replicate_false_right s.Q.length (List.replicate s.Q.length false) (List.length_replicate ..), hzero, if_pos rfl] at e2
  have hba : dotPar p.z p.x % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one (dotPar p.z p.x) with h0 | h1
    · exact h0
    · exfalso
      apply S.neg_one_ne_one h10
      have hm : (-1 : R) ^ dotPar p.z p.x = -1 := by
        rw [neg_one_pow_congr (show dotPar p.z p.x % 2 = 1 % 2 by rw [h1]), Semiring.pow_one]
      rw [hm] at e2
      exact e2
  -- `b ∈ span Z`, by the dual witness
  have hZin : inSpanRows s.Q (sectorRows s Sector.Z) p.z := by
    rcases inSpanRows_or_dual s.Q (sectorRows s Sector.Z) p.z hpz with hin | ⟨v, hv, hvperp, hvodd⟩
    · exact hin
    · exfalso
      have hcv : InCode S s (coset s v) := coset_inCode S hwf hv (fun r hr => by
        rw [dotPar_comm]; exact hvperp r hr)
      have e3 := congrFun (h _ hcv) ⟨v, hv⟩
      unfold act coset at e3
      simp only at e3
      have hva : xr v p.x = xorVec v p.x := xr_eq_xorVec _ _ (hv.trans hpx.symm)
      have hsh3 : (Pt.shift (n := s.Q.length) ⟨v, hv⟩ p.x).1 = xorVec v p.x := hva
      have hcanc : xorVec (xorVec v p.x) v = p.x := by
        rw [xorVec_comm v p.x]
        exact xorVec_cancel_right p.x v (hpx.trans hv.symm)
      rw [hsh3, hva, hcanc, hX, if_pos rfl, Semiring.mul_one, e1, Semiring.one_mul,
        xorVec_self_eq, hv, hzero, if_pos rfl] at e3
      apply S.neg_one_ne_one h10
      have hpar : dotPar p.z (xorVec v p.x) % 2 = 1 % 2 := by
        rw [dotPar_xorVec _ _ _ (hv.trans hpx.symm), dotPar_comm p.z v]
        omega
      have hm : (-1 : R) ^ dotPar p.z (xorVec v p.x) = -1 := by
        rw [neg_one_pow_congr hpar, Semiring.pow_one]
      rw [hm] at e3
      exact e3
  unfold stabSign
  have hZ : inSpanRowsBool s.Q (sectorRows s Sector.Z) p.z = true :=
    (inSpanRowsBool_iff _ _ _).mpr hZin
  have hk2 : (p.k % 2 == 0) = true := by
    have : p.k % 2 = 0 := by omega
    rw [this]; rfl
  have : (p.k % 4 == 2) = false := by rw [hk]; rfl
  rw [hk2, hX, hZ, this]
  rfl

/-- Lemma 2 in the model, both directions, on a well-formed CSS display: a
    Pauli operator with a phase fixes `V(C)` iff it lies in the generated
    group `S(C)`. -/
theorem fixesCode_iff (S : Scalars R) (h10 : (1 : R) ≠ 0) {s : CodeState}
    (hwf : EncodingWellFormed s) {p : Pauli} (hp : Pauli.Len s.Q.length p) :
    (∀ ψ, InCode S s ψ → act S p ψ = ψ) ↔ InStabGroup s p :=
  ⟨fun h => (inStabGroup_iff hwf p).mpr (stabSign_of_fixes S h10 hwf hp h),
   fun h _ hψ => act_of_inStabGroup S hψ h⟩

/-! ## The gate is injective, and Lemma 3 at angle `π/4` end to end -/

theorem Phases.ζ_neg_mul (P : Phases R den) (a : Int) : P.ζ (-a) * P.ζ a = 1 := by
  rw [← P.ζ_add, Int.add_left_neg, P.ζ_zero]

theorem cancel_two_pow (S : Scalars R) : ∀ (m : Nat) {x y : R},
    ((1 : R) + 1) ^ m * x = ((1 : R) + 1) ^ m * y → x = y
  | 0, x, y, h => by rwa [Semiring.pow_zero, Semiring.one_mul, Semiring.one_mul] at h
  | m + 1, x, y, h => by
      apply cancel_two_pow S m
      apply S.eq_of_add_self
      rw [two_pow_succ, Semiring.mul_assoc, Semiring.mul_assoc, Semiring.right_distrib,
        Semiring.one_mul, Semiring.right_distrib, Semiring.one_mul] at h
      exact h

/-- The gate is injective: `2^q U` is invertible on the joint eigenspaces. -/
theorem gateOp_injective (S : Scalars R) {den : Nat} (P : Phases R den) {n : Nat}
    {gs : List Gen} (hwf : GensWF n gs) {φ ψ : Vec R n}
    (h : gateOp S P gs φ = gateOp S P gs ψ) : φ = ψ := by
  apply eq_of_proj S gs
  intro l hl
  have hc : ∀ a ∈ gs, Pauli.Len n a.op ∧ ∀ h ∈ gs, Pauli.Len n h.op ∧ anticommutes a.op h.op = false :=
    fun a ha => ⟨(hwf a ha).1, fun h hm => ⟨(hwf h hm).1, (hwf a ha).2.2 h hm⟩⟩
  have h1 := congrArg (proj S gs l) h
  rw [← gateOp_proj_comm S P gs gs hc l φ, ← gateOp_proj_comm S P gs gs hc l ψ,
    gateOp_proj S P gs hwf l hl φ, gateOp_proj S P gs hwf l hl ψ] at h1
  funext y
  have h2 := congrFun h1 y
  try dsimp only at h2
  apply cancel_two_pow S gs.length
  have h3 := congrArg (fun t => P.ζ (-phaseNum gs l) * t) h2
  try dsimp only at h3
  have e : ∀ t : R, P.ζ (-phaseNum gs l) * (((1 : R) + 1) ^ gs.length * P.ζ (phaseNum gs l) * t) =
      ((1 : R) + 1) ^ gs.length * t := by
    intro t
    have := P.ζ_neg_mul (phaseNum gs l)
    calc P.ζ (-phaseNum gs l) * (((1 : R) + 1) ^ gs.length * P.ζ (phaseNum gs l) * t)
        = (P.ζ (-phaseNum gs l) * P.ζ (phaseNum gs l)) * (((1 : R) + 1) ^ gs.length * t) := by
          ac_rfl
      _ = ((1 : R) + 1) ^ gs.length * t := by rw [this, Semiring.one_mul]
  rw [e, e] at h3
  exact h3

/-- `ε i G` for one generator, at angle `π/4`. -/
theorem act_quarter (S : Scalars R) {n : Nat} (g : Gen) (φ : Vec R n) :
    act S g.quarter φ = fun y => S.i ^ (if g.neg then 3 else 1) * act S g.op φ y := by
  funext y
  unfold act Gen.quarter
  simp only
  rw [Semiring.pow_add]
  ac_rfl

theorem idPlus_act_self (S : Scalars R) {n : Nat} {G : Pauli} (hG : Pauli.Len n G)
    (hh : Pauli.Herm G) (b : Bool) (φ : Vec R n) :
    idPlus S b G (act S G φ) = fun y => sg b * idPlus S b G φ y := by
  have hself : anticommutes G G = false := by
    unfold anticommutes
    rw [dotPar_comm G.x G.z]
    have : (dotPar G.z G.x + dotPar G.z G.x) % 2 = 0 := by omega
    rw [this]
    rfl
  rw [← act_idPlus_of S hG hG hself, act_idPlus_self S hG hh]

/-- At angle `π/4`, `exp(i ε (π/4) G) = exp(-i ε (π/4) G) (i ε G)`: the
    quarter rotation is its flip after `i ε G` (Lemma 3, step 1). -/
theorem gexp_quarter (S : Scalars R) {den : Nat} (P : Phases R den) {n : Nat} {g : Gen}
    (hG : Pauli.Len n g.op) (hh : Pauli.Herm g.op)
    (hz : P.ζ (2 * genA g) = S.i ^ (if g.neg then 3 else 1)) (φ : Vec R n) :
    gexp S P g φ = gexp S P { g with neg := !g.neg } (act S g.quarter φ) := by
  rw [act_quarter]
  unfold gexp
  funext y
  rw [idPlus_smul, idPlus_smul, idPlus_act_self S hG hh, idPlus_act_self S hG hh]
  have ha : genA { g with neg := !g.neg } = -genA g := by
    unfold genA; cases g.neg <;> simp
  show _ = P.ζ (genA { g with neg := !g.neg }) * _ + P.ζ (-genA { g with neg := !g.neg }) * _
  rw [ha, AddCommGroup.neg_neg]
  simp only
  rw [sg_false, sg_true]
  -- `ζ(a) = q ζ(-a)` and `ζ(-a) = -q ζ(a)` with `q = ζ(2a)`
  have hq2 : S.i ^ (if g.neg then 3 else 1) * S.i ^ (if g.neg then 3 else 1) = -1 := by
    rw [← Semiring.pow_add]
    cases g.neg
    · show S.i ^ 2 = -1
      rw [Semiring.pow_two, S.i_mul_i]
    · show S.i ^ 6 = -1
      rw [S.i_pow_mod, show 6 % 4 = 2 from rfl, Semiring.pow_two, S.i_mul_i]
  have e1 : P.ζ (genA g) = S.i ^ (if g.neg then 3 else 1) * P.ζ (-genA g) := by
    rw [← hz, ← P.ζ_add]
    congr 1
    omega
  have e2 : P.ζ (-genA g) = -(S.i ^ (if g.neg then 3 else 1) * P.ζ (genA g)) := by
    rw [e1, ← Semiring.mul_assoc, hq2, Ring.neg_mul, Semiring.one_mul, AddCommGroup.neg_neg]
  conv => lhs; rw [e1]; rhs; rw [e2]
  rw [Ring.neg_mul, ← Ring.neg_eq_neg_one_mul, Ring.mul_neg, Ring.mul_neg, Semiring.one_mul]
  try dsimp only
  ac_rfl

/-- `V_P` over a list of generators: `∏_{j ∈ J(P)} i ε_j G_j`. -/
def vProd (n : Nat) (p : Pauli) (gs : List Gen) : Pauli :=
  (gs.filter (fun g => anticommutes g.op p)).foldr (fun g acc => Pauli.mul g.quarter acc)
    (Pauli.one n)

theorem vOp_eq (n : Nat) (gate : Gate) (p : Pauli) : vOp n gate p = vProd n p gate.gens := rfl

theorem vProd_len {n : Nat} (p : Pauli) : ∀ (gs : List Gen), (∀ g ∈ gs, Pauli.Len n g.op) →
    Pauli.Len n (vProd n p gs)
  | [], _ => Pauli.len_one n
  | g :: gs, h => by
      unfold vProd
      cases ha : anticommutes g.op p
      · rw [List.filter_cons_of_neg (by rw [ha]; exact Bool.false_ne_true)]
        exact vProd_len p gs (fun a ha => h a (List.mem_cons_of_mem g ha))
      · rw [List.filter_cons_of_pos (p := fun g : Gen => anticommutes g.op p) ha]
        exact Pauli.len_mul (h g (List.mem_cons_self ..))
          (vProd_len p gs (fun a ha => h a (List.mem_cons_of_mem g ha)))

/-- Lemma 3, step 2, in the model: at angle `π/4`, `U = U' V_P`, with `U'` the
    gate flipped at `P`. -/
theorem gateOp_quarter (S : Scalars R) {den : Nat} (P : Phases R den) {n : Nat} (p : Pauli)
    (hz : ∀ m : Nat, 4 * m = den → P.ζ (2 * (m : Int)) = S.i) :
    ∀ (gs : List Gen), GensWF n gs → (∀ g ∈ gs, 4 * g.num = den) → ∀ φ : Vec R n,
      gateOp S P gs φ = gateOp S P (flipGens p gs) (act S (vProd n p gs) φ)
  | [], _, _, φ => by
      show φ = act S (Pauli.one n) φ
      rw [act_one]
  | g :: gs, hwf, hq, φ => by
      have hg := hwf g (List.mem_cons_self ..)
      have ih := gateOp_quarter S P p hz gs hwf.tail (fun a ha => hq a (List.mem_cons_of_mem g ha))
      have hlens : ∀ a ∈ gs, Pauli.Len n a.op := fun a ha => (hwf a (List.mem_cons_of_mem g ha)).1
      show gexp S P g (gateOp S P gs φ) = gexp S P (flipGen p g) (gateOp S P (flipGens p gs) _)
      rw [ih φ]
      unfold vProd flipGen
      cases ha : anticommutes g.op p
      · rw [List.filter_cons_of_neg (by rw [ha]; exact Bool.false_ne_true)]
        rfl
      · rw [List.filter_cons_of_pos (p := fun g : Gen => anticommutes g.op p) ha]
        simp only [if_true]
        have hz' : P.ζ (2 * genA g) = S.i ^ (if g.neg then 3 else 1) := by
          have h4 := hq g (List.mem_cons_self ..)
          have hi := hz g.num h4
          unfold genA
          cases g.neg
          · simp only [Bool.false_eq_true, if_false]
            rw [hi, Semiring.pow_one]
          · simp only [if_true]
            have hn := P.ζ_neg_mul (2 * (g.num : Int))
            rw [hi] at hn
            rw [show 2 * -(g.num : Int) = -(2 * (g.num : Int)) by omega]
            have h3 : S.i ^ 3 * S.i = 1 := by
              rw [← Semiring.pow_succ, S.i_pow_four]
            calc P.ζ (-(2 * (g.num : Int)))
                = P.ζ (-(2 * (g.num : Int))) * (S.i ^ 3 * S.i) := by rw [h3, Semiring.mul_one]
              _ = (P.ζ (-(2 * (g.num : Int))) * S.i) * S.i ^ 3 := by ac_rfl
              _ = S.i ^ 3 := by rw [hn, Semiring.one_mul]
        have hql : Pauli.Len n g.quarter := hg.1
        have hvl := vProd_len (n := n) p gs hlens
        rw [gexp_quarter S P hg.1 hg.2.1 hz']
        congr 1
        rw [act_gateOp S P hql _ (fun a ha => by
            obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
            rw [flipGen_op]; exact hlens a0 ha0),
          flipGens_of_commuting g.quarter _ (fun a ha => by
            obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
            rw [flipGen_op]
            show anticommutes a0.op g.op = false
            exact (hwf a0 (List.mem_cons_of_mem g ha0)).2.2 g (List.mem_cons_self ..))]
        exact congrArg _ (act_mul S hql hvl φ).symm

/-- Lemma 3's test, decided by Lemma 1: `V_g ∈ S(C)` for every displayed row. -/
def quarterPreservesTest (s : CodeState) (gate : Gate) : Bool :=
  s.rows.all (fun r => stabSign s (vOp s.Q.length gate (rowPauli s.Q r)) == some false)

/-- Lemma 3, end to end, in the model: when every angle is `π/4`,
    `preserves_U(C)` holds iff `V_g ∈ S(C)` for every displayed row `g`, iff
    the test passes. -/
theorem preserves_quarter_iff (S : Scalars R) (h10 : (1 : R) ≠ 0) {s : CodeState} {gate : Gate}
    (P : Phases R gate.den)
    (hz : ∀ m : Nat, 4 * m = gate.den → P.ζ (2 * (m : Int)) = S.i)
    (hwf : GensWF s.Q.length gate.gens) (hs : EncodingWellFormed s)
    (hq : quarterAngles gate = true) :
    Preserves S s gate P ↔ quarterPreservesTest s gate = true := by
  have hq' : ∀ g ∈ gate.gens, 4 * g.num = gate.den := fun g hg =>
    Nat.eq_of_beq_eq_true (List.all_eq_true.mp hq g hg)
  have hlens : ∀ a ∈ gate.gens, Pauli.Len s.Q.length a.op := fun a ha => (hwf a ha).1
  unfold quarterPreservesTest
  rw [List.all_eq_true]
  constructor
  · intro hpres r hr
    have hV := vProd_len (n := s.Q.length) (rowPauli s.Q r) gate.gens hlens
    have hfix : ∀ ψ, InCode S s ψ → act S (vProd s.Q.length (rowPauli s.Q r) gate.gens) ψ = ψ := by
      intro ψ hψ
      have h1 := hpres ψ hψ r hr
      rw [act_gateOp S P (rowPauli_len s.Q r) gate.gens hlens, hψ r hr,
        gateOp_quarter S P (rowPauli s.Q r) hz gate.gens hwf hq' ψ] at h1
      exact (gateOp_injective S P (hwf.flipGens _) h1).symm
    rw [vOp_eq, stabSign_of_fixes S h10 hs hV hfix]
    rfl
  · intro htest ψ hψ r hr
    have h1 := beq_iff_eq.mp (htest r hr)
    rw [vOp_eq] at h1
    have hin := (inStabGroup_iff hs _).mpr h1
    rw [act_gateOp S P (rowPauli_len s.Q r) gate.gens hlens, hψ r hr,
      gateOp_quarter S P (rowPauli s.Q r) hz gate.gens hwf hq' ψ, act_of_inStabGroup S hψ hin]

end Action

/-! ## The hypotheses on the scalars are satisfiable

The complex numbers satisfy `Scalars` and, for every `den ≥ 1`, `Phases`
(`ζ m = exp(i π m / den)`), but they are not available without Mathlib. The
field `F₁₇` is a finite witness: `i = 13` (`13² = -1`), and `3` has order 16,
so `ζ m = 3^m` is a phase map for `den = 8`, which covers every angle in
`(π/8) ℤ`. -/

/-- `ζ m = 3^m` in `F₁₇`. -/
def zeta17 (m : Int) : Fin 17 := (3 : Fin 17) ^ (m % 16).toNat

theorem zeta17_table : ∀ x : Fin 16, ∀ y : Fin 16,
    (3 : Fin 17) ^ ((x.val + y.val) % 16) = (3 : Fin 17) ^ x.val * (3 : Fin 17) ^ y.val := by
  decide

/-- `F₁₇` with `i = 13`. -/
def scalars17 : Scalars (Fin 17) where
  i := 13
  i_mul_i := by decide
  cancel2 := by decide

/-- The phases `ζ m = 3^m` of a gate with denominator `8` over `F₁₇`. -/
def phases17 : Phases (Fin 17) 8 where
  ζ := zeta17
  ζ_zero := by decide
  ζ_den := by decide
  ζ_add := fun a b => by
    unfold zeta17
    have hx : (a % 16).toNat < 16 := by omega
    have hy : (b % 16).toNat < 16 := by omega
    have h := zeta17_table ⟨_, hx⟩ ⟨_, hy⟩
    simp only at h
    rw [← h]
    congr 1
    omega

/-- The `π/4` hypothesis of `preserves_quarter_iff` holds for the witness:
    `ζ(4) = 3^4 = 13 = i` when `den = 8`. -/
theorem phases17_quarter : ∀ m : Nat, 4 * m = 8 → phases17.ζ (2 * (m : Int)) = scalars17.i := by
  intro m hm
  have : m = 2 := by omega
  subst this
  decide

end CodeCalculus.PauliModel
