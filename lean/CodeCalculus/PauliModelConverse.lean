import CodeCalculus.PauliModel

/-!
# Link 1, predicate ⇒ condition, in the finite operator model

`PauliModel.lean` proves the direction test ⇒ predicate of the at-state rules
of Rows A and C–F (`JUDGMENT_LAYER.md` §2h) in a finite operator model. This
module proves the converse, predicate ⇒ test, and composes both directions
(§4.93 of `spec/OPERATIONAL_SEMANTICS.md`).

The step that §4.37 proves with an inner product and positivity is the half
of Lemma 6 that reads `E_l V* ≠ 0` for every realized pattern `l`. Here it is
a trace computation that needs neither (`trace_sector`):

* `Π̃ = ∏_k (I + s_k)` over the generators of the frame group maps every
  state into the frame sector (`sectorProj_inSector`);
* expanding `E_l Π̃` over masks, the trace of a Pauli operator is `2^n i^k`
  when it is `i^k I` and `0` otherwise (`trace_act`), and when `l` is
  realized every surviving term equals `2^n` (`term_eq_one`);
* the surviving masks contain `0` and are closed under `⊕`, so they number
  `2^d` (`bsum_indicator_pow2`), and the trace is `2^(n+d)`.

So if `a E_l ψ = b E_l ψ` for every `ψ` of the frame sector, then
`a 2^(n+d) = b 2^(n+d)`, and `a = b` because `R` has no `2`-torsion
(`scalar_eq_of_sector`). Every ring of `Scalars` qualifies, `F₁₇` included.

The converse also needs `ζ` of exact order `2 den` (`Phases.Primitive`;
`phases17_primitive`). The phase hypotheses alone do not imply it, and the
converse then fails: `converse_fails_without_order` is a one-qubit
counterexample at `den = 6` over `F₁₇` with `ζ m = i^m`.

What is proved:

* Predicate ⇒ test, and both directions composed with `PauliModel.lean`:
  Row A `test_of_preserves`, `preserves_iff`; Row C `test_of_preservesFrame`,
  `preservesFrame_iff`; Row D `test_of_phaseFrame`, `phaseFrame_iff`; Row E,
  case 2, `test_of_imageSign`, `imageSign_iff`; Row F `test_of_addresses`,
  `addresses_iff`, `addresses_iff_of_sound`. Rows E and F take entries that
  commute with the displayed rows, which a sound frame has
  (`entry_commutes_rows`).
* Row E, case 1 of Lemma 11, at angle `π/4`, both directions:
  `imageQuarter_iff`.
* Lemma 2 for a consistent frame group, both directions: `fixesSector_iff`.
  It reads the trace of `P Π̃` and needs no CSS structure or coset state.
-/

namespace CodeCalculus.PauliModel

open Lean.Grind
open CodeCalculus CodeCalculus.GateRows

section Converse

variable {R : Type} [CommRing R]

local instance instMulAssocC : Std.Associative (α := R) (· * ·) := ⟨Semiring.mul_assoc⟩
local instance instMulCommC : Std.Commutative (α := R) (· * ·) := ⟨CommRing.mul_comm⟩
local instance instAddAssocC : Std.Associative (α := R) (· + ·) := ⟨Semiring.add_assoc⟩
local instance instAddCommC : Std.Commutative (α := R) (· + ·) := ⟨Semiring.add_comm⟩

/-! ## Finite sums over Boolean lists -/

/-- `Σ_{U ∈ F₂^k} f(U)`. -/
def bsum : Nat → (List Bool → R) → R
  | 0, f => f []
  | k + 1, f => bsum k (fun U => f (false :: U)) + bsum k (fun U => f (true :: U))

theorem bsum_congr : ∀ (k : Nat) {f g : List Bool → R},
    (∀ U, U.length = k → f U = g U) → bsum k f = bsum k g
  | 0, f, g, h => h [] rfl
  | k + 1, f, g, h => by
      show bsum k _ + bsum k _ = bsum k _ + bsum k _
      rw [bsum_congr k (f := fun U => f (false :: U)) (g := fun U => g (false :: U))
          (fun U hU => h _ (by simp [hU])),
        bsum_congr k (f := fun U => f (true :: U)) (g := fun U => g (true :: U))
          (fun U hU => h _ (by simp [hU]))]

theorem bsum_add : ∀ (k : Nat) (f g : List Bool → R),
    bsum k (fun U => f U + g U) = bsum k f + bsum k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
      show bsum k (fun U => f (false :: U) + g (false :: U)) +
        bsum k (fun U => f (true :: U) + g (true :: U)) =
          (bsum k _ + bsum k _) + (bsum k _ + bsum k _)
      rw [bsum_add k, bsum_add k]
      ac_rfl

theorem bsum_mul_left : ∀ (k : Nat) (c : R) (f : List Bool → R),
    bsum k (fun U => c * f U) = c * bsum k f
  | 0, _, _ => rfl
  | k + 1, c, f => by
      show bsum k (fun U => c * f (false :: U)) + bsum k (fun U => c * f (true :: U)) =
        c * (bsum k _ + bsum k _)
      rw [bsum_mul_left k, bsum_mul_left k, Semiring.left_distrib]

theorem bsum_zero : ∀ (k : Nat), bsum k (fun _ => (0 : R)) = 0
  | 0 => rfl
  | k + 1 => by
      show bsum k (fun _ => (0 : R)) + bsum k (fun _ => (0 : R)) = 0
      rw [bsum_zero k, Semiring.add_zero]

theorem bsum_swap : ∀ (a b : Nat) (f : List Bool → List Bool → R),
    bsum a (fun U => bsum b (fun V => f U V)) = bsum b (fun V => bsum a (fun U => f U V))
  | 0, _, _ => rfl
  | a + 1, b, f => by
      show bsum a (fun U => bsum b (fun V => f (false :: U) V)) +
        bsum a (fun U => bsum b (fun V => f (true :: U) V)) = _
      rw [bsum_swap a b, bsum_swap a b, ← bsum_add]
      rfl

theorem bsum_append : ∀ (a b : Nat) (f : List Bool → R),
    bsum (a + b) f = bsum a (fun T => bsum b (fun M => f (T ++ M)))
  | 0, b, f => by rw [Nat.zero_add]; rfl
  | a + 1, b, f => by
      rw [show a + 1 + b = (a + b) + 1 by omega]
      show bsum (a + b) (fun U => f (false :: U)) + bsum (a + b) (fun U => f (true :: U)) = _
      rw [bsum_append a b, bsum_append a b]
      rfl

/-- The sum is invariant under the translation `U ↦ U ⊕ t`. -/
theorem bsum_xr : ∀ (k : Nat) (f : List Bool → R) (t : List Bool), t.length = k →
    bsum k (fun U => f (xr U t)) = bsum k f
  | 0, f, t, ht => by
      cases t with
      | nil => rfl
      | cons _ _ => cases ht
  | k + 1, f, t, ht => by
      cases t with
      | nil => cases ht
      | cons b t =>
          have ht' : t.length = k := by simpa using ht
          show bsum k (fun U => f (xr (false :: U) (b :: t))) +
            bsum k (fun U => f (xr (true :: U) (b :: t))) =
              bsum k (fun U => f (false :: U)) + bsum k (fun U => f (true :: U))
          cases b
          · show bsum k (fun U => (fun V => f (false :: V)) (xr U t)) +
              bsum k (fun U => (fun V => f (true :: V)) (xr U t)) = _
            rw [bsum_xr k (fun V => f (false :: V)) t ht', bsum_xr k (fun V => f (true :: V)) t ht']
          · show bsum k (fun U => (fun V => f (true :: V)) (xr U t)) +
              bsum k (fun U => (fun V => f (false :: V)) (xr U t)) = _
            rw [bsum_xr k (fun V => f (false :: V)) t ht', bsum_xr k (fun V => f (true :: V)) t ht',
              Semiring.add_comm]

theorem exists_of_any {α : Type} (p : α → Bool) :
    ∀ (L : List α), L.any p = true → ∃ a ∈ L, p a = true
  | [], h => by cases h
  | a :: L, h => by
      cases ha : p a
      · have hL : L.any p = true := by
          rw [List.any_cons, ha, Bool.false_or] at h
          exact h
        obtain ⟨b, hb, hpb⟩ := exists_of_any p L hL
        exact ⟨b, List.mem_cons_of_mem a hb, hpb⟩
      · exact ⟨a, List.mem_cons_self .., ha⟩

theorem all_false_of_any (p : List Bool → Bool) (k : Nat)
    (h : (allBoolLists k).any p = false) : ∀ U, U.length = k → p U = false := by
  intro U hU
  cases hp : p U
  · rfl
  · have : (allBoolLists k).any p = true :=
      List.any_eq_true.mpr ⟨U, (mem_allBoolLists k U).mpr hU, hp⟩
    rw [h] at this
    cases this

theorem xr_xr_self (U t : List Bool) (h : U.length = t.length) : xr (xr U t) t = U := by
  rw [xr_xr _ _ _ rfl, xorVec_self_eq, ← h]
  exact xr_replicate U U.length

/-- The indicator of a set of masks that contains `0` and is closed under
    `⊕` sums to a power of two: the set is a subgroup of `F₂^k`. -/
theorem bsum_indicator_pow2 : ∀ (k : Nat) (A : List Bool → Bool),
    A (List.replicate k false) = true →
    (∀ U V, U.length = k → V.length = k → A U = true → A V = true → A (xr U V) = true) →
    ∃ d : Nat, bsum k (fun U => if A U = true then (1 : R) else 0) = ((1 : R) + 1) ^ d
  | 0, A, h0, _ => ⟨0, by
      have h0' : A [] = true := h0
      show (if A [] = true then (1 : R) else 0) = _
      rw [if_pos h0', Semiring.pow_zero]⟩
  | k + 1, A, h0, hcl => by
      let A0 : List Bool → Bool := fun U => A (false :: U)
      let A1 : List Bool → Bool := fun U => A (true :: U)
      obtain ⟨d, hd⟩ := bsum_indicator_pow2 k A0 h0 (fun U V hU hV hA hB => by
        have := hcl (false :: U) (false :: V) (by simp [hU]) (by simp [hV]) hA hB
        exact this)
      show ∃ d, bsum k (fun U => if A0 U = true then (1 : R) else 0) +
        bsum k (fun U => if A1 U = true then (1 : R) else 0) = _
      cases hany : (allBoolLists k).any A1
      · refine ⟨d, ?_⟩
        rw [hd, bsum_congr k (g := fun _ => (0 : R)) (fun U hU => by
          rw [all_false_of_any A1 k hany U hU]; rfl), bsum_zero, Semiring.add_zero]
      · obtain ⟨t, ht, hAt⟩ := exists_of_any A1 _ hany
        have htl : t.length = k := (mem_allBoolLists k t).mp ht
        refine ⟨d + 1, ?_⟩
        have e : bsum k (fun U => if A1 U = true then (1 : R) else 0) =
            bsum k (fun U => (fun V => if A0 V = true then (1 : R) else 0) (xr U t)) := by
          apply bsum_congr k
          intro U hU
          have hiff : A1 U = A0 (xr U t) := by
            apply Bool.eq_iff_iff.mpr
            constructor
            · intro h1
              exact hcl (true :: U) (true :: t) (by simp [hU]) (by simp [htl]) h1 hAt
            · intro h2
              have h3 := hcl (false :: xr U t) (true :: t) (by simp [xr_length, hU])
                (by simp [htl]) h2 hAt
              have e3 : xr (false :: xr U t) (true :: t) = true :: U := by
                show (false != true) :: xr (xr U t) t = true :: U
                rw [xr_xr_self U t (hU.trans htl.symm)]
                rfl
              rw [e3] at h3
              exact h3
          show (if A1 U = true then (1 : R) else 0) = (if A0 (xr U t) = true then (1 : R) else 0)
          rw [hiff]
        rw [e, bsum_xr k (fun V => if A0 V = true then (1 : R) else 0) t htl, hd, two_pow_succ, Semiring.right_distrib, Semiring.one_mul]

/-! ## Coordinates, basis vectors, and the trace -/

/-- The coordinate of a state at a Boolean list (`0` off length `n`). -/
def ev {n : Nat} (ψ : Vec R n) (y : List Bool) : R :=
  if h : y.length = n then ψ ⟨y, h⟩ else 0

theorem ev_of {n : Nat} (ψ : Vec R n) {y : List Bool} (h : y.length = n) :
    ev ψ y = ψ ⟨y, h⟩ := dif_pos h

/-- The basis state `|y⟩`. -/
def bas {n : Nat} (y : List Bool) : Vec R n := fun w => if w.1 = y then 1 else 0

/-- The trace of a map of states, read on the basis. -/
def trace (n : Nat) (A : Vec R n → Vec R n) : R := bsum n (fun y => ev (A (bas y)) y)

theorem trace_congr {n : Nat} {A B : Vec R n → Vec R n}
    (h : ∀ y : Pt n, A (bas y.1) y = B (bas y.1) y) : trace n A = trace n B := by
  unfold trace
  apply bsum_congr
  intro y hy
  rw [ev_of _ hy, ev_of _ hy]
  exact h ⟨y, hy⟩

/-- The character sum: `Σ_y (-1)^{z·y}` is `2^n` at `z = 0` and `0` otherwise. -/
theorem bsum_sign : ∀ (n : Nat) (z : List Bool), z.length = n →
    bsum n (fun y => (-1 : R) ^ dotPar z y) =
      if z = List.replicate n false then ((1 : R) + 1) ^ n else 0
  | 0, z, hz => by
      cases z with
      | nil =>
          split
          · show (-1 : R) ^ 0 = ((1 : R) + 1) ^ 0
            rw [Semiring.pow_zero, Semiring.pow_zero]
          · next h => exact absurd rfl h
      | cons _ _ => cases hz
  | n + 1, z, hz => by
      cases z with
      | nil => cases hz
      | cons b z =>
          have hz' : z.length = n := by simpa using hz
          have ih := bsum_sign n z hz'
          show bsum n (fun y => (-1 : R) ^ dotPar (b :: z) (false :: y)) +
            bsum n (fun y => (-1 : R) ^ dotPar (b :: z) (true :: y)) = _
          cases b
          · have e : ∀ c : Bool, (fun y => (-1 : R) ^ dotPar (false :: z) (c :: y)) =
                fun y => (-1 : R) ^ dotPar z y := by
              intro c
              funext y
              show (-1 : R) ^ ((if false && c then 1 else 0) + dotPar z y) = _
              rw [Bool.false_and]
              simp only [Bool.false_eq_true, if_false, Nat.zero_add]
            rw [e false, e true, ih]
            have hrep : (false :: z = List.replicate (n + 1) false) ↔ z = List.replicate n false :=
              ⟨fun h => List.tail_eq_of_cons_eq h, fun h => by rw [h]; rfl⟩
            rcases Decidable.em (z = List.replicate n false) with hzr | hzr
            · rw [if_pos hzr, if_pos (hrep.mpr hzr), two_pow_succ, Semiring.right_distrib,
                Semiring.one_mul]
            · rw [if_neg hzr, if_neg (fun h => hzr (hrep.mp h)), Semiring.add_zero]
          · have e0 : (fun y => (-1 : R) ^ dotPar (true :: z) (false :: y)) =
                fun y => (-1 : R) ^ dotPar z y := by
              funext y
              show (-1 : R) ^ ((if true && false then 1 else 0) + dotPar z y) = _
              simp only [Bool.true_and, Bool.false_eq_true, if_false, Nat.zero_add]
            have e1 : (fun y => (-1 : R) ^ dotPar (true :: z) (true :: y)) =
                fun y => -1 * (-1 : R) ^ dotPar z y := by
              funext y
              show (-1 : R) ^ ((if true && true then 1 else 0) + dotPar z y) = _
              simp only [Bool.true_and, if_true]
              rw [Semiring.pow_add, Semiring.pow_one]
            rw [e0, e1, bsum_mul_left, ← Ring.neg_eq_neg_one_mul, AddCommGroup.add_neg_cancel,
              if_neg (fun h => by cases h)]

/-! ## Expanding `E_l` over masks, and the trace of a Pauli operator -/

theorem act_bsum (S : Scalars R) {n : Nat} (p : Pauli) : ∀ (k : Nat) (F : List Bool → Vec R n),
    act S p (fun y => bsum k (fun T => F T y)) = fun y => bsum k (fun T => act S p (F T) y)
  | 0, _ => rfl
  | k + 1, F => by
      show act S p (fun y => bsum k (fun T => F (false :: T) y) +
        bsum k (fun T => F (true :: T) y)) = _
      rw [act_add, act_bsum S p k, act_bsum S p k]
      rfl

/-- `E_l = Σ_T l^T P_T`. -/
theorem proj_expand (S : Scalars R) {n : Nat} : ∀ (gs : List Gen) (l : List Bool),
    l.length = gs.length → (∀ g ∈ gs, Pauli.Len n g.op) → ∀ φ : Vec R n,
      proj S gs l φ = fun y =>
        bsum gs.length (fun T => sg (parityOn l T) * act S (selProd n gs T) φ y)
  | [], [], _, _, φ => by
      funext y
      show φ y = sg (parityOn [] []) * act S (Pauli.one n) φ y
      rw [act_one]
      show φ y = sg false * φ y
      rw [sg_false, Semiring.one_mul]
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | g :: gs, b :: l, h, hlen, φ => by
      have hl : l.length = gs.length := by simpa using h
      have hg := hlen g (List.mem_cons_self ..)
      have hgs : ∀ a ∈ gs, Pauli.Len n a.op := fun a ha => hlen a (List.mem_cons_of_mem g ha)
      have ih := proj_expand S gs l hl hgs φ
      show idPlus S b g.op (proj S gs l φ) = _
      unfold idPlus
      rw [ih, act_bsum]
      funext y
      show _ = bsum gs.length (fun T => sg (parityOn l T) * act S (selProd n gs T) φ y) +
        bsum gs.length (fun T => sg (Bool.xor b (parityOn l T)) *
          act S (Pauli.mul g.op (selProd n gs T)) φ y)
      congr 1
      rw [← bsum_mul_left]
      apply bsum_congr
      intro T _
      rw [act_smul, act_mul S hg (selProd_len (n := n) gs T hgs), sg_xor]
      try dsimp only
      ac_rfl

theorem proj_append (S : Scalars R) {n : Nat} : ∀ (gs hs : List Gen) (l l' : List Bool),
    l.length = gs.length → ∀ φ : Vec R n,
      proj S (gs ++ hs) (l ++ l') φ = proj S gs l (proj S hs l' φ)
  | [], _, [], _, _, _ => rfl
  | [], _, _ :: _, _, h, _ => by cases h
  | _ :: _, _, [], _, h, _ => by cases h
  | g :: gs, hs, b :: l, l', h, φ => by
      show idPlus S b g.op (proj S (gs ++ hs) (l ++ l') φ) = idPlus S b g.op (proj S gs l _)
      rw [proj_append S gs hs l l' (by simpa using h) φ]

/-- The trace of `E_l` is `Σ_T l^T tr(P_T)`. -/
theorem trace_expand (S : Scalars R) {n : Nat} (gs : List Gen) (l : List Bool)
    (hl : l.length = gs.length) (hlen : ∀ g ∈ gs, Pauli.Len n g.op) :
    trace n (proj S gs l) =
      bsum gs.length (fun T => sg (parityOn l T) * trace n (act S (selProd n gs T))) := by
  unfold trace
  rw [bsum_congr n (g := fun y => bsum gs.length (fun T =>
      sg (parityOn l T) * ev (act S (selProd n gs T) (bas y)) y)) (fun y hy => by
    rw [ev_of _ hy, proj_expand S gs l hl hlen]
    dsimp only
    apply bsum_congr
    intro T _
    rw [ev_of _ hy])]
  rw [bsum_swap]
  apply bsum_congr
  intro T _
  rw [bsum_mul_left]

theorem xr_eq_self_iff : ∀ (y x : List Bool), y.length = x.length →
    (xr y x = y ↔ x = List.replicate x.length false)
  | [], [], _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: y, b :: x, h => by
      have ih := xr_eq_self_iff y x (by simpa using h)
      show ((a != b) :: xr y x = a :: y) ↔ (b :: x = false :: List.replicate x.length false)
      constructor
      · intro he
        have h1 := List.head_eq_of_cons_eq he
        have hb : b = false := by revert h1; cases a <;> cases b <;> decide
        rw [hb]
        exact congrArg (List.cons false) (ih.mp (List.tail_eq_of_cons_eq he))
      · intro he
        rw [List.head_eq_of_cons_eq he, ih.mpr (List.tail_eq_of_cons_eq he)]
        cases a <;> rfl

/-- The trace of a Pauli operator: `2^n i^k` for `i^k I`, and `0` otherwise. -/
theorem trace_act (S : Scalars R) {n : Nat} {p : Pauli} (hp : Pauli.Len n p) :
    trace n (act S p) =
      if p.x = List.replicate n false ∧ p.z = List.replicate n false then
        S.i ^ p.k * ((1 : R) + 1) ^ n
      else 0 := by
  unfold trace
  rw [bsum_congr n (g := fun y => S.i ^ p.k *
      ((-1 : R) ^ dotPar p.z (xr y p.x) * (if xr y p.x = y then 1 else 0)))
    (fun y hy => by rw [ev_of _ hy]; rfl)]
  rcases Decidable.em (p.x = List.replicate n false) with hx | hx
  · rw [bsum_congr n (g := fun y => S.i ^ p.k * (-1 : R) ^ dotPar p.z y) (fun y _ => by
        rw [hx, xr_replicate, if_pos rfl, Semiring.mul_one])]
    rw [bsum_mul_left, bsum_sign n p.z hp.2]
    rcases Decidable.em (p.z = List.replicate n false) with hz | hz
    · rw [if_pos hz, if_pos ⟨hx, hz⟩]
    · rw [if_neg hz, if_neg (fun h => hz h.2), Semiring.mul_zero]
  · rw [bsum_congr n (g := fun _ => (0 : R)) (fun y hy => by
        have hne : ¬ xr y p.x = y := fun h => hx (by
          have := (xr_eq_self_iff y p.x (hy.trans hp.1.symm)).mp h
          rwa [hp.1] at this)
        rw [if_neg hne, Semiring.mul_zero, Semiring.mul_zero]),
      bsum_zero, if_neg (fun h => hx h.1)]

/-! ## Pauli algebra: products of commuting Hermitian operators -/

theorem acf_iff (a : Nat) : ((a % 2 == 1) = false) ↔ a % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h] <;> decide

theorem anticommutes_false_iff (p q : Pauli) :
    anticommutes p q = false ↔ (dotPar p.x q.z + dotPar p.z q.x) % 2 = 0 := acf_iff _

theorem dotPar_xorVec_left_mod (a b w : List Bool) (h : a.length = b.length) :
    dotPar (xorVec a b) w % 2 = (dotPar a w + dotPar b w) % 2 := by
  rw [dotPar_comm, dotPar_xorVec _ _ _ h, dotPar_comm w a, dotPar_comm w b]

theorem anticommutes_mul {p q r : Pauli} (hx : q.x.length = r.x.length)
    (hz : q.z.length = r.z.length) (h1 : anticommutes p q = false)
    (h2 : anticommutes p r = false) : anticommutes p (Pauli.mul q r) = false := by
  rw [anticommutes_false_iff] at h1 h2 ⊢
  show (dotPar p.x (xorVec q.z r.z) + dotPar p.z (xorVec q.x r.x)) % 2 = 0
  have e1 := dotPar_xorVec p.x q.z r.z hz
  have e2 := dotPar_xorVec p.z q.x r.x hx
  omega

theorem herm_mul {p q : Pauli} (hx : p.x.length = q.x.length) (hz : p.z.length = q.z.length)
    (hp : Pauli.Herm p) (hq : Pauli.Herm q) (hc : anticommutes p q = false) :
    Pauli.Herm (Pauli.mul p q) := by
  unfold Pauli.Herm at hp hq ⊢
  rw [anticommutes_false_iff] at hc
  show (p.k + q.k + 2 * dotPar p.z q.x + dotPar (xorVec p.z q.z) (xorVec p.x q.x)) % 2 = 0
  have e1 := dotPar_xorVec_left_mod p.z q.z (xorVec p.x q.x) hz
  have e2 := dotPar_xorVec p.z p.x q.x hx
  have e3 := dotPar_xorVec q.z p.x q.x hx
  have e4 := dotPar_comm p.x q.z
  omega

theorem herm_one (n : Nat) : Pauli.Herm (Pauli.one n) := by
  show (0 + dotPar (List.replicate n false) (List.replicate n false)) % 2 = 0
  rw [dotPar_replicate_false]

theorem anticommutes_one (p : Pauli) (n : Nat) : anticommutes p (Pauli.one n) = false := by
  rw [anticommutes_false_iff]
  show (dotPar p.x (List.replicate n false) + dotPar p.z (List.replicate n false)) % 2 = 0
  rw [dotPar_replicate_false, dotPar_replicate_false]

theorem selProd_nil (n : Nat) (M : List Bool) : selProd n [] M = Pauli.one n := by
  cases M with
  | nil => rfl
  | cons b M => cases b <;> rfl

theorem anticommutes_selProd {n : Nat} (p : Pauli) : ∀ (gs : List Gen) (T : List Bool),
    (∀ g ∈ gs, Pauli.Len n g.op ∧ anticommutes p g.op = false) →
      anticommutes p (selProd n gs T) = false
  | [], T, _ => by rw [selProd_nil]; exact anticommutes_one p n
  | _ :: _, [], _ => anticommutes_one p n
  | g :: gs, false :: T, h =>
      anticommutes_selProd p gs T (fun a ha => h a (List.mem_cons_of_mem g ha))
  | g :: gs, true :: T, h => by
      have hg := h g (List.mem_cons_self ..)
      have hs := selProd_len (n := n) gs T (fun a ha => (h a (List.mem_cons_of_mem g ha)).1)
      exact anticommutes_mul (hg.1.1.trans hs.1.symm) (hg.1.2.trans hs.2.symm) hg.2
        (anticommutes_selProd p gs T (fun a ha => h a (List.mem_cons_of_mem g ha)))

/-- A product of commuting Hermitian generators is Hermitian. -/
theorem selProd_herm {n : Nat} : ∀ (gs : List Gen), GensWF n gs → ∀ T : List Bool,
    Pauli.Herm (selProd n gs T)
  | [], _, T => by rw [selProd_nil]; exact herm_one n
  | _ :: _, _, [] => herm_one n
  | g :: gs, hwf, false :: T => selProd_herm gs hwf.tail T
  | g :: gs, hwf, true :: T => by
      have hg := hwf g (List.mem_cons_self ..)
      have hs := selProd_len (n := n) gs T (fun a ha => (hwf a (List.mem_cons_of_mem g ha)).1)
      exact herm_mul (hg.1.1.trans hs.1.symm) (hg.1.2.trans hs.2.symm) hg.2.1
        (selProd_herm gs hwf.tail T)
        (anticommutes_selProd g.op gs T (fun a ha =>
          ⟨(hwf a (List.mem_cons_of_mem g ha)).1, hg.2.2 a (List.mem_cons_of_mem g ha)⟩))

theorem selProd_zero {n : Nat} : ∀ (gs : List Gen) (k : Nat),
    selProd n gs (List.replicate k false) = Pauli.one n
  | [], k => selProd_nil n _
  | _ :: _, 0 => rfl
  | _ :: gs, k + 1 => selProd_zero gs k

theorem xorVec_left_comm (a b c : List Bool) (hab : a.length = b.length)
    (hbc : b.length = c.length) :
    xorVec a (xorVec b c) = xorVec b (xorVec a c) := by
  rw [← xorVec_assoc _ _ _ hab hbc, xorVec_comm a b, xorVec_assoc _ _ _ hab.symm (hab.trans hbc)]

theorem xorVec_xorVec_cancel (g a b : List Bool) (hga : g.length = a.length)
    (hab : a.length = b.length) : xorVec (xorVec g a) (xorVec g b) = xorVec a b := by
  have hagb : a.length = (xorVec g b).length := by
    rw [xorVec_length _ _ (hga.trans hab)]; exact hga.symm
  have hgab : g.length = (xorVec a b).length := by rw [xorVec_length _ _ hab]; exact hga
  rw [xorVec_assoc _ _ _ hga hagb, xorVec_left_comm a g b hga.symm (hga.trans hab),
    xorVec_cancel_left g _ hgab]

/-- The `X` and `Z` parts of `P_T` are linear in the mask. -/
theorem selProd_xr {n : Nat} : ∀ (gs : List Gen) (T T' : List Bool),
    T.length = gs.length → T'.length = gs.length → (∀ g ∈ gs, Pauli.Len n g.op) →
      (selProd n gs (xr T T')).x = xorVec (selProd n gs T).x (selProd n gs T').x ∧
      (selProd n gs (xr T T')).z = xorVec (selProd n gs T).z (selProd n gs T').z
  | [], [], [], _, _, _ => by
      show List.replicate n false = xorVec (List.replicate n false) (List.replicate n false) ∧
        List.replicate n false = xorVec (List.replicate n false) (List.replicate n false)
      rw [xorVec_self_eq, List.length_replicate]
      exact ⟨rfl, rfl⟩
  | [], _ :: _, _, h, _, _ => by cases h
  | [], [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _, _ => by cases h
  | _ :: _, _ :: _, [], _, h, _ => by cases h
  | g :: gs, a :: T, a' :: T', h, h', hlen => by
      have hg := hlen g (List.mem_cons_self ..)
      have hgs : ∀ b ∈ gs, Pauli.Len n b.op := fun b hb => hlen b (List.mem_cons_of_mem g hb)
      have ih := selProd_xr gs T T' (by simpa using h) (by simpa using h') hgs
      have hA := selProd_len (n := n) gs T hgs
      have hB := selProd_len (n := n) gs T' hgs
      cases a <;> cases a'
      · exact ih
      · show xorVec g.op.x (selProd n gs (xr T T')).x =
            xorVec (selProd n gs T).x (xorVec g.op.x (selProd n gs T').x) ∧
          xorVec g.op.z (selProd n gs (xr T T')).z =
            xorVec (selProd n gs T).z (xorVec g.op.z (selProd n gs T').z)
        rw [ih.1, ih.2]
        exact ⟨xorVec_left_comm _ _ _ (hg.1.trans hA.1.symm) (hA.1.trans hB.1.symm),
          xorVec_left_comm _ _ _ (hg.2.trans hA.2.symm) (hA.2.trans hB.2.symm)⟩
      · show xorVec g.op.x (selProd n gs (xr T T')).x =
            xorVec (xorVec g.op.x (selProd n gs T).x) (selProd n gs T').x ∧
          xorVec g.op.z (selProd n gs (xr T T')).z =
            xorVec (xorVec g.op.z (selProd n gs T).z) (selProd n gs T').z
        rw [ih.1, ih.2]
        exact ⟨(xorVec_assoc _ _ _ (hg.1.trans hA.1.symm) (hA.1.trans hB.1.symm)).symm,
          (xorVec_assoc _ _ _ (hg.2.trans hA.2.symm) (hA.2.trans hB.2.symm)).symm⟩
      · show (selProd n gs (xr T T')).x =
            xorVec (xorVec g.op.x (selProd n gs T).x) (xorVec g.op.x (selProd n gs T').x) ∧
          (selProd n gs (xr T T')).z =
            xorVec (xorVec g.op.z (selProd n gs T).z) (xorVec g.op.z (selProd n gs T').z)
        rw [ih.1, ih.2]
        exact ⟨(xorVec_xorVec_cancel _ _ _ (hg.1.trans hA.1.symm) (hA.1.trans hB.1.symm)).symm,
          (xorVec_xorVec_cancel _ _ _ (hg.2.trans hA.2.symm) (hA.2.trans hB.2.symm)).symm⟩

theorem Pauli.Eqv.symm' {p q : Pauli} (h : Pauli.Eqv p q) : Pauli.Eqv q p :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem Pauli.Eqv.trans' {p q r : Pauli} (h : Pauli.Eqv p q) (h' : Pauli.Eqv q r) :
    Pauli.Eqv p r :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

theorem mul_congr_right (p : Pauli) {q q' : Pauli} (h : Pauli.Eqv q q') :
    Pauli.Eqv (Pauli.mul p q) (Pauli.mul p q') := by
  obtain ⟨hk, hx, hz⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · show (p.k + q.k + 2 * dotPar p.z q.x) % 4 = (p.k + q'.k + 2 * dotPar p.z q'.x) % 4
    rw [hx]
    omega
  · show xorVec p.x q.x = xorVec p.x q'.x
    rw [hx]
  · show xorVec p.z q.z = xorVec p.z q'.z
    rw [hz]

theorem mul_assoc_eqv {n : Nat} {p q r : Pauli} (hp : Pauli.Len n p) (hq : Pauli.Len n q)
    (hr : Pauli.Len n r) :
    Pauli.Eqv (Pauli.mul (Pauli.mul p q) r) (Pauli.mul p (Pauli.mul q r)) := by
  refine ⟨?_, ?_, ?_⟩
  · show (p.k + q.k + 2 * dotPar p.z q.x + r.k + 2 * dotPar (xorVec p.z q.z) r.x) % 4 =
      (p.k + (q.k + r.k + 2 * dotPar q.z r.x) + 2 * dotPar p.z (xorVec q.x r.x)) % 4
    have e1 := dotPar_xorVec_left_mod p.z q.z r.x (hp.2.trans hq.2.symm)
    have e2 := dotPar_xorVec p.z q.x r.x (hq.1.trans hr.1.symm)
    omega
  · exact xorVec_assoc _ _ _ (hp.1.trans hq.1.symm) (hq.1.trans hr.1.symm)
  · exact xorVec_assoc _ _ _ (hp.2.trans hq.2.symm) (hq.2.trans hr.2.symm)

theorem one_mul_eqv {n : Nat} {p : Pauli} (hp : Pauli.Len n p) :
    Pauli.Eqv p (Pauli.mul (Pauli.one n) p) := by
  refine ⟨?_, ?_, ?_⟩
  · show p.k % 4 = (0 + p.k + 2 * dotPar (List.replicate n false) p.x) % 4
    rw [dotPar_replicate_false_left]
    omega
  · exact (xorVec_replicate_false_left n p.x hp.1).symm
  · exact (xorVec_replicate_false_left n p.z hp.2).symm

/-- `P_{T ++ M}` over `gs ++ hs` is `P_T P_M`. -/
theorem selProd_append_eqv {n : Nat} : ∀ (gs hs : List Gen) (T M : List Bool),
    T.length = gs.length → (∀ g ∈ gs, Pauli.Len n g.op) → (∀ g ∈ hs, Pauli.Len n g.op) →
      Pauli.Eqv (selProd n (gs ++ hs) (T ++ M)) (Pauli.mul (selProd n gs T) (selProd n hs M))
  | [], hs, [], M, _, _, hh => one_mul_eqv (selProd_len hs M hh)
  | [], _, _ :: _, _, h, _, _ => by cases h
  | _ :: _, _, [], _, h, _, _ => by cases h
  | g :: gs, hs, false :: T, M, h, hg, hh =>
      selProd_append_eqv gs hs T M (by simpa using h)
        (fun a ha => hg a (List.mem_cons_of_mem g ha)) hh
  | g :: gs, hs, true :: T, M, h, hg, hh => by
      have hgs : ∀ a ∈ gs, Pauli.Len n a.op := fun a ha => hg a (List.mem_cons_of_mem g ha)
      have ih := selProd_append_eqv gs hs T M (by simpa using h) hgs hh
      show Pauli.Eqv (Pauli.mul g.op (selProd n (gs ++ hs) (T ++ M)))
        (Pauli.mul (Pauli.mul g.op (selProd n gs T)) (selProd n hs M))
      exact Pauli.Eqv.trans' (mul_congr_right g.op ih)
        (Pauli.Eqv.symm' (mul_assoc_eqv (hg g (List.mem_cons_self ..)) (selProd_len gs T hgs)
          (selProd_len hs M hh)))

/-! ## The frame sector through the generators of the frame group -/

/-- A generator of the frame group as a rotation generator; only its
    operator is read. -/
def wrapGen (p : Pauli) : Gen := ⟨false, 0, p⟩

/-- The generators of `S_F(C)` as a list of rotation generators. -/
def frameGenList (s : CodeState) (F : Frame) : List Gen := (frameGens s F).map wrapGen

/-- `Π̃ = ∏_k (I + s_k)` over the generators `s_k` of the frame group. -/
def sectorProj (S : Scalars R) (s : CodeState) (F : Frame) (φ : Vec R s.Q.length) :
    Vec R s.Q.length :=
  proj S (frameGenList s F) (List.replicate (frameGenList s F).length false) φ

theorem mem_frameGens {s : CodeState} {F : Frame} {σ : Sector} {g : List Bool × Bool}
    (hg : g ∈ sectorGens s F σ) : signedPauli s.Q.length σ g ∈ frameGens s F := by
  cases σ
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩)

theorem frameGens_cases {s : CodeState} {F : Frame} {p : Pauli} (hp : p ∈ frameGens s F) :
    (∃ g ∈ sectorGens s F Sector.X, p = signedPauli s.Q.length Sector.X g) ∨
      (∃ g ∈ sectorGens s F Sector.Z, p = signedPauli s.Q.length Sector.Z g) := by
  rcases List.mem_append.mp hp with h | h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨g, hg, rfl⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨g, hg, rfl⟩

theorem signedPauli_len' {s : CodeState} {F : Frame} (hF : LogField.LenOK s F) {σ : Sector}
    {g : List Bool × Bool} (hg : g ∈ sectorGens s F σ) :
    Pauli.Len s.Q.length (signedPauli s.Q.length σ g) := by
  have hl := sectorGens_len hF σ g hg
  cases σ
  · exact ⟨hl, List.length_replicate ..⟩
  · exact ⟨List.length_replicate .., hl⟩

theorem signedPauli_herm (n : Nat) (σ : Sector) (g : List Bool × Bool) :
    Pauli.Herm (signedPauli n σ g) := by
  obtain ⟨v, b⟩ := g
  cases σ
  · show ((if b then 2 else 0) + dotPar (List.replicate n false) v) % 2 = 0
    rw [dotPar_replicate_false_left]
    cases b <;> rfl
  · show ((if b then 2 else 0) + dotPar v (List.replicate n false)) % 2 = 0
    rw [dotPar_replicate_false]
    cases b <;> rfl

theorem frameGens_commute {s : CodeState} {F : Frame} (hcomm : GensCommute s F) {p q : Pauli}
    (hp : p ∈ frameGens s F) (hq : q ∈ frameGens s F) : anticommutes p q = false := by
  rw [anticommutes_false_iff]
  rcases frameGens_cases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
    rcases frameGens_cases hq with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · show (dotPar a.1 (List.replicate s.Q.length false) +
      dotPar (List.replicate s.Q.length false) b.1) % 2 = 0
    rw [dotPar_replicate_false, dotPar_replicate_false_left]
  · show (dotPar a.1 b.1 +
      dotPar (List.replicate s.Q.length false) (List.replicate s.Q.length false)) % 2 = 0
    rw [dotPar_replicate_false, Nat.add_zero, dotPar_comm]
    exact hcomm a ha b hb
  · show (dotPar (List.replicate s.Q.length false) (List.replicate s.Q.length false) +
      dotPar a.1 b.1) % 2 = 0
    rw [dotPar_replicate_false, Nat.zero_add]
    exact hcomm b hb a ha
  · show (dotPar (List.replicate s.Q.length false) b.1 +
      dotPar a.1 (List.replicate s.Q.length false)) % 2 = 0
    rw [dotPar_replicate_false, dotPar_replicate_false_left]

/-- The generators of the frame group are Hermitian and commute (F1, W1). -/
theorem frameGenList_wf {s : CodeState} {F : Frame} (hF : LogField.LenOK s F)
    (hcomm : GensCommute s F) : GensWF s.Q.length (frameGenList s F) := by
  intro g hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
  refine ⟨?_, ?_, ?_⟩
  · rcases frameGens_cases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> exact signedPauli_len' hF ha
  · rcases frameGens_cases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> exact signedPauli_herm _ _ _
  · intro h hh
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hh
    exact frameGens_commute hcomm hp hq

/-- Each generator fixes `∏_k (I + s_k) φ`. -/
theorem act_proj_zero_mem (S : Scalars R) {n : Nat} : ∀ (gs : List Gen), GensWF n gs →
    ∀ g ∈ gs, ∀ φ : Vec R n,
      act S g.op (proj S gs (List.replicate gs.length false) φ) =
        proj S gs (List.replicate gs.length false) φ
  | [], _, _, hg, _ => absurd hg List.not_mem_nil
  | h :: gs, hwf, g, hg, φ => by
      have hh := hwf h (List.mem_cons_self ..)
      show act S g.op (idPlus S false h.op (proj S gs (List.replicate gs.length false) φ)) =
        idPlus S false h.op _
      rcases List.mem_cons.mp hg with rfl | hg'
      · rw [act_idPlus_self S hh.1 hh.2.1]
        funext y
        rw [sg_false, Semiring.one_mul]
      · have hgw := hwf g hg
        rw [act_idPlus_of S hgw.1 hh.1 (hgw.2.2 h (List.mem_cons_self ..)),
          act_proj_zero_mem S gs hwf.tail g hg' φ]

theorem act_sector_of_fix (S : Scalars R) {n : Nat} (σ : Sector) (v : List Bool) (b : Bool)
    {ψ : Vec R n} (h : act S (signedPauli n σ (v, b)) ψ = ψ) :
    act S (sectorPauli n σ v) ψ = fun y => sg b * ψ y := by
  rw [act_congr S (signedPauli_eqv n σ v b), act_signP] at h
  funext y
  have h2 := congrFun h y
  try dsimp only at h2
  rw [← h2, ← Semiring.mul_assoc, sg_mul_self, Semiring.one_mul]

theorem sectorProj_fix (S : Scalars R) {s : CodeState} {F : Frame} (hF : LogField.LenOK s F)
    (hcomm : GensCommute s F) (φ : Vec R s.Q.length) {p : Pauli} (hp : p ∈ frameGens s F) :
    act S p (sectorProj S s F φ) = sectorProj S s F φ :=
  act_proj_zero_mem S _ (frameGenList_wf hF hcomm) (wrapGen p) (List.mem_map.mpr ⟨p, hp, rfl⟩) φ

/-- `Π̃ φ` lies in the frame sector `V_F(C)`, for every `φ`. -/
theorem sectorProj_inSector (S : Scalars R) {s : CodeState} {F : Frame}
    (hF : LogField.LenOK s F) (hcomm : GensCommute s F) (φ : Vec R s.Q.length) :
    InSector S s F (sectorProj S s F φ) := by
  refine ⟨fun r hr => ?_, fun e he => ?_⟩
  · have hmem : (rowVector s.Q r, false) ∈ sectorGens s F r.sector :=
      List.mem_append_left _
        (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true rfl⟩, rfl⟩)
    have h := act_sector_of_fix S r.sector _ false (sectorProj_fix S hF hcomm φ (mem_frameGens hmem))
    unfold rowPauli
    rw [h]
    funext y
    rw [sg_false, Semiring.one_mul]
  · have hmem : (e.vec, e.sign) ∈ sectorGens s F e.sector :=
      List.mem_append_right _
        (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true rfl⟩, rfl⟩)
    exact act_sector_of_fix S e.sector _ _ (sectorProj_fix S hF hcomm φ (mem_frameGens hmem))

theorem genBy_selProd {n : Nat} {gens : List Pauli} : ∀ (gs : List Gen) (M : List Bool),
    (∀ g ∈ gs, g.op ∈ gens) → GenBy n gens (selProd n gs M)
  | [], M, _ => by rw [selProd_nil]; exact .one
  | _ :: _, [], _ => .one
  | g :: gs, false :: M, h => genBy_selProd gs M (fun a ha => h a (List.mem_cons_of_mem g ha))
  | g :: gs, true :: M, h =>
      .mul (h g (List.mem_cons_self ..)) (genBy_selProd gs M (fun a ha => h a (List.mem_cons_of_mem g ha)))

/-! ## The trace of `E_l Π̃` (Lemma 6, `E_l V* ≠ 0`, without positivity) -/

/-- One surviving term of the trace: if `P_T s_M` is a multiple of `I`, with
    `s_M` in the frame group and `l` realized, the term `l^T i^k` is `1`. -/
theorem term_core (S : Scalars R) {s : CodeState} {F : Frame} {J : List Gen}
    {m : List Bool} (hL : InLambda s F J m) {T : List Bool} (hT : T.length = J.length)
    {P Sm : Pauli} (hP : P = selProd s.Q.length J T) (hgen : GenBy s.Q.length (frameGens s F) Sm)
    (hPh : Pauli.Herm P) (hSh : Pauli.Herm Sm) (hxs : P.x = Sm.x) (hzs : P.z = Sm.z) :
    sg (parityOn m T) * S.i ^ (Pauli.mul P Sm).k = 1 := by
  have hPh' : (P.k + dotPar Sm.z Sm.x) % 2 = 0 := by
    have h := hPh
    unfold Pauli.Herm at h
    rwa [hxs, hzs] at h
  have hSh' : (Sm.k + dotPar Sm.z Sm.x) % 2 = 0 := hSh
  have key : ∀ c : Bool, Sm.k % 4 = (P.k + (if c then 2 else 0)) % 4 →
      (Pauli.mul P Sm).k % 4 = (if c then 2 else 0) →
      sg (parityOn m T) * S.i ^ (Pauli.mul P Sm).k = 1 := by
    intro c hk hexp
    have hin : InFrameGroup s F (signP c (selProd s.Q.length J T)) := by
      rw [← hP]
      exact ⟨Sm, hgen, hk, hxs.symm, hzs.symm⟩
    rw [hL T hT c hin, S.i_pow_mod, hexp]
    cases c
    · show sg false * S.i ^ 0 = 1
      rw [sg_false, Semiring.pow_zero, Semiring.mul_one]
    · show sg true * S.i ^ 2 = 1
      rw [sg_true, Semiring.pow_two, S.i_mul_i, neg_one_mul_self]
  have hk : (Pauli.mul P Sm).k = P.k + Sm.k + 2 * dotPar Sm.z Sm.x := by
    show P.k + Sm.k + 2 * dotPar P.z Sm.x = _
    rw [hzs]
  cases hc : ((Sm.k + 3 * P.k) % 4 == 2)
  · have h1 : (Sm.k + 3 * P.k) % 4 ≠ 2 := fun h => by
      rw [h] at hc
      exact absurd hc (by decide)
    apply key false
    · rw [if_neg Bool.false_ne_true, Nat.add_zero]
      omega
    · rw [if_neg Bool.false_ne_true, hk]
      omega
  · have h1 : (Sm.k + 3 * P.k) % 4 = 2 := beq_iff_eq.mp hc
    apply key true
    · rw [if_pos rfl]
      omega
    · rw [if_pos rfl, hk]
      omega

theorem term_eq_one (S : Scalars R) {s : CodeState} {F : Frame} (hF : LogField.LenOK s F)
    (hcomm : GensCommute s F) {J : List Gen} (hJ : GensWF s.Q.length J) {m : List Bool}
    (hL : InLambda s F J m) {T M : List Bool} (hT : T.length = J.length)
    (hx : (Pauli.mul (selProd s.Q.length J T) (selProd s.Q.length (frameGenList s F) M)).x =
      List.replicate s.Q.length false)
    (hz : (Pauli.mul (selProd s.Q.length J T) (selProd s.Q.length (frameGenList s F) M)).z =
      List.replicate s.Q.length false) :
    sg (parityOn m T) *
      S.i ^ (Pauli.mul (selProd s.Q.length J T) (selProd s.Q.length (frameGenList s F) M)).k = 1 := by
  have hwfF := frameGenList_wf hF hcomm
  have hPl := selProd_len (n := s.Q.length) J T (fun a ha => (hJ a ha).1)
  have hSl := selProd_len (n := s.Q.length) (frameGenList s F) M (fun a ha => (hwfF a ha).1)
  exact term_core S hL hT rfl
    (genBy_selProd _ M (fun g hg => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
      exact hp))
    (selProd_herm J hJ T) (selProd_herm _ hwfF M)
    (eq_of_xorVec_zero' _ _ _ hPl.1 hSl.1 hx) (eq_of_xorVec_zero' _ _ _ hPl.2 hSl.2 hz)

/-- The trace of `E_l Π̃` is a power of two for every realized pattern `l`:
    `E_l V_F(C) ≠ 0` (Lemma 6, `if`), with no inner product. -/
theorem trace_sector (S : Scalars R) {s : CodeState} {F : Frame} (hF : LogField.LenOK s F)
    (hcomm : GensCommute s F) {J : List Gen} (hJ : GensWF s.Q.length J) {m : List Bool}
    (hm : m.length = J.length) (hL : InLambda s F J m) :
    ∃ d : Nat, trace s.Q.length (fun φ => proj S J m (sectorProj S s F φ)) = ((1 : R) + 1) ^ d := by
  have hwfF := frameGenList_wf hF hcomm
  have hlenJ : ∀ g ∈ J, Pauli.Len s.Q.length g.op := fun g hg => (hJ g hg).1
  have hlenF : ∀ g ∈ frameGenList s F, Pauli.Len s.Q.length g.op := fun g hg => (hwfF g hg).1
  have hlenL : ∀ g ∈ J ++ frameGenList s F, Pauli.Len s.Q.length g.op := fun g hg => by
    rcases List.mem_append.mp hg with h | h
    · exact hlenJ g h
    · exact hlenF g h
  have e1 : (fun φ => proj S J m (sectorProj S s F φ)) =
      proj S (J ++ frameGenList s F) (m ++ List.replicate (frameGenList s F).length false) := by
    funext φ
    exact (proj_append S J _ m _ hm φ).symm
  rw [e1, trace_expand S _ _ (by simp [hm]) hlenL]
  let A : List Bool → Bool := fun U =>
    (selProd s.Q.length (J ++ frameGenList s F) U).x == List.replicate s.Q.length false &&
      (selProd s.Q.length (J ++ frameGenList s F) U).z == List.replicate s.Q.length false
  have hterm : ∀ U, U.length = (J ++ frameGenList s F).length →
      sg (parityOn (m ++ List.replicate (frameGenList s F).length false) U) *
        trace s.Q.length (act S (selProd s.Q.length (J ++ frameGenList s F) U)) =
      ((1 : R) + 1) ^ s.Q.length * (if A U = true then 1 else 0) := by
    intro U hU
    have hT : (U.take J.length).length = J.length := by
      rw [List.length_take]
      rw [List.length_append] at hU
      omega
    rw [← List.take_append_drop J.length U]
    generalize U.take J.length = T at hT
    generalize U.drop J.length = M
    have heqv := selProd_append_eqv J (frameGenList s F) T M hT hlenJ hlenF
    have hPl := selProd_len (n := s.Q.length) J T hlenJ
    have hSl := selProd_len (n := s.Q.length) (frameGenList s F) M hlenF
    have hact : act (n := s.Q.length) S (selProd s.Q.length (J ++ frameGenList s F) (T ++ M)) =
        act (n := s.Q.length) S (Pauli.mul (selProd s.Q.length J T) (selProd s.Q.length (frameGenList s F) M)) :=
      funext (fun φ => act_congr S heqv φ)
    rw [hact, trace_act S (Pauli.len_mul hPl hSl), parityOn_append m T _ M (hT.trans hm.symm),
      parityOn_of_all_false _ M (fun x hx => List.eq_of_mem_replicate hx), Bool.xor_false]
    rcases Decidable.em
        ((Pauli.mul (selProd s.Q.length J T) (selProd s.Q.length (frameGenList s F) M)).x =
          List.replicate s.Q.length false ∧
        (Pauli.mul (selProd s.Q.length J T) (selProd s.Q.length (frameGenList s F) M)).z =
          List.replicate s.Q.length false) with h | h
    · have hA : A (T ++ M) = true := by
        show ((selProd s.Q.length (J ++ frameGenList s F) (T ++ M)).x ==
          List.replicate s.Q.length false &&
          (selProd s.Q.length (J ++ frameGenList s F) (T ++ M)).z ==
          List.replicate s.Q.length false) = true
        rw [heqv.2.1, heqv.2.2, h.1, h.2, beq_self_eq_true, Bool.and_self]
      rw [if_pos h, hA, if_pos rfl, ← Semiring.mul_assoc, term_eq_one S hF hcomm hJ hL hT h.1 h.2,
        Semiring.one_mul, Semiring.mul_one]
    · have hA : A (T ++ M) = false := by
        cases hb : A (T ++ M)
        · rfl
        · exfalso
          apply h
          have hb' : ((selProd s.Q.length (J ++ frameGenList s F) (T ++ M)).x ==
              List.replicate s.Q.length false &&
              (selProd s.Q.length (J ++ frameGenList s F) (T ++ M)).z ==
              List.replicate s.Q.length false) = true := hb
          rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, heqv.2.1, heqv.2.2] at hb'
          exact hb'
      rw [if_neg h, hA, if_neg Bool.false_ne_true, Semiring.mul_zero, Semiring.mul_zero]
  rw [bsum_congr _ hterm, bsum_mul_left]
  have hA0 : A (List.replicate (J ++ frameGenList s F).length false) = true := by
    show ((selProd s.Q.length (J ++ frameGenList s F) (List.replicate _ false)).x ==
      List.replicate s.Q.length false &&
      (selProd s.Q.length (J ++ frameGenList s F) (List.replicate _ false)).z ==
      List.replicate s.Q.length false) = true
    rw [selProd_zero]
    show (List.replicate s.Q.length false == List.replicate s.Q.length false &&
      List.replicate s.Q.length false == List.replicate s.Q.length false) = true
    rw [beq_self_eq_true, Bool.and_self]
  have hAcl : ∀ U V, U.length = (J ++ frameGenList s F).length →
      V.length = (J ++ frameGenList s F).length → A U = true → A V = true →
        A (xr U V) = true := by
    intro U V hU hV hAU hAV
    have hAU' : ((selProd s.Q.length (J ++ frameGenList s F) U).x ==
        List.replicate s.Q.length false &&
        (selProd s.Q.length (J ++ frameGenList s F) U).z ==
        List.replicate s.Q.length false) = true := hAU
    have hAV' : ((selProd s.Q.length (J ++ frameGenList s F) V).x ==
        List.replicate s.Q.length false &&
        (selProd s.Q.length (J ++ frameGenList s F) V).z ==
        List.replicate s.Q.length false) = true := hAV
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hAU' hAV'
    have hl := selProd_xr (n := s.Q.length) (J ++ frameGenList s F) U V hU hV hlenL
    show ((selProd s.Q.length (J ++ frameGenList s F) (xr U V)).x ==
      List.replicate s.Q.length false &&
      (selProd s.Q.length (J ++ frameGenList s F) (xr U V)).z ==
      List.replicate s.Q.length false) = true
    have hrep : xorVec (List.replicate s.Q.length false) (List.replicate s.Q.length false) =
        List.replicate s.Q.length false := by
      rw [xorVec_self_eq, List.length_replicate]
    rw [hl.1, hl.2, hAU'.1, hAU'.2, hAV'.1, hAV'.2, hrep, beq_self_eq_true, Bool.and_self]
  obtain ⟨d, hd⟩ := bsum_indicator_pow2 (R := R) _ A hA0 hAcl
  exact ⟨s.Q.length + d, by rw [hd, Semiring.pow_add]⟩

/-- Lemma 6, `if`, read as cancellation: a scalar identity that holds on the
    `l`-component of every state of the frame sector holds outright, for
    every realized pattern `l`. -/
theorem scalar_eq_of_sector (S : Scalars R) {s : CodeState} {F : Frame}
    (hF : LogField.LenOK s F) (hcomm : GensCommute s F) {J : List Gen}
    (hJ : GensWF s.Q.length J) {m : List Bool} (hm : m.length = J.length)
    (hL : InLambda s F J m) {a b : R}
    (h : ∀ ψ, InSector S s F ψ → ∀ y, a * proj S J m ψ y = b * proj S J m ψ y) : a = b := by
  obtain ⟨d, hd⟩ := trace_sector S hF hcomm hJ hm hL
  have h1 : a * trace s.Q.length (fun φ => proj S J m (sectorProj S s F φ)) =
      b * trace s.Q.length (fun φ => proj S J m (sectorProj S s F φ)) := by
    unfold trace
    rw [← bsum_mul_left, ← bsum_mul_left]
    apply bsum_congr
    intro y hy
    rw [ev_of _ hy]
    exact h _ (sectorProj_inSector S hF hcomm _) ⟨y, hy⟩
  rw [hd] at h1
  apply cancel_two_pow S d
  rw [CommRing.mul_comm, h1, CommRing.mul_comm]

/-- With no `-I` in the frame group, the empty pattern is realized. -/
theorem inLambda_nil {s : CodeState} {F : Frame} (hF : LogField.LenOK s F)
    (hcons : ∀ σ, SectorConsistent s F σ) (hcomm : GensCommute s F) : InLambda s F [] [] := by
  intro T hT c hc
  cases T with
  | cons _ _ => cases hT
  | nil =>
      cases c
      · rfl
      · exfalso
        have h1 := (inFrameGroup_iff hF hcons hcomm _).mp hc
        rw [frameSign_signP] at h1
        have h2 : frameSign s F (Pauli.one s.Q.length) = some true := h1
        rw [frameSign_one] at h2
        cases h2

/-- A scalar that acts on the frame sector as another acts is that scalar:
    `V_F(C) ≠ 0` for a consistent frame. -/
theorem scalar_eq_on_sector (S : Scalars R) {s : CodeState} {F : Frame}
    (hF : LogField.LenOK s F) (hcons : ∀ σ, SectorConsistent s F σ) (hcomm : GensCommute s F)
    {a b : R} (h : ∀ ψ, InSector S s F ψ → ∀ y, a * ψ y = b * ψ y) : a = b :=
  scalar_eq_of_sector S hF hcomm (J := []) (fun _ h => absurd h List.not_mem_nil) (m := []) rfl
    (inLambda_nil hF hcons hcomm) (fun ψ hψ y => h ψ hψ y)

/-! ## Phases of exact order -/

/-- `ζ` has exact order `2 den`: `ζ m = 1` only when `2 den ∣ m`. It is a
    property of `ζ`, not of the ring: in `ℂ` the intended
    `ζ m = exp(i π m / den)` has it, while `ζ m = i^m` at `den = 6` is a
    phase map over `ℂ` too and lacks it. The direction test ⇒ predicate does not
    need it; the converse does (`converse_fails_without_order`). -/
def Phases.Primitive {den : Nat} (P : Phases R den) : Prop :=
  ∀ m : Int, P.ζ m = 1 → (2 * (den : Int)) ∣ m

theorem Phases.dvd_of_eq {den : Nat} (P : Phases R den) (hP : P.Primitive) {a b : Int}
    (h : P.ζ a = P.ζ b) : (2 * (den : Int)) ∣ a - b := by
  apply hP
  rw [Int.sub_eq_add_neg, P.ζ_add, h, CommRing.mul_comm, P.ζ_neg_mul]

theorem emod_of_two_mul_dvd {d x : Int} (h : 2 * d ∣ 2 * x) : x % d = 0 := by
  obtain ⟨t, ht⟩ := h
  apply Int.emod_eq_zero_of_dvd
  exact ⟨t, Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) (by rw [ht, Int.mul_assoc])⟩

/-! ## The gate on the eigenspaces of the generators anticommuting with `p` -/

/-- `U E_m = ζ(2 Φ_J(m)) U' E_m`, with `J = J(p)`, `E_m` the projection onto
    the joint eigenspace of `J` with eigenvalues `m`, and `U'` the gate flipped
    at `p`. -/
theorem gateOp_projJ (S : Scalars R) {den : Nat} (P : Phases R den) {n : Nat} (p : Pauli) :
    ∀ (gs : List Gen), GensWF n gs → ∀ (m : List Bool),
      m.length = (gs.filter (fun g => anticommutes g.op p)).length → ∀ φ : Vec R n,
      gateOp S P gs (proj S (gs.filter (fun g => anticommutes g.op p)) m φ) =
        fun y => P.ζ (2 * phaseNum (gs.filter (fun g => anticommutes g.op p)) m) *
          gateOp S P (flipGens p gs) (proj S (gs.filter (fun g => anticommutes g.op p)) m φ) y
  | [], _, m, hm, φ => by
      cases m with
      | cons _ _ => cases hm
      | nil =>
          funext y
          show proj S [] [] φ y = P.ζ (2 * phaseNum [] []) * proj S [] [] φ y
          rw [show (2 : Int) * phaseNum [] [] = 0 from rfl, P.ζ_zero, Semiring.one_mul]
  | g :: gs, hwf, m, hm, φ => by
      have hg := hwf g (List.mem_cons_self ..)
      have hcomm : ∀ a ∈ gs, Pauli.Len n a.op ∧ anticommutes g.op a.op = false :=
        fun a ha => ⟨(hwf a (List.mem_cons_of_mem g ha)).1, hg.2.2 a (List.mem_cons_of_mem g ha)⟩
      have hcomm' : ∀ a ∈ flipGens p gs, Pauli.Len n a.op ∧ anticommutes g.op a.op = false := by
        intro a ha
        obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
        rw [flipGen_op]
        exact hcomm a0 ha0
      cases ha : anticommutes g.op p
      · have hf : (g :: gs).filter (fun g => anticommutes g.op p) =
            gs.filter (fun g => anticommutes g.op p) :=
          List.filter_cons_of_neg (by rw [ha]; exact Bool.false_ne_true)
        have hfg : flipGen p g = g := by unfold flipGen; rw [ha]; rfl
        rw [hf] at hm ⊢
        show gexp S P g (gateOp S P gs _) =
          fun y => _ * gexp S P (flipGen p g) (gateOp S P (flipGens p gs) _) y
        rw [hfg, gateOp_projJ S P p gs hwf.tail m hm φ, gexp_smul]
      · have hf : (g :: gs).filter (fun g => anticommutes g.op p) =
            g :: gs.filter (fun g => anticommutes g.op p) :=
          List.filter_cons_of_pos (p := fun g : Gen => anticommutes g.op p) ha
        rw [hf] at hm ⊢
        cases m with
        | nil => cases hm
        | cons b m =>
            have hm' : m.length = (gs.filter (fun g => anticommutes g.op p)).length := by
              simpa using hm
            have ih := gateOp_projJ S P p gs hwf.tail m hm' φ
            generalize hX : proj S (gs.filter (fun g => anticommutes g.op p)) m φ = X at ih
            show gexp S P g (gateOp S P gs (idPlus S b g.op _)) =
              fun y => P.ζ (2 * phaseNum (g :: gs.filter (fun g => anticommutes g.op p)) (b :: m)) *
                gexp S P (flipGen p g) (gateOp S P (flipGens p gs) (idPlus S b g.op _)) y
            rw [hX, ← idPlus_gateOp S P hg.1 b gs hcomm, ← idPlus_gateOp S P hg.1 b (flipGens p gs) hcomm',
              ih, idPlus_smul, gexp_smul, gexp_idPlus S P hg.1 hg.2.1]
            have hflip : gexp S P (flipGen p g) (idPlus S b g.op (gateOp S P (flipGens p gs) X)) =
                fun y => (((1 : R) + 1) * P.ζ (if b then genA g else -genA g)) *
                  idPlus S b g.op (gateOp S P (flipGens p gs) X) y := by
              have h1 := gexp_idPlus S P (g := flipGen p g) (by rw [flipGen_op]; exact hg.1)
                (by rw [flipGen_op]; exact hg.2.1) b (gateOp S P (flipGens p gs) X)
              rw [flipGen_op] at h1
              rw [h1]
              have hga : genA (flipGen p g) = -genA g := by
                unfold flipGen
                rw [ha]
                unfold genA
                cases g.neg <;> simp
              rw [hga]
              cases b
              · rfl
              · rw [if_pos rfl, if_pos rfl, Int.neg_neg]
            have hphase : phaseNum (g :: gs.filter (fun g => anticommutes g.op p)) (b :: m) =
                (if (g.neg != b) then -(g.num : Int) else (g.num : Int)) +
                  phaseNum (gs.filter (fun g => anticommutes g.op p)) m := rfl
            have ht : (if b then -genA g else genA g) =
                (if (g.neg != b) then -(g.num : Int) else (g.num : Int)) := by
              unfold genA
              cases g.neg <;> cases b <;> simp
            have ht' : (if b then genA g else -genA g) =
                -(if (g.neg != b) then -(g.num : Int) else (g.num : Int)) := by
              rw [← ht]
              cases b
              · rfl
              · show genA g = - -genA g
                rw [Int.neg_neg]
            rw [hflip, hphase, ht, ht']
            generalize (if (g.neg != b) then -(g.num : Int) else (g.num : Int)) = t
            generalize phaseNum (gs.filter (fun g => anticommutes g.op p)) m = Φ
            funext y
            try dsimp only
            have key : P.ζ (2 * (t + Φ)) * P.ζ (-t) = P.ζ t * P.ζ (2 * Φ) := by
              rw [← P.ζ_add, ← P.ζ_add]
              congr 1
              omega
            calc P.ζ (2 * Φ) * (((1 : R) + 1) * P.ζ t * idPlus S b g.op (gateOp S P (flipGens p gs) X) y)
                = ((1 : R) + 1) * (P.ζ t * P.ζ (2 * Φ)) *
                    idPlus S b g.op (gateOp S P (flipGens p gs) X) y := by ac_rfl
              _ = ((1 : R) + 1) * (P.ζ (2 * (t + Φ)) * P.ζ (-t)) *
                    idPlus S b g.op (gateOp S P (flipGens p gs) X) y := by rw [key]
              _ = P.ζ (2 * (t + Φ)) * (((1 : R) + 1) * P.ζ (-t) *
                    idPlus S b g.op (gateOp S P (flipGens p gs) X) y) := by ac_rfl

/-! ## Link 1, predicate ⇒ condition, composed with link 2 -/

theorem gensWF_filter {n : Nat} {gs : List Gen} (h : GensWF n gs) (f : Gen → Bool) :
    GensWF n (gs.filter f) := by
  intro g hg
  obtain ⟨h1, h2, h3⟩ := h g (List.mem_filter.mp hg).1
  exact ⟨h1, h2, fun b hb => h3 b (List.mem_filter.mp hb).1⟩

theorem sectorPauli_herm (n : Nat) (σ : Sector) (v : List Bool) :
    Pauli.Herm (sectorPauli n σ v) := by
  cases σ
  · show (0 + dotPar (List.replicate n false) v) % 2 = 0
    rw [dotPar_replicate_false_left]
  · show (0 + dotPar v (List.replicate n false)) % 2 = 0
    rw [dotPar_replicate_false]

/-- The generators of `J(p)` commute with the gate's and the flipped gate's
    generators. -/
theorem commJ {n : Nat} {gs : List Gen} (hwf : GensWF n gs) (p : Pauli) (hs : List Gen)
    (hhs : ∀ h ∈ hs, ∃ h0 ∈ gs, h.op = h0.op) :
    ∀ a ∈ gs.filter (fun g => anticommutes g.op p),
      Pauli.Len n a.op ∧ ∀ h ∈ hs, Pauli.Len n h.op ∧ anticommutes a.op h.op = false := by
  intro a ha
  have ha' := (List.mem_filter.mp ha).1
  refine ⟨(hwf a ha').1, fun h hh => ?_⟩
  obtain ⟨h0, hh0, he⟩ := hhs h hh
  rw [he]
  exact ⟨(hwf h0 hh0).1, (hwf a ha').2.2 h0 hh0⟩

theorem flipGens_ops (p : Pauli) (gs : List Gen) :
    ∀ h ∈ flipGens p gs, ∃ h0 ∈ gs, h.op = h0.op := by
  intro h hh
  obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hh
  exact ⟨h0, hh0, flipGen_op p h0⟩

/-- The row step of Lemmas 7 and 9, predicate ⇒ condition: if `U` maps the
    frame sector into the `+1` eigenspace of a row `g` that fixes it, then
    `ζ(2 Φ_{J(g)}(l)) = 1` for every realized pattern `l` over `J(g)`. -/
theorem row_converse (S : Scalars R) {s : CodeState} {F : Frame} (hF : LogField.LenOK s F)
    (hcomm : GensCommute s F) {gate : Gate} (P : Phases R gate.den)
    (hwf : GensWF s.Q.length gate.gens) {g : Pauli} (hg : Pauli.Len s.Q.length g)
    (hpres : ∀ ψ, InSector S s F ψ →
      act S g (gateOp S P gate.gens ψ) = gateOp S P gate.gens ψ)
    (hfix : ∀ ψ, InSector S s F ψ → act S g ψ = ψ) {m : List Bool}
    (hm : m.length = (anticommutingGens gate g).length)
    (hL : InLambda s F (anticommutingGens gate g) m) :
    P.ζ (2 * phaseNum (anticommutingGens gate g) m) = 1 := by
  have hlens : ∀ a ∈ gate.gens, Pauli.Len s.Q.length a.op := fun a ha => (hwf a ha).1
  unfold anticommutingGens at hm hL ⊢
  apply scalar_eq_of_sector S hF hcomm (gensWF_filter hwf _) hm hL
  intro ψ hψ y
  have h1 : gateOp S P (flipGens g gate.gens) ψ = gateOp S P gate.gens ψ := by
    have h0 := hpres ψ hψ
    rw [act_gateOp S P hg gate.gens hlens, hfix ψ hψ] at h0
    exact h0
  have h2 : gateOp S P gate.gens (proj S (gate.gens.filter (fun h => anticommutes h.op g)) m ψ) =
      gateOp S P (flipGens g gate.gens)
        (proj S (gate.gens.filter (fun h => anticommutes h.op g)) m ψ) := by
    rw [gateOp_proj_comm S P gate.gens _
        (commJ hwf g gate.gens (fun h hh => ⟨h, hh, rfl⟩)) m ψ,
      gateOp_proj_comm S P (flipGens g gate.gens) _
        (commJ hwf g _ (flipGens_ops g gate.gens)) m ψ, h1]
  rw [gateOp_projJ S P g gate.gens hwf m hm ψ] at h2
  have h3 : gateOp S P (flipGens g gate.gens)
      (fun y => P.ζ (2 * phaseNum (gate.gens.filter (fun h => anticommutes h.op g)) m) *
        proj S (gate.gens.filter (fun h => anticommutes h.op g)) m ψ y) =
      gateOp S P (flipGens g gate.gens) (proj S (gate.gens.filter (fun h => anticommutes h.op g)) m ψ) := by
    rw [gateOp_smul]
    exact h2
  have h4 := congrFun (gateOp_injective S P (hwf.flipGens g) h3) y
  rw [Semiring.one_mul]
  exact h4

/-- Row C, predicate ⇒ test: `preserves_U(C | F)` implies Row C's test. -/
theorem test_of_preservesFrame (S : Scalars R) {s : CodeState} {F : Frame} {gate : Gate}
    (P : Phases R gate.den) (hP : P.Primitive) (hwf : GensWF s.Q.length gate.gens)
    (hF : LogField.LenOK s F) (hcons : ∀ σ, SectorConsistent s F σ) (hcomm : GensCommute s F)
    (h : PreservesFrame S s F gate P) : preservesFrameTest s F gate = true := by
  rw [preservesFrameTest_iff_lambda hF hcons hcomm]
  intro r hr m hm hL
  exact emod_of_two_mul_dvd (hP _ (row_converse S hF hcomm P hwf (rowPauli_len s.Q r)
    (fun ψ hψ => h ψ hψ r hr) (fun ψ hψ => hψ.1 r hr) hm hL))

/-- Row C, end to end in both directions. -/
theorem preservesFrame_iff (S : Scalars R) {s : CodeState} {F : Frame} {gate : Gate}
    (P : Phases R gate.den) (hP : P.Primitive) (hwf : GensWF s.Q.length gate.gens)
    (hF : LogField.LenOK s F) (hcons : ∀ σ, SectorConsistent s F σ) (hcomm : GensCommute s F) :
    PreservesFrame S s F gate P ↔ preservesFrameTest s F gate = true :=
  ⟨test_of_preservesFrame S P hP hwf hF hcons hcomm,
   preservesFrame_of_test S P hwf hF hcons hcomm⟩

/-- Row A, predicate ⇒ test. -/
theorem test_of_preserves (S : Scalars R) {s : CodeState} {gate : Gate} (P : Phases R gate.den)
    (hP : P.Primitive) (hwf : GensWF s.Q.length gate.gens) (hs : EncodingWellFormed s)
    (h : Preserves S s gate P) : preservesTest s gate = true := by
  rw [← preservesFrameTest_nil]
  exact test_of_preservesFrame S P hP hwf (lenOK_nil s) (consistent_nil s) (gensCommute_nil hs)
    (fun ψ hψ => h ψ ((inSector_nil S s ψ).mp hψ))

/-- Row A, end to end in both directions, at every rational angle. -/
theorem preserves_iff (S : Scalars R) {s : CodeState} {gate : Gate} (P : Phases R gate.den)
    (hP : P.Primitive) (hwf : GensWF s.Q.length gate.gens) (hs : EncodingWellFormed s) :
    Preserves S s gate P ↔ preservesTest s gate = true :=
  ⟨test_of_preserves S P hP hwf hs, preserves_of_test S P hwf hs⟩

/-- Row D, predicate ⇒ test. -/
theorem test_of_phaseFrame (S : Scalars R) {s : CodeState} {F : Frame} {gate : Gate}
    (P : Phases R gate.den) (hP : P.Primitive) (hwf : GensWF s.Q.length gate.gens)
    (hF : LogField.LenOK s F) (hcons : ∀ σ, SectorConsistent s F σ) (hcomm : GensCommute s F)
    {r : Int} (h : PhaseFrame S s F gate P r) : phaseFrameTest s F gate r = true := by
  rw [phaseFrameTest_iff_lambda hF hcons hcomm]
  intro l hl hL
  have hc : ∀ a ∈ gate.gens, Pauli.Len s.Q.length a.op ∧ ∀ h ∈ gate.gens,
      Pauli.Len s.Q.length h.op ∧ anticommutes a.op h.op = false :=
    fun a ha => ⟨(hwf a ha).1, fun h hh => ⟨(hwf h hh).1, (hwf a ha).2.2 h hh⟩⟩
  have he : ((1 : R) + 1) ^ gate.gens.length * P.ζ (phaseNum gate.gens l) =
      ((1 : R) + 1) ^ gate.gens.length * P.ζ r := by
    apply scalar_eq_of_sector S hF hcomm hwf hl hL
    intro ψ hψ y
    have h1 := congrArg (proj S gate.gens l) (h ψ hψ)
    rw [← gateOp_proj_comm S P gate.gens gate.gens hc l ψ, gateOp_proj S P gate.gens hwf l hl ψ,
      proj_smul] at h1
    exact congrFun h1 y
  exact Int.emod_eq_zero_of_dvd (P.dvd_of_eq hP (cancel_two_pow S _ he))

/-- Row D, end to end in both directions. -/
theorem phaseFrame_iff (S : Scalars R) {s : CodeState} {F : Frame} {gate : Gate}
    (P : Phases R gate.den) (hP : P.Primitive) (hwf : GensWF s.Q.length gate.gens)
    (hF : LogField.LenOK s F) (hcons : ∀ σ, SectorConsistent s F σ) (hcomm : GensCommute s F)
    (r : Int) : PhaseFrame S s F gate P r ↔ phaseFrameTest s F gate r = true :=
  ⟨test_of_phaseFrame S P hP hwf hF hcons hcomm, phaseFrame_of_test S P hwf hF hcons hcomm⟩

/-- A sound entry (`LogField.Sound`: a logical of its sector) commutes with
    every displayed row. -/
theorem entry_commutes_rows {s : CodeState} {F : Frame} (hsound : LogField.Sound s F)
    {e : LogRep} (he : e ∈ F) :
    ∀ r ∈ s.rows, anticommutes (entryPauli s.Q.length e) (rowPauli s.Q r) = false := by
  intro r hr
  have hl := (isLogicalBool_iff_prop s e.sector e.vec).mp (hsound e he).2
  rw [anticommutes_false_iff]
  unfold entryPauli rowPauli
  cases hes : e.sector <;> cases hrs : r.sector <;> rw [hes] at hl
  · show (dotPar e.vec (List.replicate s.Q.length false) +
      dotPar (List.replicate s.Q.length false) (rowVector s.Q r)) % 2 = 0
    rw [dotPar_replicate_false, dotPar_replicate_false_left]
  · show (dotPar e.vec (rowVector s.Q r) +
      dotPar (List.replicate s.Q.length false) (List.replicate s.Q.length false)) % 2 = 0
    rw [dotPar_replicate_false, Nat.add_zero]
    exact hl.1 r (List.mem_filter.mpr ⟨hr, decide_eq_true hrs⟩)
  · show (dotPar (List.replicate s.Q.length false) (List.replicate s.Q.length false) +
      dotPar e.vec (rowVector s.Q r)) % 2 = 0
    rw [dotPar_replicate_false, Nat.zero_add]
    exact hl.1 r (List.mem_filter.mpr ⟨hr, decide_eq_true hrs⟩)
  · show (dotPar (List.replicate s.Q.length false) (rowVector s.Q r) +
      dotPar e.vec (List.replicate s.Q.length false)) % 2 = 0
    rw [dotPar_replicate_false, dotPar_replicate_false_left]

/-- Row E (case 2 of Lemma 11), predicate ⇒ test, for an entry that
    commutes with every displayed row (`entry_commutes_rows`). -/
theorem test_of_imageSign (S : Scalars R) {s : CodeState} {gate : Gate} (P : Phases R gate.den)
    (hP : P.Primitive) (hwf : GensWF s.Q.length gate.gens) (hs : EncodingWellFormed s)
    {e : LogRep} (he : e.vec.length = s.Q.length)
    (hlog : ∀ r ∈ s.rows, anticommutes (entryPauli s.Q.length e) (rowPauli s.Q r) = false)
    {neg : Bool} (h : ImageSign S s gate P e neg) : imageSignTest s gate e neg = true := by
  rw [imageSignTest_iff_lambda hs]
  intro m hm hL
  have hlens : ∀ a ∈ gate.gens, Pauli.Len s.Q.length a.op := fun a ha => (hwf a ha).1
  have hfl : Pauli.Len s.Q.length (entryPauli s.Q.length e) := sectorPauli_len e.sector he
  have hfh : Pauli.Herm (entryPauli s.Q.length e) := sectorPauli_herm _ _ _
  have hz : sg neg * P.ζ (2 * phaseNum (anticommutingGens gate (entryPauli s.Q.length e)) m) = 1 := by
    unfold anticommutingGens at hm hL ⊢
    apply scalar_eq_of_sector S (lenOK_nil s) (gensCommute_nil hs) (gensWF_filter hwf _) hm hL
    intro χ hχ y
    have hχ' : InCode S s χ := (inSector_nil S s χ).mp hχ
    have hψ : InCode S s (act S (entryPauli s.Q.length e) χ) := fun r hr => by
      rw [act_comm_of S (rowPauli_len s.Q r) hfl (by rw [anticommutes_comm]; exact hlog r hr),
        hχ' r hr]
    have h1 := h _ hψ
    rw [act_gateOp S P hfl gate.gens hlens, act_self S hfl hfh] at h1
    have h2 := congrArg
      (proj S (gate.gens.filter (fun h => anticommutes h.op (entryPauli s.Q.length e))) m) h1
    rw [proj_smul, ← gateOp_proj_comm S P (flipGens _ gate.gens) _
        (commJ hwf _ _ (flipGens_ops _ gate.gens)) m χ,
      ← gateOp_proj_comm S P gate.gens _ (commJ hwf _ gate.gens (fun h hh => ⟨h, hh, rfl⟩)) m χ]
      at h2
    rw [gateOp_projJ S P _ gate.gens hwf m hm χ] at h2
    have h3 : gateOp S P (flipGens (entryPauli s.Q.length e) gate.gens)
        (proj S (gate.gens.filter (fun h => anticommutes h.op (entryPauli s.Q.length e))) m χ) =
        gateOp S P (flipGens (entryPauli s.Q.length e) gate.gens)
          (fun y => (sg neg * P.ζ (2 * phaseNum
            (gate.gens.filter (fun h => anticommutes h.op (entryPauli s.Q.length e))) m)) *
            proj S (gate.gens.filter (fun h => anticommutes h.op (entryPauli s.Q.length e))) m χ y) := by
      rw [gateOp_smul]
      conv => lhs; rw [h2]
      funext y
      try dsimp only
      ac_rfl
    have h4 := congrFun (gateOp_injective S P (hwf.flipGens _) h3) y
    rw [Semiring.one_mul]
    exact h4.symm
  have hz2 : P.ζ (2 * phaseNum (anticommutingGens gate (entryPauli s.Q.length e)) m) =
      P.ζ (if neg then (gate.den : Int) else 0) := by
    have e1 : P.ζ (2 * phaseNum (anticommutingGens gate (entryPauli s.Q.length e)) m) = sg neg := by
      rw [← Semiring.one_mul (P.ζ _), ← sg_mul_self neg, Semiring.mul_assoc, hz, Semiring.mul_one]
    rw [e1]
    cases neg
    · rw [sg_false, if_neg Bool.false_ne_true, P.ζ_zero]
    · rw [sg_true, if_pos rfl, P.ζ_den]
  exact Int.emod_eq_zero_of_dvd (P.dvd_of_eq hP hz2)

/-- Row E (case 2 of Lemma 11), end to end in both directions. -/
theorem imageSign_iff (S : Scalars R) {s : CodeState} {gate : Gate} (P : Phases R gate.den)
    (hP : P.Primitive) (hwf : GensWF s.Q.length gate.gens) (hs : EncodingWellFormed s)
    {e : LogRep} (he : e.vec.length = s.Q.length)
    (hlog : ∀ r ∈ s.rows, anticommutes (entryPauli s.Q.length e) (rowPauli s.Q r) = false)
    (neg : Bool) : ImageSign S s gate P e neg ↔ imageSignTest s gate e neg = true :=
  ⟨test_of_imageSign S P hP hwf hs he hlog, imageSign_of_test S P hwf hs he⟩

/-- Row F, predicate ⇒ test, for entries that commute with every row. -/
theorem test_of_addresses (S : Scalars R) {s : CodeState} {gate : Gate} (P : Phases R gate.den)
    (hP : P.Primitive) (hwf : GensWF s.Q.length gate.gens) (hs : EncodingWellFormed s)
    {F A : Frame} (hF : LogField.LenOK s F)
    (hlog : ∀ e ∈ F, ∀ r ∈ s.rows, anticommutes (entryPauli s.Q.length e) (rowPauli s.Q r) = false)
    (h : Addresses S s gate P F A) : addressesTest s gate F A = true := by
  unfold addressesTest
  rw [Bool.and_eq_true]
  refine ⟨test_of_preserves S P hP hwf hs h.1, List.all_eq_true.mpr (fun e he => ?_)⟩
  cases hc : A.contains e
  · rw [Bool.false_or]
    exact test_of_imageSign S P hP hwf hs (hF e he) (hlog e he)
      (h.2 e he (fun hA => by
        have := List.elem_eq_true_of_mem hA
        rw [List.elem_eq_contains, hc] at this
        cases this))
  · rfl

/-- Row F, end to end in both directions. -/
theorem addresses_iff (S : Scalars R) {s : CodeState} {gate : Gate} (P : Phases R gate.den)
    (hP : P.Primitive) (hwf : GensWF s.Q.length gate.gens) (hs : EncodingWellFormed s)
    {F A : Frame} (hF : LogField.LenOK s F)
    (hlog : ∀ e ∈ F, ∀ r ∈ s.rows, anticommutes (entryPauli s.Q.length e) (rowPauli s.Q r) = false) :
    Addresses S s gate P F A ↔ addressesTest s gate F A = true :=
  ⟨test_of_addresses S P hP hwf hs hF hlog, addresses_of_test S P hwf hs hF⟩

/-- Row F, end to end, for a sound frame (every entry a logical of its
    sector). -/
theorem addresses_iff_of_sound (S : Scalars R) {s : CodeState} {gate : Gate}
    (P : Phases R gate.den) (hP : P.Primitive) (hwf : GensWF s.Q.length gate.gens)
    (hs : EncodingWellFormed s) {F A : Frame} (hsound : LogField.Sound s F) :
    Addresses S s gate P F A ↔ addressesTest s gate F A = true :=
  addresses_iff S P hP hwf hs (fun e he => (hsound e he).1)
    (fun _ he => entry_commutes_rows hsound he)

/-! ## Lemma 2 (`←`) for a frame group -/

theorem trace_act_proj (S : Scalars R) {n : Nat} {p : Pauli} (hp : Pauli.Len n p)
    (gs : List Gen) (l : List Bool) (hl : l.length = gs.length)
    (hlen : ∀ g ∈ gs, Pauli.Len n g.op) :
    trace n (fun φ => act S p (proj S gs l φ)) =
      bsum gs.length (fun T => sg (parityOn l T) *
        trace n (act S (Pauli.mul p (selProd n gs T)))) := by
  unfold trace
  rw [bsum_congr n (g := fun y => bsum gs.length (fun T =>
      sg (parityOn l T) * ev (act S (Pauli.mul p (selProd n gs T)) (bas y)) y)) (fun y hy => by
    rw [ev_of _ hy]
    show act S p (proj S gs l (bas y)) ⟨y, hy⟩ = _
    rw [proj_expand S gs l hl hlen, act_bsum]
    dsimp only
    apply bsum_congr
    intro T _
    rw [act_smul, ← act_mul S hp (selProd_len gs T hlen), ev_of _ hy])]
  rw [bsum_swap]
  apply bsum_congr
  intro T _
  rw [bsum_mul_left]

theorem i_pow_inj (S : Scalars R) (h10 : (1 : R) ≠ 0) {a b : Nat} (h : S.i ^ a = S.i ^ b) :
    a % 4 = b % 4 := by
  have h1 : S.i ^ (a + (4 - b % 4)) = 1 := by
    rw [Semiring.pow_add, h, ← Semiring.pow_add, S.i_pow_mod,
      show (b + (4 - b % 4)) % 4 = 0 by omega, Semiring.pow_zero]
  have := S.i_pow_eq_one h10 h1
  omega

/-- Lemma 2 (`←`) in the model, for a frame group: a Pauli operator with a
    phase that fixes every state of the frame sector lies in the generated
    frame group `S_F(C)`. It uses the trace of `P Π̃`, not coset states, so it
    needs no CSS structure. -/
theorem inFrameGroup_of_fixes (S : Scalars R) (h10 : (1 : R) ≠ 0) {s : CodeState} {F : Frame}
    (hF : LogField.LenOK s F) (hcons : ∀ σ, SectorConsistent s F σ) (hcomm : GensCommute s F)
    {p : Pauli} (hp : Pauli.Len s.Q.length p) (h : ∀ ψ, InSector S s F ψ → act S p ψ = ψ) :
    InFrameGroup s F p := by
  have hwfF := frameGenList_wf hF hcomm
  have hlenF : ∀ g ∈ frameGenList s F, Pauli.Len s.Q.length g.op := fun g hg => (hwfF g hg).1
  let B : List Bool → Bool := fun M =>
    (Pauli.mul p (selProd s.Q.length (frameGenList s F) M)).x == List.replicate s.Q.length false &&
      (Pauli.mul p (selProd s.Q.length (frameGenList s F) M)).z == List.replicate s.Q.length false
  cases hany : (allBoolLists (frameGenList s F).length).any B
  · exfalso
    obtain ⟨d, hd⟩ := trace_sector S hF hcomm (J := []) (fun _ h => absurd h List.not_mem_nil)
      (m := []) rfl (inLambda_nil hF hcons hcomm)
    have e1 : trace s.Q.length (fun φ => act S p (sectorProj S s F φ)) =
        trace s.Q.length (fun φ => proj S [] [] (sectorProj S s F φ)) :=
      trace_congr (fun y => by
        rw [h _ (sectorProj_inSector S hF hcomm _)]
        rfl)
    have e2 : trace s.Q.length (fun φ => act S p (sectorProj S s F φ)) = 0 := by
      unfold sectorProj
      rw [trace_act_proj S hp _ _ (List.length_replicate ..) hlenF]
      rw [bsum_congr _ (g := fun _ => (0 : R)) (fun M hM => by
        have hB := all_false_of_any B _ hany M hM
        rw [trace_act S (Pauli.len_mul hp (selProd_len _ M hlenF)), if_neg, Semiring.mul_zero]
        intro hc
        have : B M = true := by
          show ((Pauli.mul p (selProd s.Q.length (frameGenList s F) M)).x ==
            List.replicate s.Q.length false &&
            (Pauli.mul p (selProd s.Q.length (frameGenList s F) M)).z ==
            List.replicate s.Q.length false) = true
          rw [hc.1, hc.2, beq_self_eq_true, Bool.and_self]
        rw [hB] at this
        cases this), bsum_zero]
    rw [e2, hd] at e1
    apply h10
    apply cancel_two_pow S d
    rw [Semiring.mul_one, Semiring.mul_zero, e1]
  · obtain ⟨M, _, hBM⟩ := exists_of_any B _ hany
    have hBM' : ((Pauli.mul p (selProd s.Q.length (frameGenList s F) M)).x ==
        List.replicate s.Q.length false &&
        (Pauli.mul p (selProd s.Q.length (frameGenList s F) M)).z ==
        List.replicate s.Q.length false) = true := hBM
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hBM'
    have hSl := selProd_len (n := s.Q.length) (frameGenList s F) M hlenF
    have hx : p.x = (selProd s.Q.length (frameGenList s F) M).x :=
      eq_of_xorVec_zero' _ _ _ hp.1 hSl.1 hBM'.1
    have hz : p.z = (selProd s.Q.length (frameGenList s F) M).z :=
      eq_of_xorVec_zero' _ _ _ hp.2 hSl.2 hBM'.2
    have hgen : GenBy s.Q.length (frameGens s F) (selProd s.Q.length (frameGenList s F) M) :=
      genBy_selProd _ M (fun g hg => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
        exact hq)
    have hk : S.i ^ (selProd s.Q.length (frameGenList s F) M).k = S.i ^ p.k := by
      apply scalar_eq_on_sector S hF hcons hcomm
      intro ψ hψ y
      have hfixS := act_of_inFrameGroup S hF hψ ⟨_, hgen, rfl, rfl, rfl⟩
      have hp' := congrFun (h ψ hψ) y
      have hS' := congrFun hfixS y
      unfold act at hp' hS'
      rw [← hx, ← hz] at hS'
      conv => lhs; rw [← hp']
      conv => rhs; rw [← hS']
      ac_rfl
    exact ⟨_, hgen, i_pow_inj S h10 hk, hx.symm, hz.symm⟩

/-- Lemma 2 in the model, both directions, for a consistent frame group. -/
theorem fixesSector_iff (S : Scalars R) (h10 : (1 : R) ≠ 0) {s : CodeState} {F : Frame}
    (hF : LogField.LenOK s F) (hcons : ∀ σ, SectorConsistent s F σ) (hcomm : GensCommute s F)
    {p : Pauli} (hp : Pauli.Len s.Q.length p) :
    (∀ ψ, InSector S s F ψ → act S p ψ = ψ) ↔ InFrameGroup s F p :=
  ⟨inFrameGroup_of_fixes S h10 hF hcons hcomm hp, fun h _ hψ => act_of_inFrameGroup S hF hψ h⟩

/-! ## Row E, case 1 of Lemma 11, at angle `π/4` -/

/-- Row E, case 1, `image_U(C; e) ≡ Q`: `f_e U ψ = U Q ψ` on `V(C)`, that is
    `U^† f_e U ψ = Q ψ` (the represented operator is `2^q U`). -/
def ImageQuarter (S : Scalars R) (s : CodeState) (gate : Gate) (P : Phases R gate.den)
    (e : LogRep) (Q : Pauli) : Prop :=
  ∀ ψ, InCode S s ψ →
    act S (entryPauli s.Q.length e) (gateOp S P gate.gens ψ) = gateOp S P gate.gens (act S Q ψ)

/-- `∏_{g ∈ L} i ε_g G_g`. -/
def quarterProd (n : Nat) (L : List Gen) : Pauli :=
  L.foldr (fun g acc => Pauli.mul g.quarter acc) (Pauli.one n)

theorem vProd_eq_quarterProd (n : Nat) (p : Pauli) (gs : List Gen) :
    vProd n p gs = quarterProd n (gs.filter (fun g => anticommutes g.op p)) := rfl

theorem quarterProd_len {n : Nat} : ∀ (L : List Gen), (∀ g ∈ L, Pauli.Len n g.op) →
    Pauli.Len n (quarterProd n L)
  | [], _ => Pauli.len_one n
  | g :: L, h => Pauli.len_mul (n := n) (p := g.quarter) (h g (List.mem_cons_self ..))
      (quarterProd_len L (fun a ha => h a (List.mem_cons_of_mem g ha)))

theorem anticommutes_quarterProd {n : Nat} (p : Pauli) : ∀ (L : List Gen),
    (∀ g ∈ L, Pauli.Len n g.op ∧ anticommutes p g.op = false) →
      anticommutes p (quarterProd n L) = false
  | [], _ => anticommutes_one p n
  | g :: L, h => by
      have hg := h g (List.mem_cons_self ..)
      have hs := quarterProd_len (n := n) L (fun a ha => (h a (List.mem_cons_of_mem g ha)).1)
      exact anticommutes_mul (q := g.quarter) (hg.1.1.trans hs.1.symm) (hg.1.2.trans hs.2.symm)
        hg.2 (anticommutes_quarterProd p L (fun a ha => h a (List.mem_cons_of_mem g ha)))

theorem act_quarter_sq (S : Scalars R) {n : Nat} {g : Gen} (hG : Pauli.Len n g.op)
    (hh : Pauli.Herm g.op) (φ : Vec R n) :
    act S g.quarter (act S g.quarter φ) = fun y => -1 * φ y := by
  rw [act_quarter S g (act S g.quarter φ), act_quarter S g φ, act_smul, act_self S hG hh]
  funext y
  have hq2 : S.i ^ (if g.neg then 3 else 1) * S.i ^ (if g.neg then 3 else 1) = -1 := by
    rw [← Semiring.pow_add]
    cases g.neg
    · show S.i ^ 2 = -1
      rw [Semiring.pow_two, S.i_mul_i]
    · show S.i ^ 6 = -1
      rw [S.i_pow_mod, show 6 % 4 = 2 from rfl, Semiring.pow_two, S.i_mul_i]
  rw [← Semiring.mul_assoc, hq2]

/-- `V_L^2 = (-1)^{|L|}`. -/
theorem quarterProd_sq (S : Scalars R) {n : Nat} : ∀ (L : List Gen), GensWF n L →
    ∀ φ : Vec R n,
      act S (quarterProd n L) (act S (quarterProd n L) φ) = fun y => (-1 : R) ^ L.length * φ y
  | [], _, φ => by
      show act S (Pauli.one n) (act S (Pauli.one n) φ) = _
      rw [act_one, act_one]
      funext y
      show φ y = (-1 : R) ^ 0 * φ y
      rw [Semiring.pow_zero, Semiring.one_mul]
  | g :: L, hwf, φ => by
      have hg := hwf g (List.mem_cons_self ..)
      have hs := quarterProd_len (n := n) L (fun a ha => (hwf a (List.mem_cons_of_mem g ha)).1)
      have hq : Pauli.Len n g.quarter := hg.1
      have hc : anticommutes (quarterProd n L) g.quarter = false := by
        rw [anticommutes_comm]
        exact anticommutes_quarterProd g.op L (fun a ha =>
          ⟨(hwf a (List.mem_cons_of_mem g ha)).1, hg.2.2 a (List.mem_cons_of_mem g ha)⟩)
      show act S (Pauli.mul g.quarter (quarterProd n L))
        (act S (Pauli.mul g.quarter (quarterProd n L)) φ) = _
      rw [act_mul S hq hs, act_mul S hq hs, act_comm_of S hs hq hc, act_quarter_sq S hg.1 hg.2.1,
        quarterProd_sq S L hwf.tail φ]
      funext y
      rw [List.length_cons, Semiring.pow_succ]
      try dsimp only
      ac_rfl

/-- `f V_L = (-1)^{|L|} V_L f` when every generator of `L` anticommutes with `f`. -/
theorem act_quarterProd_anti (S : Scalars R) {n : Nat} {f : Pauli} (hf : Pauli.Len n f) :
    ∀ (L : List Gen), (∀ g ∈ L, Pauli.Len n g.op ∧ anticommutes f g.op = true) →
    ∀ φ : Vec R n,
      act S f (act S (quarterProd n L) φ) =
        fun y => (-1 : R) ^ L.length * act S (quarterProd n L) (act S f φ) y
  | [], _, φ => by
      show act S f (act S (Pauli.one n) φ) = fun y => _ * act S (Pauli.one n) _ y
      rw [act_one, act_one]
      funext y
      show act S f φ y = (-1 : R) ^ 0 * act S f φ y
      rw [Semiring.pow_zero, Semiring.one_mul]
  | g :: L, h, φ => by
      have hg := h g (List.mem_cons_self ..)
      have hs := quarterProd_len (n := n) L (fun a ha => (h a (List.mem_cons_of_mem g ha)).1)
      have hq : Pauli.Len n g.quarter := hg.1
      have hfq : anticommutes f g.quarter = true := hg.2
      show act S f (act S (Pauli.mul g.quarter (quarterProd n L)) φ) =
        fun y => _ * act S (Pauli.mul g.quarter (quarterProd n L)) (act S f φ) y
      rw [act_mul S hq hs, act_mul S hq hs, act_comm S hf hq, hfq,
        act_quarterProd_anti S hf L (fun a ha => h a (List.mem_cons_of_mem g ha)) φ, act_smul]
      funext y
      rw [List.length_cons, Semiring.pow_succ, sg_true]
      try dsimp only
      ac_rfl

theorem inv_mul_eqv {n : Nat} {Q : Pauli} (hQ : Pauli.Len n Q) :
    Pauli.Eqv (Pauli.mul (Pauli.inv Q) Q) (Pauli.one n) := by
  refine ⟨?_, ?_, ?_⟩
  · show ((4 - Q.k % 4) + 2 * dotPar Q.z Q.x + Q.k + 2 * dotPar Q.z Q.x) % 4 = 0 % 4
    omega
  · show xorVec Q.x Q.x = List.replicate n false
    rw [xorVec_self_eq, hQ.1]
  · show xorVec Q.z Q.z = List.replicate n false
    rw [xorVec_self_eq, hQ.2]

theorem mul_inv_eqv {n : Nat} {Q : Pauli} (hQ : Pauli.Len n Q) :
    Pauli.Eqv (Pauli.mul Q (Pauli.inv Q)) (Pauli.one n) := by
  refine ⟨?_, ?_, ?_⟩
  · show (Q.k + ((4 - Q.k % 4) + 2 * dotPar Q.z Q.x) + 2 * dotPar Q.z Q.x) % 4 = 0 % 4
    omega
  · show xorVec Q.x Q.x = List.replicate n false
    rw [xorVec_self_eq, hQ.1]
  · show xorVec Q.z Q.z = List.replicate n false
    rw [xorVec_self_eq, hQ.2]

theorem inv_len {n : Nat} {Q : Pauli} (hQ : Pauli.Len n Q) : Pauli.Len n (Pauli.inv Q) := hQ

theorem act_inv_act (S : Scalars R) {n : Nat} {Q : Pauli} (hQ : Pauli.Len n Q) (φ : Vec R n) :
    act S (Pauli.inv Q) (act S Q φ) = φ := by
  rw [← act_mul S (inv_len hQ) hQ, act_congr S (inv_mul_eqv hQ), act_one]

theorem act_act_inv (S : Scalars R) {n : Nat} {Q : Pauli} (hQ : Pauli.Len n Q) (φ : Vec R n) :
    act S Q (act S (Pauli.inv Q) φ) = φ := by
  rw [← act_mul S hQ (inv_len hQ), act_congr S (mul_inv_eqv hQ), act_one]

theorem neg_one_pow_mul_self' (m : Nat) (x : R) : (-1 : R) ^ m * ((-1 : R) ^ m * x) = x := by
  rw [← Semiring.mul_assoc, neg_one_pow_mul_self, Semiring.one_mul]

/-- Row E, case 1 of Lemma 11, end to end in both directions, at angle
    `π/4`: `image_U(C; e) ≡ Q` holds iff `Q⁻¹ f_e V_{f_e} ∈ S(C)`, iff the
    test passes. -/
theorem imageQuarter_iff (S : Scalars R) (h10 : (1 : R) ≠ 0) {s : CodeState} {gate : Gate}
    (P : Phases R gate.den) (hz : ∀ m : Nat, 4 * m = gate.den → P.ζ (2 * (m : Int)) = S.i)
    (hwf : GensWF s.Q.length gate.gens) (hs : EncodingWellFormed s)
    (hq : quarterAngles gate = true) {e : LogRep} (he : e.vec.length = s.Q.length) {Q : Pauli}
    (hQ : Pauli.Len s.Q.length Q) :
    ImageQuarter S s gate P e Q ↔ imageQuarterTest s gate e Q = true := by
  have hq' : ∀ g ∈ gate.gens, 4 * g.num = gate.den := fun g hg =>
    Nat.eq_of_beq_eq_true (List.all_eq_true.mp hq g hg)
  have hlens : ∀ a ∈ gate.gens, Pauli.Len s.Q.length a.op := fun a ha => (hwf a ha).1
  have hfl : Pauli.Len s.Q.length (entryPauli s.Q.length e) := sectorPauli_len e.sector he
  have hL := gensWF_filter hwf (fun g => anticommutes g.op (entryPauli s.Q.length e))
  have hanti : ∀ g ∈ gate.gens.filter (fun g => anticommutes g.op (entryPauli s.Q.length e)),
      Pauli.Len s.Q.length g.op ∧ anticommutes (entryPauli s.Q.length e) g.op = true := by
    intro g hg
    have hg' := List.mem_filter.mp hg
    refine ⟨(hwf g hg'.1).1, ?_⟩
    rw [anticommutes_comm]
    exact hg'.2
  have hVl := quarterProd_len (n := s.Q.length) _ (fun a ha => (hL a ha).1)
  -- the predicate as `f ψ = V Q ψ` on `V(C)`
  have step1 : ImageQuarter S s gate P e Q ↔ ∀ ψ, InCode S s ψ →
      act S (entryPauli s.Q.length e) ψ =
        act S (vProd s.Q.length (entryPauli s.Q.length e) gate.gens) (act S Q ψ) := by
    constructor
    · intro h ψ hψ
      have h1 := h ψ hψ
      rw [act_gateOp S P hfl gate.gens hlens,
        gateOp_quarter S P (entryPauli s.Q.length e) hz gate.gens hwf hq' (act S Q ψ)] at h1
      exact gateOp_injective S P (hwf.flipGens _) h1
    · intro h ψ hψ
      rw [act_gateOp S P hfl gate.gens hlens,
        gateOp_quarter S P (entryPauli s.Q.length e) hz gate.gens hwf hq' (act S Q ψ), h ψ hψ]
  -- `f ψ = V Q ψ` iff `Q⁻¹ f V ψ = ψ`
  have step2 : (∀ ψ, InCode S s ψ →
      act S (entryPauli s.Q.length e) ψ =
        act S (vProd s.Q.length (entryPauli s.Q.length e) gate.gens) (act S Q ψ)) ↔
      ∀ ψ, InCode S s ψ → act S (Pauli.mul (Pauli.inv Q) (Pauli.mul (entryPauli s.Q.length e)
        (vOp s.Q.length gate (entryPauli s.Q.length e)))) ψ = ψ := by
    rw [vOp_eq, vProd_eq_quarterProd]
    generalize gate.gens.filter (fun g => anticommutes g.op (entryPauli s.Q.length e)) = L at hL hanti hVl
    have hsq := quarterProd_sq S L hL
    have han := act_quarterProd_anti S hfl L hanti
    constructor
    · intro h ψ hψ
      have hfv : act S (entryPauli s.Q.length e) (act S (quarterProd s.Q.length L) ψ) =
          act S Q ψ := by
        rw [han, h ψ hψ, hsq]
        funext y
        try dsimp only
        rw [neg_one_pow_mul_self']
      rw [act_mul S (inv_len hQ) (Pauli.len_mul hfl hVl), act_mul S hfl hVl, hfv, act_inv_act S hQ]
    · intro h ψ hψ
      have h1 := h ψ hψ
      rw [act_mul S (inv_len hQ) (Pauli.len_mul hfl hVl), act_mul S hfl hVl] at h1
      have h2 := congrArg (act S Q) h1
      rw [act_act_inv S hQ] at h2
      rw [← h2]
      have h3 := han (act S (quarterProd s.Q.length L) ψ)
      rw [hsq, act_smul] at h3
      funext y
      have h5 := congrFun h3 y
      try dsimp only at h5
      rw [← neg_one_pow_mul_self' L.length (act S (entryPauli s.Q.length e) ψ y), h5,
        neg_one_pow_mul_self']
  rw [step1, step2, fixesCode_iff S h10 hs (Pauli.len_mul (inv_len hQ) (Pauli.len_mul hfl
    (by rw [vOp_eq, vProd_eq_quarterProd]; exact hVl))), inStabGroup_iff hs]
  unfold imageQuarterTest
  rw [beq_iff_eq]

end Converse

/-! ## The witness `F₁₇`, and the counterexample without the exact order -/

/-- `ζ m = 3^m` over `F₁₇` (`den = 8`) has exact order `16`. -/
theorem phases17_primitive : phases17.Primitive := by
  intro m hm
  have htab : ∀ x : Fin 16, (3 : Fin 17) ^ x.val = 1 → x.val = 0 := by decide
  have hx : (m % 16).toNat < 16 := by omega
  have h0 : (m % 16).toNat = 0 := htab ⟨_, hx⟩ hm
  apply Int.dvd_of_emod_eq_zero
  omega

/-- `ζ m = i^m = 13^m` over `F₁₇`. -/
def zeta17i (m : Int) : Fin 17 := (13 : Fin 17) ^ (m % 4).toNat

theorem zeta17i_table : ∀ x : Fin 4, ∀ y : Fin 4,
    (13 : Fin 17) ^ ((x.val + y.val) % 4) = (13 : Fin 17) ^ x.val * (13 : Fin 17) ^ y.val := by
  decide

/-- `ζ m = i^m` is a phase map for `den = 6` (`ζ 6 = i^6 = -1`), of order `4`
    rather than `12`. -/
def phases17six : Phases (Fin 17) 6 where
  ζ := zeta17i
  ζ_zero := by decide
  ζ_den := by decide
  ζ_add := fun a b => by
    unfold zeta17i
    have hx : (a % 4).toNat < 4 := by omega
    have hy : (b % 4).toNat < 4 := by omega
    have h := zeta17i_table ⟨_, hx⟩ ⟨_, hy⟩
    simp only at h
    rw [← h]
    congr 1
    omega

theorem phases17six_not_primitive : ¬ phases17six.Primitive := fun h => by
  have h4 := h 4 (by decide)
  exact absurd h4 (by decide)

/-- One qubit with the row `X`. -/
def counterState : CodeState := { Q := [0], rows := [⟨0, Sector.X, [0]⟩], used := [0] }

/-- `exp(i (π/3) Z)`: `num = 2`, `den = 6`. -/
def counterGate : Gate := { den := 6, gens := [⟨false, 2, ⟨0, [false], [true]⟩⟩] }

/-- `phases17six`, typed at the gate's denominator. -/
def phasesC : Phases (Fin 17) counterGate.den := phases17six

theorem counterGate_wf : GensWF counterState.Q.length counterGate.gens := by
  intro g hg
  rw [List.mem_singleton.mp hg]
  exact ⟨⟨rfl, rfl⟩, rfl, fun h hh => by rw [List.mem_singleton.mp hh]; rfl⟩

theorem counterState_wf : EncodingWellFormed counterState := (wellFormedBool_iff _).mp (by decide)

/-- With `ζ(4) = 1`, the represented gate is the scalar `2 ζ(2) = 15`. -/
theorem counterGate_scalar (ψ : Vec (Fin 17) counterState.Q.length) :
    gateOp scalars17 phasesC counterGate.gens ψ =
      fun y => (15 : Fin 17) * ψ y := by
  funext y
  show phasesC.ζ (genA ⟨false, 2, ⟨0, [false], [true]⟩⟩) * idPlus scalars17 false _ ψ y +
    phasesC.ζ (-genA ⟨false, 2, ⟨0, [false], [true]⟩⟩) * idPlus scalars17 true _ ψ y = _
  have h1 : phasesC.ζ (genA ⟨false, 2, ⟨0, [false], [true]⟩⟩) = 16 := by decide
  have h2 : phasesC.ζ (-genA ⟨false, 2, ⟨0, [false], [true]⟩⟩) = 16 := by decide
  have key : ∀ a b : Fin 17, 16 * (a + 1 * b) + 16 * (a + -1 * b) = 15 * a := by decide
  rw [h1, h2]
  unfold idPlus
  rw [sg_false, sg_true]
  exact key _ _

/-- The converse fails without the exact order. Over `F₁₇` with
    `ζ m = i^m` at `den = 6`, which satisfies every phase hypothesis, the gate
    `exp(i (π/3) Z)` preserves the code space of the row `X` in the model,
    while Row A's test fails (`6 ∤ 2`). The state is well formed and the
    generator is Hermitian. -/
theorem converse_fails_without_order :
    Preserves scalars17 counterState counterGate phasesC ∧
      preservesTest counterState counterGate = false ∧
      ¬ phasesC.Primitive := by
  refine ⟨fun ψ hψ r hr => ?_, by decide, phases17six_not_primitive⟩
  rw [counterGate_scalar, act_smul, hψ r hr]

end CodeCalculus.PauliModel
