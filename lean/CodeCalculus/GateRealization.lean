import CodeCalculus.ExactPeel
import CodeCalculus.WellFormedBool

/-!
# Gate-realization rows: the tests and their carry cells

`spec/JUDGMENT_LAYER.md` §2h states predicates about a gate
`U = ∏ exp(i ε_j θ_j G_j)` on a CSS display and decides each by a test on
the display (`spec/OPERATIONAL_SEMANTICS.md` §4.37, Lemmas 6 to 11). This
module defines the tests as computable functions and proves the carry cells
of the tests across `C-SKIP`, `C-ADD-CHECK`, and `C-SEQUENCE`.

Representation (the decisions this module makes):

* A Pauli operator `i^k X(x) Z(z)` is `Pauli`, with `x` and `z` Boolean
  vectors over the positions of `Q` and the phase exponent `k` read modulo 4.
* A gate is `Gate`: a common denominator `den` and generators `Gen`, each a
  sign `ε`, a numerator `num`, and a Pauli operator. The angle of a
  generator is `num * π / den`, so the angle domain is the nonnegative
  rational multiples of `π`, and `Φ(l) ∈ π ℤ` is `den ∣ Σ ε_j num_j l_j`.
* A stabilizer group is read through its sign function `SignFn`: the `c`
  with `c P` in the group, if there is one. `stabSign s` is the sign function
  of `S(C)` on a CSS display (Lemma 1 of §4.37).

Boundary. The predicates of §2h are statements about operators on a Hilbert
space, and this module has no such space. What is proved here is about the
tests. Lemma 1 at the state, and the reading of each test as its condition
over the generated group, are in `GateFrameGroup.lean`. The link from each
predicate to that condition (Lemmas 2, 5, and 6) is in `PauliModel.lean` and
`PauliModelConverse.lean`, in a finite operator model (§4.93), in both
directions.
-/

namespace CodeCalculus.GateRows

/-- The operator `i^k X(x) Z(z)`; `k` is read modulo 4. -/
structure Pauli where
  k : Nat
  x : List Bool
  z : List Bool
  deriving DecidableEq, Repr

/-- The identity on `n` qubits. -/
def Pauli.one (n : Nat) : Pauli := ⟨0, List.replicate n false, List.replicate n false⟩

/-- Operator product: `Z(z₁) X(x₂) = (-1)^{|z₁ ∩ x₂|} X(x₂) Z(z₁)`. -/
def Pauli.mul (p q : Pauli) : Pauli :=
  ⟨p.k + q.k + 2 * dotPar p.z q.x, xorVec p.x q.x, xorVec p.z q.z⟩

/-- Two Pauli operators anticommute. -/
def anticommutes (p q : Pauli) : Bool := (dotPar p.x q.z + dotPar p.z q.x) % 2 == 1

/-- The operator of a sector vector: `X(v)` or `Z(v)`. -/
def sectorPauli (n : Nat) : Sector → List Bool → Pauli
  | Sector.X, v => ⟨0, v, List.replicate n false⟩
  | Sector.Z, v => ⟨0, List.replicate n false, v⟩

/-- The operator of a displayed row over the namespace `Q`. -/
def rowPauli (Q : List Nat) (r : Row) : Pauli := sectorPauli Q.length r.sector (rowVector Q r)

/-- One rotation `exp(i ε (num π / den) G)`: `neg` is `ε = -1`. -/
structure Gen where
  neg : Bool
  num : Nat
  op : Pauli
  deriving DecidableEq, Repr

/-- A gate: commuting Pauli rotations with angles `num * π / den`. -/
structure Gate where
  den : Nat
  gens : List Gen
  deriving DecidableEq, Repr

/-- The sign function of a stabilizer group: `some c` when `c P` is in the
    group, with `c = true` for the sign `-1`. -/
abbrev SignFn := Pauli → Option Bool

/-- `G'` contains `G`, sign by sign. -/
def Refines (G G' : SignFn) : Prop := ∀ p c, G p = some c → G' p = some c

theorem Refines.refl (G : SignFn) : Refines G G := fun _ _ h => h

theorem Refines.trans {G G' G'' : SignFn} (h : Refines G G') (h' : Refines G' G'') :
    Refines G G'' := fun p c hp => h' p c (h p c hp)

/-- The product of the generators selected by a mask. -/
def selProd (n : Nat) : List Gen → List Bool → Pauli
  | g :: gs, true :: T => Pauli.mul g.op (selProd n gs T)
  | _ :: gs, false :: T => selProd n gs T
  | _, _ => Pauli.one n

/-- The product of the signs of a pattern over a mask (`true` is `-1`). -/
def parityOn : List Bool → List Bool → Bool
  | l :: ls, true :: T => Bool.xor l (parityOn ls T)
  | _ :: ls, false :: T => parityOn ls T
  | _, _ => false

/-- One relation of Lemma 6: if `c P_T` is in the group, the pattern's
    product over `T` is `c`. -/
def constraintOk : Option Bool → Bool → Bool
  | some c, b => b == c
  | none, _ => true

/-- The sign pattern `l` over the generators `gs` occurs on the code space
    of the group (Lemma 6). -/
def realized (G : SignFn) (n : Nat) (gs : List Gen) (l : List Bool) : Bool :=
  (allBoolLists gs.length).all (fun T => constraintOk (G (selProd n gs T)) (parityOn l T))

/-- `den * Φ(l) / π = Σ ε_j num_j l_j` over the generators `gs`. -/
def phaseNum : List Gen → List Bool → Int
  | g :: gs, b :: l => (if g.neg != b then -(g.num : Int) else (g.num : Int)) + phaseNum gs l
  | _, _ => 0

/-- Boolean implication. -/
def impB (a b : Bool) : Bool := !a || b

theorem impB_eq_true {a b : Bool} : impB a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp [impB]

/-- `Φ(l) ∈ π ℤ` for every realized pattern over `gs` (Lemma 6, the test of
    "the product of the doubled rotations fixes the code space"). -/
def fixes (G : SignFn) (n den : Nat) (gs : List Gen) : Bool :=
  (allBoolLists gs.length).all (fun l =>
    impB (realized G n gs l) (decide (phaseNum gs l % (den : Int) = 0)))

/-- The generators of the gate that anticommute with `p`: the set `J(p)`. -/
def anticommutingGens (gate : Gate) (p : Pauli) : List Gen :=
  gate.gens.filter (fun g => anticommutes g.op p)

/-- The test at one row operator (Lemma 7 for one row; Corollary 7.1 at an
    added row). -/
def rowTest (G : SignFn) (n : Nat) (gate : Gate) (p : Pauli) : Bool :=
  fixes G n gate.den (anticommutingGens gate p)

/-- The sign function of `S(C)` on a CSS display: `i^k X(a) Z(b)` is in the
    group up to the sign `(-1)^{k/2}` exactly when `k` is even, `a` is in the
    X row space, and `b` is in the Z row space (Lemma 1). -/
def stabSign (s : CodeState) : SignFn := fun p =>
  if p.k % 2 == 0 && inSpanRowsBool s.Q (sectorRows s Sector.X) p.x &&
      inSpanRowsBool s.Q (sectorRows s Sector.Z) p.z then
    some (p.k % 4 == 2)
  else none

/-- Row A's test for `preserves_U(C)` at rational angles (Lemma 7). -/
def preservesTest (s : CodeState) (gate : Gate) : Bool :=
  s.rows.all (fun g => rowTest (stabSign s) s.Q.length gate (rowPauli s.Q g))

/-! ## Monotonicity in the group -/

theorem realized_of_refines {G G' : SignFn} (h : Refines G G') (n : Nat) (gs : List Gen)
    (l : List Bool) (hr : realized G' n gs l = true) : realized G n gs l = true := by
  unfold realized at hr ⊢
  rw [List.all_eq_true] at hr ⊢
  intro T hT
  have h1 := hr T hT
  cases hG : G (selProd n gs T) with
  | none => rfl
  | some c =>
      rw [h _ c hG] at h1
      exact h1

/-- A larger group realizes fewer patterns, so the test carries to it. -/
theorem fixes_of_refines {G G' : SignFn} (h : Refines G G') (n den : Nat) (gs : List Gen)
    (hf : fixes G n den gs = true) : fixes G' n den gs = true := by
  unfold fixes at hf ⊢
  rw [List.all_eq_true] at hf ⊢
  intro l hl
  exact impB_eq_true.mpr (fun hr =>
    impB_eq_true.mp (hf l hl) (realized_of_refines h n gs l hr))

theorem rowTest_of_refines {G G' : SignFn} (h : Refines G G') (n : Nat) (gate : Gate)
    (p : Pauli) (ht : rowTest G n gate p = true) : rowTest G' n gate p = true :=
  fixes_of_refines h n gate.den _ ht

theorem fixes_nil (G : SignFn) (n den : Nat) : fixes G n den [] = true := by
  have h0 : decide ((0 : Int) % (den : Int) = 0) = true := decide_eq_true (Int.zero_emod _)
  have hp : phaseNum [] [] = 0 := rfl
  show (impB (realized G n [] []) (decide (phaseNum [] [] % (den : Int) = 0)) && true) = true
  rw [hp, h0]
  cases realized G n [] [] <;> rfl

/-- A row that commutes with every generator passes at every angle. -/
theorem rowTest_of_commuting (G : SignFn) (n : Nat) (gate : Gate) (p : Pauli)
    (hc : ∀ g ∈ gate.gens, anticommutes g.op p = false) : rowTest G n gate p = true := by
  have hnil : anticommutingGens gate p = [] := by
    unfold anticommutingGens
    apply CodeCalculus.filter_eq_nil_of_forall_not
    intro g hg
    rw [hc g hg]
    exact Bool.false_ne_true
  unfold rowTest
  rw [hnil]
  exact fixes_nil G n gate.den

/-! ## Row A across `C-SKIP`, `C-ADD-CHECK`, and `C-SEQUENCE` -/

theorem sectorRows_sublist_add (s : CodeState) (σ : Sector) (S : List Nat) (τ : Sector) :
    (sectorRows s τ).Sublist (sectorRows (addState s σ S) τ) := by
  show (s.rows.filter (fun r => r.sector = τ)).Sublist
    ((s.rows ++ [(⟨canonicalMint s.used, σ, S⟩ : Row)]).filter (fun r => r.sector = τ))
  rw [List.filter_append]
  exact List.sublist_append_left _ _

/-- Adding a check enlarges the stabilizer group. -/
theorem stabSign_refines_add (s : CodeState) (σ : Sector) (S : List Nat) :
    Refines (stabSign s) (stabSign (addState s σ S)) := by
  intro p c h
  unfold stabSign at h ⊢
  cases hcond : (p.k % 2 == 0 && inSpanRowsBool s.Q (sectorRows s Sector.X) p.x &&
      inSpanRowsBool s.Q (sectorRows s Sector.Z) p.z) with
  | false =>
      rw [hcond] at h
      cases h
  | true =>
      rw [hcond] at h
      have hc := hcond
      rw [Bool.and_eq_true, Bool.and_eq_true] at hc
      obtain ⟨⟨hk, hx⟩, hz⟩ := hc
      have hx' : inSpanRowsBool s.Q (sectorRows (addState s σ S) Sector.X) p.x = true :=
        (inSpanRowsBool_iff _ _ _).mpr (inSpanRows_of_sublist s.Q
          (sectorRows_sublist_add s σ S Sector.X) p.x ((inSpanRowsBool_iff _ _ _).mp hx))
      have hz' : inSpanRowsBool s.Q (sectorRows (addState s σ S) Sector.Z) p.z = true :=
        (inSpanRowsBool_iff _ _ _).mpr (inSpanRows_of_sublist s.Q
          (sectorRows_sublist_add s σ S Sector.Z) p.z ((inSpanRowsBool_iff _ _ _).mp hz))
      have hcond' : (p.k % 2 == 0 &&
          inSpanRowsBool (addState s σ S).Q (sectorRows (addState s σ S) Sector.X) p.x &&
          inSpanRowsBool (addState s σ S).Q (sectorRows (addState s σ S) Sector.Z) p.z) = true := by
        show (p.k % 2 == 0 && inSpanRowsBool s.Q (sectorRows (addState s σ S) Sector.X) p.x &&
          inSpanRowsBool s.Q (sectorRows (addState s σ S) Sector.Z) p.z) = true
        rw [hk, hx', hz']
        rfl
      rw [hcond']
      exact h

/-- Row A's `C-ADD-CHECK` cell on the state update (Corollary 7.1): for a
    gate that passes at the parent, the child passes exactly when the added
    row passes against the child's group. -/
theorem preservesTest_add (s : CodeState) (σ : Sector) (S : List Nat) (gate : Gate)
    (hp : preservesTest s gate = true) :
    preservesTest (addState s σ S) gate = true ↔
      rowTest (stabSign (addState s σ S)) s.Q.length gate
        (rowPauli s.Q ⟨canonicalMint s.used, σ, S⟩) = true := by
  show ((s.rows ++ [(⟨canonicalMint s.used, σ, S⟩ : Row)]).all
      (fun g => rowTest (stabSign (addState s σ S)) s.Q.length gate (rowPauli s.Q g))) = true ↔ _
  rw [List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    unfold preservesTest at hp
    rw [List.all_eq_true] at hp ⊢
    intro g hg
    exact rowTest_of_refines (stabSign_refines_add s σ S) _ gate _ (hp g hg)

/-- Row A across `C-SKIP`. -/
theorem preserves_skip {s t : CodeState} (h : Eval Command.skip s t) (gate : Gate) :
    preservesTest t gate = preservesTest s gate := by
  rw [eval_skip_eq h]

/-- Row A across `C-ADD-CHECK` (Corollary 7.1). -/
theorem preserves_addCheck {σ : Sector} {S : List Nat} {s t : CodeState}
    (h : Eval (Command.addStab σ S) s t) (gate : Gate) (hp : preservesTest s gate = true) :
    preservesTest t gate = true ↔
      rowTest (stabSign t) t.Q.length gate (rowPauli t.Q ⟨canonicalMint s.used, σ, S⟩) = true := by
  rw [eval_add_eq h]
  exact preservesTest_add s σ S gate hp

/-- Row A across `C-ADD-CHECK` when every generator commutes with the added
    row: the gate carries at every angle. -/
theorem preserves_addCheck_commuting {σ : Sector} {S : List Nat} {s t : CodeState}
    (h : Eval (Command.addStab σ S) s t) (gate : Gate) (hp : preservesTest s gate = true)
    (hc : ∀ g ∈ gate.gens,
      anticommutes g.op (rowPauli s.Q ⟨canonicalMint s.used, σ, S⟩) = false) :
    preservesTest t gate = true := by
  rw [eval_add_eq h]
  exact (preservesTest_add s σ S gate hp).mpr (rowTest_of_commuting _ _ gate _ hc)

/-- Commands built from `skip`, sequencing, and additions of rows that
    commute with every generator of the gate, over the namespace `Q`. -/
inductive CommutingAdds (gate : Gate) (Q : List Nat) : Command → Prop where
  | skip : CommutingAdds gate Q Command.skip
  | add (σ : Sector) (S : List Nat) :
      (∀ g ∈ gate.gens, anticommutes g.op
        (sectorPauli Q.length σ (Q.map (fun q => S.contains q))) = false) →
      CommutingAdds gate Q (Command.addStab σ S)
  | seq {m1 m2 : Command} : CommutingAdds gate Q m1 → CommutingAdds gate Q m2 →
      CommutingAdds gate Q (Command.seq m1 m2)

/-- Row A across `C-SEQUENCE`, for the fragment whose step cells carry
    unconditionally: a gate that passes at the parent passes at the child of
    every such command. -/
theorem preserves_commutingAdds {gate : Gate} {Q : List Nat} {m : Command}
    (hc : CommutingAdds gate Q m) : ∀ {s t : CodeState}, s.Q = Q → Eval m s t →
      preservesTest s gate = true → preservesTest t gate = true ∧ t.Q = Q := by
  induction hc with
  | skip =>
      intro s t hQ h hp
      rw [eval_skip_eq h]
      exact ⟨hp, hQ⟩
  | add σ S hcomm =>
      intro s t hQ h hp
      rw [eval_add_eq h]
      rw [← hQ] at hcomm
      exact ⟨(preservesTest_add s σ S gate hp).mpr (rowTest_of_commuting _ _ gate _ hcomm), hQ⟩
  | seq _ _ ih1 ih2 =>
      intro s t hQ h hp
      cases h with
      | seq e1 e2 =>
          obtain ⟨hp1, hQ1⟩ := ih1 hQ e1 hp
          exact ih2 hQ1 e2 hp1

/-! ## Rows C, D, and E for a group given by its sign function

The frame group `S_F(C)` of Lemma 8 is not defined here. The tests below
take any sign function, and the cells are proved under the inclusion
hypothesis the rows state. -/

/-- Row C's test for `preserves_U(C | F)` (Lemma 9), for the group `G`. -/
def preservesIn (G : SignFn) (s : CodeState) (gate : Gate) : Bool :=
  s.rows.all (fun g => rowTest G s.Q.length gate (rowPauli s.Q g))

theorem preservesTest_eq_preservesIn (s : CodeState) (gate : Gate) :
    preservesTest s gate = preservesIn (stabSign s) s gate := rfl

/-- Row D's test for `phase_U(C | F) = exp(i π r / den)` (Lemma 10). -/
def phaseTest (G : SignFn) (n : Nat) (gate : Gate) (r : Int) : Bool :=
  (allBoolLists gate.gens.length).all (fun l =>
    impB (realized G n gate.gens l) (decide ((phaseNum gate.gens l - r) % (2 * (gate.den : Int)) = 0)))

/-- Row E's test in scalar form, `image_U(C; e) ≡ ± f_e` (Lemma 11): `neg`
    is the sign `-1`. -/
def imageScalarTest (G : SignFn) (n : Nat) (gate : Gate) (p : Pauli) (neg : Bool) : Bool :=
  (allBoolLists (anticommutingGens gate p).length).all (fun l =>
    impB (realized G n (anticommutingGens gate p) l)
      (decide ((2 * phaseNum (anticommutingGens gate p) l -
        (if neg then (gate.den : Int) else 0)) % (2 * (gate.den : Int)) = 0)))

/-- Row C across `C-ADD-CHECK` under the inclusion of the groups. -/
theorem preservesIn_add {G G' : SignFn} (h : Refines G G') (s : CodeState) (σ : Sector)
    (S : List Nat) (gate : Gate) (hp : preservesIn G s gate = true) :
    preservesIn G' (addState s σ S) gate = true ↔
      rowTest G' s.Q.length gate (rowPauli s.Q ⟨canonicalMint s.used, σ, S⟩) = true := by
  show ((s.rows ++ [(⟨canonicalMint s.used, σ, S⟩ : Row)]).all
      (fun g => rowTest G' s.Q.length gate (rowPauli s.Q g))) = true ↔ _
  rw [List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true]
  constructor
  · exact fun h => h.2
  · intro hrow
    refine ⟨?_, hrow⟩
    unfold preservesIn at hp
    rw [List.all_eq_true] at hp ⊢
    intro g hg
    exact rowTest_of_refines h _ gate _ (hp g hg)

/-- Row D carries, with the same phase, under the inclusion of the groups. -/
theorem phaseTest_of_refines {G G' : SignFn} (h : Refines G G') (n : Nat) (gate : Gate)
    (r : Int) (ht : phaseTest G n gate r = true) : phaseTest G' n gate r = true := by
  unfold phaseTest at ht ⊢
  rw [List.all_eq_true] at ht ⊢
  intro l hl
  exact impB_eq_true.mpr (fun hr =>
    impB_eq_true.mp (ht l hl) (realized_of_refines h n gate.gens l hr))

/-- Row E, scalar form, carries under the inclusion of the groups. -/
theorem imageScalarTest_of_refines {G G' : SignFn} (h : Refines G G') (n : Nat) (gate : Gate)
    (p : Pauli) (neg : Bool) (ht : imageScalarTest G n gate p neg = true) :
    imageScalarTest G' n gate p neg = true := by
  unfold imageScalarTest at ht ⊢
  rw [List.all_eq_true] at ht ⊢
  intro l hl
  exact impB_eq_true.mpr (fun hr =>
    impB_eq_true.mp (ht l hl) (realized_of_refines h n _ l hr))

/-! ## The `C-DELETE-CHECK` counterexample of §4.37 -/

/-- Rows `X₀X₁` and `Z₀Z₁` on two qubits. -/
def deletionParent : CodeState :=
  { Q := [0, 1], rows := [⟨0, Sector.X, [0, 1]⟩, ⟨10000, Sector.Z, [0, 1]⟩], used := [0, 10000] }

/-- `exp(i (π/4) X₀) exp(-i (π/4) X₁)`. -/
def deletionGate : Gate :=
  { den := 4
  , gens := [⟨false, 1, ⟨0, [true, false], [false, false]⟩⟩,
             ⟨true, 1, ⟨0, [false, true], [false, false]⟩⟩] }

/-- The gate passes Row A's test at the parent and fails it after `X₀X₁` is
    deleted, so `preserves_U` does not carry across `C-DELETE-CHECK`. -/
theorem preservesTest_deletion_counterexample :
    preservesTest deletionParent deletionGate = true ∧
      preservesTest (deleteState deletionParent 0) deletionGate = false := by
  decide

end CodeCalculus.GateRows
