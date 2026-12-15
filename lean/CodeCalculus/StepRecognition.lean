import CodeCalculus.DerivesDecision
import CodeCalculus.WellFormedBool

/-!
# Step recognition for the kernel commands

`CodeCalculus/DerivesDecision.lean` decides the order sentences of `Derives`
under the hypothesis `DecidablePred (Inst cs)`: whether the instance rules
fire at a chain position, which asks whether two consecutive states are
related by `skip`, some `delete r`, some `addStab σ S`, or some
`graft q σ ids`. This module decides that question, so the order sentences
are decidable with no hypothesis.

* `eval_skip_iff`, `eval_delete_iff`, `eval_add_iff`, `eval_graft_iff` invert
  `Eval` on the four kernel commands into their rule premises, each of which
  is decidable (span membership and independence through the Bool bridges of
  `CodeCalculus/WellFormedBool.lean`).
* The existential parameters are recovered from finite candidate lists:
  a deleted identifier is a displayed row of the parent (`del_iff`); an added
  row is a row of the child (`add_iff`); a graft's qubit is in the namespace,
  its sector is one of two, and its ordered identifiers are a word of the
  touching rows' identifiers of their length (`graft_iff`).
* `inst_iff` characterizes `Inst cs a` by a position `i` and a step shape,
  and `instDecInst` makes `Inst cs` decidable. With it, `Derives dM cs
  (Ann.le x y)` and `Derives dM cs (Ann.eq x y)` are decidable for every chain
  (`decLeChain`, `decEqChain`).

**Not covered.** The source and transport premises of the `gen` fragment
(`CodeCalculus/GenDecision.lean`) range over every command, including the
Gate 6 and later moves (`rebase`, `cnotSwap`, `relabel`, `extend`, `split`,
`decouple`, and the two Hadamard rules), whose parameters this module does
not recover.

The candidate list for a graft's identifiers is exponential in the number of
touching rows; the decision is a proof of decidability, not an efficient
procedure.

No `sorry`; the module depends only on `propext` and `Quot.sound`.
-/

namespace CodeCalculus.StepRecognition

open CodeCalculus.DerivesDecision

/-! ### Decidable premises -/

instance decInSpan (Q : List Nat) (rows : List Row) (v : List Bool) :
    Decidable (inSpanRows Q rows v) :=
  decidable_of_iff _ (inSpanRowsBool_iff Q rows v)

instance decIndependent (r : Nat) (s : CodeState) : Decidable (IndependentGenerator r s) :=
  decidable_of_iff _ (independentGeneratorBool_iff r s)

instance decDisplayed (r : Nat) (s : CodeState) : Decidable (DisplayedGenerator r s) := by
  unfold DisplayedGenerator; infer_instance

instance decSupportSubset (S Q : List Nat) : Decidable (supportSubset S Q) := by
  unfold supportSubset; infer_instance

/-! ### Inverting `Eval` on the kernel commands -/

section
variable {s t : CodeState}

theorem eval_skip_iff : Eval Command.skip s t ↔ t = s :=
  ⟨fun h => by cases h; rfl, fun h => by rw [h]; exact Eval.skip _⟩

theorem eval_delete_iff {r : Nat} :
    Eval (Command.delete r) s t ↔
      DisplayedGenerator r s ∧ IndependentGenerator r s ∧ t = deleteState s r :=
  ⟨fun h => by cases h with | delete h1 h2 h3 => exact ⟨h1, h2, h3⟩,
   fun ⟨h1, h2, h3⟩ => Eval.delete h1 h2 h3⟩

theorem eval_add_iff {σ : Sector} {S : List Nat} :
    Eval (Command.addStab σ S) s t ↔
      supportSubset S s.Q ∧ S.Nodup ∧ S.Pairwise (· ≤ ·) ∧
      (∀ row ∈ s.rows, row.sector = oppositeSector σ →
        supportIntersectionSize S row.support % 2 = 0) ∧
      ¬ inSpanRows s.Q (sectorRows s σ) (rowVector s.Q ⟨canonicalMint s.used, σ, S⟩) ∧
      t = addState s σ S ∧ canonicalMint s.used < totalIdentifiers :=
  ⟨fun h => by cases h with
    | add h1 h2 h3 h4 h5 h6 h7 => exact ⟨h1, h2, h3, h4, h5, h6, h7⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => Eval.add h1 h2 h3 h4 h5 h6 h7⟩

theorem eval_graft_iff {q : Nat} {σ : Sector} {ids : List Nat} :
    Eval (Command.graft q σ ids) s t ↔
      q ∈ s.Q ∧
      (∃ r ∈ s.rows, r.sector = oppositeSector σ ∧ r.support.contains q) ∧
      touchingRows s σ q ≠ [] ∧
      ids.length = (touchingRows s σ q).length ∧ ids.Nodup ∧
      (∀ id ∈ ids, id ∈ (touchingRows s σ q).map Row.id) ∧
      coverage (graftState s q σ ids) ∧
      stateK (graftState s q σ ids) = stateK s ∧
      t = graftState s q σ ids ∧
      MintsWithinCapacity s.used (ids.length - 1) :=
  ⟨fun h => by cases h with
    | graft h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => Eval.graft h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩

end

instance decEvalSkip (s t : CodeState) : Decidable (Eval Command.skip s t) :=
  decidable_of_iff _ eval_skip_iff.symm

instance decEvalDelete (r : Nat) (s t : CodeState) : Decidable (Eval (Command.delete r) s t) :=
  decidable_of_iff _ eval_delete_iff.symm

instance decEvalAdd (σ : Sector) (S : List Nat) (s t : CodeState) :
    Decidable (Eval (Command.addStab σ S) s t) :=
  decidable_of_iff _ eval_add_iff.symm

instance decEvalGraft (q : Nat) (σ : Sector) (ids : List Nat) (s t : CodeState) :
    Decidable (Eval (Command.graft q σ ids) s t) :=
  decidable_of_iff _ eval_graft_iff.symm

/-! ### Recovering the parameters -/

/-- All words of length `n` over `A`. -/
def words (A : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => A.flatMap (fun a => (words A n).map (a :: ·))

theorem mem_words (A : List Nat) : ∀ (n : Nat) (l : List Nat),
    l ∈ words A n ↔ l.length = n ∧ ∀ x ∈ l, x ∈ A
  | 0, [] => ⟨fun _ => ⟨rfl, fun _ hx => nomatch hx⟩, fun _ => List.Mem.head _⟩
  | 0, a :: l => ⟨fun h => (by cases h with | tail _ h => cases h),
      fun ⟨h, _⟩ => absurd h (Nat.succ_ne_zero _)⟩
  | n + 1, [] => ⟨fun h => by
        obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
        obtain ⟨l', _, he⟩ := List.mem_map.mp h
        exact absurd he (List.cons_ne_nil _ _),
      fun ⟨h, _⟩ => absurd h.symm (Nat.succ_ne_zero n)⟩
  | n + 1, a :: l => by
    constructor
    · intro h
      obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
      obtain ⟨l', hl', he⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      have ih := (mem_words A n l').mp hl'
      refine ⟨by simp only [List.length_cons, ih.1], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact ih.2 x hx
    · rintro ⟨hlen, hall⟩
      have hlen' : l.length = n := by simp only [List.length_cons] at hlen; omega
      exact List.mem_flatMap.mpr ⟨a, hall a (List.Mem.head _), List.mem_map.mpr
        ⟨l, (mem_words A n l).mpr ⟨hlen', fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩, rfl⟩⟩

def Del (s t : CodeState) : Prop := ∃ r, Eval (Command.delete r) s t
def AddS (s t : CodeState) : Prop := ∃ σ S, Eval (Command.addStab σ S) s t
def GraftS (s t : CodeState) : Prop := ∃ q σ ids, Eval (Command.graft q σ ids) s t

section
variable {s t : CodeState}

theorem del_iff : Del s t ↔ ∃ r ∈ s.rows.map Row.id, Eval (Command.delete r) s t := by
  constructor
  · rintro ⟨r, h⟩
    obtain ⟨⟨row, hrow, hid⟩, _, _⟩ := eval_delete_iff.mp h
    exact ⟨r, List.mem_map.mpr ⟨row, hrow, hid⟩, h⟩
  · rintro ⟨r, _, h⟩
    exact ⟨r, h⟩

theorem add_iff : AddS s t ↔ ∃ row ∈ t.rows, Eval (Command.addStab row.sector row.support) s t := by
  constructor
  · rintro ⟨σ, S, h⟩
    obtain ⟨_, _, _, _, _, ht, _⟩ := eval_add_iff.mp h
    refine ⟨⟨canonicalMint s.used, σ, S⟩, ?_, h⟩
    rw [ht]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · rintro ⟨row, _, h⟩
    exact ⟨row.sector, row.support, h⟩

theorem graft_iff : GraftS s t ↔
    ∃ q ∈ s.Q, ∃ σ ∈ [Sector.X, Sector.Z],
      ∃ ids ∈ words ((touchingRows s σ q).map Row.id) (touchingRows s σ q).length,
        Eval (Command.graft q σ ids) s t := by
  constructor
  · rintro ⟨q, σ, ids, h⟩
    obtain ⟨hq, _, _, hlen, _, hsub, _⟩ := eval_graft_iff.mp h
    refine ⟨q, hq, σ, ?_, ids, (mem_words _ _ _).mpr ⟨hlen, hsub⟩, h⟩
    cases σ
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
  · rintro ⟨q, _, σ, _, ids, _, h⟩
    exact ⟨q, σ, ids, h⟩

end

instance decDel (s t : CodeState) : Decidable (Del s t) :=
  decidable_of_iff _ del_iff.symm

instance decAddS (s t : CodeState) : Decidable (AddS s t) :=
  decidable_of_iff _ add_iff.symm

instance decGraftS (s t : CodeState) : Decidable (GraftS s t) :=
  decidable_of_iff _ graft_iff.symm

/-! ### The instance rules by position and shape -/

/-- The atom of field `f` at position `p`. -/
abbrev A (p : Nat) (f : Field) : AExpr := .atom ⟨p, f⟩

def skipShapes (i : Nat) : List Ann :=
  [Field.n, .k, .d, .dX, .dZ, .w, .r, .kappa].map (fun f => Ann.eq (A (i + 1) f) (A i f))

def delShapes (i : Nat) : List Ann :=
  [Ann.eq (A (i + 1) .n) (A i .n),
   Ann.eq (A (i + 1) .k) (.add (A i .k) (.const 1)),
   Ann.eq (A i .k) (.sub (A (i + 1) .k) (.const 1)),
   Ann.le (A (i + 1) .dX) (A i .dX),
   Ann.le (A (i + 1) .dZ) (A i .dZ),
   Ann.le (A (i + 1) .d) (A i .d),
   Ann.le (A (i + 1) .w) (A i .w),
   Ann.le (A (i + 1) .r) (A i .r),
   Ann.le (A i .kappa) (A (i + 1) .kappa)]

def addShapes (i : Nat) : List Ann :=
  [Ann.eq (A (i + 1) .n) (A i .n),
   Ann.eq (A i .k) (.add (A (i + 1) .k) (.const 1)),
   Ann.eq (A (i + 1) .k) (.sub (A i .k) (.const 1)),
   Ann.le (A i .dX) (A (i + 1) .dX),
   Ann.le (A i .dZ) (A (i + 1) .dZ),
   Ann.le (A i .d) (A (i + 1) .d),
   Ann.le (A i .w) (A (i + 1) .w),
   Ann.le (A i .r) (A (i + 1) .r),
   Ann.le (A (i + 1) .kappa) (A i .kappa)]

def graftShapes (i : Nat) : List Ann :=
  [Ann.eq (A (i + 1) .n) (.sub (A i .n) (.const 1)),
   Ann.eq (A (i + 1) .k) (A i .k)]

/-- The instance facts one step contributes. -/
def StepFacts (i : Nat) (s t : CodeState) (a : Ann) : Prop :=
  (Eval Command.skip s t ∧ a ∈ skipShapes i) ∨ (Del s t ∧ a ∈ delShapes i) ∨
  (AddS s t ∧ a ∈ addShapes i) ∨ (GraftS s t ∧ a ∈ graftShapes i)

def stepAt (cs : List CodeState) (i : Nat) (a : Ann) : Prop :=
  match cs[i]?, cs[i + 1]? with
  | some s, some t => StepFacts i s t a
  | _, _ => False

instance decStepAt (cs : List CodeState) (i : Nat) (a : Ann) : Decidable (stepAt cs i a) := by
  unfold stepAt StepFacts
  split <;> infer_instance

theorem stepAt_of {cs : List CodeState} {i : Nat} {s t : CodeState} {a : Ann}
    (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t) (h : StepFacts i s t a) :
    stepAt cs i a := by
  unfold stepAt; rw [hi, hj]; exact h

theorem inst_iff {cs : List CodeState} {a : Ann} :
    Inst cs a ↔ ∃ i ∈ List.range cs.length, stepAt cs i a := by
  constructor
  · intro h
    cases h with
    | instSkip i f s t hi hj hs =>
      refine ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj ?_⟩
      exact Or.inl ⟨hs, List.mem_map.mpr ⟨f, by cases f <;> simp, rfl⟩⟩
    | instDeleteN i r s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inl ⟨⟨r, hs⟩, .head _⟩))⟩
    | instAddN i σ S s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inr (Or.inl ⟨⟨σ, S, hs⟩, .head _⟩)))⟩
    | instGraftN i q σ ids s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inr (Or.inr ⟨⟨q, σ, ids, hs⟩, .head _⟩)))⟩
    | instDeleteK i r s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inl ⟨⟨r, hs⟩, .tail _ (.head _)⟩))⟩
    | instDeleteKSub i r s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inl ⟨⟨r, hs⟩, .tail _ (.tail _ (.head _))⟩))⟩
    | instAddK i σ S s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inr (Or.inl ⟨⟨σ, S, hs⟩, .tail _ (.head _)⟩)))⟩
    | instAddKSub i σ S s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inr (Or.inl ⟨⟨σ, S, hs⟩, .tail _ (.tail _ (.head _))⟩)))⟩
    | instGraftK i q σ ids s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inr (Or.inr ⟨⟨q, σ, ids, hs⟩, .tail _ (.head _)⟩)))⟩
    | instDeleteDX i r s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inl ⟨⟨r, hs⟩, .tail _ (.tail _ (.tail _ (.head _)))⟩))⟩
    | instDeleteDZ i r s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inl ⟨⟨r, hs⟩, .tail _ (.tail _ (.tail _ (.tail _ (.head _))))⟩))⟩
    | instDeleteD i r s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inl ⟨⟨r, hs⟩, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩))⟩
    | instAddDX i σ S s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inr (Or.inl ⟨⟨σ, S, hs⟩, .tail _ (.tail _ (.tail _ (.head _)))⟩)))⟩
    | instAddDZ i σ S s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inr (Or.inl ⟨⟨σ, S, hs⟩,
          .tail _ (.tail _ (.tail _ (.tail _ (.head _))))⟩)))⟩
    | instAddD i σ S s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inr (Or.inl ⟨⟨σ, S, hs⟩,
          .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩)))⟩
    | instDeleteW i r s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inl ⟨⟨r, hs⟩,
          .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩))⟩
    | instDeleteR i r s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inl ⟨⟨r, hs⟩,
          .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩))⟩
    | instDeleteKappa i r s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inl ⟨⟨r, hs⟩,
          .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))⟩))⟩
    | instAddW i σ S s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inr (Or.inl ⟨⟨σ, S, hs⟩,
          .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩)))⟩
    | instAddR i σ S s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inr (Or.inl ⟨⟨σ, S, hs⟩,
          .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩)))⟩
    | instAddKappa i σ S s t hi hj hs =>
      exact ⟨i, List.mem_range.mpr (lt_of_getElem? hi), stepAt_of hi hj
        (Or.inr (Or.inr (Or.inl ⟨⟨σ, S, hs⟩,
          .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))⟩)))⟩
  · rintro ⟨i, _, h⟩
    unfold stepAt at h
    cases hi : cs[i]? with
    | none => rw [hi] at h; exact h.elim
    | some s =>
      cases hj : cs[i + 1]? with
      | none => rw [hi, hj] at h; exact h.elim
      | some t =>
        rw [hi, hj] at h
        rcases h with ⟨hs, ha⟩ | ⟨⟨r, hd⟩, ha⟩ | ⟨⟨σ, S, hd⟩, ha⟩ | ⟨⟨q, σ, ids, hd⟩, ha⟩
        · obtain ⟨f, _, rfl⟩ := List.mem_map.mp ha
          exact Inst.instSkip i f s t hi hj hs
        · simp only [delShapes, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Inst.instDeleteN i r s t hi hj hd
          · exact Inst.instDeleteK i r s t hi hj hd
          · exact Inst.instDeleteKSub i r s t hi hj hd
          · exact Inst.instDeleteDX i r s t hi hj hd
          · exact Inst.instDeleteDZ i r s t hi hj hd
          · exact Inst.instDeleteD i r s t hi hj hd
          · exact Inst.instDeleteW i r s t hi hj hd
          · exact Inst.instDeleteR i r s t hi hj hd
          · exact Inst.instDeleteKappa i r s t hi hj hd
        · simp only [addShapes, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Inst.instAddN i σ S s t hi hj hd
          · exact Inst.instAddK i σ S s t hi hj hd
          · exact Inst.instAddKSub i σ S s t hi hj hd
          · exact Inst.instAddDX i σ S s t hi hj hd
          · exact Inst.instAddDZ i σ S s t hi hj hd
          · exact Inst.instAddD i σ S s t hi hj hd
          · exact Inst.instAddW i σ S s t hi hj hd
          · exact Inst.instAddR i σ S s t hi hj hd
          · exact Inst.instAddKappa i σ S s t hi hj hd
        · simp only [graftShapes, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact Inst.instGraftN i q σ ids s t hi hj hd
          · exact Inst.instGraftK i q σ ids s t hi hj hd

instance instDecInst (cs : List CodeState) : DecidablePred (Inst cs) :=
  fun _ => decidable_of_iff _ inst_iff.symm

/-! ### The order sentences, with no hypothesis -/

instance decLeChain {dM : Field → CodeState → Nat} {cs : List CodeState} (x y : AExpr) :
    Decidable (Derives dM cs (Ann.le x y)) := decLe x y

instance decEqChain {dM : Field → CodeState → Nat} {cs : List CodeState} (x y : AExpr) :
    Decidable (Derives dM cs (Ann.eq x y)) := decEq x y

end CodeCalculus.StepRecognition
