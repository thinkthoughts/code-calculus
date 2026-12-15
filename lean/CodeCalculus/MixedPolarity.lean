import CodeCalculus.StepRecognition
import CodeCalculus.Gate6Soundness

/-!
# Mixed opposite-polarity distance chains

`OBL-JUDGMENT-TRANSPORT` composes distance bounds along a chain in one
direction: a deletion step gives `d(c_{i+1}) ≤ d(c_i)`, an addition step gives
`d(c_i) ≤ d(c_{i+1})`, and transitivity chains steps of one polarity. This
module settles the mixed case, a chain whose steps include both a deletion and
an addition, in three parts.

* Non-derivability. `not_derives_le_of_add` and `not_derives_le_of_del`: if
  some step of the chain between positions `a` and `b` is an addition, then
  `d(c_b) ≤ d(c_a)` is not derivable in `Derives`; if some step between them
  is a deletion, then `d(c_a) ≤ d(c_b)` is not derivable. The field is any of
  the three distance fields (`dX`, `dZ`, `d`), and nothing is assumed about the
  other steps. `mixed_not_derivable` combines the two: on a chain with both an
  addition and a deletion between `a` and `b`, neither order sentence and not
  the equality is derivable. The proof goes through the normal form
  `derives_le_iff` / `derives_eq_iff` of `DerivesDecision.lean`: a derivation
  of an order sentence between two atoms is a path through the chain's
  instance facts, and an integer valuation of the atoms that satisfies every
  instance fact (`Fits`) but violates the sentence rules the path out.
* Both directions occur. The `delAdd*` and `addDel*` theorems are concrete
  four-qubit chains of each shape, checked by `decide`, on which the exact
  sector distance strictly decreases and others on which it strictly
  increases, in each sector and for the full distance. So no rule that reads
  only the chain's shape can conclude either bound: the gap is in the facts,
  not in the rules.
* A positive cell. `restore_exactDistance?`: a deletion followed by the
  addition of a row with the deleted row's sector and support leaves every
  exact sector distance unchanged, because both sector row spaces are
  restored. This is the row-space restoration of `OBL-ROW-REPLACEMENT-FACTOR`
  read as a distance statement.

No `sorry` and no axiom beyond the trust basis of the modules imported.
-/

namespace CodeCalculus.MixedPolarity

open CodeCalculus.DerivesDecision
open CodeCalculus.StepRecognition

/-! ## Integer models of the instance facts -/

/-- An edge label read in an integer valuation of the terms. -/
def holds (v : AExpr → Int) : Frag.Lab → AExpr → AExpr → Prop
  | .le, x, y => v x ≤ v y
  | .eq, x, y => v x = v y

theorem holds_join {v : AExpr → Int} {l1 l2 : Frag.Lab} {x y z : AExpr}
    (h1 : holds v l1 x y) (h2 : holds v l2 y z) :
    holds v (Frag.Lab.join l1 l2) x z := by
  cases l1 <;> cases l2
  · exact Int.le_trans h1 h2
  · show v x ≤ v z
    have h2' : v y = v z := h2
    rw [← h2']; exact h1
  · show v x ≤ v z
    have h1' : v x = v y := h1
    rw [h1']; exact h2
  · exact (show v x = v y from h1).trans h2

/-- The `minOf`-free fragment is sound for any valuation that satisfies its
    base facts. -/
theorem der_holds {B : List (Frag.Edge AExpr)} {v : AExpr → Int}
    (hB : ∀ e ∈ B, holds v e.lab e.src e.dst) {l : Frag.Lab} {x y : AExpr}
    (d : Frag.Der B l x y) : holds v l x y := by
  induction d with
  | base he => exact hB _ he
  | leRefl _ => exact Int.le_refl _
  | eqRefl _ => exact rfl
  | eqSym _ ih => exact (show _ = _ from ih).symm
  | trans _ _ ih1 ih2 => exact holds_join ih1 ih2

/-- `v` satisfies every order-sentence instance fact of the chain. -/
def Fits (cs : List CodeState) (v : AExpr → Int) : Prop :=
  ∀ (l : Frag.Lab) (x y : AExpr), Inst cs (toAnn l x y) → holds v l x y

theorem base_holds {cs : List CodeState} {v : AExpr → Int} (hfit : Fits cs v) :
    ∀ e ∈ instBase cs, holds v e.lab e.src e.dst := by
  intro e he
  exact hfit _ _ _ ((instBase_spec cs e.lab e.src e.dst).mp he)

/-- A valuation that fits the chain and puts `y` strictly below `x` refutes
    `x ≤ y` between two non-meet terms. -/
theorem not_derives_le {dM : Field → CodeState → Nat} {cs : List CodeState}
    {v : AExpr → Int} (hfit : Fits cs v) {x y : AExpr}
    (hx : isMin x = false) (hy : isMin y = false) (hlt : v y < v x) :
    ¬ Derives dM cs (Ann.le x y) := by
  intro h
  have hnf := (derives_le_iff (instBase_spec cs) x y).mp h
  rw [nfLe_opq hy] at hnf
  obtain ⟨p, hp, _, hR⟩ := hnf
  rw [leaves_opq hx] at hp
  have hpx : p = x := List.mem_singleton.mp hp
  subst hpx
  unfold R at hR
  cases h1 : (p == y && decide (denotes dM cs p)) with
  | true =>
      have hpy : p = y := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).1
      rw [hpy] at hlt
      exact Int.lt_irrefl _ hlt
  | false =>
      rw [h1, Bool.false_or] at hR
      have hd : Frag.Der (instBase cs) .le p y := of_decide_eq_true hR
      have hle : v p ≤ v y := der_holds (base_holds hfit) hd
      exact Int.lt_irrefl _ (Int.lt_of_lt_of_le hlt hle)

/-- A valuation that fits the chain and separates `x` from `y` refutes
    `x = y`. -/
theorem not_derives_eq {dM : Field → CodeState → Nat} {cs : List CodeState}
    {v : AExpr → Int} (hfit : Fits cs v) {x y : AExpr} (hne : v x ≠ v y) :
    ¬ Derives dM cs (Ann.eq x y) := by
  intro h
  have hnf := (derives_eq_iff (instBase_spec cs) x y).mp h
  unfold nfEq at hnf
  cases h1 : (x == y && decide (denotes dM cs x)) with
  | true =>
      have hxy : x = y := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).1
      rw [hxy] at hne
      exact hne rfl
  | false =>
      rw [h1, Bool.false_or] at hnf
      have hd : Frag.Der (instBase cs) .eq x y := of_decide_eq_true hnf
      exact hne (der_holds (base_holds hfit) hd)

/-! ## Valuations read from the chain's steps -/

/-- The three distance fields. -/
def IsDistField (f : Field) : Prop := f = .dX ∨ f = .dZ ∨ f = .d

/-- The valuation that reads `val i` at the atoms of field `f` and `0`
    everywhere else. -/
def atomVal (f : Field) (val : Nat → Int) : AExpr → Int
  | .atom ⟨i, g⟩ => bif g == f then val i else 0
  | _ => 0

theorem atomVal_self (f : Field) (val : Nat → Int) (i : Nat) :
    atomVal f val (.atom ⟨i, f⟩) = val i := by
  simp only [atomVal, beq_self_eq_true, Bool.cond_true]

theorem atomVal_n {f : Field} (hf : IsDistField f) (val : Nat → Int) (i : Nat) :
    atomVal f val (.atom ⟨i, .n⟩) = 0 := by
  rcases hf with rfl | rfl | rfl <;> rfl

theorem atomVal_k {f : Field} (hf : IsDistField f) (val : Nat → Int) (i : Nat) :
    atomVal f val (.atom ⟨i, .k⟩) = 0 := by
  rcases hf with rfl | rfl | rfl <;> rfl

/-- Step `i` of the chain is a `skip`. -/
def SkipAt (cs : List CodeState) (i : Nat) : Prop :=
  ∃ s t, cs[i]? = some s ∧ cs[i + 1]? = some t ∧ Eval Command.skip s t

/-- Step `i` of the chain is a deletion. -/
def DelAt (cs : List CodeState) (i : Nat) : Prop :=
  ∃ r s t, cs[i]? = some s ∧ cs[i + 1]? = some t ∧ Eval (Command.delete r) s t

/-- Step `i` of the chain is an addition. -/
def AddAt (cs : List CodeState) (i : Nat) : Prop :=
  ∃ σ S s t, cs[i]? = some s ∧ cs[i + 1]? = some t ∧ Eval (Command.addStab σ S) s t

section
variable {f : Field} {val : Nat → Int} {i : Nat}

private theorem le_step (g : Field) (h : val (i + 1) ≤ val i) :
    atomVal f val (.atom ⟨i + 1, g⟩) ≤ atomVal f val (.atom ⟨i, g⟩) := by
  simp only [atomVal]
  cases hg : (g == f)
  · exact Int.le_refl 0
  · exact h

private theorem ge_step (g : Field) (h : val i ≤ val (i + 1)) :
    atomVal f val (.atom ⟨i, g⟩) ≤ atomVal f val (.atom ⟨i + 1, g⟩) := by
  simp only [atomVal]
  cases hg : (g == f)
  · exact Int.le_refl 0
  · exact h

private theorem eq_step (g : Field) (h : val (i + 1) = val i) :
    atomVal f val (.atom ⟨i + 1, g⟩) = atomVal f val (.atom ⟨i, g⟩) := by
  simp only [atomVal]
  cases hg : (g == f)
  · rfl
  · exact h

end

/-- A step-wise valuation of one distance field fits the chain when it is
    constant across `skip` steps, non-increasing across deletions, and
    non-decreasing across additions. Grafts carry no distance fact. -/
theorem fits_atomVal {cs : List CodeState} {f : Field} (hf : IsDistField f)
    {val : Nat → Int}
    (hskip : ∀ i, SkipAt cs i → val (i + 1) = val i)
    (hdel : ∀ i, DelAt cs i → val (i + 1) ≤ val i)
    (hadd : ∀ i, AddAt cs i → val i ≤ val (i + 1)) :
    Fits cs (atomVal f val) := by
  intro l x y h
  cases l with
  | le =>
      cases h with
      | instDeleteDX i r s t hi hj hs => exact le_step _ (hdel i ⟨r, s, t, hi, hj, hs⟩)
      | instDeleteDZ i r s t hi hj hs => exact le_step _ (hdel i ⟨r, s, t, hi, hj, hs⟩)
      | instDeleteD i r s t hi hj hs => exact le_step _ (hdel i ⟨r, s, t, hi, hj, hs⟩)
      | instAddDX i σ S s t hi hj hs => exact ge_step _ (hadd i ⟨σ, S, s, t, hi, hj, hs⟩)
      | instAddDZ i σ S s t hi hj hs => exact ge_step _ (hadd i ⟨σ, S, s, t, hi, hj, hs⟩)
      | instAddD i σ S s t hi hj hs => exact ge_step _ (hadd i ⟨σ, S, s, t, hi, hj, hs⟩)
      -- the `w`, `r` and `κ` rows read no distance atom: both sides are `0`
      | instDeleteW i => rcases hf with rfl | rfl | rfl <;> exact Int.le_refl 0
      | instAddW i => rcases hf with rfl | rfl | rfl <;> exact Int.le_refl 0
      | instDeleteR i => rcases hf with rfl | rfl | rfl <;> exact Int.le_refl 0
      | instAddR i => rcases hf with rfl | rfl | rfl <;> exact Int.le_refl 0
      | instDeleteKappa i => rcases hf with rfl | rfl | rfl <;> exact Int.le_refl 0
      | instAddKappa i => rcases hf with rfl | rfl | rfl <;> exact Int.le_refl 0
  | eq =>
      cases h with
      | instSkip i g s t hi hj hs => exact eq_step _ (hskip i ⟨s, t, hi, hj, hs⟩)
      | instDeleteN i =>
          show atomVal f val _ = atomVal f val _
          rw [atomVal_n hf, atomVal_n hf]
      | instAddN i =>
          show atomVal f val _ = atomVal f val _
          rw [atomVal_n hf, atomVal_n hf]
      | instGraftN i =>
          show atomVal f val _ = atomVal f val _
          rw [atomVal_n hf]; rfl
      | instDeleteK i =>
          show atomVal f val _ = atomVal f val _
          rw [atomVal_k hf]; rfl
      | instDeleteKSub i =>
          show atomVal f val _ = atomVal f val _
          rw [atomVal_k hf]; rfl
      | instAddK i =>
          show atomVal f val _ = atomVal f val _
          rw [atomVal_k hf]; rfl
      | instAddKSub i =>
          show atomVal f val _ = atomVal f val _
          rw [atomVal_k hf]; rfl
      | instGraftK i =>
          show atomVal f val _ = atomVal f val _
          rw [atomVal_k hf, atomVal_k hf]

/-! ## A step is of one kind only -/

private theorem length_filter_lt {α : Type} (p : α → Bool) :
    ∀ {l : List α} {x : α}, x ∈ l → p x = false → (l.filter p).length < l.length
  | a :: t, x, hx, hp => by
      cases hx with
      | head =>
          rw [List.filter_cons, hp]
          exact Nat.lt_succ_of_le (List.length_filter_le p t)
      | tail _ hx' =>
          have ih := length_filter_lt p hx' hp
          rw [List.filter_cons]
          cases hpa : p a
          · exact Nat.lt_succ_of_lt ih
          · exact Nat.succ_lt_succ ih

theorem used_of_add {σ : Sector} {S : List Nat} {s t : CodeState}
    (h : Eval (Command.addStab σ S) s t) : t.used.length = s.used.length + 1 := by
  obtain ⟨_, _, _, _, _, ht, _⟩ := eval_add_iff.mp h
  rw [ht]
  simp only [addState, List.length_append, List.length_singleton]

theorem used_of_delete {r : Nat} {s t : CodeState}
    (h : Eval (Command.delete r) s t) : t.used = s.used := by
  obtain ⟨_, _, ht⟩ := eval_delete_iff.mp h
  rw [ht]; rfl

theorem rows_of_delete {r : Nat} {s t : CodeState}
    (h : Eval (Command.delete r) s t) : t.rows.length < s.rows.length := by
  obtain ⟨⟨row, hrow, hid⟩, _, ht⟩ := eval_delete_iff.mp h
  rw [ht]
  apply length_filter_lt _ hrow
  simp only [hid, ne_eq, not_true_eq_false, decide_false]

private theorem same_states {cs : List CodeState} {i : Nat} {s t s' t' : CodeState}
    (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
    (hi' : cs[i]? = some s') (hj' : cs[i + 1]? = some t') : s' = s ∧ t' = t :=
  ⟨Option.some.inj (hi'.symm.trans hi), Option.some.inj (hj'.symm.trans hj)⟩

theorem not_skip_of_add {cs : List CodeState} {i : Nat} (ha : AddAt cs i)
    (hs : SkipAt cs i) : False := by
  obtain ⟨_, _, s, t, hi, hj, hadd⟩ := ha
  obtain ⟨s', t', hi', hj', hskip⟩ := hs
  obtain ⟨h1, h2⟩ := same_states hi hj hi' hj'
  rw [h1, h2] at hskip
  have hts : t = s := eval_skip_iff.mp hskip
  have := used_of_add hadd
  rw [hts] at this
  exact Nat.succ_ne_self _ this.symm

theorem not_del_of_add {cs : List CodeState} {i : Nat} (ha : AddAt cs i)
    (hd : DelAt cs i) : False := by
  obtain ⟨_, _, s, t, hi, hj, hadd⟩ := ha
  obtain ⟨_, s', t', hi', hj', hdel⟩ := hd
  obtain ⟨e1, e2⟩ := same_states hi hj hi' hj'
  rw [e1, e2] at hdel
  have h1 := used_of_add hadd
  rw [used_of_delete hdel] at h1
  exact Nat.succ_ne_self _ h1.symm

theorem not_skip_of_del {cs : List CodeState} {i : Nat} (hd : DelAt cs i)
    (hs : SkipAt cs i) : False := by
  obtain ⟨_, s, t, hi, hj, hdel⟩ := hd
  obtain ⟨s', t', hi', hj', hskip⟩ := hs
  obtain ⟨h1, h2⟩ := same_states hi hj hi' hj'
  rw [h1, h2] at hskip
  have hts : t = s := eval_skip_iff.mp hskip
  have := rows_of_delete hdel
  rw [hts] at this
  exact Nat.lt_irrefl _ this

/-! ## Non-derivability on chains with a step of each polarity -/

/-- `0` up to position `j`, `1` after it. -/
def jump (j k : Nat) : Int := if j < k then 1 else 0

theorem jump_hi {j k : Nat} (h : j < k) : jump j k = 1 := by
  simp only [jump, h, ite_true]

theorem jump_lo {j k : Nat} (h : k ≤ j) : jump j k = 0 := by
  simp only [jump, Nat.not_lt.mpr h, ite_false]

theorem jump_flat {j i : Nat} (h : i ≠ j) : jump j (i + 1) = jump j i := by
  rcases Nat.lt_or_ge i j with hij | hij
  · rw [jump_lo (Nat.succ_le_of_lt hij), jump_lo (Nat.le_of_lt hij)]
  · have hji : j < i := Nat.lt_of_le_of_ne hij (fun e => h e.symm)
    rw [jump_hi (Nat.lt_succ_of_lt hji), jump_hi hji]

theorem jump_mono (j i : Nat) : jump j i ≤ jump j (i + 1) := by
  rcases Nat.lt_or_ge j i with hji | hij
  · rw [jump_hi hji, jump_hi (Nat.lt_succ_of_lt hji)]; exact Int.le_refl 1
  · rw [jump_lo hij]
    unfold jump
    split
    · exact Int.le_of_lt Int.zero_lt_one
    · exact Int.le_refl 0

theorem fits_add {cs : List CodeState} {f : Field} (hf : IsDistField f) {j : Nat}
    (hadd : AddAt cs j) : Fits cs (atomVal f (fun k => jump j k)) := by
  apply fits_atomVal hf
  · intro i hs
    exact jump_flat (fun e => not_skip_of_add (by rw [e]; exact hadd) hs)
  · intro i hd
    rw [jump_flat (fun e => not_del_of_add (by rw [e]; exact hadd) hd)]
    exact Int.le_refl _
  · intro i _
    exact jump_mono j i

theorem fits_del {cs : List CodeState} {f : Field} (hf : IsDistField f) {j : Nat}
    (hdel : DelAt cs j) : Fits cs (atomVal f (fun k => - jump j k)) := by
  apply fits_atomVal hf
  · intro i hs
    show -jump j (i + 1) = -jump j i
    rw [jump_flat (fun e => not_skip_of_del (by rw [e]; exact hdel) hs)]
  · intro i _
    exact Int.neg_le_neg (jump_mono j i)
  · intro i ha
    show -jump j i ≤ -jump j (i + 1)
    rw [jump_flat (fun e => not_del_of_add ha (by rw [e]; exact hdel))]
    exact Int.le_refl _

/-- An addition step between positions `a` and `b` (`a ≤ j < b`) leaves
    `d(c_b) ≤ d(c_a)` underivable, for each distance field. -/
theorem not_derives_le_of_add {dM : Field → CodeState → Nat} {cs : List CodeState}
    {f : Field} (hf : IsDistField f) {a b j : Nat} (haj : a ≤ j) (hjb : j < b)
    (hadd : AddAt cs j) :
    ¬ Derives dM cs (Ann.le (.atom ⟨b, f⟩) (.atom ⟨a, f⟩)) := by
  apply not_derives_le (fits_add hf hadd) rfl rfl
  rw [atomVal_self, atomVal_self, jump_lo haj, jump_hi hjb]
  exact Int.zero_lt_one

/-- A deletion step between positions `a` and `b` (`a ≤ j < b`) leaves
    `d(c_a) ≤ d(c_b)` underivable, for each distance field. -/
theorem not_derives_le_of_del {dM : Field → CodeState → Nat} {cs : List CodeState}
    {f : Field} (hf : IsDistField f) {a b j : Nat} (haj : a ≤ j) (hjb : j < b)
    (hdel : DelAt cs j) :
    ¬ Derives dM cs (Ann.le (.atom ⟨a, f⟩) (.atom ⟨b, f⟩)) := by
  apply not_derives_le (fits_del hf hdel) rfl rfl
  rw [atomVal_self, atomVal_self, jump_lo haj, jump_hi hjb]
  decide

/-- A step of either polarity between positions `a` and `b` leaves
    `d(c_a) = d(c_b)` underivable, for each distance field. -/
theorem not_derives_eq_of_add {dM : Field → CodeState → Nat} {cs : List CodeState}
    {f : Field} (hf : IsDistField f) {a b j : Nat} (haj : a ≤ j) (hjb : j < b)
    (hadd : AddAt cs j) :
    ¬ Derives dM cs (Ann.eq (.atom ⟨a, f⟩) (.atom ⟨b, f⟩)) := by
  apply not_derives_eq (fits_add hf hadd)
  rw [atomVal_self, atomVal_self, jump_lo haj, jump_hi hjb]
  decide

theorem not_derives_eq_of_del {dM : Field → CodeState → Nat} {cs : List CodeState}
    {f : Field} (hf : IsDistField f) {a b j : Nat} (haj : a ≤ j) (hjb : j < b)
    (hdel : DelAt cs j) :
    ¬ Derives dM cs (Ann.eq (.atom ⟨a, f⟩) (.atom ⟨b, f⟩)) := by
  apply not_derives_eq (fits_del hf hdel)
  rw [atomVal_self, atomVal_self, jump_lo haj, jump_hi hjb]
  decide

/-- On a chain with a deletion and an addition between positions `a` and `b`,
    in either order and with any steps around them, neither `d(c_b) ≤ d(c_a)`
    nor `d(c_a) ≤ d(c_b)` nor `d(c_a) = d(c_b)` is derivable, for each
    distance field. -/
theorem mixed_not_derivable {dM : Field → CodeState → Nat} {cs : List CodeState}
    {f : Field} (hf : IsDistField f) {a b i j : Nat}
    (hai : a ≤ i) (hib : i < b) (hdel : DelAt cs i)
    (haj : a ≤ j) (hjb : j < b) (hadd : AddAt cs j) :
    ¬ Derives dM cs (Ann.le (.atom ⟨b, f⟩) (.atom ⟨a, f⟩)) ∧
    ¬ Derives dM cs (Ann.le (.atom ⟨a, f⟩) (.atom ⟨b, f⟩)) ∧
    ¬ Derives dM cs (Ann.eq (.atom ⟨a, f⟩) (.atom ⟨b, f⟩)) :=
  ⟨not_derives_le_of_add hf haj hjb hadd, not_derives_le_of_del hf hai hib hdel,
    not_derives_eq_of_add hf haj hjb hadd⟩

/-! ## Both directions occur on each mixed shape

Each chain below is `c₀ → c₁ → c₂` on four qubits, checked by `decide`. On
the `delAdd` chains step 0 deletes and step 1 adds; on the `addDel` chains the
order is reversed. In each sector and in each order, one chain lowers the
exact distance and another raises it, and each `*_full_*` statement records
the same for the full distance `min(d_X, d_Z)`. -/

/-- `[[4,2,2]]`: one `X` and one `Z` check on all four qubits. -/
def c422 : CodeState :=
  ⟨[0, 1, 2, 3], [⟨0, .X, [0, 1, 2, 3]⟩, ⟨1, .Z, [0, 1, 2, 3]⟩], [0, 1]⟩

/-- Two `Z` checks, on qubit 0 and on all four qubits. -/
def cZ1 : CodeState :=
  ⟨[0, 1, 2, 3], [⟨0, .Z, [0]⟩, ⟨1, .Z, [0, 1, 2, 3]⟩], [0, 1]⟩

/-- Two `X` checks, on qubit 0 and on all four qubits. -/
def cX1 : CodeState :=
  ⟨[0, 1, 2, 3], [⟨0, .X, [0]⟩, ⟨1, .X, [0, 1, 2, 3]⟩], [0, 1]⟩

/-- Two `Z` checks, on qubits 0 and 1 and on all four qubits. -/
def cZ2 : CodeState :=
  ⟨[0, 1, 2, 3], [⟨0, .Z, [0, 1]⟩, ⟨1, .Z, [0, 1, 2, 3]⟩], [0, 1]⟩

/-- Two `X` checks, on qubits 0 and 1 and on all four qubits. -/
def cX2 : CodeState :=
  ⟨[0, 1, 2, 3], [⟨0, .X, [0, 1]⟩, ⟨1, .X, [0, 1, 2, 3]⟩], [0, 1]⟩

/-- Delete then add, `d_Z` and the full distance fall: `[[4,2,2]]`, delete
    the `X` check, add `X` on qubits 0 and 1. -/
theorem delAdd_Z_down :
    Eval (.delete 0) c422 (deleteState c422 0) ∧
    Eval (.addStab .X [0, 1]) (deleteState c422 0) (addState (deleteState c422 0) .X [0, 1]) ∧
    exactDistance? .Z c422 = some 2 ∧ exactDistance? .X c422 = some 2 ∧
    exactDistance? .Z (addState (deleteState c422 0) .X [0, 1]) = some 1 := by
  decide

/-- Delete then add, `d_X` falls: the mirror image. -/
theorem delAdd_X_down :
    Eval (.delete 1) c422 (deleteState c422 1) ∧
    Eval (.addStab .Z [0, 1]) (deleteState c422 1) (addState (deleteState c422 1) .Z [0, 1]) ∧
    exactDistance? .X (addState (deleteState c422 1) .Z [0, 1]) = some 1 := by
  decide

/-- Delete then add, `d_Z` and the full distance rise: delete the weight-one
    `Z` check, add `X` on all four qubits, giving `[[4,2,2]]`. -/
theorem delAdd_Z_up :
    Eval (.delete 0) cZ1 (deleteState cZ1 0) ∧
    Eval (.addStab .X [0, 1, 2, 3]) (deleteState cZ1 0)
      (addState (deleteState cZ1 0) .X [0, 1, 2, 3]) ∧
    exactDistance? .Z cZ1 = some 1 ∧ exactDistance? .X cZ1 = some 2 ∧
    exactDistance? .Z (addState (deleteState cZ1 0) .X [0, 1, 2, 3]) = some 2 ∧
    exactDistance? .X (addState (deleteState cZ1 0) .X [0, 1, 2, 3]) = some 2 := by
  decide

/-- Delete then add, `d_X` rises: the mirror image. -/
theorem delAdd_X_up :
    Eval (.delete 0) cX1 (deleteState cX1 0) ∧
    Eval (.addStab .Z [0, 1, 2, 3]) (deleteState cX1 0)
      (addState (deleteState cX1 0) .Z [0, 1, 2, 3]) ∧
    exactDistance? .X cX1 = some 1 ∧
    exactDistance? .X (addState (deleteState cX1 0) .Z [0, 1, 2, 3]) = some 2 := by
  decide

/-- Add then delete, `d_Z` and the full distance fall: `[[4,2,2]]`, add `X`
    on qubits 0 and 1, delete the original `X` check. -/
theorem addDel_Z_down :
    Eval (.addStab .X [0, 1]) c422 (addState c422 .X [0, 1]) ∧
    Eval (.delete 0) (addState c422 .X [0, 1]) (deleteState (addState c422 .X [0, 1]) 0) ∧
    exactDistance? .Z (deleteState (addState c422 .X [0, 1]) 0) = some 1 := by
  decide

/-- Add then delete, `d_X` falls: the mirror image. -/
theorem addDel_X_down :
    Eval (.addStab .Z [0, 1]) c422 (addState c422 .Z [0, 1]) ∧
    Eval (.delete 1) (addState c422 .Z [0, 1]) (deleteState (addState c422 .Z [0, 1]) 1) ∧
    exactDistance? .X (deleteState (addState c422 .Z [0, 1]) 1) = some 1 := by
  decide

/-- Add then delete, `d_Z` and the full distance rise: add `X` on all four
    qubits, delete the `Z` check on qubits 0 and 1, giving `[[4,2,2]]`. -/
theorem addDel_Z_up :
    Eval (.addStab .X [0, 1, 2, 3]) cZ2 (addState cZ2 .X [0, 1, 2, 3]) ∧
    Eval (.delete 0) (addState cZ2 .X [0, 1, 2, 3])
      (deleteState (addState cZ2 .X [0, 1, 2, 3]) 0) ∧
    exactDistance? .Z cZ2 = some 1 ∧ exactDistance? .X cZ2 = some 2 ∧
    exactDistance? .Z (deleteState (addState cZ2 .X [0, 1, 2, 3]) 0) = some 2 ∧
    exactDistance? .X (deleteState (addState cZ2 .X [0, 1, 2, 3]) 0) = some 2 := by
  decide

/-- Add then delete, `d_X` rises: the mirror image. -/
theorem addDel_X_up :
    Eval (.addStab .Z [0, 1, 2, 3]) cX2 (addState cX2 .Z [0, 1, 2, 3]) ∧
    Eval (.delete 0) (addState cX2 .Z [0, 1, 2, 3])
      (deleteState (addState cX2 .Z [0, 1, 2, 3]) 0) ∧
    exactDistance? .X cX2 = some 1 ∧
    exactDistance? .X (deleteState (addState cX2 .Z [0, 1, 2, 3]) 0) = some 2 := by
  decide

/-- On the `delAdd_Z_down` chain no order sentence between `d_Z(c₀)` and
    `d_Z(c₂)` is derivable for the exact measure, while the exact values are
    `2` and `1`, and on `delAdd_Z_up` they are `1` and `2`: the same shape
    carries both orders. -/
theorem delAdd_Z_down_not_derivable :
    let cs := [c422, deleteState c422 0, addState (deleteState c422 0) .X [0, 1]]
    ¬ Derives exactMeasure cs (Ann.le (.atom ⟨2, .dZ⟩) (.atom ⟨0, .dZ⟩)) ∧
    ¬ Derives exactMeasure cs (Ann.le (.atom ⟨0, .dZ⟩) (.atom ⟨2, .dZ⟩)) ∧
    ¬ Derives exactMeasure cs (Ann.eq (.atom ⟨0, .dZ⟩) (.atom ⟨2, .dZ⟩)) := by
  intro cs
  obtain ⟨hdel, hadd, _⟩ := delAdd_Z_down
  exact mixed_not_derivable (Or.inr (Or.inl rfl)) (Nat.le_refl 0) (by decide)
    ⟨0, _, _, rfl, rfl, hdel⟩ (Nat.zero_le 1) (by decide) ⟨.X, [0, 1], _, _, rfl, rfl, hadd⟩

/-! ## A positive cell: the row-restoring addition -/

private theorem extNat_antisymm {a b : ExtNat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  cases a with
  | finite m =>
      cases b with
      | finite n => exact congrArg ExtNat.finite (Nat.le_antisymm h1 h2)
      | inf => exact False.elim h2
  | inf =>
      cases b with
      | finite _ => exact False.elim h1
      | inf => rfl

private theorem ofOption_inj {a b : Option Nat}
    (h : ExtNat.ofOption a = ExtNat.ofOption b) : a = b := by
  cases a <;> cases b <;> cases h <;> rfl

/-- The row a restoring addition mints: the deleted row's sector and support
    under the next identifier. -/
private theorem restored_rows (s : CodeState) (r : Nat) (row : Row) :
    (addState (deleteState s r) row.sector row.support).rows =
      s.rows.filter (fun x => x.id ≠ r) ++
        [⟨canonicalMint s.used, row.sector, row.support⟩] := rfl

/-- A deletion of the row `r` followed by the addition of a row with `r`'s
    sector and support leaves every exact sector distance unchanged: both
    sector row spaces are restored. `huniq` says `r` names one row, which I1
    gives for a well-formed state. -/
theorem restore_exactDistance? {s c1 c2 : CodeState} {r : Nat} {row : Row}
    (hrow : row ∈ s.rows) (hid : row.id = r) (huniq : ∀ x ∈ s.rows, x.id = r → x = row)
    (hdel : Eval (.delete r) s c1) (hadd : Eval (.addStab row.sector row.support) c1 c2)
    (σ : Sector) : exactDistance? σ c2 = exactDistance? σ s := by
  obtain ⟨_, _, h1⟩ := eval_delete_iff.mp hdel
  obtain ⟨_, _, _, _, _, h2, _⟩ := eval_add_iff.mp hadd
  subst h1
  subst h2
  have hQ : (addState (deleteState s r) row.sector row.support).Q = s.Q := rfl
  have hsub : ∀ τ, SpanLE s.Q
      (sectorRows (addState (deleteState s r) row.sector row.support) τ) (sectorRows s τ) := by
    intro τ
    apply spanLE_of_forall_mem
    intro x hx
    unfold sectorRows at hx
    rw [restored_rows, List.mem_filter, List.mem_append] at hx
    obtain ⟨hx | hx, hτ⟩ := hx
    · exact inSpanRows_of_mem s.Q
        (List.mem_filter.mpr ⟨(List.mem_filter.mp hx).1, hτ⟩)
    · rw [List.mem_singleton] at hx
      subst hx
      exact inSpanRows_of_mem (row := row) s.Q (List.mem_filter.mpr ⟨hrow, hτ⟩)
  have hsup : ∀ τ, SpanLE s.Q (sectorRows s τ)
      (sectorRows (addState (deleteState s r) row.sector row.support) τ) := by
    intro τ
    apply spanLE_of_forall_mem
    intro x hx
    unfold sectorRows at hx ⊢
    obtain ⟨hxs, hτ⟩ := List.mem_filter.mp hx
    rw [restored_rows]
    cases Nat.decEq x.id r with
    | isTrue h =>
        have hxr : x = row := huniq x hxs h
        subst hxr
        exact inSpanRows_of_mem (row := ⟨canonicalMint s.used, x.sector, x.support⟩) s.Q
          (List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_singleton_self _), hτ⟩)
    | isFalse h =>
        exact inSpanRows_of_mem s.Q (List.mem_filter.mpr
          ⟨List.mem_append_left _ (List.mem_filter.mpr ⟨hxs, decide_eq_true h⟩), hτ⟩)
  have hle1 := exactDistanceExt_le_of_spanLE s _ σ hQ (hsub σ) (hsub (oppositeSector σ))
  have hle2 := exactDistanceExt_le_of_spanLE _ s σ hQ.symm
    (by rw [hQ]; exact hsup σ) (by rw [hQ]; exact hsup (oppositeSector σ))
  exact ofOption_inj (extNat_antisymm hle1 hle2)

end CodeCalculus.MixedPolarity
