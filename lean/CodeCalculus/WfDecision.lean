import CodeCalculus.StepRecognition

/-!
# Deciding the well-formedness sentences of `Derives`

`Derives` (`CodeCalculus/Soundness.lean`) concludes `Ann.wf j` (the state at
chain position `j` is well formed) only by its four rules `instSkipWF`,
`instDeleteWF`, `instAddWF`, and `instGraftWF`. Each of them concludes
`Ann.wf (i + 1)` from the premise that the states at positions `i` and `i + 1`
are related by `skip`, some `delete r`, some `addStab σ S`, or some
`graft q σ ids`. No other rule concludes a `wf` sentence, and no rule reads one.

* `WfStep s t` is the disjunction of the four step shapes, with the
  parameters existentially quantified; it is decidable by the step predicates
  `Del`, `AddS`, and `GraftS` of `CodeCalculus/StepRecognition.lean`.
* `derives_wf_iff`: `Derives dM cs (Ann.wf j)` holds if and only if `j = i + 1`
  for a position `i` of the chain at which `WfStep` holds between `cs[i]` and
  `cs[i + 1]`. In particular `Ann.wf 0` is never derivable.
* `decWfChain`: `Derives dM cs (Ann.wf j)` is decidable for every chain `cs`
  and every distance measure `dM`, with no hypothesis.

With `CodeCalculus/StepRecognition.lean` (the order sentences) and
`CodeCalculus/GenStepRecognition.lean` (the generator-referencing sentences),
every sentence kind of `Derives` has a decision procedure; the `gen` decision
keeps the hypotheses stated in that module.

No `sorry`; the module depends only on `propext` and `Quot.sound`.
-/

namespace CodeCalculus.WfDecision

open CodeCalculus.StepRecognition

/-- The step shapes after which `Derives` records well-formedness. -/
def WfStep (s t : CodeState) : Prop :=
  Eval Command.skip s t ∨ Del s t ∨ AddS s t ∨ GraftS s t

instance decWfStep (s t : CodeState) : Decidable (WfStep s t) := by
  unfold WfStep; infer_instance

/-- `WfStep` between positions `i` and `i + 1` of the chain. -/
def wfStepAt (cs : List CodeState) (i : Nat) : Prop :=
  match cs[i]?, cs[i + 1]? with
  | some s, some t => WfStep s t
  | _, _ => False

instance decWfStepAt (cs : List CodeState) (i : Nat) : Decidable (wfStepAt cs i) := by
  unfold wfStepAt
  split <;> infer_instance

theorem wfStepAt_of {cs : List CodeState} {i : Nat} {s t : CodeState}
    (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t) (h : WfStep s t) :
    wfStepAt cs i := by
  unfold wfStepAt; rw [hi, hj]; exact h

/-- What the characterization says about a sentence; `True` outside the `wf`
    sentences. -/
def GoodW (cs : List CodeState) : Ann → Prop
  | .wf j => ∃ i ∈ List.range cs.length, j = i + 1 ∧ wfStepAt cs i
  | _ => True

section
variable {dM : Field → CodeState → Nat} {cs : List CodeState}

theorem goodW_of_derives {a : Ann} (h : Derives dM cs a) : GoodW cs a := by
  induction h
  case instSkipWF i s t hi hj hs =>
    exact ⟨i, List.mem_range.mpr (CodeCalculus.DerivesDecision.lt_of_getElem? hi), rfl,
      wfStepAt_of hi hj (Or.inl hs)⟩
  case instDeleteWF i r s t hi hj hs =>
    exact ⟨i, List.mem_range.mpr (CodeCalculus.DerivesDecision.lt_of_getElem? hi), rfl,
      wfStepAt_of hi hj (Or.inr (Or.inl ⟨r, hs⟩))⟩
  case instAddWF i σ S s t hi hj hs =>
    exact ⟨i, List.mem_range.mpr (CodeCalculus.DerivesDecision.lt_of_getElem? hi), rfl,
      wfStepAt_of hi hj (Or.inr (Or.inr (Or.inl ⟨σ, S, hs⟩)))⟩
  case instGraftWF i q σ ids s t hi hj hs =>
    exact ⟨i, List.mem_range.mpr (CodeCalculus.DerivesDecision.lt_of_getElem? hi), rfl,
      wfStepAt_of hi hj (Or.inr (Or.inr (Or.inr ⟨q, σ, ids, hs⟩)))⟩
  all_goals trivial

theorem derives_of_wfStepAt {i : Nat} (h : wfStepAt cs i) : Derives dM cs (Ann.wf (i + 1)) := by
  unfold wfStepAt at h
  cases hi : cs[i]? with
  | none => rw [hi] at h; exact h.elim
  | some s =>
    cases hj : cs[i + 1]? with
    | none => rw [hi, hj] at h; exact h.elim
    | some t =>
      rw [hi, hj] at h
      rcases h with hs | ⟨r, hs⟩ | ⟨σ, S, hs⟩ | ⟨q, σ, ids, hs⟩
      · exact Derives.instSkipWF i s t hi hj hs
      · exact Derives.instDeleteWF i r s t hi hj hs
      · exact Derives.instAddWF i σ S s t hi hj hs
      · exact Derives.instGraftWF i q σ ids s t hi hj hs

theorem derives_wf_iff (j : Nat) :
    Derives dM cs (Ann.wf j) ↔ ∃ i ∈ List.range cs.length, j = i + 1 ∧ wfStepAt cs i := by
  constructor
  · intro h; exact goodW_of_derives h
  · rintro ⟨i, _, rfl, h⟩
    exact derives_of_wfStepAt h

theorem not_derives_wf_zero : ¬ Derives dM cs (Ann.wf 0) := by
  intro h
  obtain ⟨i, _, he, _⟩ := (derives_wf_iff 0).mp h
  exact Nat.succ_ne_zero i he.symm

end

/-- `Ann.wf` derivability is decidable on every chain, with no hypothesis. -/
instance decWfChain {dM : Field → CodeState → Nat} {cs : List CodeState} (j : Nat) :
    Decidable (Derives dM cs (Ann.wf j)) :=
  decidable_of_iff _ (derives_wf_iff j).symm

end CodeCalculus.WfDecision
