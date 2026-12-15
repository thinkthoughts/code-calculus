import CodeCalculus.Gate6Soundness
import CodeCalculus.GenStepRecognition

/-! # A sector distance that the ledger does not reach (§4.67, Proposition 9)

`spec/OPERATIONAL_SEMANTICS.md` §4.59 calls the rule system *relatively
complete* for a property when every true claim about it has a derivation
that may use true supplied priced hypotheses. §4.67 (2026-12-10) refutes this
for the sector distances, on any term set that contains the term below. This
module checks the finite instance.

The parent `rcParent` is the direct sum of the code with the single `X`-row
`{0, 1}` and the code with the single `Z`-row `{2, 3}`. The split-subset
`E-LOCAL-HADAMARD` at `T = {0, 1}` exchanges the sector of the first row, so
the child `rcChild` displays the two `Z`-rows `{0, 1}` and `{2, 3}`.

* `rc_eval`: the step is an `Eval` of `Command.hadamard [0, 1]`.
* `rc_parent_exact`: the parent's distances are `d = d_X = d_Z = 1`.
* `rc_child_exact_x`: the child's `X` distance is `2`, and `rc_child_k`: the
  child has `k = 2`, so the `k = 0` collapse does not apply.
* `rc_split_lower_le_one`: for every ledger that is sound for the parent's
  exact distances, the `X` lower endpoint the split-subset transformer
  (`propagateGate6K`) emits is at most `1`, for every supplied hypothesis
  record. The cell reads no hypothesis, and soundness of the parent ledger
  bounds every parent lower endpoint by `1`.

What this does not cover. The statement that no other rule of the
`stdCSS-3` rule system concludes a lower bound on the child's `X` distance is
the hand argument of §4.67: the split-subset cell is the only distance cell
of this step, the reduced-product closure of `JUDGMENT_LAYER.md` §8.8 raises
a sector lower endpoint only to the full-distance lower endpoint, which
carries at `1`, and witnesses set upper endpoints only. Lean has no
transcription of the whole consumer, so that part is not machine-checked. -/

namespace CodeCalculus

/-- The parent: `X`-row `{0, 1}` and `Z`-row `{2, 3}` on four qubits. -/
def rcParent : CodeState :=
  ⟨[0, 1, 2, 3], [⟨0, Sector.X, [0, 1]⟩, ⟨1, Sector.Z, [2, 3]⟩], [0, 1]⟩

/-- The subset of the split-subset Hadamard. -/
def rcT : List Nat := [0, 1]

/-- The child of the split-subset Hadamard at `rcT`. -/
def rcChild : CodeState := splitHadamardState rcParent rcT

/-- The child displays the two `Z`-rows `{0, 1}` and `{2, 3}`. -/
theorem rc_child_rows :
    rcChild = ⟨[0, 1, 2, 3], [⟨0, Sector.Z, [0, 1]⟩, ⟨1, Sector.Z, [2, 3]⟩], [0, 1]⟩ := by
  decide

/-- The step is an evaluation of the split-subset `E-LOCAL-HADAMARD`. -/
theorem rc_eval : Eval (Command.hadamard rcT) rcParent rcChild :=
  Eval.hadamardSplit (by decide) (by decide) rfl (by decide)

/-- The parent's exact distances are all `1`. -/
theorem rc_parent_exact :
    (exactDist rcParent).full = some 1 ∧ (exactDist rcParent).x = some 1 ∧
      (exactDist rcParent).z = some 1 := by
  decide

/-- The child's exact `X` distance is `2`. -/
theorem rc_child_exact_x : (exactDist rcChild).x = some 2 := by
  decide

/-- The child's exact distances: `d_X = 2`, `d_Z = 1`, `d = 1`. -/
theorem rc_child_exact :
    (exactDist rcChild).full = some 1 ∧ (exactDist rcChild).x = some 2 ∧
      (exactDist rcChild).z = some 1 := by
  decide

/-- The child has two logical qubits. -/
theorem rc_child_k : stateK rcChild = 2 := by
  decide

/-- The split-subset transformer emits an `X` lower endpoint of at most `1`
    from every ledger sound for the parent, whatever hypothesis record is
    supplied, while the child's `X` distance is `2`. -/
theorem rc_split_lower_le_one (L : DistanceLedger) (H : Hyp)
    (hL : LedgerSound (exactDist rcParent) L) :
    leOpt (propagateGate6K (Command.hadamard rcT) rcParent rcChild L H).x.lower (some 1) ∧
      (exactDist rcChild).x = some 2 := by
  refine ⟨?_, rc_child_exact_x⟩
  have hk : stateK rcChild ≠ 0 := by rw [rc_child_k]; decide
  have hfull : leOpt L.full.lower (some 1) := by
    have h := hL.1.1
    rw [rc_parent_exact.1] at h
    exact h
  have hT : rcT.isEmpty = false := rfl
  have hC : ¬ CoversQ rcT rcParent.Q := by decide
  simp only [propagateGate6K, hk, ite_false, propagateGate6, hT, Bool.false_eq_true,
    hC, splitLedger]
  exact hfull

end CodeCalculus
