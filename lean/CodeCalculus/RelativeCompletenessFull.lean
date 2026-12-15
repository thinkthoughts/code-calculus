import CodeCalculus.ExtendDistanceLoss
import CodeCalculus.GenStepRecognition

/-! # A full distance that the ledger does not reach (§4.75, Proposition 13)

`spec/OPERATIONAL_SEMANTICS.md` §4.59 calls the rule system *relatively
complete* for a property when every true claim about it has a derivation
that may use true supplied priced hypotheses. §4.67 refutes this for the
sector distances. §4.75 (2026-12-11) refutes it for the full distance `d`, on
any term set that contains the term below. This module checks the finite
instance.

The parent `rfParent` is the check-free state on the single qubit `0`, so
`d = d_X = d_Z = 1`. The `E-EXTEND` step adds the three qubits `1, 2, 3`
and the rows `X{0,1,2,3}` and `Z{0,1,2,3}`, so the child `rfChild` is the
`[[4, 2, 2]]` code.

* `rf_eval`: the step is an `Eval` of `Command.extend [1, 2, 3] rfAdds`.
* `rf_parent_exact`: the parent's distances are all `1`.
* `rf_child_exact`: the child's distances are all `2`, and `rf_child_k`: the
  child has `k = 2`, so the `k = 0` collapse does not apply.
* `rf_extend_lower_le_one`: for every ledger sound for the parent's exact
  distances and every hypothesis record, the full-distance and both sector
  lower endpoints that the unpriced `E-EXTEND` transformer of
  `propagateGate6K` emits are at most `1`, while the child's full distance is
  `2`. The sector conjuncts cover the reduced-product closure of
  `JUDGMENT_LAYER.md` §8.8.
* `rf_extend_loss_lower_le_one`: the same for the priced distance-loss cell
  `extendLossLedger` (`ExtendDistanceLoss.lean`), for every pair of supplied
  losses. A loss lowers an endpoint and never raises one.

What this does not cover. That these two transformers are the only distance
cells of this step, and that no other rule of the `stdCSS-3` rule system
concludes a lower bound on the child's full distance, is the hand argument of
§4.75; witnesses set upper endpoints only. Lean has no transcription of the
whole consumer. -/

namespace CodeCalculus

/-- The parent: one qubit, no row. -/
def rfParent : CodeState := ⟨[0], [], []⟩

/-- The new qubits of the step. -/
def rfDelta : List Nat := [1, 2, 3]

/-- The additions of the step: the `X`-row and the `Z`-row on all four
    qubits. -/
def rfAdds : List (Sector × List Nat) := [(Sector.X, [0, 1, 2, 3]), (Sector.Z, [0, 1, 2, 3])]

/-- The child of the `E-EXTEND` step. -/
def rfChild : CodeState := extendState rfParent rfDelta rfAdds

/-- The child is the `[[4, 2, 2]]` code. -/
theorem rf_child_rows :
    rfChild = ⟨[0, 1, 2, 3], [⟨0, Sector.X, [0, 1, 2, 3]⟩, ⟨1, Sector.Z, [0, 1, 2, 3]⟩],
      [0, 1]⟩ := by
  decide

/-- The step is an evaluation of `E-EXTEND`. -/
theorem rf_eval : Eval (Command.extend rfDelta rfAdds) rfParent rfChild :=
  Eval.extend (by decide) rfl (by decide)

/-- The parent's exact distances are all `1`. -/
theorem rf_parent_exact :
    (exactDist rfParent).full = some 1 ∧ (exactDist rfParent).x = some 1 ∧
      (exactDist rfParent).z = some 1 := by
  decide

/-- The child's exact distances are all `2`. -/
theorem rf_child_exact :
    (exactDist rfChild).full = some 2 ∧ (exactDist rfChild).x = some 2 ∧
      (exactDist rfChild).z = some 2 := by
  decide

/-- The child has two logical qubits. -/
theorem rf_child_k : stateK rfChild = 2 := by
  decide

/-- The `E-EXTEND` transformer emits full-distance and sector lower
    endpoints of at most `1` from every ledger sound for the parent, whatever
    hypothesis record is supplied, while the child's full distance is `2`.
    The sector conjuncts cover the reduced-product closure of
    `JUDGMENT_LAYER.md` §8.8, which raises the full lower endpoint only to the
    smaller sector lower endpoint. -/
theorem rf_extend_lower_le_one (L : DistanceLedger) (H : Hyp)
    (_hL : LedgerSound (exactDist rfParent) L) :
    leOpt (propagateGate6K (Command.extend rfDelta rfAdds) rfParent rfChild L H).full.lower
        (some 1) ∧
      leOpt (propagateGate6K (Command.extend rfDelta rfAdds) rfParent rfChild L H).x.lower
        (some 1) ∧
      leOpt (propagateGate6K (Command.extend rfDelta rfAdds) rfParent rfChild L H).z.lower
        (some 1) ∧
      (exactDist rfChild).full = some 2 := by
  have hk : stateK rfChild ≠ 0 := by rw [rf_child_k]; decide
  have hD : rfDelta.isEmpty = false := rfl
  simp only [propagateGate6K, hk, ite_false, propagateGate6, hD, Bool.false_eq_true,
    resetLedger]
  refine ⟨?_, ?_, ?_, rf_child_exact.1⟩ <;> (show (0 : Nat) ≤ 1; omega)

/-- A lower endpoint at most `1`, lowered by a supplied loss, stays at most
    `1`. -/
theorem lossLower_le_one {lower : Option Nat} (loss : Option Nat)
    (h : leOpt lower (some 1)) : leOpt (lossLower lower loss) (some 1) := by
  cases lower with
  | none => exact absurd h (by simp [leOpt])
  | some a =>
      cases loss with
      | none => show (0 : Nat) ≤ 1; omega
      | some l =>
          have ha : a ≤ 1 := h
          show a - l ≤ 1
          omega

/-- The minimum of a value at most `1` and any value is at most `1`. -/
theorem minOpt_le_one_left {a : Option Nat} (b : Option Nat)
    (h : leOpt a (some 1)) : leOpt (minOpt a b) (some 1) := by
  cases a with
  | none => exact absurd h (by simp [leOpt])
  | some x =>
      have hx : x ≤ 1 := h
      cases b with
      | none => exact hx
      | some y => show min x y ≤ 1; omega

/-- The priced distance-loss cell (`ExtendDistanceLoss.lean`) emits
    full-distance and sector lower endpoints of at most `1` from every ledger
    sound for the parent, for every pair of supplied losses, while the child's
    full distance is `2`. The sector conjuncts cover the reduced-product
    closure of `JUDGMENT_LAYER.md` §8.8. -/
theorem rf_extend_loss_lower_le_one (L : DistanceLedger) (lossX lossZ : Option Nat)
    (hL : LedgerSound (exactDist rfParent) L) :
    leOpt (extendLossLedger L lossX lossZ).full.lower (some 1) ∧
      leOpt (extendLossLedger L lossX lossZ).x.lower (some 1) ∧
      leOpt (extendLossLedger L lossX lossZ).z.lower (some 1) ∧
      (exactDist rfChild).full = some 2 := by
  have hx : leOpt L.x.lower (some 1) := by
    have h := hL.2.1.1
    rw [rf_parent_exact.2.1] at h
    exact h
  have hz : leOpt L.z.lower (some 1) := by
    have h := hL.2.2.1
    rw [rf_parent_exact.2.2] at h
    exact h
  exact ⟨minOpt_le_one_left _ (lossLower_le_one lossX hx), lossLower_le_one lossX hx,
    lossLower_le_one lossZ hz, rf_child_exact.1⟩

end CodeCalculus
