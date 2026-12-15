import CodeCalculus.Gate6Exact
import CodeCalculus.Relabel

/-!
# The exact `P-RELABEL` carry (`spec/OPERATIONAL_SEMANTICS.md` §4.56, *Ledger*)

`P-RELABEL` carries every distance exactly: the transported state has the
parent's logical vectors, read over the transported namespace position by
position (`logicalVectors_relabel`), so `d_X`, `d_Z`, and `d` are unchanged
(`exactDist_relabel`). The ledger transport of §4.56 is then the identity on
every interval endpoint.

`propagateGate6` (`Gate6Soundness.lean`) and `propagateCmd`
(`PricedInterval.lean`) keep their sound reset for `relabel`. This module
adds the exact transformer beside them, in the way `propagateGate6` refines
`propagateCmd`: `propagateRelabel` carries the ledger across `relabel` and is
`propagateGate6` on every other command. `relabel_interval_soundness_exact`
is its soundness for the exact distance, with the priced inputs of `Hyp` as
the only hypotheses, and `propagateRelabel_refines_propagateGate6` records
that it is at least as precise.
-/

namespace CodeCalculus

/-- The `σ`-logical vectors of the transported state are the parent's. -/
theorem logicalVectors_relabel {s : CodeState} {σ : List (Nat × Nat)}
    (hwf : EncodingWellFormed s) (hok : relabel_ok s σ) (sec : Sector) :
    logicalVectors (relabelState s σ) sec = logicalVectors s sec := by
  have hsub := wf_support_sub hwf
  have hvec : ∀ (tau : Sector),
      (sectorRows (relabelState s σ) tau).map (rowVector (s.Q.map (relabelLabel σ))) =
        (sectorRows s tau).map (rowVector s.Q) := by
    intro tau
    rw [sectorRows_relabel, List.map_map]
    apply List.map_congr_left
    intro r hr
    exact rowVector_relabel hok (hsub r (List.mem_filter.mp hr).1)
  unfold logicalVectors
  show (allBoolLists (s.Q.map (relabelLabel σ)).length).filter _ = _
  rw [List.length_map]
  apply List.filter_congr
  intro v _
  unfold isLogicalBool inSpanRowsBool
  show ((sectorRows (relabelState s σ) (oppositeSector sec)).all
      (fun r => dotPar v (rowVector (s.Q.map (relabelLabel σ)) r) % 2 == 0) &&
    !(allBoolLists (sectorRows (relabelState s σ) sec).length).any (fun coeffs =>
      combineRows (s.Q.map (relabelLabel σ)).length
        ((sectorRows (relabelState s σ) sec).map (rowVector (s.Q.map (relabelLabel σ))))
        coeffs == v)) = _
  have hall : ∀ (rows : List Row) (Q : List Nat),
      rows.all (fun r => dotPar v (rowVector Q r) % 2 == 0) =
        (rows.map (rowVector Q)).all (fun w => dotPar v w % 2 == 0) := by
    intro rows Q
    rw [List.all_map]
    rfl
  have hlen : (sectorRows (relabelState s σ) sec).length = (sectorRows s sec).length := by
    rw [sectorRows_relabel, List.length_map]
  rw [hall, hall, hvec, hvec, hlen, List.length_map]

/-- `P-RELABEL` preserves every exact sector distance (§4.56). -/
theorem exactDistance_relabel {s : CodeState} {σ : List (Nat × Nat)}
    (hwf : EncodingWellFormed s) (hok : relabel_ok s σ) (sec : Sector) :
    exactDistance sec (relabelState s σ) = exactDistance sec s := by
  unfold exactDistance
  rw [logicalVectors_relabel hwf hok sec]
  show minWeight ((s.Q.map (relabelLabel σ)).length + 1) _ = _
  rw [List.length_map]

/-- `P-RELABEL` preserves the exact distances as the ledger reads them. -/
theorem exactDist_relabel {s : CodeState} {σ : List (Nat × Nat)}
    (hwf : EncodingWellFormed s) (hok : relabel_ok s σ) :
    exactDist (relabelState s σ) = exactDist s := by
  have hQ : (relabelState s σ).Q.length = s.Q.length := List.length_map _
  have hopt : ∀ sec, exactDistOpt sec (relabelState s σ) = exactDistOpt sec s := by
    intro sec
    unfold exactDistOpt
    rw [exactDistance_relabel hwf hok sec, hQ]
  unfold exactDist
  rw [hopt, hopt]

/-- The exact distances carry across an evaluation of `relabel`. -/
theorem exactDist_of_eval_relabel {σ : List (Nat × Nat)} {s t : CodeState}
    (h : Eval (Command.relabel σ) s t) (hwf : EncodingWellFormed s) :
    exactDist t = exactDist s := by
  cases h with
  | relabel hok hs' =>
      subst hs'
      exact exactDist_relabel hwf hok

/-- The §4.56 ledger transformer: `relabel` carries the ledger, and every
    other command keeps `propagateGate6`'s transformer. -/
def propagateRelabel (m : Command) (s s' : CodeState) (L : DistanceLedger) (H : Hyp) :
    DistanceLedger :=
  match m with
  | Command.relabel _ => L
  | _ => propagateGate6 m s s' L H

/-- `propagateRelabel` with the `k = 0` collapse of `propagateGate6K`. -/
def propagateRelabelK (m : Command) (s s' : CodeState) (L : DistanceLedger) (H : Hyp) :
    DistanceLedger :=
  if stateK s' = 0 then infinityLedger else propagateRelabel m s s' L H

/-- The carry is sound for any distance reading that `relabel` preserves. -/
theorem relabel_transformer_sound (δ : CodeState → ExactDist) {s s' : CodeState}
    (hδ : δ s' = δ s) (L : DistanceLedger) (hL : LedgerSound (δ s) L) :
    LedgerSound (δ s') L := by
  rw [hδ]
  exact hL

/-- Soundness of `propagateRelabelK` for the exact distance, for every
    command. The `relabel` case is the exact carry; every other case is
    `gate6_interval_soundness_exact`. -/
theorem relabel_interval_soundness_exact (H : Hyp) :
    ∀ (L : DistanceLedger) (s s' : CodeState) (m : Command),
      EncodingWellFormed s →
      Eval m s s' →
      HypTrue exactDist H m s s' →
      LedgerSound (exactDist s) L →
      LedgerSound (exactDist s') (propagateRelabelK m s s' L H) := by
  intro L s s' m hwf hEval hH hSound
  have hG := gate6_interval_soundness_exact H L s s' m hwf hEval hH hSound
  cases m with
  | relabel σ =>
      have hδ := exactDist_of_eval_relabel hEval hwf
      unfold propagateRelabelK
      by_cases hk : stateK s' = 0
      · rw [if_pos hk]
        unfold propagateGate6K at hG
        rw [if_pos hk] at hG
        exact hG
      · rw [if_neg hk]
        exact relabel_transformer_sound exactDist hδ L hSound
  | _ =>
      unfold propagateRelabelK
      unfold propagateGate6K at hG
      exact hG

/-- The carry is at least as precise as `propagateGate6`'s transport, which
    is the reset on `relabel`. -/
theorem propagateRelabel_refines_propagateGate6 (m : Command) (s s' : CodeState)
    (L : DistanceLedger) (H : Hyp) :
    (propagateRelabel m s s' L H).refines (propagateGate6 m s s' L H) := by
  cases m with
  | relabel σ =>
      show L.refines (propagateCmd (Command.relabel σ) s s' L H)
      exact refines_resetLedger L
  | _ => exact DistanceLedger.refines_refl _

end CodeCalculus
