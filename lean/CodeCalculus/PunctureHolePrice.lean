import CodeCalculus.Gate6Soundness
import CodeCalculus.ExactPeel
import CodeCalculus.EvalWellFormedness

/-!
# The `E-PUNCTURE` hole-price cell (`OBL-PUNCTURE-HOLE-PRICE`)

`spec/OPERATIONAL_SEMANTICS.md` §4.29, *Hole-price cell*;
`spec/OBLIGATIONS.md` `OBL-PUNCTURE-HOLE-PRICE`. The consumer is
`machine/intervals.py` (`puncture_price` on the `E-PUNCTURE` transport).

This is the Lean counterpart the obligation records as owed: conditional on
the cell's hypothesis, in the shape of `gate6_interval_soundness`. The
distance reading `δ` is uninterpreted. The cell's relation enters as the
premise `HoleRelation`: in each sector the child distance is
`min(w_avoid, w_hole)` for two minima with `w_avoid ≥ d_σ(parent)`, and every
supplied value is the true minimum. The theorem proves the interval
bookkeeping from it, for every combination of supplied values the consumer
accepts. It proves neither the relation nor any supplied minimum: the
relation is §4.29's hand derivation, and the minima are inputs.

The prices are per-step data, as `Hyp` and `HypTrue δ H m s s'` are in
`PricedInterval.lean`: `HoleRelation` is a premise about the one puncture
step being transported, never a law quantified over every puncture.

On `k = 0` the two sides differ, and the difference is in the safe
direction. Lean collapses a `k = 0` child to the infinity ledger
(`punctureHoleLedgerK`), as `propagateGate6K` does. The consumer refuses a
finite supplied minimum on a `k = 0` child. Lean only needs to be at least as
permissive as the consumer, so it accepts more inputs and still proves the
result sound.

Supplied values are `Option (Option Nat)`: the outer `none` means not
supplied, `some none` means the supplied minimum is over an empty set
(`+∞`, the consumer's `"inf"`), and `some (some w)` is a finite minimum.
-/

namespace CodeCalculus

/-- The supplied minima of the hole-price cell, per sector. -/
structure PunctureHoleHyp where
  avoidX : Option (Option Nat) := none
  holeX : Option (Option Nat) := none
  avoidZ : Option (Option Nat) := none
  holeZ : Option (Option Nat) := none

/-- One sector of the cell (§4.29): both minima give the point
    `min(w_avoid, w_hole)`; the hole price alone gives
    `[min(L, w_hole), w_hole]`; the avoidance minimum alone gives
    `[0, w_avoid]`; neither gives the unpriced reset. -/
def holeSector (I : Interval) (avoid hole : Option (Option Nat)) : Interval :=
  match avoid, hole with
  | some a, some h => Interval.mk (minOpt a h) (minOpt a h)
  | none, some h => Interval.mk (minOpt I.lower h) h
  | some a, none => Interval.mk (some 0) a
  | none, none => Interval.mk (some 0) none

/-- The cell's ledger: each sector by `holeSector`, and the full distance as
    the minimum of the two sector intervals. -/
def punctureHoleLedger (P : PunctureHoleHyp) (L : DistanceLedger) : DistanceLedger :=
  { full := minInterval (holeSector L.x P.avoidX P.holeX) (holeSector L.z P.avoidZ P.holeZ)
  , x := holeSector L.x P.avoidX P.holeX
  , z := holeSector L.z P.avoidZ P.holeZ }

/-- The cell's hypothesis in one sector, with parent distance `d` and child
    distance `d'`: there are minima `wa` and `wh` with `d' = min(wa, wh)` and
    `d ≤ wa` (a parent logical avoiding `q` is a parent logical), and every
    supplied value is the corresponding minimum. -/
def HoleRelation (d d' : Option Nat) (avoid hole : Option (Option Nat)) : Prop :=
  ∃ wa wh : Option Nat, d' = minOpt wa wh ∧ leOpt d wa ∧
    (∀ a, avoid = some a → a = wa) ∧ (∀ h, hole = some h → h = wh)

/-- One sector of the cell is sound under its hypothesis. -/
theorem holeSector_sound {I : Interval} {d d' : Option Nat} {avoid hole : Option (Option Nat)}
    (hI : I.contains d) (hrel : HoleRelation d d' avoid hole) :
    (holeSector I avoid hole).contains d' := by
  obtain ⟨wa, wh, hd', hda, hav, hho⟩ := hrel
  subst hd'
  cases avoid with
  | none =>
      cases hole with
      | none => exact ⟨some_zero_leOpt _, leOpt_none _⟩
      | some h =>
          rw [hho h rfl]
          refine ⟨minOpt_monotone (leOpt_trans hI.1 hda) (leOpt_refl wh), minOpt_le_right _ _⟩
  | some a =>
      cases hole with
      | none =>
          rw [hav a rfl]
          exact ⟨some_zero_leOpt _, minOpt_le_left _ _⟩
      | some h =>
          rw [hav a rfl, hho h rfl]
          exact ⟨leOpt_refl _, leOpt_refl _⟩

/-- The hole-price cell is sound, conditional on its hypothesis in each
    sector: if the parent ledger is sound and each sector satisfies
    `HoleRelation`, then `punctureHoleLedger` is sound for the child. -/
theorem puncture_hole_price_sound (δ : CodeState → ExactDist)
    (hmin : ∀ s, (δ s).full = minOpt (δ s).x (δ s).z) {s s' : CodeState}
    (P : PunctureHoleHyp)
    (hX : HoleRelation (δ s).x (δ s').x P.avoidX P.holeX)
    (hZ : HoleRelation (δ s).z (δ s').z P.avoidZ P.holeZ)
    (L : DistanceLedger) (hL : LedgerSound (δ s) L) :
    LedgerSound (δ s') (punctureHoleLedger P L) := by
  have hx := holeSector_sound hL.2.1 hX
  have hz := holeSector_sound hL.2.2 hZ
  refine ⟨?_, hx, hz⟩
  rw [hmin s']
  exact minInterval_contains hx hz

/-- The cell with the `k = 0` collapse of `propagateGate6K`. -/
def punctureHoleLedgerK (s' : CodeState) (P : PunctureHoleHyp) (L : DistanceLedger) :
    DistanceLedger :=
  if stateK s' = 0 then infinityLedger else punctureHoleLedger P L

/-- The cell as a step transformer for `E-PUNCTURE`, in the shape of
    `gate6_interval_soundness`: the full-distance identity and the `k = 0`
    reading on well-formed states are laws about `δ`, and the cell's
    hypothesis `HoleRelation` is taken for the given step only. -/
theorem puncture_hole_price_interval_soundness (δ : CodeState → ExactDist)
    (hmin : ∀ s, (δ s).full = minOpt (δ s).x (δ s).z)
    (hk0 : ∀ s, EncodingWellFormed s → stateK s = 0 →
      (δ s).full = none ∧ (δ s).x = none ∧ (δ s).z = none)
    (P : PunctureHoleHyp) :
    ∀ (L : DistanceLedger) (q : Nat) (s s' : CodeState),
      EncodingWellFormed s →
      Eval (Command.puncture q) s s' →
      HoleRelation (δ s).x (δ s').x P.avoidX P.holeX →
      HoleRelation (δ s).z (δ s').z P.avoidZ P.holeZ →
      LedgerSound (δ s) L →
      LedgerSound (δ s') (punctureHoleLedgerK s' P L) := by
  intro L q s s' hwf hEval hX hZ hL
  have hwf' : EncodingWellFormed s' := wf_of_eval_all hEval hwf
  unfold punctureHoleLedgerK
  by_cases hk : stateK s' = 0
  · rw [if_pos hk]
    obtain ⟨hf, hx, hz⟩ := hk0 s' hwf' hk
    unfold LedgerSound Interval.contains
    rw [hf, hx, hz]
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · rw [if_neg hk]
    exact puncture_hole_price_sound δ hmin P hX hZ L hL

/-- `puncture_hole_price_interval_soundness` for the exact distance: the
    full-distance identity and the `k = 0` reading are theorems
    (`exactDist_full`, `exactDist_k0`), so the cell's per-step hypothesis
    `HoleRelation` is the only premise left. -/
theorem puncture_hole_price_interval_soundness_exact (P : PunctureHoleHyp) :
    ∀ (L : DistanceLedger) (q : Nat) (s s' : CodeState),
      EncodingWellFormed s →
      Eval (Command.puncture q) s s' →
      HoleRelation (exactDist s).x (exactDist s').x P.avoidX P.holeX →
      HoleRelation (exactDist s).z (exactDist s').z P.avoidZ P.holeZ →
      LedgerSound (exactDist s) L →
      LedgerSound (exactDist s') (punctureHoleLedgerK s' P L) :=
  puncture_hole_price_interval_soundness exactDist exactDist_full exactDist_k0 P

/-- The cell refines the unpriced reset of `E-PUNCTURE`. -/
theorem punctureHoleLedger_refines_reset (P : PunctureHoleHyp) (L : DistanceLedger) :
    (punctureHoleLedger P L).refines resetLedger :=
  refines_resetLedger _

end CodeCalculus
