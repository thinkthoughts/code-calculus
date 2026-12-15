import CodeCalculus.GenCover

/-!
# The `decouple` source premise, reduced to a step predicate

`CodeCalculus/GenCover.lean` decides `gen` derivability on every chain given a
decision for `DecoupleSrc s t c`: some `E-DECOUPLE` step, with parameters `L`
(torus periods), `q` (sites per cell), `A` (ancilla sectors), `gates`, `TX`, and
`TZ` (certificate matrices), relates `s` to `t`, and the claim `c` is a row of
the state it produces. This module removes the claim from that hypothesis.

* `eval_decouple_state` (`CodeCalculus/GenCover.lean`): an `E-DECOUPLE` step
  from `s` produces `decoupleState s L q A gates`, so its child is determined
  by `s` and the parameters.
* `DecoupleStep s t`: some `E-DECOUPLE` step relates `s` to `t`.
* `decoupleSrc_iff`: `DecoupleSrc s t c` holds if and only if `DecoupleStep s t`
  holds and `c` is the claim of a row displayed by `t`.
* `decGenStep`: on every chain, `Derives dM cs (Ann.gen j r σ S)` is decidable
  given a decision for `DecoupleStep`, a predicate on two states.

`DecoupleStep` itself is decided in `CodeCalculus/DecoupleDecision.lean`
(`decDecoupleStep`), which reduces its periods, gates, and certificates to
finite candidate lists; `decGen` there applies `decGenStep` with that instance,
so the `gen` sentences are decidable on every chain with no hypothesis.

No `sorry`; the module depends only on `propext` and `Quot.sound`.
-/

namespace CodeCalculus.DecoupleStepReduction

open CodeCalculus.GenDecision CodeCalculus.GenStepRecognition CodeCalculus.GenCover

/-- Some `E-DECOUPLE` step relates `s` to `t`. -/
def DecoupleStep (s t : CodeState) : Prop :=
  ∃ (L : List Nat) (q : Nat) (A : List Sector) (gates : List TorusGate)
    (TX TZ : List (List (List (List Nat)))),
    Eval (Command.decouple L q A gates TX TZ) s t

/-- The claim of some row displayed by `t`. -/
def RowClaim (t : CodeState) (c : Claim) : Prop :=
  ∃ row ∈ t.rows, c = (row.id, row.sector, row.support)

instance decRowClaim (t : CodeState) (c : Claim) : Decidable (RowClaim t c) := by
  unfold RowClaim; infer_instance

theorem decoupleSrc_iff {s t : CodeState} {c : Claim} :
    DecoupleSrc s t c ↔ DecoupleStep s t ∧ RowClaim t c := by
  constructor
  · rintro ⟨L, q, A, gates, TX, TZ, row, hs, hrow, hc⟩
    refine ⟨⟨L, q, A, gates, TX, TZ, hs⟩, row, ?_, hc⟩
    rw [eval_decouple_state hs]
    exact hrow
  · rintro ⟨⟨L, q, A, gates, TX, TZ, hs⟩, row, hrow, hc⟩
    refine ⟨L, q, A, gates, TX, TZ, row, hs, ?_, hc⟩
    rw [← eval_decouple_state hs]
    exact hrow

section
variable [∀ s t, Decidable (DecoupleStep s t)]

instance decDecoupleSrc (s t : CodeState) (c : Claim) : Decidable (DecoupleSrc s t c) :=
  decidable_of_iff _ decoupleSrc_iff.symm

/-- On every chain, `gen` derivability is decidable, given a decision for the
    `E-DECOUPLE` step predicate. -/
def decGenStep {dM : Field → CodeState → Nat} (cs : List CodeState)
    (j r : Nat) (σ : Sector) (S : List Nat) : Decidable (Derives dM cs (Ann.gen j r σ S)) :=
  decGenAll cs j r σ S

end

end CodeCalculus.DecoupleStepReduction
