import CodeCalculus.PricedInterval

/-!
# The `L-MAPPING-CONE` conditional distance cell (§4.41)

`spec/OPERATIONAL_SEMANTICS.md` §4.41 derives, by hand,
`d_Z(C(f)) = min(D_B, D_A)` for the mapping cone, where `D_B` and `D_A` are
the minimum weights of the two kinds of nonzero class, and records the cell
that follows from it: a consumer that supplies sourced lower bounds
`ℓ_B ≤ D_B` and `ℓ_A ≤ D_A` obtains the lower endpoint `min(ℓ_B, ℓ_A)`, and
`ℓ_B` alone when `f̄₀` is injective (no class of the second kind, so
`D_A = +∞`). Upper endpoints come from validated witnesses. The other sector
is the same statement for the transposed input.

This module states the cell in the shape of the five constructor cells of
`PricedInterval.lean` (`JUDGMENT_LAYER.md` §2g.1): the ledger
`coneConditionalLedger`, and its soundness `coneConditionalLedger_sound`.
As for those cells, the distance relation of the hand derivation enters as
the hypothesis `hcell : min(D_B, D_A) ≤ d_Z`; the consumer checks the shape
of the supplied bounds, not their truth (`OBL-PRICED-INPUT-SEMANTICS`). The
module does not mechanize `d_Z = min(D_B, D_A)` itself, and no claim status
moves with it.

No `sorry`; the module adds no dependency on `Classical.choice`.
-/

namespace CodeCalculus

/-- `L-MAPPING-CONE` conditional distance cell (§4.41): the `Z` lower endpoint
    is `min(ℓ_B, ℓ_A)` from supplied sourced bounds, the `X` lower endpoint is
    a supplied bound for the transposed input, and the upper endpoints come
    from validated witnesses. -/
def coneConditionalLedger (lB lA lX uX uZ : Option Nat) : DistanceLedger :=
  constructedLedger lX (minOpt lB lA) uX uZ

/-- With `f̄₀` injective there is no class of the second kind, so no bound
    `ℓ_A` is supplied (`none`, read as `+∞`), and the `Z` lower endpoint is
    `ℓ_B` alone. -/
theorem coneConditionalLedger_injective (lB lX uX uZ : Option Nat) :
    coneConditionalLedger lB none lX uX uZ = constructedLedger lX lB uX uZ := by
  unfold coneConditionalLedger
  cases lB <;> rfl

/-- Soundness of the cone cell: sourced bounds below `D_B`, `D_A` and the
    transposed `X` quantity, the §4.41 relations as hypotheses, and validated
    witness weights above the sector distances give a sound ledger. -/
theorem coneConditionalLedger_sound (δ : ExactDist)
    (hmin : δ.full = minOpt δ.x δ.z)
    {DB DA DX lB lA lX uX uZ : Option Nat}
    (hB : leOpt lB DB) (hA : leOpt lA DA) (hX : leOpt lX DX)
    (hcellZ : leOpt (minOpt DB DA) δ.z) (hcellX : leOpt DX δ.x)
    (huX : leOpt δ.x uX) (huZ : leOpt δ.z uZ) :
    LedgerSound δ (coneConditionalLedger lB lA lX uX uZ) :=
  constructedLedger_sound δ hmin
    (leOpt_trans hX hcellX) huX
    (leOpt_trans (minOpt_monotone hB hA) hcellZ) huZ

/-- The injective case: with `D_A = +∞` the cell needs only `ℓ_B ≤ D_B` and
    `D_B ≤ d_Z`. -/
theorem coneConditionalLedger_injective_sound (δ : ExactDist)
    (hmin : δ.full = minOpt δ.x δ.z)
    {DB DX lB lX uX uZ : Option Nat}
    (hB : leOpt lB DB) (hX : leOpt lX DX)
    (hcellZ : leOpt DB δ.z) (hcellX : leOpt DX δ.x)
    (huX : leOpt δ.x uX) (huZ : leOpt δ.z uZ) :
    LedgerSound δ (coneConditionalLedger lB none lX uX uZ) := by
  rw [coneConditionalLedger_injective]
  exact constructedLedger_sound δ hmin (leOpt_trans hX hcellX) huX (leOpt_trans hB hcellZ) huZ

end CodeCalculus
