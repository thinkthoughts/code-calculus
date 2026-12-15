import CodeCalculus.Gate6Exact

/-! # Attainment of the `E-GLUE` lower endpoints

`spec/OPERATIONAL_SEMANTICS.md` §4.63 (2026-12-09) gives, for each endpoint of
the kernel and Gate 6 distance cells, a family of parents whose child distance
is that endpoint, where one exists. This module mechanizes one instance over
the exact distance (`exactDist`, `Gate6Soundness.lean`).

Seed each factor ledger with the point interval at that factor's exact
distance. The lower endpoints of `glueLedger` are then the exact distances of
the glue with the empty seam list, which `EvalExpr.glue` admits for every pair
of well-formed factors on disjoint namespaces and used sets. The hand family
of §4.63 uses one seam check instead of none, and this module does not cover
it.

Second pass (2026-12-10, `spec/OPERATIONAL_SEMANTICS.md` §4.68).
`pointLedger_refines_of_sound` holds by the definition of `LedgerSound`: a
ledger sound for the child's exact distance contains it, so the point ledger
at that distance refines it. It is the definitional reading of "no sound rule
is tighter" at a realized input, not a separate result. The attainment
theorems after it show that the `C-SKIP`,
`C-DIRECT-SUM`, `P-REBASE`, and global `E-LOCAL-HADAMARD` transformers map the
point ledgers at the parents' exact distances to the point ledger at the
child's exact distance, so every endpoint they emit at such an input is
attained. Point inputs are a subset of the inputs §4.63 treats; the interval
inputs are hand-derived only. -/

namespace CodeCalculus

/-- The ledger whose every interval is the point at the given exact distance. -/
def pointLedger (δ : ExactDist) : DistanceLedger :=
  { full := Interval.mk δ.full δ.full
  , x := Interval.mk δ.x δ.x
  , z := Interval.mk δ.z δ.z }

/-- A point ledger is sound for its own exact distance. -/
theorem pointLedger_sound (δ : ExactDist) : LedgerSound δ (pointLedger δ) :=
  ⟨⟨leOpt_refl _, leOpt_refl _⟩, ⟨leOpt_refl _, leOpt_refl _⟩,
    ⟨leOpt_refl _, leOpt_refl _⟩⟩

/-- With no seam checks the glued state is the direct sum. -/
theorem glueState_nil (a b : CodeState) : glueState a b [] = directSumState a b := by
  simp only [glueState, directSumState, List.length_nil, mintFresh, List.zip_nil_left, List.map_nil,
    List.append_nil]

/-- The glue with the empty seam list evaluates for every pair of factors on
    disjoint namespaces and used sets: the empty seam list meets the seam
    conditions vacuously. The well-formedness hypotheses are kept so the
    statement is unchanged for its callers. -/
theorem evalExpr_glue_nil {a b : CodeState}
    (_hwfA : EncodingWellFormed a) (_hwfB : EncodingWellFormed b)
    (hQ : DisjointList a.Q b.Q) (hU : DisjointList a.used b.used) :
    EvalExpr (StateExpr.glue (StateExpr.base a) (StateExpr.base b) [])
      (glueState a b []) := by
  have hcap : MintsWithinCapacity (a.used ++ b.used) ([] : List (Sector × List Nat)).length := by
    intro id hid
    cases hid
  exact EvalExpr.glue hQ hU trivial hcap (EvalExpr.base a) (EvalExpr.base b)

/-- Attainment of the `E-GLUE` lower endpoints: from point ledgers at the two
    factors' exact distances, every lower endpoint `glueLedger` emits is the
    exact distance of the glued child with no seam check, in each sector and
    for the full distance. -/
theorem glueLedger_lower_attained {a b : CodeState}
    (hwfA : EncodingWellFormed a) (hwfB : EncodingWellFormed b)
    (hQ : DisjointList a.Q b.Q) (hU : DisjointList a.used b.used) :
    EvalExpr (StateExpr.glue (StateExpr.base a) (StateExpr.base b) [])
        (glueState a b []) ∧
      (glueLedger (pointLedger (exactDist a)) (pointLedger (exactDist b))).full.lower =
        (exactDist (glueState a b [])).full ∧
      (glueLedger (pointLedger (exactDist a)) (pointLedger (exactDist b))).x.lower =
        (exactDist (glueState a b [])).x ∧
      (glueLedger (pointLedger (exactDist a)) (pointLedger (exactDist b))).z.lower =
        (exactDist (glueState a b [])).z := by
  refine ⟨evalExpr_glue_nil hwfA hwfB hQ hU, ?_⟩
  rw [glueState_nil, exactDist_directSumState (DirectSumCtx.ofWellFormed hQ hwfA hwfB)]
  exact ⟨rfl, rfl, rfl⟩

/-! ## Optimality at a realized input, and the exact transformers -/

/-- A ledger sound for an exact distance is refined by the point ledger at that
    distance: no sound ledger is tighter than the attained point. -/
theorem pointLedger_refines_of_sound {δ : ExactDist} {L : DistanceLedger}
    (h : LedgerSound δ L) : (pointLedger δ).refines L :=
  ⟨⟨h.1.1, h.1.2⟩, ⟨h.2.1.1, h.2.1.2⟩, ⟨h.2.2.1, h.2.2.2⟩⟩

/-- `C-SKIP`: the point ledger at the parent's exact distance is the point
    ledger at the child's. -/
theorem skipLedger_attained {s s' : CodeState} (h : Eval Command.skip s s') :
    skipLedger (pointLedger (exactDist s)) = pointLedger (exactDist s') := by
  cases h
  rfl

/-- `C-DIRECT-SUM`: from point ledgers at the two summands' exact distances,
    `directSumLedger` emits the point ledger at the sum's exact distance, so
    every endpoint it emits is attained. -/
theorem directSumLedger_attained {a b : CodeState}
    (hwfA : EncodingWellFormed a) (hwfB : EncodingWellFormed b)
    (hQ : DisjointList a.Q b.Q) :
    directSumLedger (pointLedger (exactDist a)) (pointLedger (exactDist b)) =
      pointLedger (exactDist (directSumState a b)) := by
  rw [exactDist_directSumState (DirectSumCtx.ofWellFormed hQ hwfA hwfB)]
  rfl

/-- `P-REBASE`: the transformer is the identity, and the child's exact
    distance is the parent's, so the point ledger is carried to the point
    ledger at the child. -/
theorem rebaseLedger_attained {σ : Sector} {M : List (List Nat)} {s s' : CodeState}
    (hQ : s.Q.Nodup) (h : Eval (Command.rebase σ M) s s') :
    pointLedger (exactDist s) = pointLedger (exactDist s') := by
  cases h with
  | rebase _ hok hs' _ =>
      subst hs'
      rw [exactDist_rebaseState s σ M hQ hok]

/-- The global `E-LOCAL-HADAMARD` cell: `hadamardLedger` maps the point
    ledger at the parent's exact distance to the point ledger at the child's.
    The Lean update `hadamardState s T` is the global sector swap for every
    nonempty `T`, so the theorem holds for every nonempty `T`, but it is a
    statement about the global swap only. The split-subset cell of §4.27(b)
    (`splitHadamardState`) is not covered here and is hand-derived only
    (§4.63, Proposition 15). -/
theorem hadamardLedger_attained (s : CodeState) {T : List Nat} (hT : T ≠ []) :
    hadamardLedger (pointLedger (exactDist s)) =
      pointLedger (exactDist (hadamardState s T)) := by
  have hx : (exactDist (hadamardState s T)).x = (exactDist s).z :=
    exactDistOpt_congr (by cases T with
      | nil => exact absurd rfl hT
      | cons _ _ => rfl) (exactDistance_hadamardState s hT Sector.X)
  have hz : (exactDist (hadamardState s T)).z = (exactDist s).x :=
    exactDistOpt_congr (by cases T with
      | nil => exact absurd rfl hT
      | cons _ _ => rfl) (exactDistance_hadamardState s hT Sector.Z)
  have hf : (exactDist (hadamardState s T)).full = (exactDist s).full := by
    rw [exactDist_full, exactDist_full, hx, hz, minOpt_comm]
  unfold hadamardLedger pointLedger
  rw [hx, hz, hf]

end CodeCalculus
