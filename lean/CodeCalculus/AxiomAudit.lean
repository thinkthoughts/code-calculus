import Lean
import CodeCalculus.ChoiceFree
import CodeCalculus.State
import CodeCalculus.Invariants
import CodeCalculus.Term
import CodeCalculus.Eval
import CodeCalculus.RebaseRank
import CodeCalculus.MaskRank
import CodeCalculus.MixSupport
import CodeCalculus.RebaseRankSector
import CodeCalculus.Judgment
import CodeCalculus.Property
import CodeCalculus.Interval
import CodeCalculus.Refinement
import CodeCalculus.PricedInterval
import CodeCalculus.WellFormedness
import CodeCalculus.RanksFit
import CodeCalculus.GraftWellFormedness
import CodeCalculus.RebaseWellFormedness
import CodeCalculus.Soundness
import CodeCalculus.Transport
import CodeCalculus.SeamChains
import CodeCalculus.ExactDistance
import CodeCalculus.TermSoundness
import CodeCalculus.Gate6Soundness
import CodeCalculus.SplitHadamard
import CodeCalculus.ExactPeel
import CodeCalculus.CnotWellFormedness
import CodeCalculus.Gate6WellFormedness
import CodeCalculus.SplitHadamardWellFormedness
import CodeCalculus.ExtendWellFormedness
import CodeCalculus.GateRealization
import CodeCalculus.GateFrames
import CodeCalculus.GateFrameGroup
import CodeCalculus.PauliModel
import CodeCalculus.PauliModelConverse
import CodeCalculus.GateDirectSum
import CodeCalculus.GateWeightFloor
import CodeCalculus.ExactDirectSum
import CodeCalculus.ExactPermute
import CodeCalculus.ExactGraft
import CodeCalculus.DualityAdjunction
import CodeCalculus.ExactGlue
import CodeCalculus.ExactGluePairs
import CodeCalculus.ExactGlueDistance
import CodeCalculus.ExactGlueSurvival
import CodeCalculus.ExpandedSoundness
import CodeCalculus.ColumnCnot
import CodeCalculus.Relabel
import CodeCalculus.RelabelGraft
import CodeCalculus.RelabelLedger
import CodeCalculus.PunctureHolePrice
import CodeCalculus.ExtendDistanceLoss
import CodeCalculus.DerivesTranslation
import CodeCalculus.Reachability
import CodeCalculus.FamilyPaths
import CodeCalculus.HgpNonReachability
import CodeCalculus.FamilyTransitions
import CodeCalculus.XOnlyPaths
import CodeCalculus.HgpSectorsTogether
import CodeCalculus.BalancedDescent
import CodeCalculus.DescentReduction
import CodeCalculus.RelativeCompleteness
import CodeCalculus.RelativeCompletenessFull
import CodeCalculus.ExactReachability
import CodeCalculus.ConstrainedReachability
import CodeCalculus.ConstrainedDetour
import CodeCalculus.ConstrainedExchange
import CodeCalculus.DerivabilityFragment
import CodeCalculus.DerivabilityMeet
import CodeCalculus.DerivesDecision
import CodeCalculus.GenDecision
import CodeCalculus.StepRecognition
import CodeCalculus.GenStepRecognition
import CodeCalculus.MixedPolarity
import CodeCalculus.CommandEquivalence
import CodeCalculus.KernelPermutation
import CodeCalculus.DeleteQuotient
import CodeCalculus.EquivalenceLaws
import CodeCalculus.KernelDecision
import CodeCalculus.KernelEquivCore
import CodeCalculus.KernelEquivMerge
import CodeCalculus.KernelEquivCompress
import CodeCalculus.KernelEquivIds
import CodeCalculus.KernelEquivDecision
import CodeCalculus.KernelAxiomatization
import CodeCalculus.KernelSwapFamily
import CodeCalculus.KernelBoundedLaws
import CodeCalculus.KernelSchemata
import CodeCalculus.KernelParityFamily
import CodeCalculus.WfDecision
import CodeCalculus.GenCover
import CodeCalculus.DecoupleStep
import CodeCalculus.Locality
import CodeCalculus.Tanner
import CodeCalculus.Gate6Locality
import CodeCalculus.DecoupleDecision
import CodeCalculus.StabilizerSort
import CodeCalculus.StabilizerSigns
import CodeCalculus.SymplecticHalving
import CodeCalculus.StabilizerKernel
import CodeCalculus.StabilizerEmbedding
import CodeCalculus.SymplecticIntervals
import CodeCalculus.StabilizerCells
import CodeCalculus.StabilizerAudit
import CodeCalculus.StabilizerPauliBridge
import CodeCalculus.DecoupleWindow
import CodeCalculus.LogicalWitness
import CodeCalculus.WitnessFields
import CodeCalculus.FuturePiFields
import CodeCalculus.AdmissibleSeamFamily
import CodeCalculus.Gate6Exact
import CodeCalculus.PricedExact
import CodeCalculus.GlueExtraction
import CodeCalculus.GlueWellFormedness
import CodeCalculus.EvalWellFormedness
import CodeCalculus.CarryAttainment
import CodeCalculus.CarryTightenings
import CodeCalculus.CarryWitnessPairs
import CodeCalculus.CertificateChecker
import CodeCalculus.CertificateInstances
import CodeCalculus.Ingestion
import CodeCalculus.IngestedInstances
import CodeCalculus.Constructors
import CodeCalculus.CayleyGroups
import CodeCalculus.CayleyTables
import CodeCalculus.CosetGroups
import CodeCalculus.ConstructorWellFormedness
import CodeCalculus.ConstructorOrthogonality
import CodeCalculus.ConstructorAssembly
import CodeCalculus.MonomialCode
import CodeCalculus.BruhatCode
import CodeCalculus.BruhatLocal
import CodeCalculus.BruhatFast
import CodeCalculus.BruhatFastClass
import CodeCalculus.BruhatRelabel
import CodeCalculus.BootstrapCode
import CodeCalculus.ConstructorOverlap
import CodeCalculus.CosetLift
import CodeCalculus.ConstructorRank
import CodeCalculus.ConstructorRankTyped
import CodeCalculus.ConcatRetention
import CodeCalculus.RankNullity
import CodeCalculus.TensorRank
import CodeCalculus.HgpRank
import CodeCalculus.MaskBlocks
import CodeCalculus.ProductRank
import CodeCalculus.ClosedK
import CodeCalculus.BalancedOverlap
import CodeCalculus.ConstructorRankNatural
import CodeCalculus.SplitCommand
import CodeCalculus.ConstructorInstances
import CodeCalculus.KernelObligations
import CodeCalculus.Fixtures
import CodeCalculus.FixtureReplay
import CodeCalculus.WellFormedBool
import CodeCalculus.FixtureEvalReplay
import CodeCalculus.TannerMoves
import CodeCalculus.ConstructorProperties
import CodeCalculus.ConeDistanceCell
import CodeCalculus.PeelUnit
import CodeCalculus.QuotientCommute

/-! # Axiom audit

Checks, at build time, the trust basis that `lean/README.md` records:

* `Classical.choice` is confined to the noncomputable denotation. Every
  constant of a `CodeCalculus` module whose axioms include `Classical.choice`
  is `denoteExpr`, `denote`, one of their generated auxiliaries, or a theorem
  whose statement mentions one of them.
* No constant depends on `sorryAx`.
* No constant depends on an axiom other than `propext`, `Quot.sound`, and
  `Classical.choice`. In particular no `native_decide` axiom is accepted.

A violation is an elaboration error, so `lake build` fails. The summary line
the command logs counts the constants that depend on no axiom, on `propext`,
and on `Quot.sound`, and names the constants that depend on
`Classical.choice`, so a reader can see the confinement set without running
`#print axioms`. -/

open Lean Elab Command

namespace CodeCalculus.AxiomAudit

/-- The constants allowed to depend on `Classical.choice`: the two denotation
    functions, their generated auxiliaries, and the theorems stated about them. -/
def isDenotation (env : Environment) (n : Name) : Bool :=
  let roots : List Name := [``CodeCalculus.denoteExpr, ``CodeCalculus.denote]
  roots.any (fun r => r.isPrefixOf n) ||
    match env.find? n with
    | some ci => (ci.type.getUsedConstants).any (fun c => roots.contains c)
    | none => false

def isStandard (a : Name) : Bool :=
  a == ``propext || a == ``Quot.sound || a == ``Classical.choice

elab "#audit_trust_basis" : command => do
  let env ← getEnv
  let mut choiceUsers : Array Name := #[]
  let mut unconfined : Array Name := #[]
  let mut sorried : Array Name := #[]
  let mut nonstandard : Array (Name × Name) := #[]
  let mut total : Nat := 0
  let mut propextUsers : Nat := 0
  let mut quotUsers : Nat := 0
  let mut axiomFree : Nat := 0
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless (`CodeCalculus).isPrefixOf modName || (`CodeCalculus).isPrefixOf n do continue
    total := total + 1
    let axs ← collectAxioms n
    if axs.isEmpty then axiomFree := axiomFree + 1
    if axs.contains ``propext then propextUsers := propextUsers + 1
    if axs.contains ``Quot.sound then quotUsers := quotUsers + 1
    for a in axs do
      if a == ``Classical.choice then
        choiceUsers := choiceUsers.push n
        unless isDenotation env n do unconfined := unconfined.push n
      else if a == ``sorryAx then
        sorried := sorried.push n
      else if isStandard a then
        pure ()
      else
        nonstandard := nonstandard.push (n, a)
  let sortNames (xs : Array Name) : Array Name :=
    xs.qsort (fun a b => a.toString < b.toString)
  logInfo m!"trust basis: {total} constants in CodeCalculus modules; \
    {axiomFree} depend on no axioms, {propextUsers} on propext, {quotUsers} on Quot.sound; \
    {choiceUsers.size} depend on Classical.choice: {sortNames choiceUsers}"
  unless unconfined.isEmpty do
    throwError "Classical.choice is not confined to the denotation: {sortNames unconfined}"
  unless sorried.isEmpty do
    throwError "sorryAx in: {sortNames sorried}"
  unless nonstandard.isEmpty do
    throwError "unexpected axioms: {nonstandard}"

end CodeCalculus.AxiomAudit

#audit_trust_basis
