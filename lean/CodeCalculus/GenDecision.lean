import CodeCalculus.ExactDistance
import CodeCalculus.EvalWellFormedness

/-!
# Deciding the generator-referencing sentences of `Derives`

`Derives` (`CodeCalculus/Soundness.lean`) concludes `Ann.gen i r σ S` (at chain
position `i` the identifier `r` names a displayed generator of sector `σ` with
support `S`) only by its `gen*` rules. Each of them is either a **source**,
concluding a claim at a position from premises about the chain, or a
**transport**, carrying one claim from position `i` to position `i + 1`. No
order rule concludes a `gen` sentence and no `gen` rule reads one other than
its single transport premise. This module uses that shape.

* `GSrc cs j c` restates the seven source rules, and `GTr cs i c c'` the
  twelve transport rules without their `Derives` premise. `GenR` is their
  closure, and `derives_gen_iff` proves `Derives dM cs (Ann.gen j r σ S) ↔
  GenR cs j (r, σ, S)` in both directions, so Lean checks the restatement.
  A consequence: `gen` derivability does not depend on the distance measure
  (`derives_gen_measure_irrel`).
* `reach C j` is a forward pass over a finite candidate cover `C`: position
  `0` keeps its sources, position `j + 1` keeps its sources and the transports
  of `reach C j`. For any cover (`CoverSpec`), `mem_reach` proves
  `c ∈ reach C j ↔ GenR cs j c`. So the `W13` refutation, *no derivation
  closes*, is a finite computation: `j + 1` filter passes over finite lists.
* `displayCover cs j` is the list of rows displayed at position `j`.
  `displayCover_spec`: it is a cover whenever `cs` is an evaluation chain with
  a well-formed head, by `judgment_soundness_of_head_exact`.
  `CodeCalculus/GenCover.lean` builds a cover from the rules' syntax instead,
  which is a cover on every chain.
* `decGen`: under those two chain hypotheses, and given decision procedures for
  `GSrc` and `GTr`, `Derives dM cs (Ann.gen j r σ S)` is decidable.

Deciding `GSrc` and `GTr` themselves, a question about which command relates
two consecutive states, is a hypothesis here. `CodeCalculus/GenStepRecognition.lean`
discharges it for every command except `decouple`, whose source premise stays a
hypothesis.

No `sorry`; the module depends only on `propext` and `Quot.sound`.
-/

namespace CodeCalculus.GenDecision

/-- A generator-referencing claim: identifier, sector, support. -/
abbrev Claim := Nat × Sector × List Nat

/-! ### The `gen` rules, split into sources and transports -/

/-- The source rules: the conclusion is not obtained from another `gen` claim. -/
inductive GSrc (cs : List CodeState) : Nat → Claim → Prop where
  | genMint (i : Nat) (sector : Sector) (support : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.addStab sector support) s t) :
      GSrc cs (i + 1) (canonicalMint s.used, sector, support)
  | genInput (r : Nat) (σ : Sector) (S : List Nat) (s : CodeState)
      (h0 : cs[0]? = some s)
      (hrow : ({ id := r, sector := σ, support := S } : Row) ∈ s.rows) :
      GSrc cs 0 (r, σ, S)
  | genGraftMint (i q : Nat) (sector : Sector) (ids : List Nat) (s t : CodeState) (row : Row)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.graft q sector ids) s t)
      (hrow : row ∈ graftMintedRows s q sector ids) :
      GSrc cs (i + 1) (row.id, row.sector, row.support)
  | genHadamardSplit (i : Nat) (T : List Nat) (s t : CodeState) (row : Row)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.hadamard T) s t)
      (hsplit : ProperSubset T s.Q)
      (hrow : row ∈ (splitHadamardState s T).rows) :
      GSrc cs (i + 1) (row.id, row.sector, row.support)
  | genRebaseMint (i : Nat) (sector : Sector) (matrix : List (List Nat)) (s t : CodeState)
      (row : Row)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.rebase sector matrix) s t)
      (hrow : row ∈ rebaseMintedRows s sector matrix) :
      GSrc cs (i + 1) (row.id, row.sector, row.support)
  | genExtendMint (i : Nat) (delta : List Nat) (adds : List (Sector × List Nat))
      (s t : CodeState) (row : Row)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.extend delta adds) s t)
      (hrow : row ∈ extendMintedRows s adds) :
      GSrc cs (i + 1) (row.id, row.sector, row.support)
  | genDecouple (i : Nat) (L : List Nat) (q : Nat) (A : List Sector)
      (gates : List TorusGate) (TX TZ : List (List (List (List Nat))))
      (s t : CodeState) (row : Row)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.decouple L q A gates TX TZ) s t)
      (hrow : row ∈ (decoupleState s L q A gates).rows) :
      GSrc cs (i + 1) (row.id, row.sector, row.support)

/-- The transport rules, without their `Derives` premise: at position `i`,
    the first claim is carried to the second at position `i + 1`. -/
inductive GTr (cs : List CodeState) : Nat → Claim → Claim → Prop where
  | genSkip (i r : Nat) (σ : Sector) (S : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval Command.skip s t) :
      GTr cs i (r, σ, S) (r, σ, S)
  | genDelete (i r r' : Nat) (σ : Sector) (S : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.delete r') s t) (hsurvives : r ≠ r') :
      GTr cs i (r, σ, S) (r, σ, S)
  | genAdd (i r : Nat) (σ : Sector) (S : List Nat) (sector : Sector) (support : List Nat)
      (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.addStab sector support) s t) :
      GTr cs i (r, σ, S) (r, σ, S)
  | genGraft (i r : Nat) (σ : Sector) (S : List Nat) (q : Nat) (sector : Sector)
      (ids : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.graft q sector ids) s t) (hsurvives : r ∉ ids) :
      GTr cs i (r, σ, S) (r, σ, graftSupport q sector σ S)
  | genExtend (i r : Nat) (σ : Sector) (S : List Nat) (delta : List Nat)
      (adds : List (Sector × List Nat)) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.extend delta adds) s t) :
      GTr cs i (r, σ, S) (r, σ, S)
  | genPeel (i r r_id : Nat) (σ : Sector) (S : List Nat) (q : Nat) (tau : Sector)
      (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.peel q tau r_id) s t) (hsurvives : r ≠ r_id) :
      GTr cs i (r, σ, S) (r, σ, peelSupport q S)
  | genPuncture (i r : Nat) (σ : Sector) (S : List Nat) (q : Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.puncture q) s t) (hsurvives : ¬ S.contains q) :
      GTr cs i (r, σ, S) (r, σ, S)
  | genHadamard (i r : Nat) (σ : Sector) (S : List Nat) (T : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.hadamard T) s t)
      (hglobal : T.Perm s.Q ∨ T = []) :
      GTr cs i (r, σ, S) (r, if T.isEmpty then σ else oppositeSector σ, S)
  | genRebase (i r : Nat) (σ : Sector) (S : List Nat) (sector : Sector)
      (matrix : List (List Nat)) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.rebase sector matrix) s t) (hsurvives : σ ≠ sector) :
      GTr cs i (r, σ, S) (r, σ, S)
  | genCnotSwap (i r : Nat) (σ : Sector) (S : List Nat) (U : List (List Bool))
      (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.cnotSwap U) s t) :
      GTr cs i (r, σ, S) (r, σ, cnotSwapSupport s.Q U σ S)
  | genSplit (i r : Nat) (σ : Sector) (S : List Nat) (QA R : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.split QA R) s t) (hsurvives : r ∉ R) :
      GTr cs i (r, σ, S) (r, σ, S)
  | genRelabel (i r : Nat) (σ : Sector) (S : List Nat) (sig : List (Nat × Nat))
      (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.relabel sig) s t) :
      GTr cs i (r, σ, S) (r, σ, sortNat (S.map (relabelLabel sig)))

/-- Closure of the sources under the transports. -/
inductive GenR (cs : List CodeState) : Nat → Claim → Prop where
  | src {j : Nat} {c : Claim} : GSrc cs j c → GenR cs j c
  | tr {i : Nat} {c c' : Claim} : GenR cs i c → GTr cs i c c' → GenR cs (i + 1) c'

/-! ### `Derives` on `gen` sentences is `GenR` -/

section
variable {dM : Field → CodeState → Nat} {cs : List CodeState}

/-- What `GenR` says about a sentence; `True` outside the `gen` sentences. -/
def GoodG (cs : List CodeState) : Ann → Prop
  | .gen j r σ S => GenR cs j (r, σ, S)
  | _ => True

theorem genR_of_derives {a : Ann} (h : Derives dM cs a) : GoodG cs a := by
  induction h
  case genMint i sector support s t hi hj hs =>
    exact GenR.src (GSrc.genMint i sector support s t hi hj hs)
  case genInput r σ S s h0 hrow => exact GenR.src (GSrc.genInput r σ S s h0 hrow)
  case genGraftMint i q sector ids s t row hi hj hs hrow =>
    exact GenR.src (GSrc.genGraftMint i q sector ids s t row hi hj hs hrow)
  case genHadamardSplit i T s t row hi hj hs hsplit hrow =>
    exact GenR.src (GSrc.genHadamardSplit i T s t row hi hj hs hsplit hrow)
  case genRebaseMint i sector matrix s t row hi hj hs hrow =>
    exact GenR.src (GSrc.genRebaseMint i sector matrix s t row hi hj hs hrow)
  case genExtendMint i delta adds s t row hi hj hs hrow =>
    exact GenR.src (GSrc.genExtendMint i delta adds s t row hi hj hs hrow)
  case genDecouple i L q A gates TX TZ s t row hi hj hs hrow =>
    exact GenR.src (GSrc.genDecouple i L q A gates TX TZ s t row hi hj hs hrow)
  case genSkip i r σ S s t hi hj hs _ ih =>
    exact GenR.tr ih (GTr.genSkip i r σ S s t hi hj hs)
  case genDelete i r r' σ S s t hi hj hs hv _ ih =>
    exact GenR.tr ih (GTr.genDelete i r r' σ S s t hi hj hs hv)
  case genAdd i r σ S sector support s t hi hj hs _ ih =>
    exact GenR.tr ih (GTr.genAdd i r σ S sector support s t hi hj hs)
  case genGraft i r σ S q sector ids s t hi hj hs hv _ ih =>
    exact GenR.tr ih (GTr.genGraft i r σ S q sector ids s t hi hj hs hv)
  case genExtend i r σ S delta adds s t hi hj hs _ ih =>
    exact GenR.tr ih (GTr.genExtend i r σ S delta adds s t hi hj hs)
  case genPeel i r r_id σ S q tau s t hi hj hs hv _ ih =>
    exact GenR.tr ih (GTr.genPeel i r r_id σ S q tau s t hi hj hs hv)
  case genPuncture i r σ S q s t hi hj hs hv _ ih =>
    exact GenR.tr ih (GTr.genPuncture i r σ S q s t hi hj hs hv)
  case genHadamard i r σ S T s t hi hj hs hg _ ih =>
    exact GenR.tr ih (GTr.genHadamard i r σ S T s t hi hj hs hg)
  case genRebase i r σ S sector matrix s t hi hj hs hv _ ih =>
    exact GenR.tr ih (GTr.genRebase i r σ S sector matrix s t hi hj hs hv)
  case genCnotSwap i r σ S U s t hi hj hs _ ih =>
    exact GenR.tr ih (GTr.genCnotSwap i r σ S U s t hi hj hs)
  case genSplit i r σ S QA R s t hi hj hs hv _ ih =>
    exact GenR.tr ih (GTr.genSplit i r σ S QA R s t hi hj hs hv)
  case genRelabel i r σ S sig s t hi hj hs _ ih =>
    exact GenR.tr ih (GTr.genRelabel i r σ S sig s t hi hj hs)
  all_goals trivial

theorem derives_of_genR {j : Nat} {c : Claim} (h : GenR cs j c) :
    Derives dM cs (Ann.gen j c.1 c.2.1 c.2.2) := by
  induction h with
  | src h =>
    cases h with
    | genMint i sector support s t hi hj hs => exact Derives.genMint i sector support s t hi hj hs
    | genInput r σ S s h0 hrow => exact Derives.genInput r σ S s h0 hrow
    | genGraftMint i q sector ids s t row hi hj hs hrow =>
      exact Derives.genGraftMint i q sector ids s t row hi hj hs hrow
    | genHadamardSplit i T s t row hi hj hs hsplit hrow =>
      exact Derives.genHadamardSplit i T s t row hi hj hs hsplit hrow
    | genRebaseMint i sector matrix s t row hi hj hs hrow =>
      exact Derives.genRebaseMint i sector matrix s t row hi hj hs hrow
    | genExtendMint i delta adds s t row hi hj hs hrow =>
      exact Derives.genExtendMint i delta adds s t row hi hj hs hrow
    | genDecouple i L q A gates TX TZ s t row hi hj hs hrow =>
      exact Derives.genDecouple i L q A gates TX TZ s t row hi hj hs hrow
  | @tr i _ _ _ h ih =>
    cases h with
    | genSkip r σ S s t hi hj hs => exact Derives.genSkip i r σ S s t hi hj hs ih
    | genDelete r r' σ S s t hi hj hs hv => exact Derives.genDelete i r r' σ S s t hi hj hs hv ih
    | genAdd r σ S sector support s t hi hj hs =>
      exact Derives.genAdd i r σ S sector support s t hi hj hs ih
    | genGraft r σ S q sector ids s t hi hj hs hv =>
      exact Derives.genGraft i r σ S q sector ids s t hi hj hs hv ih
    | genExtend r σ S delta adds s t hi hj hs =>
      exact Derives.genExtend i r σ S delta adds s t hi hj hs ih
    | genPeel r r_id σ S q tau s t hi hj hs hv =>
      exact Derives.genPeel i r r_id σ S q tau s t hi hj hs hv ih
    | genPuncture r σ S q s t hi hj hs hv => exact Derives.genPuncture i r σ S q s t hi hj hs hv ih
    | genHadamard r σ S T s t hi hj hs hg => exact Derives.genHadamard i r σ S T s t hi hj hs hg ih
    | genRebase r σ S sector matrix s t hi hj hs hv =>
      exact Derives.genRebase i r σ S sector matrix s t hi hj hs hv ih
    | genCnotSwap r σ S U s t hi hj hs => exact Derives.genCnotSwap i r σ S U s t hi hj hs ih
    | genSplit r σ S QA R s t hi hj hs hv => exact Derives.genSplit i r σ S QA R s t hi hj hs hv ih
    | genRelabel r σ S sig s t hi hj hs => exact Derives.genRelabel i r σ S sig s t hi hj hs ih

theorem derives_gen_iff (j r : Nat) (σ : Sector) (S : List Nat) :
    Derives dM cs (Ann.gen j r σ S) ↔ GenR cs j (r, σ, S) :=
  ⟨fun h => genR_of_derives h, fun h => derives_of_genR h⟩

end

/-- `gen` derivability does not read the distance measure. -/
theorem derives_gen_measure_irrel {dM dM' : Field → CodeState → Nat} {cs : List CodeState}
    (j r : Nat) (σ : Sector) (S : List Nat) :
    Derives dM cs (Ann.gen j r σ S) ↔ Derives dM' cs (Ann.gen j r σ S) :=
  (derives_gen_iff j r σ S).trans (derives_gen_iff j r σ S).symm

/-! ### Inversion of `GenR` by position -/

section
variable {cs : List CodeState}

theorem genR_zero {c : Claim} : GenR cs 0 c ↔ GSrc cs 0 c :=
  ⟨fun h => by cases h with | src h => exact h, GenR.src⟩

theorem genR_succ {j : Nat} {c : Claim} :
    GenR cs (j + 1) c ↔ GSrc cs (j + 1) c ∨ ∃ c0, GenR cs j c0 ∧ GTr cs j c0 c := by
  constructor
  · intro h
    cases h with
    | src h => exact Or.inl h
    | tr h1 h2 => exact Or.inr ⟨_, h1, h2⟩
  · rintro (h | ⟨c0, h1, h2⟩)
    · exact GenR.src h
    · exact GenR.tr h1 h2

end

/-! ### The forward pass -/

/-- `C` covers the derivable claims: every claim derivable at `j` is in `C j`. -/
def CoverSpec (cs : List CodeState) (C : Nat → List Claim) : Prop :=
  ∀ j c, GenR cs j c → c ∈ C j

section
variable (cs : List CodeState) [∀ j c, Decidable (GSrc cs j c)]
  [∀ i c c', Decidable (GTr cs i c c')]

/-- Claims kept at each position: sources, and transports of the claims kept
    at the position before, among the candidates `C j`. -/
def reach (C : Nat → List Claim) : Nat → List Claim
  | 0 => (C 0).filter (fun c => decide (GSrc cs 0 c))
  | j + 1 =>
    let P := reach C j
    (C (j + 1)).filter (fun c => decide (GSrc cs (j + 1) c ∨ ∃ c0 ∈ P, GTr cs j c0 c))

theorem mem_reach {C : Nat → List Claim} (hC : CoverSpec cs C) :
    ∀ j c, c ∈ reach cs C j ↔ GenR cs j c := by
  intro j
  induction j with
  | zero =>
    intro c
    simp only [reach, List.mem_filter, decide_eq_true_eq, genR_zero]
    exact ⟨fun h => h.2, fun h => ⟨hC 0 c (GenR.src h), h⟩⟩
  | succ j ih =>
    intro c
    simp only [reach, List.mem_filter, decide_eq_true_eq]
    rw [genR_succ]
    constructor
    · rintro ⟨_, h | ⟨c0, hm, ht⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨c0, (ih c0).mp hm, ht⟩
    · intro h
      refine ⟨hC _ _ (genR_succ.mpr h), ?_⟩
      rcases h with h | ⟨c0, hg, ht⟩
      · exact Or.inl h
      · exact Or.inr ⟨c0, (ih c0).mpr hg, ht⟩

/-- Membership through `DecidableEq` (the derived `BEq` of `Sector` is not
    lawful, so list membership has no `Decidable` instance of its own). -/
theorem mem_iff_any {l : List Claim} {x : Claim} :
    x ∈ l ↔ l.any (fun c => decide (c = x)) = true := by
  simp [List.any_eq_true]

/-- Decision relative to any cover. -/
def decGenOfCover {dM : Field → CodeState → Nat} {C : Nat → List Claim} (hC : CoverSpec cs C)
    (j r : Nat) (σ : Sector) (S : List Nat) : Decidable (Derives dM cs (Ann.gen j r σ S)) :=
  decidable_of_iff ((reach cs C j).any (fun c => decide (c = (r, σ, S))) = true)
    (by rw [← mem_iff_any, mem_reach cs hC, derives_gen_iff])

end

/-! ### The displayed rows are a cover on a well-formed evaluation chain -/

/-- The claims for the rows displayed at position `j`. -/
def displayCover (cs : List CodeState) (j : Nat) : List Claim :=
  match cs[j]? with
  | some s => s.rows.map (fun row => (row.id, row.sector, row.support))
  | none => []

theorem displayCover_spec {cs : List CodeState} (hchain : Chain cs)
    (hhead : ∀ s, cs.head? = some s → EncodingWellFormed s) :
    CoverSpec cs (displayCover cs) := by
  intro j c h
  obtain ⟨r, σ, S⟩ := c
  have hd : Derives exactMeasure cs (Ann.gen j r σ S) := derives_of_genR h
  have hm : ∃ s, cs[j]? = some s ∧ ({ id := r, sector := σ, support := S } : Row) ∈ s.rows :=
    (judgment_soundness_of_head_exact cs hchain hhead _ hd).truth
  obtain ⟨s, hs, hrow⟩ := hm
  simp only [displayCover, hs]
  exact List.mem_map.mpr ⟨_, hrow, rfl⟩

/-- On an evaluation chain with a well-formed head, `gen` derivability is
    decidable once the source and transport premises are. -/
def decGen {dM : Field → CodeState → Nat} {cs : List CodeState}
    [∀ j c, Decidable (GSrc cs j c)] [∀ i c c', Decidable (GTr cs i c c')]
    (hchain : Chain cs) (hhead : ∀ s, cs.head? = some s → EncodingWellFormed s)
    (j r : Nat) (σ : Sector) (S : List Nat) : Decidable (Derives dM cs (Ann.gen j r σ S)) :=
  decGenOfCover cs (displayCover_spec hchain hhead) j r σ S

end CodeCalculus.GenDecision
