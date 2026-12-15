import CodeCalculus.GenStepRecognition

/-!
# A syntactic cover for the `gen` fragment

`CodeCalculus/GenDecision.lean` decides `Ann.gen` sentences by a forward pass
`reach C` over a finite candidate cover `C` (`CoverSpec`). Its cover
`displayCover`, the rows displayed at each position, is a cover only on an
evaluation chain with a well-formed head, since `displayCover_spec` goes
through `judgment_soundness_of_head_exact`. This module builds a cover from the
syntax of the rules instead, so it is a cover on every chain.

* `src_displayed`: every source claim at position `j` is a row displayed by the
  state at position `j`. At position `0` this is the `genInput` premise; at
  `i + 1` each source rule's step sets the child state to an update whose rows
  include the minted or produced row.
* `trImg s t c` lists the claims a transport can carry `c` to across a step
  from `s` to `t`, ranging each transport's parameters over the candidate lists
  of `CodeCalculus/GenStepRecognition.lean` (a qubit of the namespace, a
  sector, the two global Hadamard shapes, a Boolean matrix of the namespace's
  size, a list of label pairs). `trFacts_mem`: every transport premise's
  conclusion is in that list.
* `synCover cs`: at position `0` the displayed rows, and at `j + 1` the rows
  displayed at `j + 1` together with the images under `trImg` of
  `synCover cs j`. `synCover_spec`: it is a cover for every chain `cs`, with no
  chain or well-formedness hypothesis.
* `decGenAll`: `Derives dM cs (Ann.gen j r σ S)` is decidable for every chain
  `cs`, given only a decision for the `decouple` source premise
  (`DecoupleSrc`).

The candidate lists are exponential in the namespace size; this is a proof of
decidability, not an efficient procedure.

No `sorry`; the module depends only on `propext` and `Quot.sound`.
-/

namespace CodeCalculus.GenCover

open CodeCalculus.GenDecision CodeCalculus.StepRecognition CodeCalculus.GenStepRecognition

/-! ### Sources are displayed rows -/

theorem mem_displayCover {cs : List CodeState} {j : Nat} {t : CodeState} {row : Row}
    (hj : cs[j]? = some t) (h : row ∈ t.rows) :
    (row.id, row.sector, row.support) ∈ displayCover cs j := by
  simp only [displayCover, hj]
  exact List.mem_map.mpr ⟨row, h, rfl⟩

/-- An `E-DECOUPLE` step produces the state `decoupleState`. -/
theorem eval_decouple_state {s t : CodeState} {L : List Nat} {q : Nat} {A : List Sector}
    {gates : List TorusGate} {TX TZ : List (List (List (List Nat)))}
    (h : Eval (Command.decouple L q A gates TX TZ) s t) :
    t = decoupleState s L q A gates := by
  cases h with
  | decouple _ _ hinner _ _ =>
    cases hinner with
    | seq h1 h2 =>
      obtain ⟨_, h1s, _⟩ := eval_extend_iff.mp h1
      obtain ⟨_, h2s⟩ := eval_cnotSwap_iff.mp h2
      rw [h2s, h1s]
      rfl

theorem src_displayed {cs : List CodeState} {j : Nat} {c : Claim} (h : GSrc cs j c) :
    c ∈ displayCover cs j := by
  cases h with
  | genMint i sector support s t hi hj hs =>
    obtain ⟨_, _, _, _, _, ht, _⟩ := eval_add_iff.mp hs
    exact mem_displayCover (row := ⟨canonicalMint s.used, sector, support⟩) hj
      (by rw [ht]; exact List.mem_append_right _ (List.mem_singleton_self _))
  | genInput r σ S s h0 hrow => exact mem_displayCover h0 hrow
  | genGraftMint i q sector ids s t row hi hj hs hrow =>
    obtain ⟨_, _, _, _, _, _, _, _, ht, _⟩ := eval_graft_iff.mp hs
    exact mem_displayCover hj (by rw [ht]; exact mem_graftState_of_minted hrow)
  | genHadamardSplit i T s t row hi hj hs hsplit hrow =>
    obtain ⟨_, _, ht, _⟩ := split_of hs hsplit
    exact mem_displayCover hj (by rw [ht]; exact hrow)
  | genRebaseMint i sector matrix s t row hi hj hs hrow =>
    obtain ⟨_, _, ht, _⟩ := eval_rebase_iff.mp hs
    exact mem_displayCover hj (by rw [ht]; exact List.mem_append_right _ hrow)
  | genExtendMint i delta adds s t row hi hj hs hrow =>
    obtain ⟨_, ht, _⟩ := eval_extend_iff.mp hs
    exact mem_displayCover hj (by rw [ht]; exact List.mem_append_right _ hrow)
  | genDecouple i L q A gates TX TZ s t row hi hj hs hrow =>
    exact mem_displayCover hj (by rw [eval_decouple_state hs]; exact hrow)

/-! ### Transport images -/

/-- Every claim a transport can carry `c` to across a step from `s` to `t`. -/
def trImg (s t : CodeState) (c : Claim) : List Claim :=
  [c] ++
  ((s.Q.flatMap (fun q => sectors.map (fun σ => (c.1, c.2.1, graftSupport q σ c.2.1 c.2.2)))) ++
  ((s.Q.map (fun q => (c.1, c.2.1, peelSupport q c.2.2))) ++
  (([[], s.Q].map (fun T => (c.1, if T.isEmpty then c.2.1 else oppositeSector c.2.1, c.2.2))) ++
  (((boolMats s.Q.length).map (fun U => (c.1, c.2.1, cnotSwapSupport s.Q U c.2.1 c.2.2))) ++
  ((upTo (pairs s.Q t.Q) s.Q.length).map
    (fun sig => (c.1, c.2.1, sortNat (c.2.2.map (relabelLabel sig)))))))))

theorem trFacts_mem {s t : CodeState} {c c' : Claim} (h : TrFacts s t c c') :
    c' ∈ trImg s t c := by
  have self : c ∈ trImg s t c := List.mem_append_left _ (List.mem_singleton_self _)
  rcases h with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ |
    ⟨q, hq, σ, hσ, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
    ⟨q, hq, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨T, hT, _, rfl⟩ |
    ⟨_, _, _, _, _, _, rfl⟩ | ⟨U, hU, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨sig, hsig, _, rfl⟩
  · exact self
  · exact self
  · exact self
  · exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨q, hq, List.mem_map.mpr ⟨σ, hσ, rfl⟩⟩))
  · exact self
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨q, hq, rfl⟩)))
  · exact self
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map.mpr ⟨T, hT, rfl⟩))))
  · exact self
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨U, hU, rfl⟩)))))
  · exact self
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨sig, hsig, rfl⟩)))))

/-! ### The cover -/

/-- The transport images across the step from position `j` to `j + 1`. -/
def trStep (cs : List CodeState) (j : Nat) (P : List Claim) : List Claim :=
  match cs[j]?, cs[j + 1]? with
  | some s, some t => P.flatMap (trImg s t)
  | _, _ => []

/-- The syntactic cover: displayed rows, and transport images of the cover at
    the position before. -/
def synCover (cs : List CodeState) : Nat → List Claim
  | 0 => displayCover cs 0
  | j + 1 => displayCover cs (j + 1) ++ trStep cs j (synCover cs j)

theorem synCover_spec (cs : List CodeState) : CoverSpec cs (synCover cs) := by
  intro j c h
  induction h with
  | @src j c h =>
    cases j with
    | zero => exact src_displayed h
    | succ j => exact List.mem_append_left _ (src_displayed h)
  | @tr i c c' _ ht ih =>
    have h := gtr_iff.mp ht
    unfold trAt at h
    refine List.mem_append_right _ ?_
    unfold trStep
    cases hi : cs[i]? with
    | none => rw [hi] at h; exact h.elim
    | some s =>
      cases hj : cs[i + 1]? with
      | none => rw [hi, hj] at h; exact h.elim
      | some t =>
        rw [hi, hj] at h
        exact List.mem_flatMap.mpr ⟨c, ih, trFacts_mem h⟩

/-! ### The decision on every chain -/

section
variable [∀ s t c, Decidable (DecoupleSrc s t c)]

/-- On every chain, `gen` derivability is decidable, given a decision for the
    `decouple` source premise. -/
def decGenAll {dM : Field → CodeState → Nat} (cs : List CodeState)
    (j r : Nat) (σ : Sector) (S : List Nat) : Decidable (Derives dM cs (Ann.gen j r σ S)) :=
  decGenOfCover cs (synCover_spec cs) j r σ S

end

end CodeCalculus.GenCover
