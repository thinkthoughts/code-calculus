import CodeCalculus.FamilyPaths

namespace CodeCalculus

/-!
# Elementary paths from a check-free state

Mechanizes the family-independent half of `spec/OPERATIONAL_SEMANTICS.md`
§4.59, Proposition 7.

A state is *check-free* when it displays no row. `SectorsTogether s` says that
`s` displays an `X`-row exactly when it displays a `Z`-row.

* `elementary_step_rowless`: one atomic command of the elementary fragment,
  run from a check-free state, ends at a check-free state or at a state with
  exactly one sector displayed.
* `rowless_trace`: if every state an elementary command passes through
  satisfies `SectorsTogether`, and it starts check-free, it ends check-free.
* `not_joined_of_rowless`: for a class `F` of states that all satisfy
  `SectorsTogether`, no elementary command runs inside `F` from a check-free
  state to a state that displays a row.

That every member of the HGP family and of the lifted family satisfies
`SectorsTogether` is the other half of Proposition 7 (its Lemma 3). The HGP
half is mechanized in `HgpSectorsTogether.lean` (`hgpMember_sectorsTogether`,
`hgp_rowless_not_joined`); the lifted half is hand-derived.
-/

/-- `s` displays an `X`-row exactly when it displays a `Z`-row. -/
def SectorsTogether (s : CodeState) : Prop :=
  sectorRows s Sector.X = [] ↔ sectorRows s Sector.Z = []

theorem sectorRows_of_rows_nil {s : CodeState} (h : s.rows = []) (σ : Sector) :
    sectorRows s σ = [] := by
  unfold sectorRows
  rw [h]
  rfl

/-- Adding a check to a check-free state displays exactly one sector. -/
theorem addState_not_sectorsTogether (s : CodeState) (σ : Sector) (S : List Nat)
    (h : s.rows = []) : ¬ SectorsTogether (addState s σ S) := by
  have hrows : (addState s σ S).rows = [⟨canonicalMint s.used, σ, S⟩] := by
    show s.rows ++ [(⟨canonicalMint s.used, σ, S⟩ : Row)] = _
    rw [h]
    rfl
  intro ht
  unfold SectorsTogether sectorRows at ht
  rw [hrows] at ht
  cases σ with
  | X =>
      have hz : ([(⟨canonicalMint s.used, Sector.X, S⟩ : Row)].filter
          (fun r => r.sector = Sector.Z)) = [] := rfl
      have hx := ht.mpr hz
      cases hx
  | Z =>
      have hx : ([(⟨canonicalMint s.used, Sector.Z, S⟩ : Row)].filter
          (fun r => r.sector = Sector.X)) = [] := rfl
      have hz := ht.mp hx
      cases hz

/-- One atomic elementary command from a check-free state: the child is
    check-free unless it displays exactly one sector. -/
theorem elementary_step_rowless {m : Command} {s t : CodeState} (hm : Elementary m)
    (hseq : m.isSeq = false) (h : Eval m s t) (hs : s.rows = [])
    (ht : SectorsTogether t) : t.rows = [] := by
  cases m with
  | skip =>
      rw [eval_skip_eq h]
      exact hs
  | delete r =>
      rw [eval_delete_eq h]
      show s.rows.filter (fun row => row.id ≠ r) = []
      rw [hs]
      rfl
  | addStab σ S =>
      rw [eval_add_eq h] at ht
      exact absurd ht (addState_not_sectorsTogether s σ S hs)
  | puncture q =>
      rw [eval_puncture_eq h]
      show s.rows.filter (fun row => ¬ row.support.contains q) = []
      rw [hs]
      rfl
  | extend delta adds =>
      rw [eval_extend_eq h]
      have hadds : adds = [] := hm.2
      show s.rows ++ extendMintedRows s adds = []
      rw [hs, hadds]
      rfl
  | seq m1 m2 => cases hseq
  | graft _ _ _ => exact False.elim hm
  | peel _ _ _ => exact False.elim hm
  | hadamard _ => exact False.elim hm
  | rebase _ _ => exact False.elim hm
  | cnotSwap _ => exact False.elim hm
  | split _ _ => exact False.elim hm
  | relabel _ => exact False.elim hm
  | decouple _ _ _ _ _ _ => exact False.elim hm

/-- An elementary command that starts check-free and passes only through
    states satisfying `SectorsTogether` passes only through check-free states
    and ends at one. -/
theorem rowless_trace {m : Command} {s t : CodeState} {cs : List CodeState}
    (h : Trace m s cs t) : Elementary m → s.rows = [] →
      (∀ c ∈ cs, SectorsTogether c) → t.rows = [] ∧ ∀ c ∈ cs, c.rows = [] := by
  induction h with
  | step hseq hstep =>
      intro hm hs hcs
      have ht := elementary_step_rowless hm hseq hstep hs (hcs _ (List.mem_singleton.mpr rfl))
      refine ⟨ht, ?_⟩
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact ht
  | seq _ _ ih1 ih2 =>
      intro hm hs hcs
      obtain ⟨hu, h1⟩ := ih1 hm.1 hs (fun c hc => hcs c (List.mem_append.mpr (Or.inl hc)))
      obtain ⟨ht, h2⟩ := ih2 hm.2 hu (fun c hc => hcs c (List.mem_append.mpr (Or.inr hc)))
      refine ⟨ht, ?_⟩
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact h1 c hc
      · exact h2 c hc

/-- Let every state of a class `F` display both sectors or neither. Then no
    elementary command runs inside `F` from a check-free state to a state
    that displays a row. -/
theorem not_joined_of_rowless (F : CodeState → Prop)
    (hF : ∀ c, F c → SectorsTogether c) {m : Command} {s t : CodeState}
    {cs : List CodeState} (hm : Elementary m) (h : Trace m s cs t)
    (hs : s.rows = []) (hcs : ∀ c ∈ cs, F c) : t.rows = [] :=
  (rowless_trace h hm hs (fun c hc => hF c (hcs c hc))).1

end CodeCalculus
