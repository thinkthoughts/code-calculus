import CodeCalculus.ExpandedSoundness

/-!
# `P-RELABEL`, `E-DECOUPLE`, and `A-QUOTIENT`

The three admissions of 2026-11-27 (`spec/OPERATIONAL_SEMANTICS.md` §4.56,
§4.57, §4.58).

* **`P-RELABEL`.** Well-formedness preservation is `wf_relabelState`
  (`GraftWellFormedness.lean`). This module proves the structural carries of
  `used` and of the identifiers, and clauses of the presentation-conjugation
  law of `OBL-PRESENTATION-CONJUGATION` as statements about commands.
  Deletion: `delete_r ; relabel_σ` and `relabel_σ ; delete_r` have the same
  evaluations on a well-formed state (`relabel_delete_comm`), which rests on
  the two-way simulation `eval_delete_relabel` / `eval_delete_of_relabel`.
  Skip and sequence: `relabelConj_skip` and `relabelConj_seq`, over the
  predicate `RelabelConj` for commands that keep the namespace, so no
  restriction of `σ` enters these clauses. Addition: `addStab_{τ,S} ; relabel_σ`
  and `relabel_σ ; addStab_{τ,σ S}` have the same evaluations on a well-formed
  state, for a support `S` presented on the namespace, inside `Q` and sorted
  (`relabel_add_comm`, from `eval_add_relabel` / `eval_add_of_relabel`);
  `σ S` is `relabelSupport σ S`, the image re-sorted. `S ⊆ Q` is needed for
  the same reason as for split; sortedness only because supports are
  presented sorted (`relabel_add_unsorted_witness`). Permutation: for `τ` a permutation of the
  namespace (`RelabelPermutes`), `relabel_τ ; relabel_σ` and
  `relabel_σ ; relabel_{σ τ σ⁻¹}` have the same evaluations
  (`relabel_relabel_comm`, with `relabelConjugate σ τ` for `σ τ σ⁻¹`). The
  split clause: `relabel_split_comm`, for a part `QA` inside `Q`
  (`relabel_split_outside_witness` shows the hypothesis is needed). The
  separate composition and inverse law: `relabel_compose_comm` and
  `relabel_inverse_skip`. The graft clause, which needs `σ` restricted to
  the child's namespace, is `relabel_graft_comm` in `RelabelGraft.lean`. The `n` and `k` carries (`eval_relabel_n`, `eval_relabel_k`) are
  in `ExpandedSoundness.lean`.
* **`E-DECOUPLE`.** The exact cells `n' = n + |Δ|` and `k' = k`
  (`eval_decouple_n`, `eval_decouple_k`, in `ExpandedSoundness.lean`) come
  from the factorization `extend(Δ; ancillas) ; cnotSwap(U_γ)`. This module
  holds no `E-DECOUPLE` theorem. The distance window of §4.57 is the
  `C-COLUMN-CNOT` window of §4.42 and is hand-derived only.
* **`A-QUOTIENT`.** Well-formedness is `evalExpr_quotient_wf`
  (`ConstructorAssembly.lean`); `n` and `k` are `evalExpr_quotient_n` and
  `evalExpr_quotient_k_gen` (`ExpandedSoundness.lean`). This module records a
  worked instance.
-/

namespace CodeCalculus

/-! ## `P-RELABEL` -/

theorem relabelState_used (s : CodeState) (σ : List (Nat × Nat)) :
    (relabelState s σ).used = s.used := rfl

/-- Identifiers are untouched: the transported display has the parent's
    identifier list, in order. -/
theorem relabelState_ids (s : CodeState) (σ : List (Nat × Nat)) :
    (relabelState s σ).rows.map Row.id = s.rows.map Row.id := by
  show (s.rows.map (relabelRow σ)).map Row.id = s.rows.map Row.id
  rw [List.map_map]
  rfl

/-- Deletion commutes with the relabeling on states. -/
theorem relabelState_deleteState (s : CodeState) (σ : List (Nat × Nat)) (r : Nat) :
    relabelState (deleteState s r) σ = deleteState (relabelState s σ) r := by
  show CodeState.mk (s.Q.map (relabelLabel σ))
      ((s.rows.filter (fun row => row.id ≠ r)).map (relabelRow σ)) s.used =
    CodeState.mk (s.Q.map (relabelLabel σ))
      ((s.rows.map (relabelRow σ)).filter (fun row => row.id ≠ r)) s.used
  rw [List.filter_map]
  rfl

/-- Displayedness is identifier-stable under the relabeling. -/
theorem displayed_relabel (s : CodeState) (σ : List (Nat × Nat)) (r : Nat) :
    DisplayedGenerator r (relabelState s σ) ↔ DisplayedGenerator r s := by
  constructor
  · intro h
    obtain ⟨row, hrow, hid⟩ := h
    obtain ⟨a, ha, hra⟩ := List.mem_map.mp hrow
    refine ⟨a, ha, ?_⟩
    rw [← hra] at hid
    exact hid
  · intro h
    obtain ⟨row, hrow, hid⟩ := h
    exact ⟨relabelRow σ row, List.mem_map.mpr ⟨row, hrow, rfl⟩, hid⟩

/-- Independence of a displayed generator is invariant under the relabeling
    (span membership is read on identical row vectors, `rowVector_relabel`). -/
theorem independent_relabel {s : CodeState} {σ : List (Nat × Nat)}
    (hwf : EncodingWellFormed s) (hok : relabel_ok s σ) {row : Row} (hrow : row ∈ s.rows) :
    IndependentGenerator row.id (relabelState s σ) ↔ IndependentGenerator row.id s := by
  have hsub := wf_support_sub hwf
  have hids : (s.rows.map Row.id).Nodup := hwf.2.1
  have hids' : ((relabelState s σ).rows.map Row.id).Nodup := by
    rw [relabelState_ids]
    exact hids
  have hrow' : relabelRow σ row ∈ (relabelState s σ).rows := List.mem_map.mpr ⟨row, hrow, rfl⟩
  have hfilter : (s.rows.map (relabelRow σ)).filter (fun r' =>
        r'.sector = (relabelRow σ row).sector ∧ r'.id ≠ (relabelRow σ row).id) =
      (s.rows.filter (fun r' => r'.sector = row.sector ∧ r'.id ≠ row.id)).map (relabelRow σ) := by
    rw [List.filter_map]
    rfl
  refine (independentGenerator_iff (relabelState s σ) hids' (relabelRow σ row) hrow').trans ?_
  refine Iff.trans ?_ (independentGenerator_iff s hids row hrow).symm
  show (¬ inSpanRows (s.Q.map (relabelLabel σ))
      ((s.rows.map (relabelRow σ)).filter (fun r' =>
        r'.sector = (relabelRow σ row).sector ∧ r'.id ≠ (relabelRow σ row).id))
      (rowVector (s.Q.map (relabelLabel σ)) (relabelRow σ row))) ↔ _
  rw [hfilter, rowVector_relabel hok (hsub row hrow),
    inSpanRows_relabel hok (fun r hr => hsub r (List.mem_filter.mp hr).1)]

/-- `OBL-PRESENTATION-CONJUGATION`, deletion clause, forward: a deletion of
    `S` is a deletion of `σ S` with the same identifier and the transported
    output. -/
theorem eval_delete_relabel {s t : CodeState} {σ : List (Nat × Nat)} {r : Nat}
    (hwf : EncodingWellFormed s) (hok : relabel_ok s σ)
    (h : Eval (Command.delete r) s t) :
    Eval (Command.delete r) (relabelState s σ) (relabelState t σ) := by
  cases h with
  | delete hgen hind hs' =>
      subst hs'
      obtain ⟨row, hrow, hid⟩ := hgen
      subst hid
      exact Eval.delete ((displayed_relabel s σ row.id).mpr ⟨row, hrow, rfl⟩)
        ((independent_relabel hwf hok hrow).mpr hind) (relabelState_deleteState s σ row.id)

/-- Deletion clause, backward: every deletion of `σ S` is the transport of a
    deletion of `S`. -/
theorem eval_delete_of_relabel {s t' : CodeState} {σ : List (Nat × Nat)} {r : Nat}
    (hwf : EncodingWellFormed s) (hok : relabel_ok s σ)
    (h : Eval (Command.delete r) (relabelState s σ) t') :
    ∃ t, Eval (Command.delete r) s t ∧ t' = relabelState t σ := by
  cases h with
  | delete hgen hind hs' =>
      obtain ⟨row, hrow, hid⟩ := (displayed_relabel s σ r).mp hgen
      subst hid
      refine ⟨deleteState s row.id,
        Eval.delete ⟨row, hrow, rfl⟩ ((independent_relabel hwf hok hrow).mp hind) rfl, ?_⟩
      rw [hs', relabelState_deleteState]

/-- The conjugation law as a statement about commands (§4.56): on a
    well-formed state, `delete_r ; relabel_σ` and `relabel_σ ; delete_r` have
    the same evaluations. -/
theorem relabel_delete_comm {s t : CodeState} {σ : List (Nat × Nat)} {r : Nat}
    (hwf : EncodingWellFormed s) :
    Eval (Command.seq (Command.delete r) (Command.relabel σ)) s t ↔
      Eval (Command.seq (Command.relabel σ) (Command.delete r)) s t := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h1 with
        | delete hgen hind hs1 =>
            subst hs1
            cases h2 with
            | relabel hok hs2 =>
                subst hs2
                have hok0 : relabel_ok s σ := hok
                exact Eval.seq (Eval.relabel hok0 rfl)
                  (eval_delete_relabel hwf hok0 (Eval.delete hgen hind rfl))
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h1 with
        | relabel hok hs1 =>
            subst hs1
            obtain ⟨t0, h0, ht⟩ := eval_delete_of_relabel hwf hok h2
            subst ht
            cases h0 with
            | delete hgen hind hs0 =>
                subst hs0
                have hok0 : relabel_ok (deleteState s r) σ := hok
                exact Eval.seq (Eval.delete hgen hind rfl) (Eval.relabel hok0 rfl)

/-- The conjugation law for a command `m` and its transported command `m'`
    (§4.56), for a command that keeps the namespace: on a well-formed state,
    `m ; relabel_σ` and `relabel_σ ; m'` have the same evaluations. -/
def RelabelConj (σ : List (Nat × Nat)) (m m' : Command) : Prop :=
  ∀ s t, EncodingWellFormed s →
    (Eval (Command.seq m (Command.relabel σ)) s t ↔
      Eval (Command.seq (Command.relabel σ) m') s t)

/-- The `C-DELETE-CHECK` clause: identifiers are stable, so the transported
    command is the same deletion. -/
theorem relabelConj_delete (σ : List (Nat × Nat)) (r : Nat) :
    RelabelConj σ (Command.delete r) (Command.delete r) :=
  fun _ _ hwf => relabel_delete_comm hwf

/-- The `C-SKIP` clause. -/
theorem relabelConj_skip (σ : List (Nat × Nat)) :
    RelabelConj σ Command.skip Command.skip := by
  intro s t _
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h1 with
        | skip => exact Eval.seq h2 (Eval.skip _)
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h2 with
        | skip => exact Eval.seq (Eval.skip _) h1

/-- The `C-SEQUENCE` clause: the law for two commands gives the law for their
    sequence, with the transported command the sequence of the transported
    parts. -/
theorem relabelConj_seq {σ : List (Nat × Nat)} {m1 m1' m2 m2' : Command}
    (h1 : RelabelConj σ m1 m1') (h2 : RelabelConj σ m2 m2') :
    RelabelConj σ (Command.seq m1 m2) (Command.seq m1' m2') := by
  intro s t hwf
  constructor
  · intro h
    cases h with
    | seq h12 hr =>
        cases h12 with
        | seq ha hb =>
            have hwfa := wf_of_eval_all ha hwf
            have h2' := (h2 _ t hwfa).mp (Eval.seq hb hr)
            cases h2' with
            | seq hr2 hb' =>
                have h1' := (h1 s _ hwf).mp (Eval.seq ha hr2)
                cases h1' with
                | seq hr1 ha' => exact Eval.seq hr1 (Eval.seq ha' hb')
  · intro h
    cases h with
    | seq hr h12 =>
        cases h12 with
        | seq ha' hb' =>
            have h1b := (h1 s _ hwf).mpr (Eval.seq hr ha')
            cases h1b with
            | seq ha hr2 =>
                have hwfa := wf_of_eval_all ha hwf
                have h2b := (h2 _ t hwfa).mpr (Eval.seq hr2 hb')
                cases h2b with
                | seq hb hr3 => exact Eval.seq (Eval.seq ha hb) hr3

/-- The support `σ S` transported along `σ`, re-sorted onto the display
    contract (the support of `relabelRow σ`). -/
def relabelSupport (σ : List (Nat × Nat)) (S : List Nat) : List Nat :=
  sortNat (S.map (relabelLabel σ))

/-- Addition commutes with the relabeling on states, with the transported
    support: the minted identifier and `used` are untouched by `σ`. -/
theorem relabelState_addState (s : CodeState) (σ : List (Nat × Nat)) (τ : Sector)
    (S : List Nat) :
    relabelState (addState s τ S) σ = addState (relabelState s σ) τ (relabelSupport σ S) := by
  show CodeState.mk (s.Q.map (relabelLabel σ))
      ((s.rows ++ [({ id := canonicalMint s.used, sector := τ, support := S } : Row)]).map
        (relabelRow σ))
      (s.used ++ [canonicalMint s.used]) =
    CodeState.mk (s.Q.map (relabelLabel σ))
      (s.rows.map (relabelRow σ) ++
        [({ id := canonicalMint s.used, sector := τ, support := relabelSupport σ S } : Row)])
      (s.used ++ [canonicalMint s.used])
  rw [List.map_append]
  rfl

/-- The sector rows of the transported state are the transported sector rows. -/
theorem sectorRows_relabel (s : CodeState) (σ : List (Nat × Nat)) (τ : Sector) :
    sectorRows (relabelState s σ) τ = (sectorRows s τ).map (relabelRow σ) := by
  show (s.rows.map (relabelRow σ)).filter (fun r => r.sector = τ) =
    (s.rows.filter (fun r => r.sector = τ)).map (relabelRow σ)
  rw [List.filter_map]
  rfl

/-- `OBL-PRESENTATION-CONJUGATION`, addition clause, forward: an addition of
    `S` is an addition of the transported support `σ S` to `σ C`, with the
    same minted identifier and the transported output. -/
theorem eval_add_relabel {s t : CodeState} {σ : List (Nat × Nat)} {τ : Sector} {S : List Nat}
    (hwf : EncodingWellFormed s) (hok : relabel_ok s σ)
    (h : Eval (Command.addStab τ S) s t) :
    Eval (Command.addStab τ (relabelSupport σ S)) (relabelState s σ) (relabelState t σ) := by
  have hsub := wf_support_sub hwf
  cases h with
  | add hSub hNodup _ hComm hSpan hs' hcap =>
      subst hs'
      refine Eval.add ?_ ?_ (sortNat_sorted _) ?_ ?_ (relabelState_addState s σ τ S) hcap
      · intro q hq
        obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp ((sortNat_perm _).mem_iff.mp hq)
        exact List.mem_map.mpr ⟨q0, hSub q0 hq0, rfl⟩
      · exact (sortNat_perm _).nodup_iff.mpr
          (nodup_map_of_injOn _ (fun x hx y hy hxy =>
            relabelLabel_inj hok (hSub x hx) (hSub y hy) hxy) hNodup)
      · intro row hrow hsec
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hrow
        show supportIntersectionSize (sortNat (S.map (relabelLabel σ)))
          (sortNat (a.support.map (relabelLabel σ))) % 2 = 0
        rw [supportIntersectionSize_relabel hok hSub (hsub a ha)]
        exact hComm a ha hsec
      · show ¬ inSpanRows (s.Q.map (relabelLabel σ)) (sectorRows (relabelState s σ) τ)
          (rowVector (s.Q.map (relabelLabel σ)) (relabelRow σ ⟨canonicalMint s.used, τ, S⟩))
        rw [sectorRows_relabel, rowVector_relabel hok (r := ⟨canonicalMint s.used, τ, S⟩) hSub,
          inSpanRows_relabel (rows := sectorRows s τ) hok
          (fun r hr => hsub r (List.mem_filter.mp hr).1)]
        exact hSpan

/-- Addition clause, backward: on a support presented on the namespace
    (inside `Q` and sorted), every addition of `σ S` to `σ C` is the
    transport of an addition of `S` to `C`. `S ⊆ Q` is needed for the same
    reason as for split: a label outside `Q`, which `σ` fixes, can coincide
    with the image of one inside it. Sortedness is needed only because
    supports are presented sorted: the transported support is re-sorted
    (`relabel_add_unsorted_witness`). -/
theorem eval_add_of_relabel {s t' : CodeState} {σ : List (Nat × Nat)} {τ : Sector}
    {S : List Nat} (hwf : EncodingWellFormed s) (hok : relabel_ok s σ)
    (hS : supportSubset S s.Q) (hsort : S.Pairwise (· ≤ ·))
    (h : Eval (Command.addStab τ (relabelSupport σ S)) (relabelState s σ) t') :
    ∃ t, Eval (Command.addStab τ S) s t ∧ t' = relabelState t σ := by
  have hsub := wf_support_sub hwf
  cases h with
  | add _ hNodup _ hComm hSpan hs' hcap =>
      refine ⟨addState s τ S, Eval.add hS ?_ hsort ?_ ?_ rfl hcap, ?_⟩
      · have hm : (S.map (relabelLabel σ)).Nodup := (sortNat_perm _).nodup_iff.mp hNodup
        exact (List.pairwise_map.mp hm).imp (fun hne heq => hne (congrArg _ heq))
      · intro row hrow hsec
        have h1 := hComm (relabelRow σ row) (List.mem_map.mpr ⟨row, hrow, rfl⟩) hsec
        have h2 : supportIntersectionSize (sortNat (S.map (relabelLabel σ)))
            (sortNat (row.support.map (relabelLabel σ))) % 2 = 0 := h1
        rw [supportIntersectionSize_relabel hok hS (hsub row hrow)] at h2
        exact h2
      · intro hin
        apply hSpan
        show inSpanRows (s.Q.map (relabelLabel σ)) (sectorRows (relabelState s σ) τ)
          (rowVector (s.Q.map (relabelLabel σ)) (relabelRow σ ⟨canonicalMint s.used, τ, S⟩))
        rw [sectorRows_relabel, rowVector_relabel hok (r := ⟨canonicalMint s.used, τ, S⟩) hS,
          inSpanRows_relabel (rows := sectorRows s τ) hok
          (fun r hr => hsub r (List.mem_filter.mp hr).1)]
        exact hin
      · rw [hs', relabelState_addState]

/-- The `C-ADD-CHECK` clause of the conjugation law as a statement about
    commands (§4.25, §4.56): on a well-formed state, and for a support
    presented on its namespace, `addStab_{τ,S} ; relabel_σ` and
    `relabel_σ ; addStab_{τ,σ S}` have the same evaluations. -/
theorem relabel_add_comm {s t : CodeState} {σ : List (Nat × Nat)} {τ : Sector} {S : List Nat}
    (hwf : EncodingWellFormed s) (hS : supportSubset S s.Q) (hsort : S.Pairwise (· ≤ ·)) :
    Eval (Command.seq (Command.addStab τ S) (Command.relabel σ)) s t ↔
      Eval (Command.seq (Command.relabel σ) (Command.addStab τ (relabelSupport σ S))) s t := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
        have hQ : ∀ {t1}, Eval (Command.addStab τ S) s t1 → t1.Q = s.Q := by
          intro t1 h
          cases h with
          | add _ _ _ _ _ hs' _ => subst hs'; rfl
        cases h2 with
        | relabel hok hs2 =>
            subst hs2
            have hok0 : relabel_ok s σ := by
              obtain ⟨h1', h2', h3'⟩ := hok
              exact ⟨h1', h2', fun q => (h3' q).trans (by rw [hQ h1])⟩
            exact Eval.seq (Eval.relabel hok0 rfl) (eval_add_relabel hwf hok0 h1)
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h1 with
        | relabel hok hs1 =>
            subst hs1
            obtain ⟨t0, h0, ht⟩ := eval_add_of_relabel hwf hok hS hsort h2
            subst ht
            have hok0 : relabel_ok t0 σ := by
              cases h0 with
              | add _ _ _ _ _ hs0 _ => subst hs0; exact hok
            exact Eval.seq h0 (Eval.relabel hok0 rfl)

/-- The empty two-qubit state, for the presentation witness below. -/
def relabelAddWitnessState : CodeState := { Q := [0, 1], rows := [], used := [] }

/-- The sortedness hypothesis of `relabel_add_comm` is needed. This is a
    well-formedness side condition on the command's argument, not a
    semantic failure of the law. For the
    unsorted support `[1, 0]` and the identity relabeling, the right side
    `relabel_σ ; addStab_{X,σ S}` evaluates (the transported support is
    re-sorted to `[0, 1]`), while the left side does not, since `C-ADD-CHECK`
    refuses an unsorted support. -/
theorem relabel_add_unsorted_witness :
    EncodingWellFormed relabelAddWitnessState ∧
    Eval (Command.seq (Command.relabel [(0, 0), (1, 1)])
        (Command.addStab Sector.X (relabelSupport [(0, 0), (1, 1)] [1, 0])))
      relabelAddWitnessState (addState relabelAddWitnessState Sector.X [0, 1]) ∧
    ∀ t, ¬ Eval (Command.seq (Command.addStab Sector.X [1, 0])
        (Command.relabel [(0, 0), (1, 1)])) relabelAddWitnessState t := by
  refine ⟨(wellFormedBool_iff _).mp (by decide), ?_, ?_⟩
  · have hst : relabelState relabelAddWitnessState [(0, 0), (1, 1)] = relabelAddWitnessState := by
      decide
    have hsup : relabelSupport [(0, 0), (1, 1)] [1, 0] = [0, 1] := by decide
    rw [hsup]
    refine Eval.seq (Eval.relabel ⟨by decide, by decide, fun q => Iff.rfl⟩ hst.symm) ?_
    refine Eval.add (fun q hq => hq) (by decide) (by decide)
      (fun row hrow => absurd hrow List.not_mem_nil) ?_ rfl (by decide)
    intro hin
    have hb := (inSpanRowsBool_iff _ _ _).mpr hin
    exact absurd hb (by decide)
  · intro t h
    cases h with
    | seq h1 _ =>
        cases h1 with
        | add _ _ hsort _ _ _ _ => exact absurd hsort (by decide)

/-- The transport `σ τ σ⁻¹` of a relabeling `τ` along `σ`: each pair
    `(p, τ p)` becomes `(σ p, σ (τ p))`. -/
def relabelConjugate (σ τ : List (Nat × Nat)) : List (Nat × Nat) :=
  τ.map (fun p => (relabelLabel σ p.1, relabelLabel σ p.2))

/-- Two sorted rearrangements of one list are equal. -/
theorem sortNat_eq_of_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : sortNat l₁ = sortNat l₂ :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
    (sortNat_sorted _) (sortNat_sorted _)
    (((sortNat_perm l₁).trans h).trans (sortNat_perm l₂).symm)

/-- `τ` permutes the namespace of `s`: it is applicable and `τ(Q) = Q`. -/
def RelabelPermutes (s : CodeState) (τ : List (Nat × Nat)) : Prop :=
  relabel_ok s τ ∧ ∀ q, q ∈ s.Q.map (relabelLabel τ) ↔ q ∈ s.Q

section permutation

variable {s : CodeState} {σ τ : List (Nat × Nat)}

theorem relabelPermutes_snd_mem (hτ : RelabelPermutes s τ) {p : Nat × Nat} (hp : p ∈ τ) :
    p.2 ∈ s.Q := by
  have h1 : p.1 ∈ s.Q := (hτ.1.2.2 p.1).mp (List.mem_map.mpr ⟨p, hp, rfl⟩)
  apply (hτ.2 p.2).mp
  rw [← relabelLabel_of_mem hτ.1.1 hp]
  exact List.mem_map.mpr ⟨p.1, h1, rfl⟩

theorem relabelConjugate_fst (σ τ : List (Nat × Nat)) :
    (relabelConjugate σ τ).map Prod.fst = (τ.map Prod.fst).map (relabelLabel σ) := by
  unfold relabelConjugate
  rw [List.map_map, List.map_map]
  rfl

theorem relabelConjugate_snd (σ τ : List (Nat × Nat)) :
    (relabelConjugate σ τ).map Prod.snd = (τ.map Prod.snd).map (relabelLabel σ) := by
  unfold relabelConjugate
  rw [List.map_map, List.map_map]
  rfl

/-- The conjugate is applicable to the transported state. -/
theorem relabelConjugate_ok (hσ : relabel_ok s σ) (hτ : RelabelPermutes s τ) :
    relabel_ok (relabelState s σ) (relabelConjugate σ τ) := by
  have hfst : ∀ a ∈ τ.map Prod.fst, a ∈ s.Q := fun a ha => (hτ.1.2.2 a).mp ha
  have hsnd : ∀ a ∈ τ.map Prod.snd, a ∈ s.Q := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact relabelPermutes_snd_mem hτ hp
  refine ⟨?_, ?_, ?_⟩
  · rw [relabelConjugate_fst]
    exact nodup_map_of_injOn _ (fun a ha b hb h =>
      relabelLabel_inj hσ (hfst a ha) (hfst b hb) h) hτ.1.1
  · rw [relabelConjugate_snd]
    exact nodup_map_of_injOn _ (fun a ha b hb h =>
      relabelLabel_inj hσ (hsnd a ha) (hsnd b hb) h) hτ.1.2.1
  · intro q
    rw [relabelConjugate_fst]
    show q ∈ (τ.map Prod.fst).map (relabelLabel σ) ↔ q ∈ s.Q.map (relabelLabel σ)
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨a, hfst a ha, rfl⟩
    · intro h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨a, (hτ.1.2.2 a).mpr ha, rfl⟩

/-- On the namespace, the conjugate after `σ` is `σ` after `τ`. -/
theorem relabelLabel_conjugate (hσ : relabel_ok s σ) (hτ : RelabelPermutes s τ)
    {q : Nat} (hq : q ∈ s.Q) :
    relabelLabel (relabelConjugate σ τ) (relabelLabel σ q) =
      relabelLabel σ (relabelLabel τ q) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((hτ.1.2.2 q).mpr hq)
  have hnd := (relabelConjugate_ok hσ hτ).1
  have hmem : (relabelLabel σ p.1, relabelLabel σ p.2) ∈ relabelConjugate σ τ :=
    List.mem_map.mpr ⟨p, hp, rfl⟩
  rw [relabelLabel_of_mem hnd hmem, relabelLabel_of_mem hτ.1.1 hp]

/-- Under a permutation `τ` of the namespace, `σ` is applicable after `τ`
    exactly when it is applicable before. -/
theorem relabel_ok_after_permutes (hτ : RelabelPermutes s τ) :
    relabel_ok (relabelState s τ) σ ↔ relabel_ok s σ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun q => (h3 q).trans (hτ.2 q)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun q => (h3 q).trans (hτ.2 q).symm⟩

/-- The two orders reach the same state: label `p` goes to `σ (τ p)` and each
    support `S` to `σ τ S`, re-sorted. -/
theorem relabelState_conjugate (hwf : EncodingWellFormed s) (hσ : relabel_ok s σ)
    (hτ : RelabelPermutes s τ) :
    relabelState (relabelState s τ) σ =
      relabelState (relabelState s σ) (relabelConjugate σ τ) := by
  have hsub := wf_support_sub hwf
  have hlab := fun {q : Nat} (hq : q ∈ s.Q) => relabelLabel_conjugate hσ hτ hq
  show CodeState.mk ((s.Q.map (relabelLabel τ)).map (relabelLabel σ))
      ((s.rows.map (relabelRow τ)).map (relabelRow σ)) s.used =
    CodeState.mk ((s.Q.map (relabelLabel σ)).map (relabelLabel (relabelConjugate σ τ)))
      ((s.rows.map (relabelRow σ)).map (relabelRow (relabelConjugate σ τ))) s.used
  congr 1
  · rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro q hq
    exact (hlab hq).symm
  · rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro row hrow
    show Row.mk row.id row.sector
        (sortNat ((sortNat (row.support.map (relabelLabel τ))).map (relabelLabel σ))) =
      Row.mk row.id row.sector
        (sortNat ((sortNat (row.support.map (relabelLabel σ))).map
          (relabelLabel (relabelConjugate σ τ))))
    congr 1
    apply sortNat_eq_of_perm
    refine (((sortNat_perm _).map _).trans ?_).trans ((sortNat_perm _).map _).symm
    rw [List.map_map, List.map_map]
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro q hq
    exact (hlab (hsub row hrow q hq)).symm

end permutation

/-- The clause for `P-RELABEL` with a permutation `τ` of the namespace
    (§4.56): on a well-formed state, `relabel_τ ; relabel_σ` and
    `relabel_σ ; relabel_{σ τ σ⁻¹}` have the same evaluations. A `τ` with
    `τ(Q) ≠ Q` is outside the law. -/
theorem relabel_relabel_comm {s t : CodeState} {σ τ : List (Nat × Nat)}
    (hwf : EncodingWellFormed s) (hτ : RelabelPermutes s τ) :
    Eval (Command.seq (Command.relabel τ) (Command.relabel σ)) s t ↔
      Eval (Command.seq (Command.relabel σ) (Command.relabel (relabelConjugate σ τ))) s t := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h1 with
        | relabel _ hs1 =>
            subst hs1
            cases h2 with
            | relabel hok hs2 =>
                subst hs2
                have hσ := (relabel_ok_after_permutes hτ).mp hok
                exact Eval.seq (Eval.relabel hσ rfl)
                  (Eval.relabel (relabelConjugate_ok hσ hτ) (relabelState_conjugate hwf hσ hτ))
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h1 with
        | relabel hσ hs1 =>
            subst hs1
            cases h2 with
            | relabel _ hs2 =>
                subst hs2
                exact Eval.seq (Eval.relabel hτ.1 rfl)
                  (Eval.relabel ((relabel_ok_after_permutes hτ).mpr hσ)
                    (relabelState_conjugate hwf hσ hτ).symm)

/-! ### The `E-SPLIT` clause -/

/-- Deleting a list of identifiers commutes with the relabeling on states. -/
theorem relabelState_deleteAll (σ : List (Nat × Nat)) (R : List Nat) :
    ∀ s : CodeState, relabelState (deleteAll s R) σ = deleteAll (relabelState s σ) R := by
  induction R with
  | nil => intro s; rfl
  | cons r rest ih =>
      intro s
      show relabelState (deleteAll (deleteState s r) rest) σ =
        deleteAll (deleteState (relabelState s σ) r) rest
      rw [ih, relabelState_deleteState]

/-- A transported support lies inside the transported part `σ QA` exactly
    when the support lies inside `QA`, for `QA` and the support inside `Q`. -/
theorem relabel_inside_iff {s : CodeState} {σ : List (Nat × Nat)} (hok : relabel_ok s σ)
    {QA sup : List Nat} (hQA : ∀ q ∈ QA, q ∈ s.Q) (hsup : ∀ q ∈ sup, q ∈ s.Q) (q : Nat)
    (hq : q ∈ sup) : relabelLabel σ q ∈ QA.map (relabelLabel σ) ↔ q ∈ QA := by
  constructor
  · intro h
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp h
    rw [relabelLabel_inj hok (hQA a ha) (hsup q hq) heq] at ha
    exact ha
  · intro h
    exact List.mem_map.mpr ⟨q, h, rfl⟩

/-- The crossing premise of `E-SPLIT` transports along the relabeling. -/
theorem relabel_split_cover_iff {s : CodeState} {σ : List (Nat × Nat)} (hok : relabel_ok s σ)
    {QA : List Nat} (hQA : ∀ q ∈ QA, q ∈ s.Q) (R : List Nat) {row : Row}
    (hsup : ∀ q ∈ row.support, q ∈ s.Q) :
    ((∀ q ∈ (relabelRow σ row).support, q ∈ QA.map (relabelLabel σ)) ∨
        (∀ q ∈ (relabelRow σ row).support, q ∉ QA.map (relabelLabel σ)) ∨
        (relabelRow σ row).id ∈ R) ↔
      ((∀ q ∈ row.support, q ∈ QA) ∨ (∀ q ∈ row.support, q ∉ QA) ∨ row.id ∈ R) := by
  have hmem : ∀ (P : Nat → Prop),
      (∀ q ∈ (relabelRow σ row).support, P q) ↔
        (∀ q ∈ row.support, P (relabelLabel σ q)) := by
    intro P
    constructor
    · intro h q hq
      exact h _ ((sortNat_perm _).mem_iff.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩))
    · intro h q' hq'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ((sortNat_perm _).mem_iff.mp hq')
      exact h q hq
  rw [hmem (fun q => q ∈ QA.map (relabelLabel σ)), hmem (fun q => q ∉ QA.map (relabelLabel σ))]
  have hin : (∀ q ∈ row.support, relabelLabel σ q ∈ QA.map (relabelLabel σ)) ↔
      (∀ q ∈ row.support, q ∈ QA) :=
    ⟨fun h q hq => (relabel_inside_iff hok hQA hsup q hq).mp (h q hq),
      fun h q hq => (relabel_inside_iff hok hQA hsup q hq).mpr (h q hq)⟩
  have hout : (∀ q ∈ row.support, relabelLabel σ q ∉ QA.map (relabelLabel σ)) ↔
      (∀ q ∈ row.support, q ∉ QA) :=
    ⟨fun h q hq hA => h q hq ((relabel_inside_iff hok hQA hsup q hq).mpr hA),
      fun h q hq hA => h q hq ((relabel_inside_iff hok hQA hsup q hq).mp hA)⟩
  rw [hin, hout]
  rfl

/-- `E-SPLIT` clause, forward: a split along `QA` is a split of `σ C` along
    `σ QA`, with the same cut identifiers and the transported output. -/
theorem eval_split_relabel {s t : CodeState} {σ : List (Nat × Nat)} {QA R : List Nat}
    (hwf : EncodingWellFormed s) (hok : relabel_ok s σ)
    (h : Eval (Command.split QA R) s t) :
    Eval (Command.split (QA.map (relabelLabel σ)) R) (relabelState s σ) (relabelState t σ) := by
  have hsub := wf_support_sub hwf
  cases h with
  | split hQAnd hQA hRnd hRdisp hcover hs' =>
      subst hs'
      refine Eval.split ?_ ?_ hRnd ?_ ?_ (relabelState_deleteAll σ R s)
      · exact nodup_map_of_injOn _ (fun a ha b hb hab =>
          relabelLabel_inj hok (hQA a ha) (hQA b hb) hab) hQAnd
      · intro q hq
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
        exact List.mem_map.mpr ⟨a, hQA a ha, rfl⟩
      · intro r hr
        exact (displayed_relabel s σ r).mpr (hRdisp r hr)
      · intro row hrow
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hrow
        exact (relabel_split_cover_iff hok hQA R (hsub a ha)).mpr (hcover a ha)

/-- `E-SPLIT` clause, backward, for a part `QA` inside the namespace: every
    split of `σ C` along `σ QA` is the transport of a split of `C` along
    `QA`. The hypothesis is needed for the same reason as for additions: a
    label outside `Q`, which `σ` fixes, can coincide with the image of one
    inside it. -/
theorem eval_split_of_relabel {s t' : CodeState} {σ : List (Nat × Nat)} {QA R : List Nat}
    (hwf : EncodingWellFormed s) (hok : relabel_ok s σ) (hQA : ∀ q ∈ QA, q ∈ s.Q)
    (h : Eval (Command.split (QA.map (relabelLabel σ)) R) (relabelState s σ) t') :
    ∃ t, Eval (Command.split QA R) s t ∧ t' = relabelState t σ := by
  have hsub := wf_support_sub hwf
  cases h with
  | split hQAnd _ hRnd hRdisp hcover hs' =>
      refine ⟨deleteAll s R, Eval.split ?_ hQA hRnd ?_ ?_ rfl, ?_⟩
      · exact (List.pairwise_map.mp hQAnd).imp (fun hne heq => hne (congrArg _ heq))
      · intro r hr
        exact (displayed_relabel s σ r).mp (hRdisp r hr)
      · intro row hrow
        exact (relabel_split_cover_iff hok hQA R (hsub row hrow)).mp
          (hcover (relabelRow σ row) (List.mem_map.mpr ⟨row, hrow, rfl⟩))
      · rw [hs', relabelState_deleteAll]

/-- The `E-SPLIT` clause of the conjugation law (§4.56): on a well-formed
    state and for a part `QA` inside its namespace, `split_{QA;R} ; relabel_σ`
    and `relabel_σ ; split_{σ QA;R}` have the same evaluations. -/
theorem relabel_split_comm {s t : CodeState} {σ : List (Nat × Nat)} {QA R : List Nat}
    (hwf : EncodingWellFormed s) (hQA : ∀ q ∈ QA, q ∈ s.Q) :
    Eval (Command.seq (Command.split QA R) (Command.relabel σ)) s t ↔
      Eval (Command.seq (Command.relabel σ)
        (Command.split (QA.map (relabelLabel σ)) R)) s t := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
        have hQ : ∀ {t1}, Eval (Command.split QA R) s t1 → t1.Q = s.Q := by
          intro t1 h
          cases h with
          | split _ _ _ _ _ hs' => subst hs'; exact deleteAll_Q R s
        cases h2 with
        | relabel hok hs2 =>
            subst hs2
            have hok0 : relabel_ok s σ := by
              obtain ⟨h1', h2', h3'⟩ := hok
              exact ⟨h1', h2', fun q => (h3' q).trans (by rw [hQ h1])⟩
            exact Eval.seq (Eval.relabel hok0 rfl) (eval_split_relabel hwf hok0 h1)
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h1 with
        | relabel hok hs1 =>
            subst hs1
            obtain ⟨t0, h0, ht⟩ := eval_split_of_relabel hwf hok hQA h2
            subst ht
            have hok0 : relabel_ok t0 σ := by
              cases h0 with
              | split _ _ _ _ _ hs0 =>
                  subst hs0
                  obtain ⟨h1', h2', h3'⟩ := hok
                  exact ⟨h1', h2', fun q => (h3' q).trans (by rw [deleteAll_Q R s])⟩
            exact Eval.seq h0 (Eval.relabel hok0 rfl)

/-- The hypothesis `QA ⊆ Q` of `relabel_split_comm` is needed. On the empty
    two-qubit state with `σ = 0 ↦ 2, 1 ↦ 3`, the label `2` lies outside `Q`
    and `σ` fixes it, so `σ [2] = [2] ⊆ σ(Q)`: the right side
    `relabel_σ ; split_{σ[2];[]}` evaluates, while `split_{[2];[]}` is refused
    on the parent. -/
theorem relabel_split_outside_witness :
    EncodingWellFormed relabelAddWitnessState ∧
    Eval (Command.seq (Command.relabel [(0, 2), (1, 3)])
        (Command.split ([2].map (relabelLabel [(0, 2), (1, 3)])) []))
      relabelAddWitnessState (relabelState relabelAddWitnessState [(0, 2), (1, 3)]) ∧
    ∀ t, ¬ Eval (Command.seq (Command.split [2] []) (Command.relabel [(0, 2), (1, 3)]))
      relabelAddWitnessState t := by
  refine ⟨(wellFormedBool_iff _).mp (by decide), ?_, ?_⟩
  · have hst : relabelState relabelAddWitnessState [(0, 2), (1, 3)] =
        { Q := [2, 3], rows := [], used := [] } := by decide
    have hQA : [2].map (relabelLabel [(0, 2), (1, 3)]) = [2] := by decide
    rw [hQA, hst]
    refine Eval.seq (Eval.relabel ⟨by decide, by decide, fun q => Iff.rfl⟩ hst.symm) ?_
    exact Eval.split (by decide) (fun q hq => by
        rw [List.mem_singleton.mp hq]; decide) (by decide)
      (fun r hr => absurd hr List.not_mem_nil) (fun row hrow => absurd hrow List.not_mem_nil) rfl
  · intro t h
    cases h with
    | seq h1 _ =>
        cases h1 with
        | split _ hQA _ _ _ _ => exact absurd (hQA 2 (by decide)) (by decide)

/-! ### Composition and inverse of relabelings (§4.56) -/

/-- The composite `τ ∘ σ`, given on `σ`'s sources. -/
def relabelCompose (σ τ : List (Nat × Nat)) : List (Nat × Nat) :=
  σ.map (fun p => (p.1, relabelLabel τ p.2))

/-- `τ` is a relabeling given without repetition whose sources are exactly
    the images of `σ`: `dom(τ) = σ(Q)` when `σ` is applicable to `s`. -/
def RelabelAfter (σ τ : List (Nat × Nat)) : Prop :=
  (τ.map Prod.fst).Nodup ∧ (τ.map Prod.snd).Nodup ∧
  ∀ q, q ∈ τ.map Prod.fst ↔ q ∈ σ.map Prod.snd

section compose

variable {s : CodeState} {σ τ : List (Nat × Nat)}

theorem relabelCompose_fst (σ τ : List (Nat × Nat)) :
    (relabelCompose σ τ).map Prod.fst = σ.map Prod.fst := by
  unfold relabelCompose
  rw [List.map_map]
  rfl

theorem relabelCompose_snd (σ τ : List (Nat × Nat)) :
    (relabelCompose σ τ).map Prod.snd = (σ.map Prod.snd).map (relabelLabel τ) := by
  unfold relabelCompose
  rw [List.map_map, List.map_map]
  rfl

/-- The transported namespace is the list of images of `σ`, as a set. -/
theorem mem_relabel_Q_iff (hσ : relabel_ok s σ) (q : Nat) :
    q ∈ s.Q.map (relabelLabel σ) ↔ q ∈ σ.map Prod.snd := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((hσ.2.2 a).mpr ha)
    rw [relabelLabel_of_mem hσ.1 hp]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  · intro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    rw [← relabelLabel_of_mem hσ.1 hp]
    exact List.mem_map.mpr ⟨p.1, (hσ.2.2 p.1).mp (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩

theorem relabel_ok_after (hσ : relabel_ok s σ) (hτ : RelabelAfter σ τ) :
    relabel_ok (relabelState s σ) τ :=
  ⟨hτ.1, hτ.2.1, fun q => (hτ.2.2 q).trans (mem_relabel_Q_iff hσ q).symm⟩

/-- On the namespace, the composite is `τ` after `σ`. -/
theorem relabelLabel_compose (hσ : relabel_ok s σ) {q : Nat} (hq : q ∈ s.Q) :
    relabelLabel (relabelCompose σ τ) q = relabelLabel τ (relabelLabel σ q) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((hσ.2.2 q).mpr hq)
  have hnd : ((relabelCompose σ τ).map Prod.fst).Nodup := by
    rw [relabelCompose_fst]; exact hσ.1
  have hmem : (p.1, relabelLabel τ p.2) ∈ relabelCompose σ τ := List.mem_map.mpr ⟨p, hp, rfl⟩
  rw [relabelLabel_of_mem hnd hmem, relabelLabel_of_mem hσ.1 hp]

theorem relabelCompose_ok (hσ : relabel_ok s σ) (hτ : RelabelAfter σ τ) :
    relabel_ok s (relabelCompose σ τ) := by
  have hok' := relabel_ok_after hσ hτ
  refine ⟨?_, ?_, ?_⟩
  · rw [relabelCompose_fst]; exact hσ.1
  · rw [relabelCompose_snd]
    exact nodup_map_of_injOn _ (fun a ha b hb hab =>
      relabelLabel_inj hok' ((mem_relabel_Q_iff hσ a).mpr ha)
        ((mem_relabel_Q_iff hσ b).mpr hb) hab) hσ.2.1
  · intro q
    rw [relabelCompose_fst]
    exact hσ.2.2 q

/-- `σ` is recovered from the composite when `τ` is applicable after it. -/
theorem relabel_ok_of_compose (hc : relabel_ok s (relabelCompose σ τ)) :
    relabel_ok s σ := by
  obtain ⟨h1, h2, h3⟩ := hc
  rw [relabelCompose_fst] at h1 h3
  rw [relabelCompose_snd] at h2
  exact ⟨h1, (List.pairwise_map.mp h2).imp (fun hne heq => hne (congrArg _ heq)), h3⟩

theorem relabelState_compose (hwf : EncodingWellFormed s) (hσ : relabel_ok s σ) :
    relabelState (relabelState s σ) τ = relabelState s (relabelCompose σ τ) := by
  have hsub := wf_support_sub hwf
  show CodeState.mk ((s.Q.map (relabelLabel σ)).map (relabelLabel τ))
      ((s.rows.map (relabelRow σ)).map (relabelRow τ)) s.used =
    CodeState.mk (s.Q.map (relabelLabel (relabelCompose σ τ)))
      (s.rows.map (relabelRow (relabelCompose σ τ))) s.used
  congr 1
  · rw [List.map_map]
    apply List.map_congr_left
    intro q hq
    exact (relabelLabel_compose hσ hq).symm
  · rw [List.map_map]
    apply List.map_congr_left
    intro row hrow
    show Row.mk row.id row.sector
        (sortNat ((sortNat (row.support.map (relabelLabel σ))).map (relabelLabel τ))) =
      Row.mk row.id row.sector (sortNat (row.support.map (relabelLabel (relabelCompose σ τ))))
    congr 1
    apply sortNat_eq_of_perm
    refine ((sortNat_perm _).map _).trans ?_
    rw [List.map_map]
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro q hq
    exact (relabelLabel_compose hσ (hsub row hrow q hq)).symm

end compose

/-- The composition law of §4.56: on a well-formed state, for `τ` given
    without repetition with `dom(τ)` the image of `σ`,
    `relabel_σ ; relabel_τ` has the same evaluations as `relabel_{τ∘σ}`. -/
theorem relabel_compose_comm {s t : CodeState} {σ τ : List (Nat × Nat)}
    (hwf : EncodingWellFormed s) (hτ : RelabelAfter σ τ) :
    Eval (Command.seq (Command.relabel σ) (Command.relabel τ)) s t ↔
      Eval (Command.relabel (relabelCompose σ τ)) s t := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h1 with
        | relabel hσ hs1 =>
            subst hs1
            cases h2 with
            | relabel _ hs2 =>
                subst hs2
                exact Eval.relabel (relabelCompose_ok hσ hτ) (relabelState_compose hwf hσ)
  · intro h
    cases h with
    | relabel hc hs =>
        subst hs
        have hσ := relabel_ok_of_compose hc
        exact Eval.seq (Eval.relabel hσ rfl)
          (Eval.relabel (relabel_ok_after hσ hτ) (relabelState_compose hwf hσ).symm)

/-- The inverse relabeling: each pair reversed. -/
def relabelInverse (σ : List (Nat × Nat)) : List (Nat × Nat) :=
  σ.map (fun p => (p.2, p.1))

theorem relabelInverse_after {σ : List (Nat × Nat)} (hσ1 : (σ.map Prod.fst).Nodup)
    (hσ2 : (σ.map Prod.snd).Nodup) : RelabelAfter σ (relabelInverse σ) := by
  unfold relabelInverse RelabelAfter
  rw [List.map_map, List.map_map]
  exact ⟨hσ2, hσ1, fun _ => Iff.rfl⟩

/-- A sorted repeat-free list is its own sort. -/
theorem sortNat_of_sorted {l : List Nat} (h : l.Pairwise (· ≤ ·)) : sortNat l = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
    (sortNat_sorted _) h (sortNat_perm l)

/-- The inverse law of §4.56: on a well-formed state to which `σ` is
    applicable, `relabel_σ ; relabel_{σ⁻¹}` has the same evaluations as
    `skip`. -/
theorem relabel_inverse_skip {s t : CodeState} {σ : List (Nat × Nat)}
    (hwf : EncodingWellFormed s) (hσ : relabel_ok s σ) :
    Eval (Command.seq (Command.relabel σ) (Command.relabel (relabelInverse σ))) s t ↔
      Eval Command.skip s t := by
  rw [relabel_compose_comm hwf (relabelInverse_after hσ.1 hσ.2.1)]
  have hc := relabelCompose_ok hσ (relabelInverse_after hσ.1 hσ.2.1)
  have hid : ∀ q ∈ s.Q, relabelLabel (relabelCompose σ (relabelInverse σ)) q = q := by
    intro q hq
    rw [relabelLabel_compose hσ hq]
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((hσ.2.2 q).mpr hq)
    rw [relabelLabel_of_mem hσ.1 hp]
    have hnd : ((relabelInverse σ).map Prod.fst).Nodup := (relabelInverse_after hσ.1 hσ.2.1).1
    exact relabelLabel_of_mem hnd (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hsub := wf_support_sub hwf
  have hsorted : ∀ r ∈ s.rows, r.support.Pairwise (· ≤ ·) := fun r hr =>
    of_decide_eq_true (List.all_eq_true.mp hwf.2.2.2.2.2.1 r hr)
  have hstate : relabelState s (relabelCompose σ (relabelInverse σ)) = s := by
    obtain ⟨Q, rows, used⟩ := s
    show CodeState.mk (Q.map _) (rows.map _) used = CodeState.mk Q rows used
    congr 1
    · conv => rhs; rw [← List.map_id Q]
      exact List.map_congr_left (fun q hq => hid q hq)
    · conv => rhs; rw [← List.map_id rows]
      apply List.map_congr_left
      intro row hrow
      obtain ⟨id, sec, sup⟩ := row
      show Row.mk id sec (sortNat (sup.map _)) = Row.mk id sec sup
      congr 1
      have hmap : sup.map (relabelLabel (relabelCompose σ (relabelInverse σ))) = sup := by
        conv => rhs; rw [← List.map_id sup]
        exact List.map_congr_left (fun q hq => hid q (hsub _ hrow q hq))
      rw [hmap]
      exact sortNat_of_sorted (hsorted _ hrow)
  constructor
  · intro h
    cases h with
    | relabel _ hs => rw [hs, hstate]; exact Eval.skip _
  · intro h
    cases h with
    | skip => exact Eval.relabel hc hstate.symm

/-- A worked instance: the transport of a two-row state along `0 ↦ 5, 1 ↦ 3`. -/
def relabelExampleState : CodeState :=
  { Q := [0, 1], rows := [⟨0, Sector.X, [0, 1]⟩, ⟨1, Sector.Z, [0, 1]⟩], used := [0, 1] }

theorem relabelExample_state :
    relabelState relabelExampleState [(0, 5), (1, 3)] =
      { Q := [5, 3], rows := [⟨0, Sector.X, [3, 5]⟩, ⟨1, Sector.Z, [3, 5]⟩], used := [0, 1] } := by
  decide

theorem relabelExample_eval :
    Eval (Command.relabel [(0, 5), (1, 3)]) relabelExampleState
      (relabelState relabelExampleState [(0, 5), (1, 3)]) :=
  Eval.relabel ⟨by decide, by decide, fun q => by
    show q ∈ [0, 1] ↔ q ∈ [0, 1]
    exact Iff.rfl⟩ rfl

/-- Inapplicability: a relabeling whose sources miss a qubit has no
    derivation. -/
theorem not_eval_relabel_short_domain (t : CodeState) :
    ¬ Eval (Command.relabel [(0, 5)]) relabelExampleState t := by
  intro h
  cases h with
  | relabel hok _ =>
      have h1 : (1 : Nat) ∈ ([(0, 5)] : List (Nat × Nat)).map Prod.fst :=
        (hok.2.2 1).mpr (by decide)
      exact absurd h1 (by decide)

/-! ## `A-QUOTIENT` -/

/-- Two disjoint weight-2 `X` checks swapped by a free `Z₂` action. -/
def quotientExampleState : CodeState :=
  { Q := [0, 1, 2, 3], rows := [⟨0, Sector.X, [0, 1]⟩, ⟨1, Sector.X, [2, 3]⟩], used := [0, 1] }

/-- The action `{id, (0 2)(1 3)}`. -/
def quotientExampleAction : List (List (Nat × Nat)) :=
  [[(0, 0), (1, 1), (2, 2), (3, 3)], [(0, 2), (1, 3), (2, 0), (3, 1)]]

/-- The quotient is a two-qubit state with the one `X` check `{0, 1}`: both
    parent rows project to it and the second is dropped as dependent. -/
theorem quotientExample_state :
    quotientState quotientExampleState quotientExampleAction =
      { Q := [0, 1], rows := [⟨0, Sector.X, [0, 1]⟩], used := [0] } := by
  decide

theorem quotientExample_eval :
    EvalExpr (StateExpr.quotient (StateExpr.base quotientExampleState) quotientExampleAction)
      (quotientState quotientExampleState quotientExampleAction) :=
  EvalExpr.quotient ((wellFormedBool_iff _).mp (by decide)) (by decide) (by decide)
    (by decide) (by decide) (EvalExpr.base _)

/-- A non-free action (a transposition fixing qubits `2` and `3`) has no
    derivation. -/
theorem not_evalExpr_quotient_not_free (t : CodeState) :
    ¬ EvalExpr (StateExpr.quotient (StateExpr.base quotientExampleState)
      [[(0, 0), (1, 1), (2, 2), (3, 3)], [(0, 1), (1, 0), (2, 2), (3, 3)]]) t := by
  intro h
  cases h with
  | quotient _ _ hfree _ _ he0 =>
      cases he0
      exact absurd hfree (by decide)

end CodeCalculus
