import CodeCalculus.CommandEquivalence
import CodeCalculus.Soundness
import CodeCalculus.SplitHadamard

namespace CodeCalculus

/-!
# Conditional permutation of kernel moves over `Eval`

`spec/OPERATIONAL_SEMANTICS.md` §4.10 (`OBL-CROSS-SECTOR-PERMUTATION`).
`KernelObligations.lean` states the permutation facts as
equations on the state functions (`delete_delete_comm`, `delete_add_comm`,
`add_add_ne`). This module lifts them to `Eval`, with the applicability
premises of each order, and mechanizes the four-case analysis of §4.10 for
the three command pairs.

The four cases of §4.10, for two commands over one well-formed state `S`:

1. both orders apply and the results are `≡`-equal;
2. both orders apply and the results are not `≡`-equal;
3. exactly one order applies;
4. neither order applies.

What is here:

* **Delete/delete.** `cmdAgree_delete_delete` (`CommandEquivalence.lean`)
  already gives Case 1 whenever both apply. `eval_delete_delete_iff` adds the
  applicability side: on a well-formed state the sequence applies iff both
  identifiers are displayed and distinct, so for two rows of opposite
  sectors both orders apply iff each deletion applies on `S`, and otherwise
  neither does (Case 4).
* **Delete/add.** `delete_add_results_eq`: whenever both orders apply on a
  well-formed state, the two results are equal (Case 1, never Case 2), for
  any two sectors. `eval_add_delete_to_delete_add`: if the deleted
  identifier is not the identifier the addition mints, then the
  add-then-delete order applying forces the delete-then-add order to apply,
  with the same result; so the reverse single-order case is impossible. The
  hypothesis is needed: `not_cmdEquiv_add_delete_minted` is the mint-binding
  counterexample, and on a well-formed state every displayed identifier
  satisfies it (`ne_canonicalMint_of_displayed`). For a deleted row `ρ` of
  the sector opposite to the added one, `delete_add_applicable_iff` gives the
  side condition: add-then-delete applies iff delete-then-add applies and the
  added support commutes with `ρ`. Case 3 is therefore exactly
  "delete-then-add applies and the support anticommutes with `ρ`"
  (`delete_add_case3_iff`), which is the condition of §4.10 (fixture `W8`).
  `delete_add_cases` assembles the four-case analysis without excluded
  middle.
* **Add/add.** The statement of §4.10 for this pair is not a `CmdEquiv` law
  (`not_cmdEquiv_add_add`): the two orders mint the same two identifiers in
  opposite sector assignments. The statement proved here is the corrected
  one. `add_add_applicable_iff`: for opposite sectors, the sequence applies
  iff each addition applies on `S`, the two supports commute, and the second
  mint is within capacity; `add_add_applicable_comm` makes the condition
  order-independent, so Case 3 never occurs, and anticommuting supports give
  Case 4 (`add_add_not_applicable_of_odd`). `add_add_results_transpose`:
  whenever both orders apply, the results have the same namespace and the
  same `used` list, and one is `≡`-equal to the other with the two minted
  identifiers transposed, while the results themselves are never `≡`-equal
  (Case 2, never Case 1).

No result here reads a distance or a price.
-/

/-! ## Applicability of one addition -/

/-- The premises of `C-ADD-CHECK` on a state, as one proposition. -/
def AddApplies (s : CodeState) (sector : Sector) (support : List Nat) : Prop :=
  supportSubset support s.Q ∧ support.Nodup ∧ support.Pairwise (· ≤ ·) ∧
  (∀ row ∈ s.rows, row.sector = oppositeSector sector →
    supportIntersectionSize support row.support % 2 = 0) ∧
  ¬ inSpanRows s.Q (sectorRows s sector)
      (rowVector s.Q ⟨canonicalMint s.used, sector, support⟩) ∧
  canonicalMint s.used < totalIdentifiers

theorem eval_add_iff {s t : CodeState} {sector : Sector} {support : List Nat} :
    Eval (Command.addStab sector support) s t ↔
      AddApplies s sector support ∧ t = addState s sector support := by
  constructor
  · intro h
    cases h with
    | add h1 h2 h3 h4 h5 h6 h7 => exact ⟨⟨h1, h2, h3, h4, h5, h7⟩, h6⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h7⟩, h6⟩
    exact Eval.add h1 h2 h3 h4 h5 h6 h7

/-- The vector of a row reads only its support. -/
theorem rowVector_support_only (Q : List Nat) (i j : Nat) (σ τ : Sector) (support : List Nat) :
    rowVector Q ⟨i, σ, support⟩ = rowVector Q ⟨j, τ, support⟩ := rfl

theorem eq_oppositeSector_of_ne {σ τ : Sector} (h : σ ≠ τ) : τ = oppositeSector σ := by
  cases σ <;> cases τ <;> first | rfl | exact absurd rfl h

theorem eq_oppositeSector_symm {σ τ : Sector} (h : τ = oppositeSector σ) :
    σ = oppositeSector τ := by
  rw [h, oppositeSector_involutive]

/-- On a well-formed state a displayed identifier is not the next mint. -/
theorem ne_canonicalMint_of_displayed {s : CodeState} {r : Nat} (hwf : EncodingWellFormed s)
    (hd : DisplayedGenerator r s) : r ≠ canonicalMint s.used := by
  obtain ⟨row, hmem, hid⟩ := hd
  intro h
  apply canonicalMint_fresh s.used
  rw [← h, ← hid]
  exact List.contains_iff_mem.mpr (ids_subset_used_of_wf hwf row hmem)

/-- Deletion keeps every `C-ADD-CHECK` premise: it does not change `Q` or
    `used`, and it only removes rows. -/
theorem addApplies_deleteState {s : CodeState} {sector : Sector} {support : List Nat}
    (r : Nat) (h : AddApplies s sector support) : AddApplies (deleteState s r) sector support := by
  obtain ⟨h1, h2, h3, h4, h5, h7⟩ := h
  refine ⟨h1, h2, h3, fun row hrow hs => h4 row (List.mem_filter.mp hrow).1 hs, ?_, h7⟩
  intro hspan
  exact h5 (inSpanRows_of_sublist s.Q (sectorRows_deleteState_sublist s r sector) _ hspan)

/-- Deleting a row of the sector opposite to `sector` leaves the `sector`
    rows unchanged. -/
theorem sectorRows_deleteState_of_other {s : CodeState} (hids : (s.rows.map Row.id).Nodup)
    {row : Row} (hmem : row ∈ s.rows) {sector : Sector} (hσ : row.sector ≠ sector) :
    sectorRows (deleteState s row.id) sector = sectorRows s sector := by
  show (s.rows.filter (fun x => x.id ≠ row.id)).filter (fun x => x.sector = sector) = _
  rw [List.filter_filter]
  apply List.filter_congr
  intro x hx
  by_cases hs : x.sector = sector
  · have hne : x.id ≠ row.id := by
      intro h
      have hx_eq : x = row := id_inj_of_nodup hids hx hmem h
      rw [hx_eq] at hs
      exact hσ hs
    simp [hs, hne]
  · simp [hs]

/-- Undoing `addApplies_deleteState` for a row of the opposite sector: the
    premises on `S` follow from those after deleting the row, together with
    the commutation of the support with the deleted row. -/
theorem addApplies_of_deleteState {s : CodeState} (hids : (s.rows.map Row.id).Nodup)
    {row : Row} (hmem : row ∈ s.rows) {sector : Sector} {support : List Nat}
    (hsec : row.sector = oppositeSector sector)
    (h : AddApplies (deleteState s row.id) sector support)
    (heven : supportIntersectionSize support row.support % 2 = 0) :
    AddApplies s sector support := by
  obtain ⟨h1, h2, h3, h4, h5, h7⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_, h7⟩
  · intro x hx hxs
    by_cases hxid : x.id = row.id
    · rw [id_inj_of_nodup hids hx hmem hxid]
      exact heven
    · exact h4 x (List.mem_filter.mpr ⟨hx, decide_eq_true hxid⟩) hxs
  · have e := sectorRows_deleteState_of_other hids hmem
      (show row.sector ≠ sector by rw [hsec]; exact oppositeSector_ne sector)
    intro hspan
    apply h5
    rw [e]
    exact hspan

/-! ## Independence across one addition -/

theorem rowById_addState {s : CodeState} {r : Nat} (sector : Sector) (support : List Nat)
    (hd : DisplayedGenerator r s) :
    rowById (addState s sector support) r = rowById s r := by
  show (s.rows ++ _).find? _ = s.rows.find? _
  rw [List.find?_append]
  cases h : s.rows.find? (fun row => decide (row.id = r)) with
  | none =>
      obtain ⟨row, hmem, hid⟩ := hd
      have := List.find?_eq_none.mp h row hmem
      simp [hid] at this
  | some row => rfl

/-- Independence of a displayed row after an addition implies its
    independence before: the addition only adds a peer. -/
theorem independentGenerator_of_addState {s : CodeState} {r : Nat} {sector : Sector}
    {support : List Nat} (hd : DisplayedGenerator r s)
    (h : IndependentGenerator r (addState s sector support)) : IndependentGenerator r s := by
  unfold IndependentGenerator at h ⊢
  rw [rowById_addState sector support hd] at h
  cases hrow : rowById s r with
  | none =>
      rw [hrow] at h
      exact h
  | some row =>
      rw [hrow] at h
      intro hspan
      apply h
      show inSpanRows s.Q ((s.rows ++ _).filter _) _
      rw [List.filter_append]
      exact inSpanRows_of_sublist s.Q (List.sublist_append_left _ _) _ hspan

/-- An addition in another sector keeps a displayed row independent. -/
theorem independentGenerator_addState_other {s : CodeState} (hids : (s.rows.map Row.id).Nodup)
    {row : Row} (hmem : row ∈ s.rows) {sector : Sector} {support : List Nat}
    (hsec : row.sector ≠ sector) (h : IndependentGenerator row.id s) :
    IndependentGenerator row.id (addState s sector support) := by
  have hd : DisplayedGenerator row.id s := ⟨row, hmem, rfl⟩
  unfold IndependentGenerator at h ⊢
  rw [rowById_addState sector support hd]
  rw [rowById_of_mem s hids row hmem] at h ⊢
  intro hspan
  apply h
  have e : (addState s sector support).rows.filter
      (fun r' => r'.sector = row.sector ∧ r'.id ≠ row.id) =
      s.rows.filter (fun r' => r'.sector = row.sector ∧ r'.id ≠ row.id) := by
    rw [addState_rows, List.filter_append]
    have hnil : [addRow s sector support].filter
        (fun r' => r'.sector = row.sector ∧ r'.id ≠ row.id) = [] := by
      simp [addRow, Ne.symm hsec]
    rw [hnil, List.append_nil]
  rw [e] at hspan
  exact hspan

/-! ## Delete/delete -/

/-- On a well-formed state, `delete r1; delete r2` applies iff both
    identifiers are displayed and distinct. -/
theorem eval_delete_delete_iff {s : CodeState} {r1 r2 : Nat} (hwf : EncodingWellFormed s) :
    (∃ t, Eval (Command.seq (Command.delete r1) (Command.delete r2)) s t) ↔
      DisplayedGenerator r1 s ∧ DisplayedGenerator r2 s ∧ r1 ≠ r2 := by
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨u, h1, h2⟩ := (eval_seq_iff _ _ s t).mp h
    obtain ⟨hd1, hu⟩ := (eval_delete_iff_of_wf hwf).mp h1
    subst hu
    obtain ⟨hd2, _⟩ := (eval_delete_iff_of_wf (wf_deleteState s r1 hwf)).mp h2
    obtain ⟨hd2s, hne⟩ := displayed_deleteState_iff.mp hd2
    exact ⟨hd1, hd2s, fun h => hne h.symm⟩
  · rintro ⟨hd1, hd2, hne⟩
    exact ⟨_, Eval.seq ((eval_delete_iff_of_wf hwf).mpr ⟨hd1, rfl⟩)
      ((eval_delete_iff_of_wf (wf_deleteState s r1 hwf)).mpr
        ⟨displayed_deleteState_iff.mpr ⟨hd2, fun h => hne h.symm⟩, rfl⟩)⟩

/-- Delete/delete for two distinct identifiers (in particular two rows of
    opposite sectors): the sequence applies iff each deletion applies on `S`.
    With `cmdAgree_delete_delete` this is §4.10's delete/delete case: Case 1
    when both apply, Case 4 otherwise. -/
theorem delete_delete_applicable_iff {s : CodeState} {r1 r2 : Nat} (hwf : EncodingWellFormed s)
    (hne : r1 ≠ r2) :
    (∃ t, Eval (Command.seq (Command.delete r1) (Command.delete r2)) s t) ↔
      (∃ t, Eval (Command.delete r1) s t) ∧ (∃ t, Eval (Command.delete r2) s t) := by
  rw [eval_delete_delete_iff hwf]
  constructor
  · rintro ⟨hd1, hd2, _⟩
    exact ⟨⟨_, (eval_delete_iff_of_wf hwf).mpr ⟨hd1, rfl⟩⟩,
      ⟨_, (eval_delete_iff_of_wf hwf).mpr ⟨hd2, rfl⟩⟩⟩
  · rintro ⟨⟨t1, h1⟩, ⟨t2, h2⟩⟩
    exact ⟨((eval_delete_iff_of_wf hwf).mp h1).1, ((eval_delete_iff_of_wf hwf).mp h2).1, hne⟩

/-! ## Delete/add -/

/-- The delete-then-add order, unfolded. -/
theorem eval_delete_add_iff {s t : CodeState} {r : Nat} {sector : Sector} {support : List Nat} :
    Eval (Command.seq (Command.delete r) (Command.addStab sector support)) s t ↔
      DisplayedGenerator r s ∧ IndependentGenerator r s ∧
        AddApplies (deleteState s r) sector support ∧
        t = addState (deleteState s r) sector support := by
  rw [eval_seq_iff]
  constructor
  · rintro ⟨u, h1, h2⟩
    cases h1 with
    | delete hd hi hu =>
        subst hu
        obtain ⟨ha, ht⟩ := eval_add_iff.mp h2
        exact ⟨hd, hi, ha, ht⟩
  · rintro ⟨hd, hi, ha, ht⟩
    exact ⟨_, Eval.delete hd hi rfl, eval_add_iff.mpr ⟨ha, ht⟩⟩

/-- The add-then-delete order, unfolded. -/
theorem eval_add_delete_iff {s t : CodeState} {r : Nat} {sector : Sector} {support : List Nat} :
    Eval (Command.seq (Command.addStab sector support) (Command.delete r)) s t ↔
      AddApplies s sector support ∧
        DisplayedGenerator r (addState s sector support) ∧
        IndependentGenerator r (addState s sector support) ∧
        t = deleteState (addState s sector support) r := by
  rw [eval_seq_iff]
  constructor
  · rintro ⟨u, h1, h2⟩
    obtain ⟨ha, hu⟩ := eval_add_iff.mp h1
    subst hu
    cases h2 with
    | delete hd hi ht => exact ⟨ha, hd, hi, ht⟩
  · rintro ⟨ha, hd, hi, ht⟩
    exact ⟨_, eval_add_iff.mpr ⟨ha, rfl⟩, Eval.delete hd hi ht⟩

/-- Delete/add, Case 1 and never Case 2: on a well-formed state, whenever
    both orders apply their results are equal, for any two sectors. -/
theorem delete_add_results_eq {s t1 t2 : CodeState} {r : Nat} {sector : Sector}
    {support : List Nat} (hwf : EncodingWellFormed s)
    (h1 : Eval (Command.seq (Command.delete r) (Command.addStab sector support)) s t1)
    (h2 : Eval (Command.seq (Command.addStab sector support) (Command.delete r)) s t2) :
    t1 = t2 := by
  obtain ⟨hd, _, _, ht1⟩ := eval_delete_add_iff.mp h1
  obtain ⟨_, _, _, ht2⟩ := eval_add_delete_iff.mp h2
  rw [ht1, ht2]
  exact (delete_add_comm s r sector support (ne_canonicalMint_of_displayed hwf hd)).symm

/-- Delete/add, no reverse single-order case: when the deleted identifier is
    not the one the addition mints, add-then-delete applying forces
    delete-then-add to apply, with the same result. No well-formedness and
    no sector hypothesis is needed. -/
theorem eval_add_delete_to_delete_add {s t : CodeState} {r : Nat} {sector : Sector}
    {support : List Nat} (hr : r ≠ canonicalMint s.used)
    (h : Eval (Command.seq (Command.addStab sector support) (Command.delete r)) s t) :
    Eval (Command.seq (Command.delete r) (Command.addStab sector support)) s t := by
  obtain ⟨ha, hd, hi, ht⟩ := eval_add_delete_iff.mp h
  have hds : DisplayedGenerator r s := by
    obtain ⟨row, hmem, hid⟩ := hd
    rcases List.mem_append.mp hmem with hm | hm
    · exact ⟨row, hm, hid⟩
    · rw [List.mem_singleton] at hm
      subst hm
      exact absurd hid.symm hr
  refine eval_delete_add_iff.mpr ⟨hds, independentGenerator_of_addState hds hi,
    addApplies_deleteState r ha, ?_⟩
  rw [ht]
  exact delete_add_comm s r sector support hr

/-- The same on a well-formed state, for a displayed identifier. -/
theorem eval_add_delete_to_delete_add_of_displayed {s t : CodeState} {r : Nat}
    {sector : Sector} {support : List Nat} (hwf : EncodingWellFormed s)
    (hd : DisplayedGenerator r s)
    (h : Eval (Command.seq (Command.addStab sector support) (Command.delete r)) s t) :
    Eval (Command.seq (Command.delete r) (Command.addStab sector support)) s t :=
  eval_add_delete_to_delete_add (ne_canonicalMint_of_displayed hwf hd) h

/-- Delete/add across sectors, the side condition of §4.10: for a displayed
    row `ρ` of the sector opposite to the added one, add-then-delete applies
    iff delete-then-add applies and the added support commutes with `ρ`. -/
theorem delete_add_applicable_iff {s : CodeState} (hwf : EncodingWellFormed s) {row : Row}
    (hmem : row ∈ s.rows) {sector : Sector} {support : List Nat}
    (hsec : row.sector = oppositeSector sector) :
    (∃ t, Eval (Command.seq (Command.addStab sector support) (Command.delete row.id)) s t) ↔
      (∃ t, Eval (Command.seq (Command.delete row.id) (Command.addStab sector support)) s t) ∧
        supportIntersectionSize support row.support % 2 = 0 := by
  have hids : (s.rows.map Row.id).Nodup := hwf.2.1
  have hd : DisplayedGenerator row.id s := ⟨row, hmem, rfl⟩
  constructor
  · rintro ⟨t, h⟩
    refine ⟨⟨t, eval_add_delete_to_delete_add_of_displayed hwf hd h⟩, ?_⟩
    exact (eval_add_delete_iff.mp h).1.2.2.2.1 row hmem hsec
  · rintro ⟨⟨t, h⟩, heven⟩
    obtain ⟨_, hi, ha', _⟩ := eval_delete_add_iff.mp h
    have ha := addApplies_of_deleteState hids hmem hsec ha' heven
    have hsec' : row.sector ≠ sector := by rw [hsec]; exact oppositeSector_ne sector
    refine ⟨_, eval_add_delete_iff.mpr ⟨ha, ?_, independentGenerator_addState_other hids hmem
      hsec' hi, rfl⟩⟩
    exact ⟨row, List.mem_append_left _ hmem, rfl⟩

/-- Delete/add across sectors, Case 3 exactly: delete-then-add applies and
    add-then-delete does not iff delete-then-add applies and the added
    support anticommutes with the deleted row (fixture `W8`). -/
theorem delete_add_case3_iff {s : CodeState} (hwf : EncodingWellFormed s) {row : Row}
    (hmem : row ∈ s.rows) {sector : Sector} {support : List Nat}
    (hsec : row.sector = oppositeSector sector) :
    ((∃ t, Eval (Command.seq (Command.delete row.id) (Command.addStab sector support)) s t) ∧
      ¬ ∃ t, Eval (Command.seq (Command.addStab sector support) (Command.delete row.id)) s t) ↔
      (∃ t, Eval (Command.seq (Command.delete row.id) (Command.addStab sector support)) s t) ∧
        supportIntersectionSize support row.support % 2 = 1 := by
  rw [delete_add_applicable_iff hwf hmem hsec]
  constructor
  · rintro ⟨hda, hno⟩
    refine ⟨hda, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (supportIntersectionSize support row.support) with h0 | h1
    · exact absurd ⟨hda, h0⟩ hno
    · exact h1
  · rintro ⟨hda, hodd⟩
    refine ⟨hda, fun ⟨_, h0⟩ => ?_⟩
    omega

/-- The four-case analysis of §4.10 for a deletion and an addition across
    sectors, without excluded middle. If delete-then-add applies, either both
    orders apply with equal results (Case 1) or add-then-delete does not and
    the support anticommutes with the deleted row (Case 3). If
    delete-then-add does not apply, neither order does (Case 4). Case 2 and
    the reverse single-order case do not occur. -/
theorem delete_add_cases {s : CodeState} (hwf : EncodingWellFormed s) {row : Row}
    (hmem : row ∈ s.rows) {sector : Sector} {support : List Nat}
    (hsec : row.sector = oppositeSector sector) :
    ((∃ t, Eval (Command.seq (Command.delete row.id) (Command.addStab sector support)) s t) →
      ((∃ t, Eval (Command.seq (Command.addStab sector support) (Command.delete row.id)) s t) ∧
        ∀ t1 t2,
          Eval (Command.seq (Command.delete row.id) (Command.addStab sector support)) s t1 →
          Eval (Command.seq (Command.addStab sector support) (Command.delete row.id)) s t2 →
          t1 = t2) ∨
      ((¬ ∃ t, Eval (Command.seq (Command.addStab sector support) (Command.delete row.id)) s t) ∧
        supportIntersectionSize support row.support % 2 = 1)) ∧
    ((¬ ∃ t, Eval (Command.seq (Command.delete row.id) (Command.addStab sector support)) s t) →
      ¬ ∃ t, Eval (Command.seq (Command.addStab sector support) (Command.delete row.id)) s t) := by
  refine ⟨fun hda => ?_, fun hno ⟨t, h⟩ =>
    hno ⟨t, eval_add_delete_to_delete_add_of_displayed hwf ⟨row, hmem, rfl⟩ h⟩⟩
  rcases Nat.mod_two_eq_zero_or_one (supportIntersectionSize support row.support) with h0 | h1
  · exact Or.inl ⟨(delete_add_applicable_iff hwf hmem hsec).mpr ⟨hda, h0⟩,
      fun _ _ ht1 ht2 => delete_add_results_eq hwf ht1 ht2⟩
  · exact Or.inr ⟨((delete_add_case3_iff hwf hmem hsec).mpr ⟨hda, h1⟩).2, h1⟩

/-! ## Add/add -/

/-- The second addition's premises, after a first addition in the opposite
    sector. -/
theorem addApplies_addState_iff {s : CodeState} {σ τ : Sector} {a b : List Nat}
    (hτ : τ = oppositeSector σ) (ha : AddApplies s σ a) :
    AddApplies (addState s σ a) τ b ↔
      AddApplies s τ b ∧ supportIntersectionSize b a % 2 = 0 ∧
        canonicalMint (s.used ++ [canonicalMint s.used]) < totalIdentifiers := by
  have hστ : σ = oppositeSector τ := eq_oppositeSector_symm hτ
  have hne : σ ≠ τ := by rw [hτ]; exact (oppositeSector_ne σ).symm
  have hsec : sectorRows (addState s σ a) τ = sectorRows s τ := by
    unfold sectorRows
    rw [addState_rows, List.filter_append]
    have hnil : [addRow s σ a].filter (fun x => x.sector = τ) = [] := by
      simp [addRow, hne]
    rw [hnil, List.append_nil]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h7⟩
    refine ⟨⟨h1, h2, h3, fun row hrow hs => h4 row (List.mem_append_left _ hrow) hs, ?_,
      ha.2.2.2.2.2⟩, ?_, h7⟩
    · intro hspan
      apply h5
      rw [hsec]
      exact hspan
    · exact h4 (addRow s σ a) (List.mem_append_right _ (List.mem_singleton_self _)) hστ
  · rintro ⟨⟨h1, h2, h3, h4, h5, _⟩, heven, hcap⟩
    refine ⟨h1, h2, h3, ?_, ?_, hcap⟩
    · intro row hrow hs
      rcases List.mem_append.mp hrow with hm | hm
      · exact h4 row hm hs
      · rw [List.mem_singleton] at hm
        subst hm
        exact heven
    · intro hspan
      apply h5
      rw [hsec] at hspan
      exact hspan

/-- Add/add across sectors: the sequence applies iff each addition applies
    on `S`, the supports commute, and the second mint is within capacity. -/
theorem add_add_applicable_iff {s : CodeState} {σ τ : Sector} {a b : List Nat}
    (hτ : τ = oppositeSector σ) :
    (∃ t, Eval (Command.seq (Command.addStab σ a) (Command.addStab τ b)) s t) ↔
      AddApplies s σ a ∧ AddApplies s τ b ∧ supportIntersectionSize a b % 2 = 0 ∧
        canonicalMint (s.used ++ [canonicalMint s.used]) < totalIdentifiers := by
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨u, h1, h2⟩ := (eval_seq_iff _ _ s t).mp h
    obtain ⟨ha, hu⟩ := eval_add_iff.mp h1
    subst hu
    obtain ⟨hb, _⟩ := eval_add_iff.mp h2
    obtain ⟨hb', heven, hcap⟩ := (addApplies_addState_iff hτ ha).mp hb
    refine ⟨ha, hb', ?_, hcap⟩
    rw [supportIntersectionSize_comm a b ha.2.1 hb'.2.1]
    exact heven
  · rintro ⟨ha, hb, heven, hcap⟩
    have heven' : supportIntersectionSize b a % 2 = 0 := by
      rw [supportIntersectionSize_comm b a hb.2.1 ha.2.1]
      exact heven
    exact ⟨_, Eval.seq (eval_add_iff.mpr ⟨ha, rfl⟩)
      (eval_add_iff.mpr ⟨(addApplies_addState_iff hτ ha).mpr ⟨hb, heven', hcap⟩, rfl⟩)⟩

/-- Add/add across sectors: applicability does not depend on the order, so
    Case 3 never occurs. -/
theorem add_add_applicable_comm {s : CodeState} {σ τ : Sector} {a b : List Nat}
    (hτ : τ = oppositeSector σ) :
    (∃ t, Eval (Command.seq (Command.addStab σ a) (Command.addStab τ b)) s t) ↔
      (∃ t, Eval (Command.seq (Command.addStab τ b) (Command.addStab σ a)) s t) := by
  rw [add_add_applicable_iff hτ, add_add_applicable_iff (eq_oppositeSector_symm hτ)]
  constructor
  · rintro ⟨ha, hb, heven, hcap⟩
    refine ⟨hb, ha, ?_, hcap⟩
    rw [supportIntersectionSize_comm b a hb.2.1 ha.2.1]
    exact heven
  · rintro ⟨hb, ha, heven, hcap⟩
    refine ⟨ha, hb, ?_, hcap⟩
    rw [supportIntersectionSize_comm a b ha.2.1 hb.2.1]
    exact heven

/-- Add/add across sectors, Case 4: when each addition applies on `S` but
    the supports anticommute, neither order applies. -/
theorem add_add_not_applicable_of_odd {s : CodeState} {σ τ : Sector} {a b : List Nat}
    (hτ : τ = oppositeSector σ) (hodd : supportIntersectionSize a b % 2 = 1) :
    (¬ ∃ t, Eval (Command.seq (Command.addStab σ a) (Command.addStab τ b)) s t) ∧
      ¬ ∃ t, Eval (Command.seq (Command.addStab τ b) (Command.addStab σ a)) s t := by
  have h1 : ¬ ∃ t, Eval (Command.seq (Command.addStab σ a) (Command.addStab τ b)) s t := by
    intro h
    have := ((add_add_applicable_iff hτ).mp h).2.2.1
    omega
  exact ⟨h1, fun h => h1 ((add_add_applicable_comm hτ).mpr h)⟩

/-- Swap two identifiers. -/
def swapId (i j x : Nat) : Nat := if x = i then j else if x = j then i else x

/-- Transpose two row identifiers of a state; `Q` and `used` are unchanged. -/
def transposeIds (i j : Nat) (t : CodeState) : CodeState :=
  { t with rows := t.rows.map (fun row => { row with id := swapId i j row.id }) }

theorem transposeIds_rows_of_fresh (i j : Nat) (rows : List Row)
    (h : ∀ row ∈ rows, row.id ≠ i ∧ row.id ≠ j) :
    rows.map (fun row => { row with id := swapId i j row.id }) = rows := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
      rw [List.map_cons, ih (fun row hr => h row (List.mem_cons_of_mem _ hr))]
      have hx := h x (List.mem_cons_self ..)
      have : swapId i j x.id = x.id := by
        unfold swapId
        simp [hx.1, hx.2]
      rw [this]

/-- Add/add across sectors, Case 2 and never Case 1, with the corrected
    statement. When both orders apply on a well-formed state, the two
    results have the same namespace and the same `used` list; the second is
    `≡`-equal to the first with the two minted identifiers transposed; and
    the two results are not `≡`-equal. -/
theorem add_add_results_transpose {s t1 t2 : CodeState} {σ τ : Sector} {a b : List Nat}
    (hwf : EncodingWellFormed s) (hτ : τ = oppositeSector σ)
    (h1 : Eval (Command.seq (Command.addStab σ a) (Command.addStab τ b)) s t1)
    (h2 : Eval (Command.seq (Command.addStab τ b) (Command.addStab σ a)) s t2) :
    t2.Q = t1.Q ∧ t2.used = t1.used ∧
      (t2 ≡ transposeIds (canonicalMint s.used)
        (canonicalMint (s.used ++ [canonicalMint s.used])) t1) ∧
      ¬ (t1 ≡ t2) := by
  have hne : σ ≠ τ := by rw [hτ]; exact (oppositeSector_ne σ).symm
  obtain ⟨u1, h1a, h1b⟩ := (eval_seq_iff _ _ s t1).mp h1
  obtain ⟨_, hu1⟩ := eval_add_iff.mp h1a
  subst hu1
  obtain ⟨_, ht1⟩ := eval_add_iff.mp h1b
  subst ht1
  obtain ⟨u2, h2a, h2b⟩ := (eval_seq_iff _ _ s t2).mp h2
  obtain ⟨_, hu2⟩ := eval_add_iff.mp h2a
  subst hu2
  obtain ⟨_, ht2⟩ := eval_add_iff.mp h2b
  subst ht2
  -- The two minted identifiers.
  have hi1 : canonicalMint s.used ∉ s.used :=
    fun h => canonicalMint_fresh s.used (List.contains_iff_mem.mpr h)
  have hi2 : canonicalMint (s.used ++ [canonicalMint s.used]) ∉
      s.used ++ [canonicalMint s.used] :=
    fun h => canonicalMint_fresh _ (List.contains_iff_mem.mpr h)
  have hi12 : canonicalMint s.used ≠ canonicalMint (s.used ++ [canonicalMint s.used]) :=
    fun h => hi2 (by rw [← h]; exact List.mem_append_right _ (List.mem_singleton_self _))
  have hfresh : ∀ row ∈ s.rows, row.id ≠ canonicalMint s.used ∧
      row.id ≠ canonicalMint (s.used ++ [canonicalMint s.used]) := by
    intro row hrow
    have hu := ids_subset_used_of_wf hwf row hrow
    exact ⟨fun h => hi1 (h ▸ hu), fun h => hi2 (h ▸ List.mem_append_left _ hu)⟩
  have hs1 : swapId (canonicalMint s.used) (canonicalMint (s.used ++ [canonicalMint s.used]))
      (canonicalMint s.used) = canonicalMint (s.used ++ [canonicalMint s.used]) := by
    unfold swapId
    simp
  have hs2 : swapId (canonicalMint s.used) (canonicalMint (s.used ++ [canonicalMint s.used]))
      (canonicalMint (s.used ++ [canonicalMint s.used])) = canonicalMint s.used := by
    unfold swapId
    simp [Ne.symm hi12]
  refine ⟨rfl, rfl, ⟨fun _ => Iff.rfl, fun row => ?_, fun _ => Iff.rfl⟩, ?_⟩
  · have hT : (transposeIds (canonicalMint s.used)
        (canonicalMint (s.used ++ [canonicalMint s.used])) (addState (addState s σ a) τ b)).rows =
        s.rows ++ [⟨canonicalMint (s.used ++ [canonicalMint s.used]), σ, a⟩] ++
          [⟨canonicalMint s.used, τ, b⟩] := by
      show List.map _ (s.rows ++ [⟨canonicalMint s.used, σ, a⟩] ++
        [⟨canonicalMint (s.used ++ [canonicalMint s.used]), τ, b⟩]) = _
      rw [List.map_append, List.map_append, transposeIds_rows_of_fresh _ _ s.rows hfresh]
      simp only [List.map_cons, List.map_nil, hs1, hs2]
    have h2r : (addState (addState s τ b) σ a).rows = s.rows ++ [⟨canonicalMint s.used, τ, b⟩] ++
        [⟨canonicalMint (s.used ++ [canonicalMint s.used]), σ, a⟩] := rfl
    rw [row_contains_iff_mem, row_contains_iff_mem, hT, h2r]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
  · intro heq
    have hmem : (⟨canonicalMint s.used, σ, a⟩ : Row) ∈
        (addState (addState s σ a) τ b).rows :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
    have hc := (heq.2.1 _).mp ((row_contains_iff_mem _ _).mpr hmem)
    rw [row_contains_iff_mem] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact (hfresh _ hc).1 rfl
      · rw [List.mem_singleton] at hc
        exact hne (congrArg Row.sector hc)
    · rw [List.mem_singleton] at hc
      exact hi12 (congrArg Row.id hc)

end CodeCalculus
