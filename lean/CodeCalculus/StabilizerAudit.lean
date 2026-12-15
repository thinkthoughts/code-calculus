import CodeCalculus.StabilizerCells

/-!
# Re-discharge evidence for the stabilizer-sort kernel (line `stdStab-1`)

Lean companion to `spec/OPERATIONAL_SEMANTICS.md` §4.95, the dated
re-discharge audit of `OBL-JUDGMENT-SOUNDNESS` and `OBL-JUDGMENT-TRANSPORT`
on the stabilizer sort, modelled on §4.40, with the kernel laws that audit
leans on:

* **Partial-inverse laws** (`OBL-PARTIAL-INVERSE-LAWS` on the stabilizer
  sort). Add-then-delete of the minted row restores `Q` and the rows exactly,
  with `used` grown by the retired identifier (`add_then_delete_state`,
  `xeval_add_then_delete`, `xeval_add_then_delete_result`,
  `add_then_delete_used_grows`). Delete-then-add of the same Pauli pair is
  applicable on a well-formed state and restores the row space, with a fresh
  identifier (`xeval_delete_then_add`, `delete_then_add_span_iff`,
  `delete_then_add_used`).
* **Direct-sum laws** (`OBL-DIRECT-SUM-LAWS`): associativity as an equality
  (`stabDirectSum_assoc`), commutativity up to `≡` (`StabEquiv`,
  `stabDirectSum_comm_equiv`).
* **Frame law, deletion clause** (`OBL-FRAME-LAW`): on well-formed summands
  with disjoint `Q` and `used`, `sdelete r` applies to `a ⊕ b` iff `r` is
  displayed in one summand, never both (`stab_frame_delete_applicable`,
  `stab_frame_delete_not_both`), and it is then that summand's deletion,
  applicable to the summand, beside the untouched other summand
  (`xeval_stab_frame_delete_left`, `xeval_stab_frame_delete_right`; the state
  equalities `stab_frame_delete_left`, `stab_frame_delete_right`).
* **Transport** (`OBL-JUDGMENT-TRANSPORT`, positive half, single polarity):
  along a chain of additions and skips every logical of the end state is a
  logical of the start, so `d` does not fall (`addChain_logical`,
  `addChain_dist`); along a chain of deletions and skips every logical of the
  start is a logical of the end, so `d` does not rise (`deleteChain_logical`,
  `deleteChain_dist`). `n` is carried along both (`Q` is unchanged).

No `sorry`, no axiom.
-/

namespace CodeCalculus

open Symplectic StabilizerKernel StabilizerCells

namespace StabilizerAudit

/-! ## Partial-inverse laws -/

theorem filter_ne_fresh (t : StabState) (h : t.ListWF) :
    t.rows.filter (fun row => row.id ≠ canonicalMint t.used) = t.rows :=
  List.filter_eq_self.mpr (fun row hr => decide_eq_true (fun he =>
    canonicalMint_fresh t.used (List.contains_iff_mem.mpr (he ▸ h.2.2.1 row hr))))

/-- Add-then-delete of the minted row: `Q` and the rows are restored; `used`
    keeps the retired identifier. -/
theorem add_then_delete_state (t : StabState) (h : t.ListWF) (x z : List Nat) :
    stabDeleteState (stabAddState t x z) (canonicalMint t.used) =
      ⟨t.Q, t.rows, t.used ++ [canonicalMint t.used]⟩ := by
  show (⟨t.Q, (t.rows ++ [stabAddRow t x z]).filter (fun row => row.id ≠ canonicalMint t.used),
    t.used ++ [canonicalMint t.used]⟩ : StabState) = _
  have hdrop : [stabAddRow t x z].filter (fun row => row.id ≠ canonicalMint t.used) = [] := by
    simp [stabAddRow]
  rw [List.filter_append, filter_ne_fresh t h, hdrop, List.append_nil]

/-- The add-then-delete sequence applies on a well-formed state whenever the
    addition does. -/
theorem xeval_add_then_delete (t : StabState) (hwf : t.WellFormed) {x z : List Nat}
    (hp : AddPremise t x z) (hcap : canonicalMint t.used < totalIdentifiers) :
    XEval (XCommand.xseq (XCommand.sadd x z) (XCommand.sdelete (canonicalMint t.used)))
      (SortedState.stab t) (SortedState.stab ⟨t.Q, t.rows, t.used ++ [canonicalMint t.used]⟩) := by
  refine XEval.xseq (XEval.sadd hp.subX hp.subZ hp.ndX hp.ndZ hp.srtX hp.srtZ hp.comm hp.span hcap)
    ?_
  rw [← add_then_delete_state t hwf.1 x z]
  have hmem : stabAddRow t x z ∈ (stabAddState t x z).rows :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  exact XEval.sdelete ⟨stabAddRow t x z, hmem, rfl,
    (wf_stabAddState t x z hwf hp).2.2 _ hmem⟩

/-- Every add-then-delete evaluation ends at the restored state. -/
theorem xeval_add_then_delete_result {t : StabState} (h : t.ListWF) {x z : List Nat}
    {y : SortedState}
    (he : XEval (XCommand.xseq (XCommand.sadd x z) (XCommand.sdelete (canonicalMint t.used)))
      (SortedState.stab t) y) :
    y = SortedState.stab ⟨t.Q, t.rows, t.used ++ [canonicalMint t.used]⟩ := by
  cases he with
  | xseq h1 h2 =>
      cases h1 with
      | sadd =>
          cases h2 with
          | sdelete _ => rw [add_then_delete_state t h x z]

/-- The endpoint is not `≡` to the start: `used` has grown by the retired
    identifier, which was not in `used` before. -/
theorem add_then_delete_used_grows (t : StabState) :
    canonicalMint t.used ∉ t.used ∧ canonicalMint t.used ∈ t.used ++ [canonicalMint t.used] :=
  ⟨fun hm => canonicalMint_fresh t.used (List.contains_iff_mem.mpr hm),
    List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩

/-- Delete-then-add of the same Pauli pair applies on a well-formed state with
    capacity for one mint. -/
theorem xeval_delete_then_add (t : StabState) (h : t.WellFormed) (r : PauliRow)
    (hr : r ∈ t.rows) (hcap : canonicalMint t.used < totalIdentifiers) :
    XEval (XCommand.xseq (XCommand.sdelete r.id) (XCommand.sadd r.x r.z)) (SortedState.stab t)
      (SortedState.stab (stabAddState (stabDeleteState t r.id) r.x r.z)) := by
  obtain ⟨hsx, hsz⟩ := h.1.2.2.2.1 r hr
  obtain ⟨hnx, hnz, hpx, hpz⟩ := h.1.2.2.2.2 r hr
  refine XEval.xseq (XEval.sdelete ⟨r, hr, rfl, h.2.2 r hr⟩) ?_
  exact XEval.sadd hsx hsz hnx hnz hpx hpz
    (fun row hrow => h.2.1 r hr row (List.mem_filter.mp hrow).1) (h.2.2 r hr) hcap

/-- Delete-then-add mints a fresh identifier: `used` grows by one. -/
theorem delete_then_add_used (t : StabState) (r : PauliRow) :
    (stabAddState (stabDeleteState t r.id) r.x r.z).used = t.used ++ [canonicalMint t.used] :=
  rfl

/-- Delete-then-add restores the row space. -/
theorem delete_then_add_span_iff (t : StabState) (h : t.WellFormed) (r : PauliRow)
    (hr : r ∈ t.rows) (v : List Bool) (hv : v.length = 2 * t.Q.length) :
    InSpan (2 * t.Q.length) (stabAddState (stabDeleteState t r.id) r.x r.z).vecs v ↔
      InSpan (2 * t.Q.length) t.vecs v := by
  have hvecs : (stabAddState (stabDeleteState t r.id) r.x r.z).vecs =
      (t.rows.filter (fun x => x.id ≠ r.id)).map (symVec t.Q) ++ [symVec t.Q r] :=
    List.map_append ..
  have hlen' : ∀ u ∈ (t.rows.filter (fun x => x.id ≠ r.id)).map (symVec t.Q) ++
      [symVec t.Q r], u.length = 2 * t.Q.length := by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact length_vecs_of t.Q _ u hu
    · rw [List.mem_singleton.mp hu]; exact length_symVec t.Q r
  rw [hvecs]
  constructor
  · intro hin
    refine inSpan_trans _ _ _ hlen' t.length_vecs ?_ hv hin
    intro u hu
    apply inSpan_of_mem _ _ _ t.length_vecs
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hu
      exact List.mem_map_of_mem (List.mem_filter.mp hr').1
    · rw [List.mem_singleton.mp hu]
      exact List.mem_map_of_mem hr
  · intro hin
    refine inSpan_trans _ _ _ t.length_vecs hlen' ?_ hv hin
    intro u hu
    apply inSpan_of_mem _ _ _ hlen'
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hu
    by_cases hid : r'.id = r.id
    · have := SymplecticHalving.inj_of_nodup_map PauliRow.id t.rows h.1.2.1 r' hr' r hr hid
      subst this
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · exact List.mem_append_left _
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr', decide_eq_true hid⟩))

/-! ## Direct-sum laws -/

/-- `≡` on the stabilizer sort (`spec/STATE_MODEL.md` §7.3): the same `Q`,
    labeled rows and `used`, each read as a set. -/
def StabEquiv (a b : StabState) : Prop :=
  (∀ q, q ∈ a.Q ↔ q ∈ b.Q) ∧ (∀ r, r ∈ a.rows ↔ r ∈ b.rows) ∧ (∀ x, x ∈ a.used ↔ x ∈ b.used)

theorem stabDirectSum_assoc (a b c : StabState) :
    stabDirectSumState (stabDirectSumState a b) c =
      stabDirectSumState a (stabDirectSumState b c) := by
  unfold stabDirectSumState
  simp only [List.append_assoc]

theorem stabDirectSum_comm_equiv (a b : StabState) :
    StabEquiv (stabDirectSumState a b) (stabDirectSumState b a) :=
  ⟨fun _ => by unfold stabDirectSumState; simp only [List.mem_append]; exact Or.comm,
    fun _ => by unfold stabDirectSumState; simp only [List.mem_append]; exact Or.comm,
    fun _ => by unfold stabDirectSumState; simp only [List.mem_append]; exact Or.comm⟩

/-! ## Frame law, deletion clause -/

theorem stab_frame_delete_left (a b : StabState) (r : Nat) (hb : ∀ row ∈ b.rows, row.id ≠ r) :
    stabDeleteState (stabDirectSumState a b) r =
      stabDirectSumState (stabDeleteState a r) b := by
  show (⟨a.Q ++ b.Q, (a.rows ++ b.rows).filter (fun row => row.id ≠ r), a.used ++ b.used⟩ :
    StabState) = ⟨a.Q ++ b.Q, a.rows.filter (fun row => row.id ≠ r) ++ b.rows, a.used ++ b.used⟩
  rw [List.filter_append,
    List.filter_eq_self.mpr (fun row hr => decide_eq_true (hb row hr))]

theorem stab_frame_delete_right (a b : StabState) (r : Nat) (ha : ∀ row ∈ a.rows, row.id ≠ r) :
    stabDeleteState (stabDirectSumState a b) r =
      stabDirectSumState a (stabDeleteState b r) := by
  show (⟨a.Q ++ b.Q, (a.rows ++ b.rows).filter (fun row => row.id ≠ r), a.used ++ b.used⟩ :
    StabState) = ⟨a.Q ++ b.Q, a.rows ++ b.rows.filter (fun row => row.id ≠ r), a.used ++ b.used⟩
  rw [List.filter_append,
    List.filter_eq_self.mpr (fun row hr => decide_eq_true (ha row hr))]

/-! ### Applicability of the deletion clause

On well-formed summands with disjoint namespaces and disjoint `used` sets:
`sdelete r` applies to `a ⊕ b` iff `r` is displayed in `a` or in `b`
(`stab_frame_delete_applicable`), never in both
(`stab_frame_delete_not_both`), and then it is the summand's deletion, which
applies to that summand, with the other summand untouched
(`xeval_stab_frame_delete_left`, `xeval_stab_frame_delete_right`). -/

/-- A row identifier is displayed in at most one summand when the `used`
    sets are disjoint. -/
theorem stab_frame_delete_not_both {a b : StabState} (hU : DisjointList a.used b.used)
    (ha : a.ListWF) (hb : b.ListWF) (r : Nat) :
    ¬ ((∃ row ∈ a.rows, row.id = r) ∧ (∃ row ∈ b.rows, row.id = r)) := by
  rintro ⟨⟨row, hrow, hid⟩, ⟨row', hrow', hid'⟩⟩
  have h1 : r ∈ a.used := hid ▸ ha.2.2.1 row hrow
  have h2 : r ∈ b.used := hid' ▸ hb.2.2.1 row' hrow'
  exact hU r h1 h2

/-- On a well-formed state, `sdelete r` applies iff `r` is displayed: J2 makes
    every displayed row independent of the others. -/
theorem xeval_sdelete_of_displayed {t : StabState} (ht : t.WellFormed) {row : PauliRow}
    (hrow : row ∈ t.rows) {r : Nat} (hid : row.id = r) :
    XEval (XCommand.sdelete r) (SortedState.stab t) (SortedState.stab (stabDeleteState t r)) := by
  subst hid
  exact XEval.sdelete ⟨row, hrow, rfl, ht.2.2 row hrow⟩

/-- The applicability direction of the deletion clause of `OBL-FRAME-LAW`:
    `sdelete r` applies to `a ⊕ b` iff `r` is displayed in one summand. -/
theorem stab_frame_delete_applicable {a b : StabState} (hQ : DisjointList a.Q b.Q)
    (hU : DisjointList a.used b.used) (ha : a.WellFormed) (hb : b.WellFormed) (r : Nat) :
    (∃ y, XEval (XCommand.sdelete r) (SortedState.stab (stabDirectSumState a b)) y) ↔
      ((∃ row ∈ a.rows, row.id = r) ∨ (∃ row ∈ b.rows, row.id = r)) := by
  constructor
  · rintro ⟨y, h⟩
    cases h with
    | sdelete hr =>
      obtain ⟨row, hrow, hid, _⟩ := hr
      rcases List.mem_append.mp hrow with h1 | h1
      · exact Or.inl ⟨row, h1, hid⟩
      · exact Or.inr ⟨row, h1, hid⟩
  · intro h
    have hs := wf_stabDirectSumState hQ hU ha hb
    rcases h with ⟨row, hrow, hid⟩ | ⟨row, hrow, hid⟩
    · exact ⟨_, xeval_sdelete_of_displayed hs (List.mem_append_left b.rows hrow) hid⟩
    · exact ⟨_, xeval_sdelete_of_displayed hs (List.mem_append_right a.rows hrow) hid⟩

/-- The deletion clause, left summand, at the evaluation level: the deletion
    applies to `a ⊕ b` and to `a`, and its result is `a`'s deletion beside an
    untouched `b`. -/
theorem xeval_stab_frame_delete_left {a b : StabState} (hQ : DisjointList a.Q b.Q)
    (hU : DisjointList a.used b.used) (ha : a.WellFormed) (hb : b.WellFormed)
    {row : PauliRow} (hrow : row ∈ a.rows) {r : Nat} (hid : row.id = r) :
    XEval (XCommand.sdelete r) (SortedState.stab (stabDirectSumState a b))
        (SortedState.stab (stabDirectSumState (stabDeleteState a r) b)) ∧
      XEval (XCommand.sdelete r) (SortedState.stab a) (SortedState.stab (stabDeleteState a r)) := by
  have hs := wf_stabDirectSumState hQ hU ha hb
  have hnb : ∀ row' ∈ b.rows, row'.id ≠ r := fun row' hrow' he =>
    stab_frame_delete_not_both hU ha.1 hb.1 r ⟨⟨row, hrow, hid⟩, ⟨row', hrow', he⟩⟩
  refine ⟨?_, xeval_sdelete_of_displayed ha hrow hid⟩
  rw [← stab_frame_delete_left a b r hnb]
  exact xeval_sdelete_of_displayed hs (List.mem_append_left b.rows hrow) hid

/-- The deletion clause, right summand, at the evaluation level. -/
theorem xeval_stab_frame_delete_right {a b : StabState} (hQ : DisjointList a.Q b.Q)
    (hU : DisjointList a.used b.used) (ha : a.WellFormed) (hb : b.WellFormed)
    {row : PauliRow} (hrow : row ∈ b.rows) {r : Nat} (hid : row.id = r) :
    XEval (XCommand.sdelete r) (SortedState.stab (stabDirectSumState a b))
        (SortedState.stab (stabDirectSumState a (stabDeleteState b r))) ∧
      XEval (XCommand.sdelete r) (SortedState.stab b) (SortedState.stab (stabDeleteState b r)) := by
  have hs := wf_stabDirectSumState hQ hU ha hb
  have hna : ∀ row' ∈ a.rows, row'.id ≠ r := fun row' hrow' he =>
    stab_frame_delete_not_both hU ha.1 hb.1 r ⟨⟨row', hrow', he⟩, ⟨row, hrow, hid⟩⟩
  refine ⟨?_, xeval_sdelete_of_displayed hb hrow hid⟩
  rw [← stab_frame_delete_right a b r hna]
  exact xeval_sdelete_of_displayed hs (List.mem_append_right a.rows hrow) hid

/-! ## Transport along single-polarity chains -/

/-- Chains of additions and skips on the stabilizer sort. -/
inductive AddChain : XCommand → Prop where
  | sskip : AddChain XCommand.sskip
  | sadd (x z : List Nat) : AddChain (XCommand.sadd x z)
  | xseq {a b : XCommand} : AddChain a → AddChain b → AddChain (XCommand.xseq a b)

/-- Chains of deletions and skips on the stabilizer sort. -/
inductive DeleteChain : XCommand → Prop where
  | sskip : DeleteChain XCommand.sskip
  | sdelete (r : Nat) : DeleteChain (XCommand.sdelete r)
  | xseq {a b : XCommand} : DeleteChain a → DeleteChain b → DeleteChain (XCommand.xseq a b)

/-- Along an addition chain, `Q` is kept and every logical of the end state is
    a logical of the start. -/
theorem addChain_logical {m : XCommand} (hm : AddChain m) :
    ∀ {t : StabState} {y : SortedState}, XEval m (SortedState.stab t) y →
      ∃ t', y = SortedState.stab t' ∧ t'.Q = t.Q ∧
        ∀ v, PauliLogical t'.Q.length t'.vecs v → PauliLogical t.Q.length t.vecs v := by
  induction hm with
  | sskip =>
      intro t y h
      cases h
      exact ⟨t, rfl, rfl, fun _ hv => hv⟩
  | sadd x z =>
      intro t y h
      cases h
      refine ⟨_, rfl, rfl, fun v hv => ?_⟩
      have hvecs : (stabAddState t x z).vecs = t.vecs ++ [symVec t.Q (stabAddRow t x z)] :=
        List.map_append ..
      have hsub : t.vecs.Sublist (stabAddState t x z).vecs := by
        rw [hvecs]; exact List.sublist_append_left _ _
      exact logical_of_sublist hsub (fun g hg => (stabAddState t x z).length_vecs g hg) hv
  | xseq _ _ iha ihb =>
      intro t y h
      cases h with
      | xseq h1 h2 =>
          obtain ⟨t1, rfl, hQ1, hl1⟩ := iha h1
          obtain ⟨t2, rfl, hQ2, hl2⟩ := ihb h2
          refine ⟨t2, rfl, hQ2.trans hQ1, fun v hv => hl1 v (hl2 v hv)⟩

/-- Along a deletion chain, `Q` is kept and every logical of the start is a
    logical of the end state. -/
theorem deleteChain_logical {m : XCommand} (hm : DeleteChain m) :
    ∀ {t : StabState} {y : SortedState}, XEval m (SortedState.stab t) y →
      ∃ t', y = SortedState.stab t' ∧ t'.Q = t.Q ∧
        ∀ v, PauliLogical t.Q.length t.vecs v → PauliLogical t'.Q.length t'.vecs v := by
  induction hm with
  | sskip =>
      intro t y h
      cases h
      exact ⟨t, rfl, rfl, fun _ hv => hv⟩
  | sdelete r =>
      intro t y h
      cases h
      exact ⟨_, rfl, rfl, fun v hv =>
        logical_of_sublist (stabDelete_vecs_sublist t r) t.length_vecs hv⟩
  | xseq _ _ iha ihb =>
      intro t y h
      cases h with
      | xseq h1 h2 =>
          obtain ⟨t1, rfl, hQ1, hl1⟩ := iha h1
          obtain ⟨t2, rfl, hQ2, hl2⟩ := ihb h2
          refine ⟨t2, rfl, hQ2.trans hQ1, fun v hv => hl2 v (hl1 v hv)⟩

/-- **Lower-bound transport.** Along an addition chain the Pauli distance
    does not fall, and `n` is carried. -/
theorem addChain_dist {m : XCommand} (hm : AddChain m) {t t' : StabState}
    (h : XEval m (SortedState.stab t) (SortedState.stab t')) {e e' : ExtNat}
    (he : PauliDistExt t e) (he' : PauliDistExt t' e') :
    e ≤ e' ∧ t'.Q.length = t.Q.length := by
  obtain ⟨t2, ht2, hQ, hl⟩ := addChain_logical hm h
  cases ht2
  exact ⟨dist_le_of_logical_imp (t := t') (t' := t) (by rw [hQ]) hl he' he, by rw [hQ]⟩

/-- **Upper-bound transport.** Along a deletion chain the Pauli distance does
    not rise, and `n` is carried. -/
theorem deleteChain_dist {m : XCommand} (hm : DeleteChain m) {t t' : StabState}
    (h : XEval m (SortedState.stab t) (SortedState.stab t')) {e e' : ExtNat}
    (he : PauliDistExt t e) (he' : PauliDistExt t' e') :
    e' ≤ e ∧ t'.Q.length = t.Q.length := by
  obtain ⟨t2, ht2, hQ, hl⟩ := deleteChain_logical hm h
  cases ht2
  exact ⟨dist_le_of_logical_imp (t := t) (t' := t') (by rw [hQ]) hl he he', by rw [hQ]⟩

end StabilizerAudit

end CodeCalculus
