import CodeCalculus.ExactPeel
import CodeCalculus.Gate6Soundness

/-!
# Derived output well-formedness for `E-LOCAL-HADAMARD`, `E-PUNCTURE`, and `E-PEEL`

The rules `Eval.hadamard`, `Eval.puncture`, and `Eval.peel` have no output
well-formedness premise (decided 2026-12-11). This module proves the child
well formed from the well-formedness of the parent and the other premises of
each rule:

* `wf_swapState`, `wf_hadamardState`: the sector exchange and the identity
  (`spec/OPERATIONAL_SEMANTICS.md` §4.27(a)).
* `wf_punctureState`: check puncturing (§4.29).
* `wf_peelState`: the peel (§4.28). The zero-check guard of the rule is not
  used: a well-formed parent has no opposite-sector row equal to `{q}`,
  because that row would have odd overlap with the peeled row.

The introduction lemmas `eval_hadamard_of_wf`, `eval_puncture_of_wf`, and
`eval_peel_of_wf` keep their earlier statements, as `eval_rebase_of_wf` does
for `P-REBASE`. `Eval.extend` is covered in `ExtendWellFormedness.lean`, and
`wf_of_eval_all` (`EvalWellFormedness.lean`) lifts the lemmas to every
command.

The module also states the skip identities of §4.6 as `Eval` equivalences.
-/

namespace CodeCalculus

/-! ## Skip identities in sequencing form (§4.6) -/

/-- `skip ; m` evaluates exactly as `m`. -/
theorem eval_skip_seq_iff {m : Command} {s t : CodeState} :
    Eval (Command.seq Command.skip m) s t ↔ Eval m s t := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h1
        exact h2
  · intro h
    exact Eval.seq (Eval.skip s) h

/-- `m ; skip` evaluates exactly as `m`. -/
theorem eval_seq_skip_iff {m : Command} {s t : CodeState} :
    Eval (Command.seq m Command.skip) s t ↔ Eval m s t := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h2
        exact h1
  · intro h
    exact Eval.seq h (Eval.skip t)

/-! ## The sector exchange -/

theorem swapRow_id (r : Row) : (swapRow r).id = r.id := rfl

theorem swapRow_support (r : Row) : (swapRow r).support = r.support := rfl

theorem swapRow_sector (r : Row) : (swapRow r).sector = oppositeSector r.sector := rfl

theorem map_id_swapRow (rows : List Row) : (rows.map swapRow).map Row.id = rows.map Row.id := by
  rw [List.map_map]
  rfl

theorem inSpanRows_map_swapRow (Q : List Nat) (rows : List Row) (t : List Bool) :
    inSpanRows Q (rows.map swapRow) t ↔ inSpanRows Q rows t := by
  unfold inSpanRows
  rw [map_rowVector_swapRow, List.length_map]

theorem oppositeSector_inj {a b : Sector} (h : oppositeSector a = oppositeSector b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The peers of a swapped row are the swapped peers. -/
theorem filter_peers_swap (a : Row) : ∀ rows : List Row,
    (rows.map swapRow).filter (fun r' => r'.sector = (swapRow a).sector ∧ r'.id ≠ a.id) =
      (rows.filter (fun r' => r'.sector = a.sector ∧ r'.id ≠ a.id)).map swapRow
  | [] => rfl
  | w :: rows => by
      rw [List.map_cons]
      rcases Decidable.em (w.sector = a.sector ∧ w.id ≠ a.id) with hw | hw
      · have h1 : decide ((swapRow w).sector = (swapRow a).sector ∧ (swapRow w).id ≠ a.id) = true :=
          decide_eq_true ⟨congrArg oppositeSector hw.1, hw.2⟩
        rw [List.filter_cons_of_pos
            (p := fun r' : Row => decide (r'.sector = (swapRow a).sector ∧ r'.id ≠ a.id)) h1,
          List.filter_cons_of_pos
            (p := fun r' : Row => decide (r'.sector = a.sector ∧ r'.id ≠ a.id)) (decide_eq_true hw),
          List.map_cons, filter_peers_swap a rows]
      · have h1 : ¬ decide ((swapRow w).sector = (swapRow a).sector ∧ (swapRow w).id ≠ a.id) = true := by
          intro h
          have h' := of_decide_eq_true h
          exact hw ⟨oppositeSector_inj h'.1, h'.2⟩
        have h2 : ¬ decide (w.sector = a.sector ∧ w.id ≠ a.id) = true :=
          fun h => hw (of_decide_eq_true h)
        rw [List.filter_cons_of_neg
            (p := fun r' : Row => decide (r'.sector = (swapRow a).sector ∧ r'.id ≠ a.id)) h1,
          List.filter_cons_of_neg
            (p := fun r' : Row => decide (r'.sector = a.sector ∧ r'.id ≠ a.id)) h2,
          filter_peers_swap a rows]

/-- The sector exchange preserves well-formedness (§4.27(a)). -/
theorem wf_swapState (s : CodeState) (hwf : EncodingWellFormed s) :
    EncodingWellFormed (swapState s) := by
  have hsupnd : ∀ row ∈ s.rows, row.support.Nodup := fun row hrow => support_nodup_of_wf hwf hrow
  obtain ⟨hQ, hids, hused, hsup, hnd, hsort, hI1, hI2⟩ := hwf
  have hids' : ((swapState s).rows.map Row.id).Nodup := by
    show ((s.rows.map swapRow).map Row.id).Nodup
    rw [map_id_swapRow]
    exact hids
  refine ⟨hQ, hids', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((s.rows.map swapRow).map Row.id).all (fun id => s.used.contains id) = true
    rw [map_id_swapRow]
    exact hused
  · show (s.rows.map swapRow).all (fun r => r.support.all (fun q => s.Q.contains q)) = true
    rw [List.all_eq_true] at hsup ⊢
    intro row hrow
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hrow
    exact hsup a ha
  · show (s.rows.map swapRow).all (fun r => decide r.support.Nodup) = true
    rw [List.all_eq_true] at hnd ⊢
    intro row hrow
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hrow
    exact hnd a ha
  · show (s.rows.map swapRow).all (fun r => decide (r.support.Pairwise (· ≤ ·))) = true
    rw [List.all_eq_true] at hsort ⊢
    intro row hrow
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hrow
    exact hsort a ha
  · intro rX rZ hX hZ hsX hsZ
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hX
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hZ
    have haZ : a.sector = Sector.Z := by
      rw [swapRow_sector] at hsX
      cases hs : a.sector with
      | X => rw [hs] at hsX; exact absurd hsX (by decide)
      | Z => rfl
    have hbX : b.sector = Sector.X := by
      rw [swapRow_sector] at hsZ
      cases hs : b.sector with
      | X => rfl
      | Z => rw [hs] at hsZ; exact absurd hsZ (by decide)
    show supportIntersectionSize a.support b.support % 2 = 0
    rw [supportIntersectionSize_comm a.support b.support (hsupnd a ha) (hsupnd b hb)]
    exact hI1 b a hb ha hbX haZ
  · intro row hrow
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hrow
    rw [independentGenerator_iff (swapState s) hids' (swapRow a) hrow]
    show ¬ inSpanRows s.Q
      ((s.rows.map swapRow).filter (fun r' => r'.sector = (swapRow a).sector ∧ r'.id ≠ a.id))
      (rowVector s.Q a)
    rw [filter_peers_swap a s.rows, inSpanRows_map_swapRow]
    exact (independentGenerator_iff s hids a ha).mp (hI2 a ha)

/-- `E-LOCAL-HADAMARD` at `T = Q` or `T = ∅` preserves well-formedness. -/
theorem wf_hadamardState (s : CodeState) (T : List Nat) (hwf : EncodingWellFormed s) :
    EncodingWellFormed (hadamardState s T) := by
  unfold hadamardState
  cases T.isEmpty with
  | true => exact hwf
  | false => exact wf_swapState s hwf

/-- `Eval.hadamard` has no output well-formedness premise (2026-12-11); the
    child's well-formedness is `wf_hadamardState`. The parent hypothesis is
    kept so the statement is unchanged for its callers. -/
theorem eval_hadamard_of_wf (s : CodeState) (T : List Nat) (_hwf : EncodingWellFormed s)
    (hT : T.Perm s.Q ∨ T = []) : Eval (Command.hadamard T) s (hadamardState s T) :=
  Eval.hadamard hT rfl

/-! ## Deleting one qubit position -/

theorem shortenRow_pos (q : Nat) (w : Row) (hc : w.support.contains q = true) :
    shortenRow q w =
      { id := w.id, sector := w.sector, support := w.support.filter (fun y => y ≠ q) } := by
  unfold shortenRow
  rw [ite_eq_left hc]

theorem shortenRow_neg (q : Nat) (w : Row) (hc : ¬ w.support.contains q = true) :
    shortenRow q w = w := by
  unfold shortenRow
  rw [ite_eq_right hc]

theorem shortenRow_id (q : Nat) (w : Row) : (shortenRow q w).id = w.id := by
  rcases Decidable.em (w.support.contains q = true) with hc | hc
  · rw [shortenRow_pos q w hc]
  · rw [shortenRow_neg q w hc]

theorem shortenRow_support_sublist (q : Nat) (w : Row) :
    (shortenRow q w).support.Sublist w.support := by
  rcases Decidable.em (w.support.contains q = true) with hc | hc
  · rw [shortenRow_pos q w hc]
    exact List.filter_sublist
  · rw [shortenRow_neg q w hc]
    exact List.Sublist.refl _

theorem shortenRow_support_mem {q x : Nat} {w : Row} (hx : x ∈ (shortenRow q w).support) :
    x ∈ w.support ∧ x ≠ q := by
  rcases Decidable.em (w.support.contains q = true) with hc | hc
  · rw [shortenRow_pos q w hc] at hx
    have h := List.mem_filter.mp hx
    exact ⟨h.1, of_decide_eq_true h.2⟩
  · rw [shortenRow_neg q w hc] at hx
    exact ⟨hx, fun hxq => hc (by rw [← hxq]; exact List.contains_iff_mem.mpr hx)⟩

theorem oppositeSector_oppositeSector (τ : Sector) : oppositeSector (oppositeSector τ) = τ := by
  cases τ <;> rfl

theorem eq_Z_of_X_opp {τ : Sector} (h : Sector.X = oppositeSector τ) : Sector.Z = τ := by
  cases τ <;> first | rfl | exact absurd h (by decide)

theorem sector_cases (σ τ : Sector) : σ = τ ∨ σ = oppositeSector τ := by
  cases σ <;> cases τ <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem eq_of_dropAt_entryAt (i : Nat) (a b : List Bool) (ha : i < a.length) (hb : i < b.length)
    (hd : dropAt i a = dropAt i b) (he : entryAt i a = entryAt i b) : a = b := by
  rw [← insertAt_entryAt_dropAt i a ha, ← insertAt_entryAt_dropAt i b hb, hd, he]

/-- The vector of a row that misses `q`, over the namespace without `q`, is
    its vector over the namespace with `q`, with that position removed. -/
theorem rowVector_drop_of_qfree (Q1 Q2 : List Nat) (q : Nat) (h1 : q ∉ Q1) (h2 : q ∉ Q2)
    (w : Row) (hw : w.support.contains q = false) :
    rowVector (Q1 ++ Q2) w = dropAt Q1.length (rowVector (Q1 ++ q :: Q2) w) := by
  have h := rowVector_shortenRow Q1 Q2 q h1 h2 w
  rw [shortenRow_neg q w (by rw [hw]; exact Bool.false_ne_true)] at h
  exact h

theorem entryAt_rowVector_split (Q1 Q2 : List Nat) (q : Nat) (w : Row) :
    entryAt Q1.length (rowVector (Q1 ++ q :: Q2) w) = w.support.contains q := by
  unfold rowVector
  exact entryAt_append_length _ Q1 q Q2

/-- A combination of rows that miss `q` is `false` at the position of `q`. -/
theorem entryAt_inSpanRows_qfree (Q1 Q2 : List Nat) (q : Nat) (L : List Row)
    (hL : ∀ w ∈ L, w.support.contains q = false) {z : List Bool}
    (hz : inSpanRows (Q1 ++ q :: Q2) L z) : entryAt Q1.length z = false := by
  obtain ⟨cs, _, hcomb⟩ := hz
  rw [← hcomb]
  apply entryAt_combineRows_false Q1.length _ _ cs (rowVectors_length _ L)
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  rw [entryAt_rowVector_split]
  exact hL w hw

/-- Span membership among rows that miss `q` lifts from the namespace without
    `q` to the namespace with `q`. -/
theorem inSpanRows_lift_qfree (Q1 Q2 : List Nat) (q : Nat) (h1 : q ∉ Q1) (h2 : q ∉ Q2)
    (L : List Row) (hL : ∀ w ∈ L, w.support.contains q = false) (a : Row)
    (ha : a.support.contains q = false)
    (h : inSpanRows (Q1 ++ Q2) L (rowVector (Q1 ++ Q2) a)) :
    inSpanRows (Q1 ++ q :: Q2) L (rowVector (Q1 ++ q :: Q2) a) := by
  obtain ⟨cs, hcs, hcomb⟩ := h
  have hlenQ : (Q1 ++ q :: Q2).length = Q1.length + Q2.length + 1 := by
    rw [List.length_append, List.length_cons]
    omega
  have hmlen : ∀ u ∈ L.map (rowVector (Q1 ++ q :: Q2)),
      u.length = Q1.length + Q2.length + 1 := by
    intro u hu
    rw [← hlenQ]
    exact rowVectors_length _ _ u hu
  have hmap : L.map (rowVector (Q1 ++ Q2)) =
      (L.map (rowVector (Q1 ++ q :: Q2))).map (dropAt Q1.length) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro w hw
    exact rowVector_drop_of_qfree Q1 Q2 q h1 h2 w (hL w hw)
  rw [hmap, List.length_append,
    ← combineRows_dropAt Q1.length (Q1.length + Q2.length) (Nat.le_add_right _ _) _ _ hmlen,
    rowVector_drop_of_qfree Q1 Q2 q h1 h2 a ha, ← hlenQ] at hcomb
  have hz : inSpanRows (Q1 ++ q :: Q2) L
      (combineRows (Q1 ++ q :: Q2).length (L.map (rowVector (Q1 ++ q :: Q2))) cs) :=
    ⟨cs, hcs, rfl⟩
  have hzlen := length_of_inSpanRows hz
  have heq := eq_of_dropAt_entryAt Q1.length _ _ (by rw [hzlen, hlenQ]; omega)
    (by rw [rowVector_length, hlenQ]; omega) hcomb
    ((entryAt_inSpanRows_qfree Q1 Q2 q L hL hz).trans
      ((entryAt_rowVector_split Q1 Q2 q a).trans ha).symm)
  rw [← heq]
  exact hz

/-! ## `E-PUNCTURE` -/

theorem qfree_of_mem_puncture {s : CodeState} {q : Nat} {w : Row}
    (hw : w ∈ (punctureState s q).rows) : w ∈ s.rows ∧ w.support.contains q = false := by
  have h := List.mem_filter.mp hw
  refine ⟨h.1, ?_⟩
  have hn : ¬ w.support.contains q = true := of_decide_eq_true h.2
  cases hc : w.support.contains q with
  | false => rfl
  | true => exact absurd hc hn

/-- `E-PUNCTURE` preserves well-formedness (§4.29). -/
theorem wf_punctureState (s : CodeState) (q : Nat) (hwf : EncodingWellFormed s) (hq : q ∈ s.Q) :
    EncodingWellFormed (punctureState s q) := by
  obtain ⟨Q1, Q2, heq, h1, h2⟩ := split_of_mem_nodup hq hwf.1
  have hsubQ := supports_subset_of_wf hwf
  obtain ⟨hQ, hids, hused, hsup, hnd, hsort, hI1, hI2⟩ := hwf
  have hQ' : (punctureState s q).Q = Q1 ++ Q2 := by
    show s.Q.filter (fun qa => qa ≠ q) = Q1 ++ Q2
    rw [heq]
    exact filter_ne_split Q1 Q2 q h1 h2
  have hsubl : (punctureState s q).rows.Sublist s.rows := List.filter_sublist
  have hids' : ((punctureState s q).rows.map Row.id).Nodup :=
    List.Nodup.sublist (List.Sublist.map Row.id hsubl) hids
  refine ⟨List.Nodup.sublist List.filter_sublist hQ, hids', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.all_eq_true] at hused ⊢
    intro id hid
    exact hused id ((List.Sublist.map Row.id hsubl).subset hid)
  · rw [List.all_eq_true]
    intro row hrow
    obtain ⟨hmem, hfree⟩ := qfree_of_mem_puncture hrow
    rw [List.all_eq_true]
    intro x hx
    apply List.contains_iff_mem.mpr
    apply List.mem_filter.mpr
    refine ⟨hsubQ row hmem x hx, decide_eq_true ?_⟩
    intro hxq
    rw [hxq] at hx
    rw [List.contains_iff_mem.mpr hx] at hfree
    exact Bool.noConfusion hfree
  · rw [List.all_eq_true] at hnd ⊢
    intro row hrow
    exact hnd row (hsubl.subset hrow)
  · rw [List.all_eq_true] at hsort ⊢
    intro row hrow
    exact hsort row (hsubl.subset hrow)
  · intro rX rZ hX hZ hsX hsZ
    exact hI1 rX rZ (hsubl.subset hX) (hsubl.subset hZ) hsX hsZ
  · intro a ha'
    obtain ⟨ha, hafree⟩ := qfree_of_mem_puncture ha'
    rw [independentGenerator_iff (punctureState s q) hids' a ha', hQ']
    intro hspan
    apply (independentGenerator_iff s hids a ha).mp (hI2 a ha)
    rw [heq]
    apply inSpanRows_of_sublist (Q1 ++ q :: Q2) (List.Sublist.filter _ hsubl)
    apply inSpanRows_lift_qfree Q1 Q2 q h1 h2 _ _ a hafree hspan
    intro w hw
    exact (qfree_of_mem_puncture (List.mem_filter.mp hw).1).2

/-- `Eval.puncture` has no output well-formedness premise (2026-12-11); the
    child's well-formedness is `wf_punctureState`. The parent hypothesis is
    kept so the statement is unchanged for its callers. -/
theorem eval_puncture_of_wf (s : CodeState) (q : Nat) (_hwf : EncodingWellFormed s)
    (hq : q ∈ s.Q) : Eval (Command.puncture q) s (punctureState s q) :=
  Eval.puncture hq rfl

/-! ## `E-PEEL` -/

/-- The peers of a shortened row in the peeled display are the shortened
    peers. -/
theorem filter_peers_peel (s : CodeState) (q r_id : Nat) (a : Row) :
    (peelState s q r_id).rows.filter
        (fun r' => r'.sector = (shortenRow q a).sector ∧ r'.id ≠ (shortenRow q a).id) =
      ((s.rows.filter (fun row => row.id ≠ r_id)).filter
        (fun r' => r'.sector = a.sector ∧ r'.id ≠ a.id)).map (shortenRow q) := by
  show ((s.rows.filter (fun row => row.id ≠ r_id)).map (shortenRow q)).filter _ = _
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  show decide ((shortenRow q x).sector = (shortenRow q a).sector ∧
    (shortenRow q x).id ≠ (shortenRow q a).id) = decide (x.sector = a.sector ∧ x.id ≠ a.id)
  rw [shortenRow_sector, shortenRow_sector, shortenRow_id, shortenRow_id]

/-- `E-PEEL` preserves well-formedness (§4.28). The zero-check guard of the
    rule is not used: in a well-formed parent an opposite-sector row supported
    on `q` alone would anticommute with the peeled row. -/
theorem wf_peelState {s : CodeState} {q : Nat} {τ : Sector} {r : Row} {Q1 Q2 : List Nat}
    (P : PeelCtx s q τ r Q1 Q2) : EncodingWellFormed (peelState s q r.id) := by
  have hwf := P.wf
  have hsubQ := supports_subset_of_wf hwf
  have hsupnd : ∀ row ∈ s.rows, row.support.Nodup := fun row hrow => support_nodup_of_wf hwf hrow
  obtain ⟨hQ, hids, hused, hsup, hnd, hsort, hI1, hI2⟩ := hwf
  have hmemrow : ∀ row ∈ (peelState s q r.id).rows,
      ∃ a, a ∈ s.rows ∧ a.id ≠ r.id ∧ shortenRow q a = row := by
    intro row hrow
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hrow
    have h := List.mem_filter.mp ha
    exact ⟨a, h.1, of_decide_eq_true h.2, rfl⟩
  have hidmap : (peelState s q r.id).rows.map Row.id =
      (s.rows.filter (fun row => row.id ≠ r.id)).map Row.id := by
    show ((s.rows.filter (fun row => row.id ≠ r.id)).map (shortenRow q)).map Row.id = _
    rw [List.map_map]
    apply List.map_congr_left
    intro w _
    exact shortenRow_id q w
  have hidsub : ((peelState s q r.id).rows.map Row.id).Sublist (s.rows.map Row.id) := by
    rw [hidmap]
    exact List.Sublist.map Row.id List.filter_sublist
  have hids' : ((peelState s q r.id).rows.map Row.id).Nodup := List.Nodup.sublist hidsub hids
  have hQ' : (peelState s q r.id).Q.Nodup := List.Nodup.sublist List.filter_sublist hQ
  have hsub' : ∀ a ∈ s.rows, ∀ x ∈ (shortenRow q a).support, x ∈ (peelState s q r.id).Q := by
    intro a ha x hx
    obtain ⟨hxa, hxq⟩ := shortenRow_support_mem hx
    exact List.mem_filter.mpr ⟨hsubQ a ha x hxa, decide_eq_true hxq⟩
  have hi : ∀ w : Row, Q1.length < (rowVector s.Q w).length := P.rowVector_lt
  refine ⟨hQ', hids', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.all_eq_true] at hused ⊢
    intro id hid
    exact hused id (hidsub.subset hid)
  · rw [List.all_eq_true]
    intro row hrow
    obtain ⟨a, ha, _, rfl⟩ := hmemrow row hrow
    rw [List.all_eq_true]
    intro x hx
    exact List.contains_iff_mem.mpr (hsub' a ha x hx)
  · rw [List.all_eq_true]
    intro row hrow
    obtain ⟨a, ha, _, rfl⟩ := hmemrow row hrow
    exact decide_eq_true (List.Nodup.sublist (shortenRow_support_sublist q a) (hsupnd a ha))
  · rw [List.all_eq_true] at hsort ⊢
    intro row hrow
    obtain ⟨a, ha, _, rfl⟩ := hmemrow row hrow
    exact decide_eq_true (List.Pairwise.sublist (shortenRow_support_sublist q a)
      (of_decide_eq_true (hsort a ha)))
  · intro rX rZ hX hZ hsX hsZ
    obtain ⟨a, ha, haid, rfl⟩ := hmemrow rX hX
    obtain ⟨b, hb, hbid, rfl⟩ := hmemrow rZ hZ
    rw [shortenRow_sector] at hsX hsZ
    rw [supportIntersectionSize_eq_dotPar_rowVector (peelState s q r.id).Q (shortenRow q a)
        (shortenRow q b) hQ'
        (List.Nodup.sublist (shortenRow_support_sublist q a) (hsupnd a ha)) (hsub' a ha),
      P.rowVector_peel a, P.rowVector_peel b]
    have hev := dotPar_rowVector_even_of_wf P.wf ha hb (by rw [hsX, hsZ]; rfl)
    have hsplit := dotPar_dropAt_dropAt Q1.length (rowVector s.Q a) (rowVector s.Q b) (hi a) (hi b)
    have hand : (entryAt Q1.length (rowVector s.Q a) && entryAt Q1.length (rowVector s.Q b)) =
        false := by
      rw [P.entryAt_rowVector, P.entryAt_rowVector]
      rcases sector_cases a.sector τ with haτ | haτ
      · rw [P.qfree ha haτ haid]
        rfl
      · have hbτ : b.sector = τ := by
          rw [hsZ]
          rw [hsX] at haτ
          exact eq_Z_of_X_opp haτ
        rw [P.qfree hb hbτ hbid, Bool.and_false]
    rw [hand] at hsplit
    have hsame : dotPar (rowVector s.Q a) (rowVector s.Q b) =
        dotPar (dropAt Q1.length (rowVector s.Q a)) (dropAt Q1.length (rowVector s.Q b)) := by
      rw [hsplit]
      show 0 + _ = _
      rw [Nat.zero_add]
    rw [← hsame]
    exact hev
  · intro row hrow
    obtain ⟨a, ha, haid, rfl⟩ := hmemrow row hrow
    rw [independentGenerator_iff (peelState s q r.id) hids' (shortenRow q a) hrow,
      filter_peers_peel, P.rowVector_peel a]
    intro hspan
    obtain ⟨z, hz, hd⟩ := P.span_lift _ hspan
    have hzlen : Q1.length < z.length := by
      rw [length_of_inSpanRows hz, P.Q_length]
      omega
    have hpeer : ∀ p ∈ (s.rows.filter (fun row => row.id ≠ r.id)).filter
        (fun r' => r'.sector = a.sector ∧ r'.id ≠ a.id),
        p ∈ s.rows ∧ p.id ≠ r.id ∧ p.sector = a.sector := by
      intro p hp
      have h := List.mem_filter.mp hp
      have h' := List.mem_filter.mp h.1
      exact ⟨h'.1, of_decide_eq_true h'.2, (of_decide_eq_true h.2).1⟩
    have he : entryAt Q1.length z = entryAt Q1.length (rowVector s.Q a) := by
      rcases sector_cases a.sector τ with haτ | haσ
      · have hz' := hz
        rw [P.heq] at hz'
        rw [entryAt_inSpanRows_qfree Q1 Q2 q _ (fun p hp =>
            P.qfree (hpeer p hp).1 ((hpeer p hp).2.2.trans haτ) (hpeer p hp).2.1) hz',
          P.entryAt_rowVector, P.qfree ha haτ haid]
      · have hva : dotPar (rowVector s.Q a) (rowVector s.Q r) % 2 = 0 :=
          dotPar_rowVector_even_of_wf P.wf ha P.hr
            (by rw [P.hrτ, haσ, oppositeSector_oppositeSector])
        have hzr : dotPar z (rowVector s.Q r) % 2 = 0 := by
          rw [dotPar_comm]
          apply dotPar_even_of_inSpanRows s.Q _ _ z hz
          intro p hp
          exact dotPar_rowVector_even_of_wf P.wf P.hr (hpeer p hp).1
            (by rw [P.hrτ, (hpeer p hp).2.2, haσ])
        have h1 := dotPar_dropAt_dropAt Q1.length z (rowVector s.Q r) hzlen (hi r)
        have h2 := dotPar_dropAt_dropAt Q1.length (rowVector s.Q a) (rowVector s.Q r) (hi a) (hi r)
        rw [hd, P.entryAt_r] at h1
        rw [P.entryAt_r] at h2
        cases hez : entryAt Q1.length z <;> cases hea : entryAt Q1.length (rowVector s.Q a)
        · rfl
        · rw [hez] at h1
          rw [hea] at h2
          change dotPar z (rowVector s.Q r) = 0 + _ at h1
          change dotPar (rowVector s.Q a) (rowVector s.Q r) = 1 + _ at h2
          omega
        · rw [hez] at h1
          rw [hea] at h2
          change dotPar z (rowVector s.Q r) = 1 + _ at h1
          change dotPar (rowVector s.Q a) (rowVector s.Q r) = 0 + _ at h2
          omega
        · rfl
    have hzeq : z = rowVector s.Q a := eq_of_dropAt_entryAt Q1.length _ _ hzlen (hi a) hd he
    apply (independentGenerator_iff s hids a ha).mp (hI2 a ha)
    rw [← hzeq]
    exact inSpanRows_of_sublist s.Q (List.Sublist.filter _ List.filter_sublist) z hz

/-- `Eval.peel` has no output well-formedness premise (2026-12-11); the
    child's well-formedness is `wf_peelState`. The parent hypothesis is kept
    so the statement is unchanged for its callers. -/
theorem eval_peel_of_wf (s : CodeState) (q : Nat) (τ : Sector) (r_id : Nat)
    (_hwf : EncodingWellFormed s) (hq : q ∈ s.Q)
    (hrow : ∃ row, row ∈ s.rows ∧ row.id = r_id ∧ row.sector = τ ∧ row.support.contains q)
    (hlen1 : (touchingRows s τ q).length = 1)
    (hno : ¬ ∃ row ∈ s.rows, row.sector = oppositeSector τ ∧ row.support = [q]) :
    Eval (Command.peel q τ r_id) s (peelState s q r_id) :=
  Eval.peel hq hrow hlen1 hno rfl

end CodeCalculus
