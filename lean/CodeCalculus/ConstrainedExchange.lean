import CodeCalculus.ConstrainedDetour

namespace CodeCalculus

/-!
# Constrained reachability: raising a valley, and a pair that needs four phases

Mechanizes part of `spec/OPERATIONAL_SEMANTICS.md` §4.90, which
continues §4.77 (`ConstrainedReachability.lean`) and §4.81
(`ConstrainedDetour.lean`).

* `exactDistanceExt_le_of_display`, `distAtLeast_of_display`: the exact
  distance reads only the namespace list and the displayed sectors and
  supports, not the identifiers.
* `along_raise`: the path half of §4.90, Lemma 6. A one-row detour
  `delete a; add σ S` from `p` is replaced by
  `add τ Y; delete a; add σ S; delete y`, where `y` is the identifier the
  first addition mints. For a predicate preserved by additions and read off
  the display, the new path stays inside the predicate when `p`, the old
  valley, and the old end state satisfy it, and it ends at the same display.
  Its only valley is the old valley with `Y` added. `along_raise_dist` is
  the instance `d ≥ t0`. The existence of a suitable `Y` (a counting
  argument on dimensions) is hand-derived only.
* `valley_dist_same`, `valley_dist_opp`: §4.81, Lemma 5, the distances of
  the valley of one deletion, stated at every threshold `t0`.
  `exchange_valley_iff`: §4.90, Proposition 6, the same at a state with
  `k = 0`, where only the two new families of logicals remain.
* `one_valley_iff`: §4.81, Proposition 5, under the capacity bound. A
  delete-then-add command reaches the display of `c2` with `d ≥ t0`
  throughout iff the state keeping a longest prefix of that display, as a
  sublist of the rows of `c1`, has `d ≥ t0`; `delete_to_sublist` gives the
  deletions that reach it.
* `four_phase_witness`: §4.90, Example 7. A five-qubit pair joined by an
  add–delete–add–delete path with `d ≥ 2` throughout,
  `four_phase_no_valley` and `four_phase_no_peak`: no delete-then-add and no
  add-then-delete kernel command joins the same pair under `d ≥ 2`. Both are
  proved for every command of the two shapes, not by search.
-/

/-! ## The distance reads only the display -/

theorem filter_sector_map_rowVector (Q : List Nat) (σ : Sector) :
    ∀ l1 l2 : List Row, l1.map display = l2.map display →
      (l1.filter (fun r => r.sector = σ)).map (rowVector Q) =
        (l2.filter (fun r => r.sector = σ)).map (rowVector Q)
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: as, b :: bs, h => by
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      obtain ⟨hab, hrest⟩ := h
      have ih := filter_sector_map_rowVector Q σ as bs hrest
      have hs : a.sector = b.sector := congrArg Prod.fst hab
      have hsup : a.support = b.support := congrArg Prod.snd hab
      have hv : rowVector Q a = rowVector Q b := by
        unfold rowVector; rw [hsup]
      rw [List.filter_cons, List.filter_cons, hs]
      cases hd : decide (b.sector = σ) with
      | false => rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; exact ih
      | true => rw [if_pos rfl, if_pos rfl, List.map_cons, List.map_cons, hv, ih]

theorem spanLE_of_map_eq (Q : List Nat) {l1 l2 : List Row}
    (h : l1.map (rowVector Q) = l2.map (rowVector Q)) : SpanLE Q l1 l2 := by
  intro v ⟨cs, hlen, hc⟩
  have hl : l1.length = l2.length := by
    have := congrArg List.length h
    rw [List.length_map, List.length_map] at this
    exact this
  exact ⟨cs, hlen.trans hl, h ▸ hc⟩

/-- Two states with the same namespace list and the same displayed sectors
    and supports have the same exact distance; this is one inequality. -/
theorem exactDistanceExt_le_of_display {s t : CodeState} (hQ : t.Q = s.Q)
    (h : t.rows.map display = s.rows.map display) (σ : Sector) :
    exactDistanceExt σ t ≤ exactDistanceExt σ s :=
  exactDistanceExt_le_of_spanLE s t σ hQ
    (spanLE_of_map_eq s.Q (filter_sector_map_rowVector s.Q σ t.rows s.rows h))
    (spanLE_of_map_eq s.Q (filter_sector_map_rowVector s.Q (oppositeSector σ) t.rows s.rows h))

theorem distAtLeast_of_display (t0 : Nat) {s t : CodeState} (hQ : s.Q = t.Q)
    (h : s.rows.map display = t.rows.map display) (ht : DistAtLeast t0 t) :
    DistAtLeast t0 s :=
  fun σ => ExtNat.le_trans_cr (ht σ) (exactDistanceExt_le_of_display hQ.symm h.symm σ)

/-! ## Raising a valley (§4.90, Lemma 6, path half) -/

/-- The display after `add τ Y; delete a; add σ S; delete y` is the display
    after `delete a; add σ S`. -/
theorem raise_display {p : CodeState} (hwf : EncodingWellFormed p) (a : Nat)
    (τ σ : Sector) (Y S : List Nat) :
    (deleteState (addState (addState (deleteState p a) τ Y) σ S)
        (canonicalMint p.used)).rows.map display =
      (addState (deleteState p a) σ S).rows.map display := by
  have hfresh : ∀ r ∈ (deleteState p a).rows, r.id ≠ canonicalMint p.used := by
    intro r hr he
    have hr' : r ∈ p.rows := (List.mem_filter.mp hr).1
    apply canonicalMint_fresh p.used
    rw [← he]
    exact List.contains_iff_mem.mpr (ids_subset_used_of_wf hwf r hr')
  have hm' : canonicalMint (p.used ++ [canonicalMint p.used]) ≠ canonicalMint p.used := by
    intro he
    apply canonicalMint_fresh (p.used ++ [canonicalMint p.used])
    rw [he]
    exact List.contains_iff_mem.mpr (List.mem_append_right _ (List.mem_singleton_self _))
  have hD : (deleteState p a).rows.filter (fun r => r.id ≠ canonicalMint p.used) =
      (deleteState p a).rows := by
    apply List.filter_eq_self.mpr
    intro r hr
    exact decide_eq_true (hfresh r hr)
  show (((deleteState p a).rows ++ [(⟨canonicalMint p.used, τ, Y⟩ : Row)] ++
      [(⟨canonicalMint (p.used ++ [canonicalMint p.used]), σ, S⟩ : Row)]).filter
        (fun (r : Row) => r.id ≠ canonicalMint p.used)).map display =
    ((deleteState p a).rows ++ [(⟨canonicalMint p.used, σ, S⟩ : Row)]).map display
  rw [List.filter_append, List.filter_append, hD]
  have e1 : [(⟨canonicalMint p.used, τ, Y⟩ : Row)].filter
      (fun r => r.id ≠ canonicalMint p.used) = [] := by
    rw [List.filter_cons]; simp
  have e2 : [(⟨canonicalMint (p.used ++ [canonicalMint p.used]), σ, S⟩ : Row)].filter
      (fun r => r.id ≠ canonicalMint p.used) =
        [⟨canonicalMint (p.used ++ [canonicalMint p.used]), σ, S⟩] := by
    rw [List.filter_cons, List.filter_nil, if_pos (decide_eq_true hm')]
  rw [e1, e2, List.append_nil, List.map_append, List.map_append]
  rfl

/-- §4.90, Lemma 6, path half. Let `delete a; add σ S` evaluate `p` to `q`,
    and let `add τ Y; delete a; add σ S; delete y` evaluate `p` to `t`, where
    `y` is the identifier the first addition mints. If additions preserve `φ`
    and `φ` reads only the namespace list and the display, then `φ` at `p`,
    at the old valley `deleteState p a`, and at `q` gives `φ` along the new
    path, which ends at the display of `q`. -/
theorem along_raise {φ : CodeState → Prop}
    (hadd : ∀ σ S s t, Eval (.addStab σ S) s t → EncodingWellFormed s → φ s → φ t)
    (hdisp : ∀ s t, s.Q = t.Q → s.rows.map display = t.rows.map display → φ t → φ s)
    {p q t : CodeState} {a : Nat} {σ τ : Sector} {S Y : List Nat}
    (hwf : EncodingWellFormed p)
    (h0 : Eval (.seq (.delete a) (.addStab σ S)) p q)
    (h : Eval (.seq (.addStab τ Y) (.seq (.delete a) (.seq (.addStab σ S)
      (.delete (canonicalMint p.used))))) p t)
    (hp : φ p) (hv : φ (deleteState p a)) (hq : φ q) :
    Along φ (.seq (.addStab τ Y) (.seq (.delete a) (.seq (.addStab σ S)
      (.delete (canonicalMint p.used))))) p t ∧ SameDisplay t q := by
  cases h0 with
  | seq h01 h02 =>
  have ha : DisplayedGenerator a p := ((eval_delete_iff_of_wf hwf).mp h01).1
  rw [eval_delete_eq h01] at h02
  have hqe := eval_add_eq h02
  cases h with
  | seq h1 hrest =>
  cases hrest with
  | seq h2 hrest2 =>
  cases hrest2 with
  | seq h3 h4 =>
  have hwf1 := wf_of_eval_all h1 hwf
  have hp1 := hadd _ _ _ _ h1 hwf hp
  have hre := eval_add_delete_to_delete_add_of_displayed hwf ha (Eval.seq h1 h2)
  cases hre with
  | seq g1 g2 =>
  have hw := eval_delete_eq g1
  subst hw
  have hwfw := wf_of_eval_all g1 hwf
  have hv1 := hadd _ _ _ _ g2 hwfw hv
  have hwfv1 := wf_of_eval_all h2 hwf1
  have hq1 := hadd _ _ _ _ h3 hwfv1 hv1
  have hve := eval_add_eq g2
  have hq1e := eval_add_eq h3
  have hte := eval_delete_eq h4
  have hQ : t.Q = q.Q := by
    rw [hte, hq1e, hve, hqe]; rfl
  have hD : t.rows.map display = q.rows.map display := by
    rw [hte, hq1e, hve, hqe]
    exact raise_display hwf a τ σ Y S
  refine ⟨Along.seq (Along.atom trivial h1 hp hp1)
    (Along.seq (Along.atom trivial h2 hp1 hv1)
      (Along.seq (Along.atom trivial h3 hv1 hq1)
        (Along.atom trivial h4 hq1 (hdisp _ _ hQ hD hq)))), ?_⟩
  exact ⟨fun x => by rw [hQ], hD⟩

/-- §4.90, Lemma 6, path half, for `d ≥ t0`: the raised path keeps
    `d ≥ t0` when `p`, the old valley, and the old end state do. -/
theorem along_raise_dist (t0 : Nat) {p q t : CodeState} {a : Nat} {σ τ : Sector}
    {S Y : List Nat} (hwf : EncodingWellFormed p)
    (h0 : Eval (.seq (.delete a) (.addStab σ S)) p q)
    (h : Eval (.seq (.addStab τ Y) (.seq (.delete a) (.seq (.addStab σ S)
      (.delete (canonicalMint p.used))))) p t)
    (hp : DistAtLeast t0 p) (hv : DistAtLeast t0 (deleteState p a))
    (hq : DistAtLeast t0 q) :
    Along (DistAtLeast t0) (.seq (.addStab τ Y) (.seq (.delete a) (.seq (.addStab σ S)
      (.delete (canonicalMint p.used))))) p t ∧ SameDisplay t q :=
  along_raise (distAtLeast_add_preserve t0) (fun _ _ hQ hD ht => distAtLeast_of_display t0 hQ hD ht)
    hwf h0 h hp hv hq

/-! ## §4.81, Lemma 5: the valley of one deletion -/

/-- A lower bound on the weight of every σ-logical is a lower bound on the
    σ-distance. -/
theorem le_exactDistanceExt_of_forall {s : CodeState} {σ : Sector} {t0 : Nat}
    (h : ∀ v ∈ logicalVectors s σ, t0 ≤ weight v) :
    ExtNat.finite t0 ≤ exactDistanceExt σ s := by
  show ExtNat.le (ExtNat.finite t0) (ExtNat.ofOption (minWeight? (logicalVectors s σ)))
  cases hm : minWeight? (logicalVectors s σ) with
  | none => exact True.intro
  | some m =>
      obtain ⟨v, hv, hw⟩ := minWeight?_attained _ m hm
      show t0 ≤ m
      rw [← hw]
      exact h v hv

/-- A σ-logical of a state with σ-distance at least `t0` has weight at least
    `t0`. -/
theorem le_weight_of_logical {s : CodeState} {σ : Sector} {t0 : Nat}
    (hd : ExtNat.finite t0 ≤ exactDistanceExt σ s) {v : List Bool}
    (hv : v ∈ logicalVectors s σ) : t0 ≤ weight v :=
  ExtNat.le_trans_cr hd (exactDistanceExt_le_of_logical hv)

theorem exactDistanceExt_deleteState_le (s : CodeState) (r : Nat) (σ : Sector) :
    exactDistanceExt σ (deleteState s r) ≤ exactDistanceExt σ s :=
  exactDistanceExt_le_of_spanLE s (deleteState s r) σ rfl
    (spanLE_of_sublist _ (sectorRows_deleteState_sublist s r σ))
    (spanLE_of_sublist _ (sectorRows_deleteState_sublist s r (oppositeSector σ)))

theorem ne_oppositeSector (σ : Sector) : σ ≠ oppositeSector σ := by
  cases σ <;> exact fun h => Sector.noConfusion h

/-- §4.81, Lemma 5, in the sector `τ` of the deleted row `ρ`, read at every
    threshold: the valley has `d_τ ≥ t0` iff `d_τ(C) ≥ t0` and every vector of
    `span(C_τ)` outside `span(C_τ ∖ ρ)` (that is, of `ρ + span(C_τ ∖ ρ)`) has
    weight at least `t0`. -/
theorem valley_dist_same (t0 : Nat) {s : CodeState} (hwf : EncodingWellFormed s)
    {row : Row} (hmem : row ∈ s.rows) :
    ExtNat.finite t0 ≤ exactDistanceExt row.sector (deleteState s row.id) ↔
      ExtNat.finite t0 ≤ exactDistanceExt row.sector s ∧
        ∀ v : List Bool, v.length = s.Q.length →
          inSpanRows s.Q (sectorRows s row.sector) v →
          ¬ inSpanRows s.Q (sectorRows (deleteState s row.id) row.sector) v →
          t0 ≤ weight v := by
  have hopp : sectorRows (deleteState s row.id) (oppositeSector row.sector) =
      sectorRows s (oppositeSector row.sector) :=
    sectorRows_deleteState_of_other hwf.2.1 hmem (ne_oppositeSector row.sector)
  constructor
  · intro hd
    refine ⟨ExtNat.le_trans_cr hd (exactDistanceExt_deleteState_le s row.id _), ?_⟩
    intro v hlen hin hout
    apply le_weight_of_logical hd
    refine (mem_logicalVectors_iff _ _ _).mpr ⟨hlen, (isLogicalBool_iff_prop _ _ _).mpr ⟨?_, hout⟩⟩
    rw [hopp]
    intro r hr
    exact dotPar_even_of_span_opposite hwf hin (List.mem_filter.mp hr).1
      (of_decide_eq_true (List.mem_filter.mp hr).2)
  · rintro ⟨hd, hcond⟩
    apply le_exactDistanceExt_of_forall
    intro v hv
    obtain ⟨hlen, hlog⟩ := (mem_logicalVectors_iff _ _ _).mp hv
    obtain ⟨horth, hout⟩ := (isLogicalBool_iff_prop _ _ _).mp hlog
    rw [hopp] at horth
    cases hb : inSpanRowsBool s.Q (sectorRows s row.sector) v with
    | true => exact hcond v hlen ((exact_inSpanRowsBool_iff _ _ _).mp hb) hout
    | false =>
        apply le_weight_of_logical hd
        refine (mem_logicalVectors_iff _ _ _).mpr ⟨hlen, (isLogicalBool_iff_prop _ _ _).mpr
          ⟨horth, fun h => ?_⟩⟩
        rw [(exact_inSpanRowsBool_iff _ _ _).mpr h] at hb
        exact Bool.noConfusion hb

/-- §4.81, Lemma 5, in the sector opposite to the deleted row `ρ`, read at
    every threshold: the valley has `d_τ̄ ≥ t0` iff `d_τ̄(C) ≥ t0` and every
    vector orthogonal to `C_τ ∖ ρ` with odd overlap with `ρ` has weight at
    least `t0`. -/
theorem valley_dist_opp (t0 : Nat) {s : CodeState} (hwf : EncodingWellFormed s)
    {row : Row} (hmem : row ∈ s.rows) :
    ExtNat.finite t0 ≤ exactDistanceExt (oppositeSector row.sector) (deleteState s row.id) ↔
      ExtNat.finite t0 ≤ exactDistanceExt (oppositeSector row.sector) s ∧
        ∀ v : List Bool, v.length = s.Q.length →
          (∀ r ∈ sectorRows (deleteState s row.id) row.sector,
            dotPar v (rowVector s.Q r) % 2 = 0) →
          dotPar v (rowVector s.Q row) % 2 = 1 →
          t0 ≤ weight v := by
  have hids := hwf.2.1
  have hopp : sectorRows (deleteState s row.id) (oppositeSector row.sector) =
      sectorRows s (oppositeSector row.sector) :=
    sectorRows_deleteState_of_other hids hmem (ne_oppositeSector row.sector)
  have hinv : oppositeSector (oppositeSector row.sector) = row.sector :=
    oppositeSector_involutive row.sector
  constructor
  · intro hd
    refine ⟨ExtNat.le_trans_cr hd (exactDistanceExt_deleteState_le s row.id _), ?_⟩
    intro v hlen horth hodd
    apply le_weight_of_logical hd
    refine (mem_logicalVectors_iff _ _ _).mpr ⟨hlen, (isLogicalBool_iff_prop _ _ _).mpr ⟨?_, ?_⟩⟩
    · rw [hinv]; exact horth
    · rw [hopp]
      intro hin
      have := dotPar_even_of_span_opposite hwf hin hmem hinv.symm
      rw [hodd] at this
      exact Nat.noConfusion this
  · rintro ⟨hd, hcond⟩
    apply le_exactDistanceExt_of_forall
    intro v hv
    obtain ⟨hlen, hlog⟩ := (mem_logicalVectors_iff _ _ _).mp hv
    obtain ⟨horth, hout⟩ := (isLogicalBool_iff_prop _ _ _).mp hlog
    rw [hinv] at horth
    rw [hopp] at hout
    cases Nat.mod_two_eq_zero_or_one (dotPar v (rowVector s.Q row)) with
    | inr hodd => exact hcond v hlen horth hodd
    | inl heven =>
        apply le_weight_of_logical hd
        refine (mem_logicalVectors_iff _ _ _).mpr ⟨hlen, (isLogicalBool_iff_prop _ _ _).mpr
          ⟨?_, hout⟩⟩
        rw [hinv]
        intro r hr
        have hrm := (List.mem_filter.mp hr).1
        by_cases he : r.id = row.id
        · rw [id_inj_of_nodup hids hrm hmem he]; exact heven
        · exact horth r (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hrm, decide_eq_true he⟩,
            (List.mem_filter.mp hr).2⟩)

/-- §4.90, Proposition 6: at a state with `k = 0`, deleting the row `ρ` of
    sector `τ` leaves a valley with `d ≥ t0` iff every vector of
    `span(C_τ)` outside `span(C_τ ∖ ρ)`, and every vector orthogonal to
    `C_τ ∖ ρ` with odd overlap with `ρ`, has weight at least `t0`. Neither
    condition reads the row added next. -/
theorem exchange_valley_iff (t0 : Nat) {s : CodeState} (hwf : EncodingWellFormed s)
    (hk : stateK s = 0) {row : Row} (hmem : row ∈ s.rows) :
    DistAtLeast t0 (deleteState s row.id) ↔
      (∀ v : List Bool, v.length = s.Q.length →
          inSpanRows s.Q (sectorRows s row.sector) v →
          ¬ inSpanRows s.Q (sectorRows (deleteState s row.id) row.sector) v →
          t0 ≤ weight v) ∧
        (∀ v : List Bool, v.length = s.Q.length →
          (∀ r ∈ sectorRows (deleteState s row.id) row.sector,
            dotPar v (rowVector s.Q r) % 2 = 0) →
          dotPar v (rowVector s.Q row) % 2 = 1 →
          t0 ≤ weight v) := by
  have top : ∀ σ, ExtNat.finite t0 ≤ exactDistanceExt σ s := fun σ =>
    le_exactDistanceExt_of_forall (fun v hv => by
      rw [logicalVectors_eq_nil_of_stateK_zero hwf hk σ] at hv
      exact absurd hv List.not_mem_nil)
  have hsame := valley_dist_same t0 hwf hmem
  have hopp := valley_dist_opp t0 hwf hmem
  constructor
  · intro hd
    exact ⟨(hsame.mp (hd _)).2, (hopp.mp (hd _)).2⟩
  · rintro ⟨h1, h2⟩ σ
    have e1 := hsame.mpr ⟨top _, h1⟩
    have e2 := hopp.mpr ⟨top _, h2⟩
    cases hσ : row.sector with
    | X => rw [hσ] at e1 e2; cases σ with
      | X => exact e1
      | Z => exact e2
    | Z => rw [hσ] at e1 e2; cases σ with
      | X => exact e2
      | Z => exact e1

/-! ## Shapes of two-phase paths -/

/-- A deletion-only command keeps the namespace and leaves a sublist of the
    rows. -/
theorem deletions_rows : ∀ (m : Command), Uses true false false false m →
    ∀ {s u : CodeState}, Eval m s u → u.rows.Sublist s.rows ∧ u.Q = s.Q
  | .skip, _, _, _, h => by cases h; exact ⟨List.Sublist.refl _, rfl⟩
  | .delete _, _, _, _, h => by rw [eval_delete_eq h]; exact ⟨List.filter_sublist, rfl⟩
  | .addStab _ _, hm, _, _, _ => absurd hm Bool.false_ne_true
  | .puncture _, hm, _, _, _ => absurd hm Bool.false_ne_true
  | .extend _ _, hm, _, _, _ => absurd hm.1 Bool.false_ne_true
  | .seq a b, hm, _, _, h => by
      cases h with
      | seq h1 h2 =>
        obtain ⟨s1, q1⟩ := deletions_rows a hm.1 h1
        obtain ⟨s2, q2⟩ := deletions_rows b hm.2 h2
        exact ⟨s2.trans s1, q2.trans q1⟩
  | .graft _ _ _, hm, _, _, _ => False.elim hm
  | .peel _ _ _, hm, _, _, _ => False.elim hm
  | .hadamard _, hm, _, _, _ => False.elim hm
  | .rebase _ _, hm, _, _, _ => False.elim hm
  | .cnotSwap _, hm, _, _, _ => False.elim hm
  | .split _ _, hm, _, _, _ => False.elim hm
  | .relabel _, hm, _, _, _ => False.elim hm
  | .decouple _ _ _ _ _ _, hm, _, _, _ => False.elim hm

/-- An addition-only command keeps the namespace and extends the rows. -/
theorem additions_rows : ∀ (m : Command), Uses false true false false m →
    ∀ {s u : CodeState}, Eval m s u → s.rows <+: u.rows ∧ u.Q = s.Q
  | .skip, _, _, _, h => by cases h; exact ⟨List.prefix_refl _, rfl⟩
  | .delete _, hm, _, _, _ => absurd hm Bool.false_ne_true
  | .addStab _ _, _, _, _, h => by
      rw [eval_add_eq h]; exact ⟨List.prefix_append _ _, rfl⟩
  | .puncture _, hm, _, _, _ => absurd hm Bool.false_ne_true
  | .extend _ _, hm, _, _, _ => absurd hm.1 Bool.false_ne_true
  | .seq a b, hm, _, _, h => by
      cases h with
      | seq h1 h2 =>
        obtain ⟨s1, q1⟩ := additions_rows a hm.1 h1
        obtain ⟨s2, q2⟩ := additions_rows b hm.2 h2
        exact ⟨s1.trans s2, q2.trans q1⟩
  | .graft _ _ _, hm, _, _, _ => False.elim hm
  | .peel _ _ _, hm, _, _, _ => False.elim hm
  | .hadamard _, hm, _, _, _ => False.elim hm
  | .rebase _ _, hm, _, _, _ => False.elim hm
  | .cnotSwap _, hm, _, _, _ => False.elim hm
  | .split _ _, hm, _, _, _ => False.elim hm
  | .relabel _, hm, _, _, _ => False.elim hm
  | .decouple _ _ _ _ _ _, hm, _, _, _ => False.elim hm

/-! ## §4.81, Proposition 5: one valley -/

/-- Deleting the row `a` from `pre ++ a :: l` leaves `pre ++ l` when the
    identifiers are distinct. -/
theorem filter_id_middle {pre l : List Row} {a : Row}
    (hnd : ((pre ++ a :: l).map Row.id).Nodup) :
    (pre ++ a :: l).filter (fun r => r.id ≠ a.id) = pre ++ l := by
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
  obtain ⟨_, ⟨hal, _⟩, hdisj⟩ := hnd
  rw [List.filter_append, List.filter_cons]
  have hpre : pre.filter (fun r => r.id ≠ a.id) = pre := by
    apply List.filter_eq_self.mpr
    intro r hr
    exact decide_eq_true (hdisj r.id (List.mem_map.mpr ⟨r, hr, rfl⟩) a.id (List.mem_cons_self ..))
  have hl : l.filter (fun r => r.id ≠ a.id) = l := by
    apply List.filter_eq_self.mpr
    intro r hr
    exact decide_eq_true (fun e => hal (e ▸ List.mem_map.mpr ⟨r, hr, rfl⟩))
  rw [hpre, hl, if_neg (by simp)]

/-- Deletions reach every sublist of the rows, with `Q` and `used` kept. -/
theorem delete_to_sublist {l1 l2 : List Row} (hsub : l1.Sublist l2) :
    ∀ (pre : List Row) (s : CodeState), s.rows = pre ++ l2 → EncodingWellFormed s →
      ∃ m, Uses true false false false m ∧ Eval m s ⟨s.Q, pre ++ l1, s.used⟩ := by
  induction hsub with
  | slnil =>
      intro pre s hs _
      obtain ⟨Q, rows, used⟩ := s
      simp only at hs
      subst hs
      exact ⟨.skip, trivial, Eval.skip _⟩
  | cons a _ ih =>
      intro pre s hs hwf
      have hd : DisplayedGenerator a.id s :=
        ⟨a, by rw [hs]; exact List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
      have hdel : Eval (.delete a.id) s (deleteState s a.id) :=
        Eval.delete hd (independentGenerator_of_wf hwf hd) rfl
      obtain ⟨m, hm, he⟩ := ih pre (deleteState s a.id) (by
        show s.rows.filter (fun r => r.id ≠ a.id) = _
        have hnd := hwf.2.1
        rw [hs] at hnd ⊢
        exact filter_id_middle hnd) (wf_of_eval_all hdel hwf)
      exact ⟨.seq (.delete a.id) m, ⟨rfl, hm⟩, Eval.seq hdel he⟩
  | cons_cons a _ ih =>
      intro pre s hs hwf
      obtain ⟨m, hm, he⟩ := ih (pre ++ [a]) s (by rw [hs, List.append_assoc]; rfl) hwf
      refine ⟨m, hm, ?_⟩
      rw [List.append_assoc] at he
      exact he

/-- §4.81, Proposition 5, under the capacity bound. Let `keep` be a sublist
    of the rows of `c1` whose display is a prefix of the display of `c2`, of
    the greatest length among such prefixes, and let `V*` be `c1` with only
    the rows of `keep`. Some delete-then-add command takes `c1` to the display
    of `c2` with `d ≥ t0` throughout iff `d(V*) ≥ t0`.

    Remark: the capacity bound `hcap` is a hypothesis of both directions
    here, while the hand proof of §4.81, Proposition 5, derives its
    necessity; only the sufficiency side needs it as an input. -/
theorem one_valley_iff (t0 : Nat) {c1 c2 : CodeState} (h1 : EncodingWellFormed c1)
    (h2 : EncodingWellFormed c2) (hQ : ∀ q, q ∈ c1.Q ↔ q ∈ c2.Q) {keep : List Row}
    (hkeep : keep.Sublist c1.rows) (hpre : keep.map display <+: c2.rows.map display)
    (hmax : ∀ P : List (Sector × List Nat), P <+: c2.rows.map display →
      P.Sublist (c1.rows.map display) → P.length ≤ keep.length)
    (hcap : c1.used.length + (c2.rows.length - keep.length) ≤ totalIdentifiers) :
    (∃ m1 m2 t, Uses true false false false m1 ∧ Uses false true false false m2 ∧
        Along (DistAtLeast t0) (.seq m1 m2) c1 t ∧ SameDisplay t c2) ↔
      DistAtLeast t0 ⟨c1.Q, keep, c1.used⟩ := by
  constructor
  · rintro ⟨m1, m2, t, hm1, hm2, ha, ht⟩
    cases ha with
    | atom hat _ _ _ => exact False.elim hat
    | seq a1 a2 =>
        rename_i u
        have hu := a1.tgt
        obtain ⟨hsub, hQu⟩ := deletions_rows m1 hm1 a1.eval
        obtain ⟨hpu, _⟩ := additions_rows m2 hm2 a2.eval
        have hUpre : u.rows.map display <+: c2.rows.map display := by
          rw [← ht.2]; exact hpu.map display
        have hlen := hmax _ hUpre (hsub.map display)
        rw [List.length_map] at hlen
        have hUK : u.rows.map display <+: keep.map display :=
          List.prefix_of_prefix_length_le hUpre hpre (by rw [List.length_map, List.length_map]; exact hlen)
        have hUeq : u.rows.map display = (keep.take u.rows.length).map display := by
          rw [List.map_take, ← List.length_map (f := display)]
          exact List.prefix_iff_eq_take.mp hUK
        intro σ
        have e1 : exactDistanceExt σ u ≤
            exactDistanceExt σ ⟨c1.Q, keep.take u.rows.length, c1.used⟩ :=
          exactDistanceExt_le_of_display (s := ⟨c1.Q, keep.take u.rows.length, c1.used⟩) hQu hUeq σ
        have e2 : exactDistanceExt σ (⟨c1.Q, keep.take u.rows.length, c1.used⟩ : CodeState) ≤
            exactDistanceExt σ ⟨c1.Q, keep, c1.used⟩ :=
          exactDistanceExt_le_of_spanLE ⟨c1.Q, keep, c1.used⟩ _ σ rfl
            (spanLE_of_sublist _ ((List.take_sublist _ keep).filter _))
            (spanLE_of_sublist _ ((List.take_sublist _ keep).filter _))
        exact ExtNat.le_trans_cr (ExtNat.le_trans_cr (hu σ) e1) e2
  · intro hV
    obtain ⟨md, hmd, hed⟩ := delete_to_sublist hkeep [] c1 rfl h1
    have hwfV := wf_of_eval_all hed h1
    have hdisp : (⟨c1.Q, [] ++ keep, c1.used⟩ : CodeState).rows.map display =
        (c2.rows.take keep.length).map display := by
      show ([] ++ keep).map display = _
      rw [List.nil_append, List.map_take, ← List.length_map (f := display)]
      exact List.prefix_iff_eq_take.mp hpre
    have hcap' : (⟨c1.Q, [] ++ keep, c1.used⟩ : CodeState).used.length +
        (c2.rows.drop keep.length).length ≤ totalIdentifiers := by
      rw [List.length_drop]; exact hcap
    obtain ⟨ma, t, hma, hea, _, hQt, hdt, _⟩ :=
      add_all_reach c2 h2 (c2.rows.drop keep.length) (c2.rows.take keep.length)
        ⟨c1.Q, [] ++ keep, c1.used⟩ (List.take_append_drop _ _).symm hwfV hQ hdisp hcap'
    refine ⟨md, ma, t, hmd, hma,
      along_valley (distAtLeast_delete_reflect t0) (distAtLeast_add_preserve t0) hmd hma
        hed hea h1 hV, ⟨fun q => by rw [hQt]; exact hQ q, hdt⟩⟩

/-! ## §4.90, Example 7: a pair that needs four phases -/

/-- `S`: the `X`-rows `{0,2,3,4}` and `{0,1}`, the `Z`-row `{0,1,2,3,4}`;
    `k = 2`, `d = 2`. -/
def fourS : CodeState :=
  ⟨[0, 1, 2, 3, 4], [⟨0, .X, [0, 2, 3, 4]⟩, ⟨1, .Z, [0, 1, 2, 3, 4]⟩, ⟨2, .X, [0, 1]⟩],
    [0, 1, 2]⟩

/-- `T`: the `X`-row `{0,1}` of `S` replaced by `{1,2,3,4}`, which spans the
    same `X`-space together with `{0,2,3,4}`. -/
def fourT : CodeState :=
  ⟨[0, 1, 2, 3, 4], [⟨0, .X, [0, 2, 3, 4]⟩, ⟨1, .Z, [0, 1, 2, 3, 4]⟩, ⟨4, .X, [1, 2, 3, 4]⟩],
    [0, 1, 2, 3, 4]⟩

/-- Add `X{1,2}`, delete `X{0,1}`, add `X{1,2,3,4}`, delete `X{1,2}`. -/
def fourCmd : Command :=
  .seq (.addStab .X [1, 2]) (.seq (.delete 2) (.seq (.addStab .X [1, 2, 3, 4]) (.delete 3)))

theorem wf_fourS : EncodingWellFormed fourS := (wellFormedBool_iff _).mp (by decide)

def fourS1 : CodeState := addState fourS .X [1, 2]
def fourS2 : CodeState := deleteState fourS1 2
def fourS3 : CodeState := addState fourS2 .X [1, 2, 3, 4]

theorem four_distances :
    (∀ σ, exactDistanceExt σ fourS = .finite 2) ∧ (∀ σ, exactDistanceExt σ fourS1 = .finite 2) ∧
      (∀ σ, exactDistanceExt σ fourS2 = .finite 2) ∧
      (∀ σ, exactDistanceExt σ fourS3 = .finite 2) ∧
      (∀ σ, exactDistanceExt σ fourT = .finite 2) := by
  refine ⟨fun σ => ?_, fun σ => ?_, fun σ => ?_, fun σ => ?_, fun σ => ?_⟩ <;>
    cases σ <;> decide

/-- §4.90, Example 7: the four-phase path keeps `d ≥ 2`. Its valley
    `fourS2` is `S` with `X{0,1}` exchanged for `X{1,2}`. -/
theorem four_phase_witness : Along (DistAtLeast 2) fourCmd fourS fourT := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := four_distances
  have two : ∀ c, (∀ σ, exactDistanceExt σ c = .finite 2) → DistAtLeast 2 c :=
    fun c e σ => by rw [e σ]; exact Nat.le_refl 2
  have e1 : Eval (.addStab .X [1, 2]) fourS fourS1 :=
    Eval.add (by decide) (by decide) (by decide) (by decide)
      (not_inSpanRows_of_bool (by decide)) rfl (by decide)
  have e2 : Eval (.delete 2) fourS1 fourS2 :=
    Eval.delete (by decide) (independentGenerator_of_bool (by decide)) rfl
  have e3 : Eval (.addStab .X [1, 2, 3, 4]) fourS2 fourS3 :=
    Eval.add (by decide) (by decide) (by decide) (by decide)
      (not_inSpanRows_of_bool (by decide)) rfl (by decide)
  have e4 : Eval (.delete 3) fourS3 fourT :=
    Eval.delete (by decide) (independentGenerator_of_bool (by decide)) (by decide)
  exact Along.seq (Along.atom trivial e1 (two _ d0) (two _ d1))
    (Along.seq (Along.atom trivial e2 (two _ d1) (two _ d2))
      (Along.seq (Along.atom trivial e3 (two _ d2) (two _ d3))
        (Along.atom trivial e4 (two _ d3) (two _ d4))))

/-- A state with the namespace and display of `v` has no larger `Z`-distance
    than `v`. -/
theorem not_dist_two_of_display {u v : CodeState} (hQ : u.Q = v.Q)
    (h : u.rows.map display = v.rows.map display) (hv : exactDistanceExt .Z v = .finite 1) :
    ¬ DistAtLeast 2 u := by
  intro hu
  have h1 := ExtNat.le_trans_cr (hu .Z) (exactDistanceExt_le_of_display hQ h .Z)
  rw [hv] at h1
  exact (by decide : ¬ (2 : Nat) ≤ 1) h1

/-- The candidate valleys of a delete-then-add path from `fourS` to `fourT`:
    the prefixes of the display of `fourT` that are subsequences of the
    display of `fourS`. -/
def fourV0 : CodeState := ⟨[0, 1, 2, 3, 4], [], []⟩
def fourV1 : CodeState := ⟨[0, 1, 2, 3, 4], [⟨0, .X, [0, 2, 3, 4]⟩], [0]⟩
def fourV2 : CodeState :=
  ⟨[0, 1, 2, 3, 4], [⟨0, .X, [0, 2, 3, 4]⟩, ⟨1, .Z, [0, 1, 2, 3, 4]⟩], [0, 1]⟩

/-- §4.90, Example 7: every delete-then-add kernel command from `fourS` to
    the display of `fourT` has a valley with `d_Z = 1`; by §4.81, Theorem 7,
    none keeps `d ≥ 2`. -/
theorem four_phase_no_valley {m1 m2 : Command} (hm1 : Uses true false false false m1)
    (hm2 : Uses false true false false m2) {u t : CodeState} (h1 : Eval m1 fourS u)
    (h2 : Eval m2 u t) (ht : SameDisplay t fourT) : ¬ DistAtLeast 2 u := by
  obtain ⟨hsub, hQu⟩ := deletions_rows m1 hm1 h1
  obtain ⟨hpre, _⟩ := additions_rows m2 hm2 h2
  have hL1 := hsub.map display
  have hL2 : u.rows.map display <+: t.rows.map display := hpre.map display
  rw [ht.2] at hL2
  generalize hL : u.rows.map display = L at hL1 hL2
  match L, hL1, hL2 with
  | [], _, _ => exact not_dist_two_of_display (v := fourV0) hQu hL (by decide)
  | [x0], _, h =>
      have e : x0 = (.X, [0, 2, 3, 4]) := ((List.cons_prefix_cons).mp h).1
      subst e
      exact not_dist_two_of_display (v := fourV1) hQu hL (by decide)
  | [x0, x1], _, h =>
      have e0 : x0 = (.X, [0, 2, 3, 4]) := ((List.cons_prefix_cons).mp h).1
      have e1 : x1 = (.Z, [0, 1, 2, 3, 4]) :=
        ((List.cons_prefix_cons).mp ((List.cons_prefix_cons).mp h).2).1
      subst e0; subst e1
      exact not_dist_two_of_display (v := fourV2) hQu hL (by decide)
  | [_, _, x2], hs, h =>
      have e2 : x2 = (.X, [1, 2, 3, 4]) :=
        ((List.cons_prefix_cons).mp ((List.cons_prefix_cons).mp
          ((List.cons_prefix_cons).mp h).2).2).1
      subst e2
      have hm : ((Sector.X, [1, 2, 3, 4]) : Sector × List Nat) ∈ fourS.rows.map display :=
        hs.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
      rcases List.mem_cons.mp hm with e | hm
      · exact absurd (congrArg Prod.snd e) (by decide)
      rcases List.mem_cons.mp hm with e | hm
      · exact absurd (congrArg Prod.fst e) (by decide)
      rcases List.mem_cons.mp hm with e | hm
      · exact absurd (congrArg Prod.snd e) (by decide)
      exact absurd hm List.not_mem_nil
  | _ :: _ :: _ :: _ :: _, _, h =>
      have h3 := ((List.cons_prefix_cons).mp ((List.cons_prefix_cons).mp
        ((List.cons_prefix_cons).mp h).2).2).2
      exact absurd (List.prefix_nil.mp h3) (fun e => nomatch e)

/-- §4.90, Example 7: no add-then-delete kernel command takes `fourS` to the
    display of `fourT` at all. Its peak would display the `X`-rows
    `{0,2,3,4}`, `{0,1}`, and `{1,2,3,4}`, which are dependent. -/
theorem four_phase_no_peak {m1 m2 : Command} (hm1 : Uses false true false false m1)
    (hm2 : Uses true false false false m2) {u t : CodeState} (h1 : Eval m1 fourS u)
    (h2 : Eval m2 u t) (ht : SameDisplay t fourT) : False := by
  obtain ⟨hpre, hQu⟩ := additions_rows m1 hm1 h1
  obtain ⟨hsub, _⟩ := deletions_rows m2 hm2 h2
  have hwfu := wf_of_eval_all h1 wf_fourS
  have hmem : ((Sector.X, [1, 2, 3, 4]) : Sector × List Nat) ∈ t.rows.map display := by
    rw [ht.2]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  obtain ⟨r, hrt, hrd⟩ := List.mem_map.mp hmem
  have hr : r ∈ u.rows := hsub.subset hrt
  have hrs : r.sector = .X := congrArg Prod.fst hrd
  have hrS : r.support = [1, 2, 3, 4] := congrArg Prod.snd hrd
  have hS := hpre.sublist
  have m0 : (⟨0, .X, [0, 2, 3, 4]⟩ : Row) ∈ u.rows := hS.subset (List.mem_cons_self ..)
  have m2 : (⟨2, .X, [0, 1]⟩ : Row) ∈ u.rows :=
    hS.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  have hids := hwfu.2.1
  have n0 : r.id ≠ 0 := fun e => by
    have := id_inj_of_nodup hids hr m0 e
    rw [this] at hrS; exact absurd hrS (by decide)
  have n2 : r.id ≠ 2 := fun e => by
    have := id_inj_of_nodup hids hr m2 e
    rw [this] at hrS; exact absurd hrS (by decide)
  have hind := independentGenerator_of_wf hwfu ⟨r, hr, rfl⟩
  unfold IndependentGenerator at hind
  rw [rowById_of_mem u hids r hr] at hind
  apply hind
  have hf : fourS.rows.filter (fun r' => r'.sector = r.sector ∧ r'.id ≠ r.id) =
      [⟨0, .X, [0, 2, 3, 4]⟩, ⟨2, .X, [0, 1]⟩] := by
    simp [fourS, hrs, Ne.symm n0, Ne.symm n2]
  have hsl : ([⟨0, .X, [0, 2, 3, 4]⟩, ⟨2, .X, [0, 1]⟩] : List Row).Sublist
      (u.rows.filter (fun r' => r'.sector = r.sector ∧ r'.id ≠ r.id)) := by
    rw [← hf]; exact hS.filter _
  apply inSpanRows_of_sublist u.Q hsl
  have hv : rowVector u.Q r = rowVector u.Q ⟨0, .X, [1, 2, 3, 4]⟩ := by
    unfold rowVector; rw [hrS]
  rw [hv, hQu]
  exact inSpanRows_of_bool (by decide)

end CodeCalculus
