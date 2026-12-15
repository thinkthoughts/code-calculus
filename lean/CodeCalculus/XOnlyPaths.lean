import CodeCalculus.FamilyPaths

/-! # Elementary paths that stay inside the proper `X`-only states (§4.67)

`spec/OPERATIONAL_SEMANTICS.md` §4.67 (2026-12-10) derives by hand that every
well-formed state on at least two qubits whose `Z` row space is zero and
whose `X` row space has dimension at most `n - 1` is a member of the balanced
family `F_{L-BALANCED}` (Proposition 10), and concludes that this class is
transition complete for the elementary fragment (Corollary 3). This module
mechanizes the path half of Corollary 3, over displays:

* `XOnlyProper s`: `s` is well-formed, has at least two qubits, displays
  `X`-rows only, and displays fewer rows than it has qubits. For a
  well-formed state the displayed rows are independent (I2), so the last
  clause says that the `X` row space has dimension at most `n - 1`.
* `xOnly_transition_inside`: between two such states, under the H-4
  capacity bound, the path of `elementary_transition_inside` (delete, extend,
  puncture, add) ends at a state that agrees with the target on display, and
  every state it passes through, after each atomic command, satisfies
  `XOnlyProper`.

The membership half, Proposition 10, is a hand derivation with a finite
check in `machine/experiments/family_transition_checks.py`. Lean has no
membership predicate for the balanced family, so no family-level statement is
machine-checked here. -/

namespace CodeCalculus

/-- Every displayed row is an `X`-row. -/
def XOnly (s : CodeState) : Prop := ∀ r ∈ s.rows, r.sector = Sector.X

/-- The proper `X`-only states: well-formed, at least two qubits, `X`-rows
    only, and fewer displayed rows than qubits. -/
def XOnlyProper (s : CodeState) : Prop :=
  EncodingWellFormed s ∧ 2 ≤ s.Q.length ∧ XOnly s ∧ s.rows.length < s.Q.length

/-! ### The phases, one evaluation at a time -/

/-- A deletion-only command keeps the namespace and shrinks the display to a
    sublist. -/
theorem eval_delete_phase {m : Command} {s t : CodeState} (h : Eval m s t) :
    Uses true false false false m → t.Q = s.Q ∧ t.rows.Sublist s.rows := by
  induction h with
  | skip _ => intro _; exact ⟨rfl, List.Sublist.refl _⟩
  | seq _ _ ih1 ih2 =>
      intro hm
      obtain ⟨hQ1, hr1⟩ := ih1 hm.1
      obtain ⟨hQ2, hr2⟩ := ih2 hm.2
      exact ⟨hQ2.trans hQ1, hr2.trans hr1⟩
  | delete _ _ heq => intro _; subst heq; exact ⟨rfl, List.filter_sublist⟩
  | add _ _ _ _ _ _ _ => intro hm; exact Bool.noConfusion (hm : false = true)
  | puncture _ _ => intro hm; exact Bool.noConfusion (hm : false = true)
  | extend _ _ _ => intro hm; exact Bool.noConfusion (hm.1 : false = true)
  | graft _ _ _ _ _ _ _ _ _ _ => intro hm; exact False.elim hm
  | rebase _ _ _ _ => intro hm; exact False.elim hm
  | hadamard _ _ => intro hm; exact False.elim hm
  | hadamardSplit _ _ _ _ => intro hm; exact False.elim hm
  | peel _ _ _ _ _ => intro hm; exact False.elim hm
  | cnotSwap _ _ => intro hm; exact False.elim hm
  | split _ _ _ _ _ _ => intro hm; exact False.elim hm
  | relabel _ _ => intro hm; exact False.elim hm
  | decouple _ _ _ _ _ _ => intro hm; exact False.elim hm

/-- An addition-only command keeps the namespace and extends the display. -/
theorem eval_add_phase {m : Command} {s t : CodeState} (h : Eval m s t) :
    Uses false true false false m → t.Q = s.Q ∧ s.rows <+: t.rows := by
  induction h with
  | skip _ => intro _; exact ⟨rfl, List.prefix_refl _⟩
  | seq _ _ ih1 ih2 =>
      intro hm
      obtain ⟨hQ1, hr1⟩ := ih1 hm.1
      obtain ⟨hQ2, hr2⟩ := ih2 hm.2
      exact ⟨hQ2.trans hQ1, hr1.trans hr2⟩
  | delete _ _ _ => intro hm; exact Bool.noConfusion (hm : false = true)
  | add _ _ _ _ _ heq _ =>
      intro _
      subst heq
      exact ⟨rfl, List.prefix_append _ _⟩
  | puncture _ _ => intro hm; exact Bool.noConfusion (hm : false = true)
  | extend _ _ _ => intro hm; exact Bool.noConfusion (hm.1 : false = true)
  | graft _ _ _ _ _ _ _ _ _ _ => intro hm; exact False.elim hm
  | rebase _ _ _ _ => intro hm; exact False.elim hm
  | hadamard _ _ => intro hm; exact False.elim hm
  | hadamardSplit _ _ _ _ => intro hm; exact False.elim hm
  | peel _ _ _ _ _ => intro hm; exact False.elim hm
  | cnotSwap _ _ => intro hm; exact False.elim hm
  | split _ _ _ _ _ _ => intro hm; exact False.elim hm
  | relabel _ _ => intro hm; exact False.elim hm
  | decouple _ _ _ _ _ _ => intro hm; exact False.elim hm

/-- Punctures and row-free extensions keep a check-free state check-free. -/
theorem eval_rowless_phase {punct ext : Bool} {m : Command} {s t : CodeState}
    (h : Eval m s t) : Uses false false punct ext m → s.rows = [] → t.rows = [] := by
  induction h with
  | skip _ => intro _ hs; exact hs
  | seq _ _ ih1 ih2 => intro hm hs; exact ih2 hm.2 (ih1 hm.1 hs)
  | delete _ _ _ => intro hm; exact Bool.noConfusion (hm : false = true)
  | add _ _ _ _ _ _ _ => intro hm; exact Bool.noConfusion (hm : false = true)
  | puncture _ heq =>
      intro _ hs
      subst heq
      simp only [punctureState, hs, List.filter_nil]
  | @extend delta adds s s' _ heq _ =>
      intro hm hs
      obtain ⟨_, _, ha⟩ := hm
      subst ha
      subst heq
      simp only [extendState, hs, List.nil_append]
      rfl
  | graft _ _ _ _ _ _ _ _ _ _ => intro hm; exact False.elim hm
  | rebase _ _ _ _ => intro hm; exact False.elim hm
  | hadamard _ _ => intro hm; exact False.elim hm
  | hadamardSplit _ _ _ _ => intro hm; exact False.elim hm
  | peel _ _ _ _ _ => intro hm; exact False.elim hm
  | cnotSwap _ _ => intro hm; exact False.elim hm
  | split _ _ _ _ _ _ => intro hm; exact False.elim hm
  | relabel _ _ => intro hm; exact False.elim hm
  | decouple _ _ _ _ _ _ => intro hm; exact False.elim hm

/-! ### The phases, along a trace -/

theorem trace_delete_phase {m : Command} {s t : CodeState} {cs : List CodeState}
    (h : Trace m s cs t) :
    Uses true false false false m → ∀ x ∈ cs, x.Q = s.Q ∧ x.rows.Sublist s.rows := by
  induction h with
  | step _ hstep =>
      intro hm x hx
      rw [List.mem_singleton.mp hx]
      exact eval_delete_phase hstep hm
  | seq h1 _ ih1 ih2 =>
      intro hm x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih1 hm.1 x hx
      · obtain ⟨hQu, hru⟩ := eval_delete_phase h1.eval hm.1
        obtain ⟨hQx, hrx⟩ := ih2 hm.2 x hx
        exact ⟨hQx.trans hQu, hrx.trans hru⟩

theorem trace_add_phase {m : Command} {s t : CodeState} {cs : List CodeState}
    (h : Trace m s cs t) :
    Uses false true false false m → ∀ x ∈ cs, x.Q = t.Q ∧ x.rows <+: t.rows := by
  induction h with
  | step _ hstep =>
      intro _ x hx
      rw [List.mem_singleton.mp hx]
      exact ⟨rfl, List.prefix_refl _⟩
  | seq _ h2 ih1 ih2 =>
      intro hm x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨hQx, hrx⟩ := ih1 hm.1 x hx
        obtain ⟨hQt, hrt⟩ := eval_add_phase h2.eval hm.2
        exact ⟨hQx.trans hQt.symm, hrx.trans hrt⟩
      · exact ih2 hm.2 x hx

theorem trace_rowless_phase {punct ext : Bool} {m : Command} {s t : CodeState}
    {cs : List CodeState} (h : Trace m s cs t) :
    Uses false false punct ext m → s.rows = [] → ∀ x ∈ cs, x.rows = [] := by
  induction h with
  | step _ hstep =>
      intro hm hs x hx
      rw [List.mem_singleton.mp hx]
      exact eval_rowless_phase hstep hm hs
  | seq h1 _ ih1 ih2 =>
      intro hm hs x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih1 hm.1 hs x hx
      · exact ih2 hm.2 (eval_rowless_phase h1.eval hm.1 hs) x hx

/-! ### The path -/

/-- Two duplicate-free lists with the same members have the same length. -/
theorem length_eq_of_mem_iff {a b : List Nat} (ha : a.Nodup) (hb : b.Nodup)
    (h : ∀ q, q ∈ a ↔ q ∈ b) : a.length = b.length :=
  Nat.le_antisymm (nodup_subset_length_le a b ha (fun q hq => (h q).mp hq))
    (nodup_subset_length_le b a hb (fun q hq => (h q).mpr hq))

/-- §4.67, Corollary 3, path half. Between two proper `X`-only states, under
    the H-4 capacity bound, there is an elementary command whose evaluation
    ends at a state that agrees with the target on display and passes, after
    each atomic command, only through proper `X`-only states. -/
theorem xOnly_transition_inside (c1 c2 : CodeState)
    (h1 : XOnlyProper c1) (h2 : XOnlyProper c2)
    (hcap : c1.used.length + c2.rows.length ≤ totalIdentifiers) :
    ∃ m cs t, Elementary m ∧ Trace m c1 cs t ∧ EncodingWellFormed t ∧
      SameDisplay t c2 ∧ ∀ x ∈ cs, XOnlyProper x := by
  obtain ⟨hwf1, hn1, hx1, hr1⟩ := h1
  obtain ⟨hwf2, hn2, hx2, hr2⟩ := h2
  -- delete the rows of the source
  obtain ⟨md, hmd, hed⟩ := delete_all_reach c1.rows.length c1 (Nat.le_refl _) hwf1
  -- extend by the qubits of the target the source lacks
  have hLnd : (c2.Q.filter (fun q => !(c1.Q.contains q))).Nodup :=
    hwf2.1.sublist List.filter_sublist
  have hLdisj : ∀ q ∈ c2.Q.filter (fun q => !(c1.Q.contains q)), q ∉ c1.Q :=
    fun q hq => ((mem_filter_not_contains c2.Q c1.Q q).mp hq).2
  obtain ⟨me, Qe, hme, hee, hndQe, hmemQe⟩ :=
    extend_all_reach _ c1.Q c1.used hwf1.1 hLnd hLdisj
  -- puncture the qubits of the source the target lacks
  obtain ⟨mp, Qp, hmp, hep, hndQp, hmemQp⟩ :=
    puncture_list_reach (c1.Q.filter (fun q => !(c2.Q.contains q))) Qe c1.used hndQe
  have hQp : ∀ q, q ∈ Qp ↔ q ∈ c2.Q := by
    intro q
    rw [hmemQp q, hmemQe q, mem_filter_not_contains, mem_filter_not_contains]
    constructor
    · rintro ⟨h | h, hn⟩
      · cases hc : c2.Q.contains q with
        | true => exact List.contains_iff_mem.mp hc
        | false =>
            exact absurd ⟨h, fun hin => by
              rw [List.contains_iff_mem.mpr hin] at hc
              exact Bool.noConfusion hc⟩ hn
      · exact h.1
    · intro hq
      refine ⟨?_, fun h => h.2 hq⟩
      cases hc : c1.Q.contains q with
      | true => exact Or.inl (List.contains_iff_mem.mp hc)
      | false =>
          exact Or.inr ⟨hq, fun hin => by
            rw [List.contains_iff_mem.mpr hin] at hc
            exact Bool.noConfusion hc⟩
  -- add the rows of the target
  obtain ⟨ma, t, hma, hea, hwf, hQ, hdisp, _⟩ :=
    add_all_reach c2 hwf2 c2.rows [] ⟨Qp, [], c1.used⟩ rfl (wf_rowless Qp c1.used hndQp)
      hQp rfl hcap
  obtain ⟨csd, htd⟩ := trace_of_eval md hed
  obtain ⟨cse, hte⟩ := trace_of_eval me hee
  obtain ⟨csp, htp⟩ := trace_of_eval mp hep
  obtain ⟨csa, hta⟩ := trace_of_eval ma hea
  have hwfd : EncodingWellFormed ⟨c1.Q, [], c1.used⟩ := wf_rowless _ _ hwf1.1
  have htrace : Trace (.seq md (.seq me (.seq mp ma))) c1
      (csd ++ (cse ++ (csp ++ csa))) t :=
    Trace.seq htd (Trace.seq hte (Trace.seq htp hta))
  have hsame : SameDisplay t c2 := ⟨fun q => by rw [hQ]; exact hQp q, hdisp⟩
  refine ⟨.seq md (.seq me (.seq mp ma)), csd ++ (cse ++ (csp ++ csa)), t,
    ⟨uses_elementary _ hmd, uses_elementary _ hme, uses_elementary _ hmp,
      uses_elementary _ hma⟩, htrace, hwf, hsame, ?_⟩
  intro x hx
  have hwfx : EncodingWellFormed x := trace_wf htrace hwf1 x hx
  have hfrom1 : (∀ q ∈ c1.Q, q ∈ x.Q) → c1.Q.length ≤ x.Q.length :=
    nodup_subset_length_le c1.Q x.Q hwf1.1
  have hfrom2 : (∀ q ∈ c2.Q, q ∈ x.Q) → c2.Q.length ≤ x.Q.length :=
    nodup_subset_length_le c2.Q x.Q hwf2.1
  -- the check-free phases
  have hrowless : x.rows = [] → 2 ≤ x.Q.length → XOnlyProper x := by
    intro hnil hn
    refine ⟨hwfx, hn, ?_, ?_⟩
    · intro r hr
      rw [hnil] at hr
      cases hr
    · rw [hnil]
      exact Nat.lt_of_lt_of_le (by decide) hn
  rcases List.mem_append.mp hx with hx | hx
  · -- deletion phase: a sublist of the source display, on the source namespace
    obtain ⟨hQx, hrx⟩ := trace_delete_phase htd hmd x hx
    refine ⟨hwfx, by rw [hQx]; exact hn1, ?_, ?_⟩
    · intro r hr
      exact hx1 r (hrx.subset hr)
    · rw [hQx]
      exact Nat.lt_of_le_of_lt hrx.length_le hr1
  · rcases List.mem_append.mp hx with hx | hx
    · exact hrowless (trace_rowless_phase hte hme rfl x hx)
        (Nat.le_trans hn1 (hfrom1 (trace_grow hte hme hwfd x hx)))
    · rcases List.mem_append.mp hx with hx | hx
      · exact hrowless (trace_rowless_phase htp hmp rfl x hx)
          (Nat.le_trans hn2 (hfrom2 (fun q hq =>
            trace_shrink htp hmp x hx q ((hQp q).mpr hq))))
      · -- addition phase: a prefix of the final display, on the target namespace
        obtain ⟨hQx, hrx⟩ := trace_add_phase hta hma x hx
        have hlenQ : x.Q.length = c2.Q.length := by
          rw [hQx]
          exact length_eq_of_mem_iff hwf.1 hwf2.1 hsame.1
        have hlenR : t.rows.length = c2.rows.length := by
          have := congrArg List.length hdisp
          simpa only [List.length_map] using this
        refine ⟨hwfx, by rw [hlenQ]; exact hn2, ?_, ?_⟩
        · intro r hr
          have hrt : display r ∈ t.rows.map display :=
            List.mem_map_of_mem (hrx.subset hr)
          rw [hdisp] at hrt
          obtain ⟨r', hr', hdr⟩ := List.mem_map.mp hrt
          have hsec : r'.sector = r.sector := congrArg Prod.fst hdr
          rw [← hsec]
          exact hx2 r' hr'
        · rw [hlenQ]
          exact Nat.lt_of_le_of_lt (Nat.le_trans hrx.length_le (Nat.le_of_eq hlenR)) hr2

end CodeCalculus
