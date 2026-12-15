import CodeCalculus.Reachability

namespace CodeCalculus

/-!
# Expressivity and paths that keep the qubit count

Mechanizes the two statements of `spec/OPERATIONAL_SEMANTICS.md` §4.59 that
`Reachability.lean` left hand-derived.

* Theorem 3 (expressivity). `expressivity`: for a well-formed state `c`, some
  closed term `m ▷ empty` with `m` in the generating fragment has a value
  that agrees with `c` on display exactly when `c` has at most
  `totalIdentifiers` displayed rows. `evalTerm_rows_le` and
  `expressivity_of_term` give the other half: the value of a closed term is
  well-formed, has at most `totalIdentifiers` rows, and is therefore
  expressed by the generating fragment. They take as a hypothesis that the
  value of the term's expression has its identifier history inside the
  enumeration. `evalExpr_empty_used_within_capacity` discharges it for
  `empty`. It is not derived here for the other constructors.
* Proposition 5 (transition completeness inside `CSS_{>= c}`).
  `elementary_transition_inside`: the path of
  `elementary_transition_complete` can be taken as delete, extend, puncture,
  add, and then every state it passes through, after each atomic command, is
  well-formed and has at least as many qubits as the source or as the
  target. `elementary_transition_inside_ge` is the form with a threshold
  `c`.

"The states an evaluation passes through" is `Trace` (`TermSoundness.lean`):
one state per primitive step.

The identification of a named family with `CSS_{>= c}` (`spec/TAXONOMY.md`,
derivation (U)) is not mechanized, so these theorems do not machine-check a
family-level statement.
-/

/-! ### Lists -/

/-- A duplicate-free list contained in another is no longer than it. -/
theorem nodup_subset_length_le :
    ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a l1 ih =>
      intro l2 hnd hsub
      have ha : a ∈ l2 := hsub a (List.Mem.head _)
      have hnd' := List.nodup_cons.mp hnd
      have hsub' : ∀ x ∈ l1, x ∈ l2.filter (fun y => y ≠ a) := by
        intro x hx
        have hne : x ≠ a := fun h => hnd'.1 (h ▸ hx)
        exact List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem _ hx), decide_eq_true hne⟩
      have h1 := ih (l2.filter (fun y => y ≠ a)) hnd'.2 hsub'
      have h2 := length_filter_ne_lt l2 a ha
      simp only [List.length_cons]
      omega

/-- A duplicate-free list of naturals below `N` has at most `N` entries. -/
theorem nodup_lt_length_le (N : Nat) (l : List Nat) (hnd : l.Nodup)
    (h : ∀ x ∈ l, x < N) : l.length ≤ N := by
  have := nodup_subset_length_le l (List.range N) hnd
    (fun x hx => List.mem_range.mpr (h x hx))
  rwa [List.length_range] at this

theorem mem_filter_not_contains (l P : List Nat) (q : Nat) :
    q ∈ l.filter (fun x => !(P.contains x)) ↔ q ∈ l ∧ q ∉ P := by
  rw [List.mem_filter]
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨h, fun hin => ?_⟩
    rw [List.contains_iff_mem.mpr hin] at hc
    exact absurd hc (by decide)
  · rintro ⟨h, hn⟩
    refine ⟨h, ?_⟩
    cases hc : P.contains q with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) hn

/-! ### The namespace along an evaluation -/

/-- Without `E-PUNCTURE`, an elementary command keeps every qubit. -/
theorem uses_grow {del add ext : Bool} {m : Command} {s t : CodeState} (h : Eval m s t) :
    Uses del add false ext m → EncodingWellFormed s → ∀ q ∈ s.Q, q ∈ t.Q := by
  induction h with
  | skip _ => intro _ _ q hq; exact hq
  | seq h1 _ ih1 ih2 =>
      intro hm hwf q hq
      exact ih2 hm.2 (wf_of_eval_all h1 hwf) q (ih1 hm.1 hwf q hq)
  | delete _ _ heq => intro _ _ q hq; subst heq; exact hq
  | add _ _ _ _ _ heq _ => intro _ _ q hq; subst heq; exact hq
  | @extend delta adds s s' hok heq _ =>
      intro hm hwf q hq
      obtain ⟨_, hd, ha⟩ := hm
      subst ha
      subst heq
      match delta, hd, hok with
      | [p], _, hok =>
          have hpQ : p ∉ s.Q := fun hin =>
            hok.1 p (List.Mem.head _) (List.contains_iff_mem.mpr hin)
          have hnd1 : (s.Q ++ [p]).Nodup := nodup_append_singleton s.Q p hwf.1 hpQ
          show q ∈ sortNat ((s.Q ++ [p]).eraseDups)
          rw [eraseDups_of_nodup _ hnd1]
          exact (sortNat_perm _).mem_iff.mpr (List.mem_append_left _ hq)
  | puncture _ _ => intro hm; exact Bool.noConfusion (hm : false = true)
  | graft _ _ _ _ _ _ _ _ _ _ => intro hm; exact False.elim hm
  | rebase _ _ _ _ => intro hm; exact False.elim hm
  | hadamard _ _ => intro hm; exact False.elim hm
  | hadamardSplit _ _ _ _ => intro hm; exact False.elim hm
  | peel _ _ _ _ _ => intro hm; exact False.elim hm
  | cnotSwap _ _ => intro hm; exact False.elim hm
  | split _ _ _ _ _ _ => intro hm; exact False.elim hm
  | relabel _ _ => intro hm; exact False.elim hm
  | decouple _ _ _ _ _ _ => intro hm; exact False.elim hm

/-- Without `E-EXTEND`, an elementary command adds no qubit. -/
theorem uses_shrink {del add punct : Bool} {m : Command} {s t : CodeState}
    (h : Eval m s t) :
    Uses del add punct false m → ∀ q ∈ t.Q, q ∈ s.Q := by
  induction h with
  | skip _ => intro _ q hq; exact hq
  | seq _ _ ih1 ih2 => intro hm q hq; exact ih1 hm.1 q (ih2 hm.2 q hq)
  | delete _ _ heq => intro _ q hq; subst heq; exact hq
  | add _ _ _ _ _ heq _ => intro _ q hq; subst heq; exact hq
  | puncture _ heq =>
      intro _ q hq
      subst heq
      exact (List.mem_filter.mp hq).1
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

/-- Every state of a trace from a well-formed state is well-formed. -/
theorem trace_wf {m : Command} {s t : CodeState} {cs : List CodeState}
    (h : Trace m s cs t) : EncodingWellFormed s → ∀ x ∈ cs, EncodingWellFormed x := by
  induction h with
  | step _ hstep =>
      intro hwf x hx
      rw [List.mem_singleton.mp hx]
      exact wf_of_eval_all hstep hwf
  | seq h1 _ ih1 ih2 =>
      intro hwf x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih1 hwf x hx
      · exact ih2 (wf_of_eval_all h1.eval hwf) x hx

/-- Without `E-PUNCTURE`, every state of a trace contains the source
    namespace. -/
theorem trace_grow {del add ext : Bool} {m : Command} {s t : CodeState}
    {cs : List CodeState} (h : Trace m s cs t) :
    Uses del add false ext m → EncodingWellFormed s →
      ∀ x ∈ cs, ∀ q ∈ s.Q, q ∈ x.Q := by
  induction h with
  | step _ hstep =>
      intro hm hwf x hx q hq
      rw [List.mem_singleton.mp hx]
      exact uses_grow hstep hm hwf q hq
  | seq h1 _ ih1 ih2 =>
      intro hm hwf x hx q hq
      rcases List.mem_append.mp hx with hx | hx
      · exact ih1 hm.1 hwf x hx q hq
      · exact ih2 hm.2 (wf_of_eval_all h1.eval hwf) x hx q
          (uses_grow h1.eval hm.1 hwf q hq)

/-- Without `E-EXTEND`, every state of a trace contains the target
    namespace. -/
theorem trace_shrink {del add punct : Bool} {m : Command} {s t : CodeState}
    {cs : List CodeState} (h : Trace m s cs t) :
    Uses del add punct false m → ∀ x ∈ cs, ∀ q ∈ t.Q, q ∈ x.Q := by
  induction h with
  | step _ _ =>
      intro _ x hx q hq
      rw [List.mem_singleton.mp hx]
      exact hq
  | seq _ h2 ih1 ih2 =>
      intro hm x hx q hq
      rcases List.mem_append.mp hx with hx | hx
      · exact ih1 hm.1 x hx q (uses_shrink h2.eval hm.2 q hq)
      · exact ih2 hm.2 x hx q hq

/-! ### Puncturing a chosen set of qubits -/

/-- Puncture the qubits of `P` that a check-free state has. -/
theorem puncture_list_reach :
    ∀ (P Q u : List Nat), Q.Nodup →
      ∃ m Q', Uses false false true false m ∧ Eval m ⟨Q, [], u⟩ ⟨Q', [], u⟩ ∧
        Q'.Nodup ∧ ∀ q, q ∈ Q' ↔ (q ∈ Q ∧ q ∉ P) := by
  intro P
  induction P with
  | nil =>
      intro Q u hQ
      exact ⟨.skip, Q, trivial, Eval.skip _, hQ,
        fun q => ⟨fun h => ⟨h, fun h' => by cases h'⟩, fun h => h.1⟩⟩
  | cons p P ih =>
      intro Q u hQ
      cases hc : Q.contains p with
      | false =>
          have hp : p ∉ Q := fun hin => by
            rw [List.contains_iff_mem.mpr hin] at hc
            exact Bool.noConfusion hc
          obtain ⟨m, Q', hm, hev, hQ', hmem⟩ := ih Q u hQ
          refine ⟨m, Q', hm, hev, hQ', fun q => ?_⟩
          rw [hmem q]
          constructor
          · rintro ⟨hq, hn⟩
            refine ⟨hq, fun h => ?_⟩
            rcases List.mem_cons.mp h with h | h
            · exact hp (h ▸ hq)
            · exact hn h
          · rintro ⟨hq, hn⟩
            exact ⟨hq, fun h => hn (List.mem_cons_of_mem _ h)⟩
      | true =>
          have hp : p ∈ Q := List.contains_iff_mem.mp hc
          have hsub : (Q.filter (fun qa => qa ≠ p)).Sublist Q := List.filter_sublist
          have hev : Eval (.puncture p) ⟨Q, [], u⟩ ⟨Q.filter (fun qa => qa ≠ p), [], u⟩ :=
            Eval.puncture hp rfl
          obtain ⟨m, Q', hm, hev2, hQ', hmem⟩ := ih _ u (hQ.sublist hsub)
          refine ⟨.seq (.puncture p) m, Q', ⟨rfl, hm⟩, Eval.seq hev hev2, hQ', fun q => ?_⟩
          rw [hmem q, List.mem_filter]
          constructor
          · rintro ⟨⟨hq, hne⟩, hn⟩
            refine ⟨hq, fun h => ?_⟩
            rcases List.mem_cons.mp h with h | h
            · exact of_decide_eq_true hne h
            · exact hn h
          · rintro ⟨hq, hn⟩
            exact ⟨⟨hq, decide_eq_true (fun h => hn (h ▸ List.Mem.head _))⟩,
              fun h => hn (List.mem_cons_of_mem _ h)⟩

/-! ### Proposition 5 -/

/-- §4.59, Proposition 5. Between two well-formed states, under the H-4
    capacity bound, there is an elementary command whose evaluation ends at a
    state that agrees with the target on display and passes, after each
    atomic command, only through well-formed states with at least as many
    qubits as the source or as the target. -/
theorem elementary_transition_inside (c1 c2 : CodeState)
    (h1 : EncodingWellFormed c1) (h2 : EncodingWellFormed c2)
    (hcap : c1.used.length + c2.rows.length ≤ totalIdentifiers) :
    ∃ m cs t, Elementary m ∧ Trace m c1 cs t ∧ EncodingWellFormed t ∧
      SameDisplay t c2 ∧ t.used = c1.used ++ mintFresh c1.used c2.rows.length ∧
      ∀ x ∈ cs, EncodingWellFormed x ∧
        (c1.Q.length ≤ x.Q.length ∨ c2.Q.length ≤ x.Q.length) := by
  -- delete the rows of the source
  obtain ⟨md, hmd, hed⟩ := delete_all_reach c1.rows.length c1 (Nat.le_refl _) h1
  -- extend by the qubits of the target the source lacks
  have hLnd : (c2.Q.filter (fun q => !(c1.Q.contains q))).Nodup :=
    h2.1.sublist List.filter_sublist
  have hLdisj : ∀ q ∈ c2.Q.filter (fun q => !(c1.Q.contains q)), q ∉ c1.Q :=
    fun q hq => ((mem_filter_not_contains c2.Q c1.Q q).mp hq).2
  obtain ⟨me, Qe, hme, hee, hndQe, hmemQe⟩ :=
    extend_all_reach _ c1.Q c1.used h1.1 hLnd hLdisj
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
  obtain ⟨ma, t, hma, hea, hwf, hQ, hdisp, hused⟩ :=
    add_all_reach c2 h2 c2.rows [] ⟨Qp, [], c1.used⟩ rfl (wf_rowless Qp c1.used hndQp)
      hQp rfl hcap
  obtain ⟨csd, htd⟩ := trace_of_eval md hed
  obtain ⟨cse, hte⟩ := trace_of_eval me hee
  obtain ⟨csp, htp⟩ := trace_of_eval mp hep
  obtain ⟨csa, hta⟩ := trace_of_eval ma hea
  have hwfd : EncodingWellFormed ⟨c1.Q, [], c1.used⟩ := wf_rowless _ _ h1.1
  have htrace : Trace (.seq md (.seq me (.seq mp ma))) c1
      (csd ++ (cse ++ (csp ++ csa))) t :=
    Trace.seq htd (Trace.seq hte (Trace.seq htp hta))
  refine ⟨.seq md (.seq me (.seq mp ma)), csd ++ (cse ++ (csp ++ csa)), t,
    ⟨uses_elementary _ hmd, uses_elementary _ hme, uses_elementary _ hmp,
      uses_elementary _ hma⟩,
    htrace, hwf, ⟨fun q => by rw [hQ]; exact hQp q, hdisp⟩, hused, ?_⟩
  intro x hx
  refine ⟨trace_wf htrace h1 x hx, ?_⟩
  have hfrom1 : (∀ q ∈ c1.Q, q ∈ x.Q) → c1.Q.length ≤ x.Q.length :=
    nodup_subset_length_le c1.Q x.Q h1.1
  have hfrom2 : (∀ q ∈ c2.Q, q ∈ x.Q) → c2.Q.length ≤ x.Q.length :=
    nodup_subset_length_le c2.Q x.Q h2.1
  rcases List.mem_append.mp hx with hx | hx
  · exact Or.inl (hfrom1 (trace_grow htd hmd h1 x hx))
  · rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (hfrom1 (trace_grow hte hme hwfd x hx))
    · rcases List.mem_append.mp hx with hx | hx
      · exact Or.inr (hfrom2 (fun q hq =>
          trace_shrink htp hmp x hx q ((hQp q).mpr hq)))
      · exact Or.inr (hfrom2 (fun q hq =>
          trace_shrink hta hma x hx q (by rw [hQ]; exact (hQp q).mpr hq)))

/-- Proposition 5 with a threshold: when both endpoints have at least `c`
    qubits, so does every state on the path. -/
theorem elementary_transition_inside_ge (c : Nat) (c1 c2 : CodeState)
    (h1 : EncodingWellFormed c1) (h2 : EncodingWellFormed c2)
    (hc1 : c ≤ c1.Q.length) (hc2 : c ≤ c2.Q.length)
    (hcap : c1.used.length + c2.rows.length ≤ totalIdentifiers) :
    ∃ m cs t, Elementary m ∧ Trace m c1 cs t ∧ EncodingWellFormed t ∧
      SameDisplay t c2 ∧ t.used = c1.used ++ mintFresh c1.used c2.rows.length ∧
      ∀ x ∈ cs, EncodingWellFormed x ∧ c ≤ x.Q.length := by
  obtain ⟨m, cs, t, hm, htr, hwf, hd, hu, hall⟩ :=
    elementary_transition_inside c1 c2 h1 h2 hcap
  refine ⟨m, cs, t, hm, htr, hwf, hd, hu, fun x hx => ?_⟩
  obtain ⟨hx1, hx2⟩ := hall x hx
  refine ⟨hx1, ?_⟩
  rcases hx2 with h | h
  · exact Nat.le_trans hc1 h
  · exact Nat.le_trans hc2 h

/-! ### Theorem 3 -/

/-- A well-formed state whose identifier history lies inside the enumeration
    displays at most `totalIdentifiers` rows. -/
theorem rows_length_le_of_used {t : CodeState} (hwf : EncodingWellFormed t)
    (h : ∀ id ∈ t.used, id < totalIdentifiers) :
    t.rows.length ≤ totalIdentifiers := by
  have := nodup_lt_length_le totalIdentifiers (t.rows.map Row.id) hwf.2.1
    (fun x hx => by
      obtain ⟨r, hr, hrx⟩ := List.mem_map.mp hx
      exact hrx ▸ h _ (ids_subset_used_of_wf hwf r hr))
  rwa [List.length_map] at this

theorem evalExpr_empty_used_within_capacity {s : CodeState}
    (h : EvalExpr StateExpr.empty s) : ∀ id ∈ s.used, id < totalIdentifiers := by
  cases h
  intro id hid
  have hused : emptyCodeState.used = [] := rfl
  rw [hused] at hid
  cases hid

/-- The value of a closed term is well-formed and displays at most
    `totalIdentifiers` rows, given well-formed base states and an expression
    value whose identifier history lies inside the enumeration. -/
theorem evalTerm_rows_le {term : ClosedTerm} {t : CodeState}
    (h : EvalTerm term t) (hbase : ExprBaseWF term.expr)
    (hrange : ∀ s, EvalExpr term.expr s → ∀ id ∈ s.used, id < totalIdentifiers) :
    EncodingWellFormed t ∧ t.rows.length ≤ totalIdentifiers := by
  cases h with
  | eval hexpr hcmd =>
      have hwf := wf_of_eval_all hcmd (wf_of_evalExpr hexpr hbase)
      exact ⟨hwf, rows_length_le_of_used hwf
        (eval_used_within_capacity hcmd (hrange _ hexpr))⟩

/-- §4.59, Theorem 3, second half: the value of a closed term is expressed by
    the generating fragment over `empty`, under the hypotheses of
    `evalTerm_rows_le`. -/
theorem expressivity_of_term {term : ClosedTerm} {t : CodeState}
    (h : EvalTerm term t) (hbase : ExprBaseWF term.expr)
    (hrange : ∀ s, EvalExpr term.expr s → ∀ id ∈ s.used, id < totalIdentifiers) :
    ∃ m t', Generating m ∧ EvalTerm { command := m, expr := StateExpr.empty } t' ∧
      EncodingWellFormed t' ∧ SameDisplay t' t ∧
      t'.used = mintFresh [] t.rows.length := by
  obtain ⟨hwf, hle⟩ := evalTerm_rows_le h hbase hrange
  exact elementary_generation_complete t hwf hle

/-- §4.59, Theorem 3: a well-formed state is expressed, up to display, by a
    closed term of the generating fragment over `empty` exactly when it
    displays at most `totalIdentifiers` rows. -/
theorem expressivity (c : CodeState) (hwf : EncodingWellFormed c) :
    (∃ m t, Generating m ∧ EvalTerm { command := m, expr := StateExpr.empty } t ∧
      SameDisplay t c) ↔ c.rows.length ≤ totalIdentifiers := by
  constructor
  · rintro ⟨m, t, _, h, hd⟩
    have hle := (evalTerm_rows_le h trivial
      (fun _ hs => evalExpr_empty_used_within_capacity hs)).2
    have hlen := congrArg List.length hd.2
    simp only [List.length_map] at hlen
    omega
  · intro hle
    obtain ⟨m, t, hm, h, _, hd, _⟩ := elementary_generation_complete c hwf hle
    exact ⟨m, t, hm, h, hd⟩

end CodeCalculus
