import CodeCalculus.FamilyPaths
import CodeCalculus.Gate6WellFormedness
import CodeCalculus.SplitHadamard
import CodeCalculus.EvalWellFormedness

namespace CodeCalculus

/-!
# `≡`-exact reachability for the elementary fragment

Mechanizes `spec/OPERATIONAL_SEMANTICS.md` §4.59, Theorem 4: for
well-formed states `c1` and `c2`, some command of the elementary fragment
evaluates `c1` to a state `≡` to `c2` exactly when `ExactCond c1 c2` holds.

* `exactCond_of_eval`, `exact_reach_necessary`: the condition is necessary.
* `exact_reach_sufficient`: it is sufficient.
* `exact_reach_iff`: the characterization.

`ExactCond c1 c2` has three clauses. The identifier history of `c2` contains
that of `c1`. Every identifier of `c2`'s history that is new lies in the
enumeration, and every smaller identifier is in `c2`'s history, so the new
identifiers are the next canonical mints over `c1`'s history. Every row of
`c2` whose identifier is in `c1`'s history is a row of `c1`.
-/

/-- The condition of §4.59, Theorem 4. -/
def ExactCond (c1 c2 : CodeState) : Prop :=
  (∀ x, x ∈ c1.used → x ∈ c2.used) ∧
  (∀ x, x ∈ c2.used → x ∉ c1.used →
    x < totalIdentifiers ∧ ∀ y, y < x → y ∈ c2.used) ∧
  (∀ r, r ∈ c2.rows → r.id ∈ c1.used → r ∈ c1.rows)

theorem exactCond_refl (s : CodeState) : ExactCond s s :=
  ⟨fun _ h => h, fun _ h hn => absurd h hn, fun r hr hid => by
    exact hr⟩

theorem exactCond_trans {s u t : CodeState} (h1 : ExactCond s u) (h2 : ExactCond u t) :
    ExactCond s t := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  refine ⟨fun x hx => a2 x (a1 x hx), ?_, ?_⟩
  · intro x hx hns
    rcases Decidable.em (x ∈ u.used) with hu | hu
    · obtain ⟨hlt, hlow⟩ := b1 x hu hns
      exact ⟨hlt, fun y hy => a2 y (hlow y hy)⟩
    · exact b2 x hx hu
  · intro r hr hid
    exact c1 r (c2 r hr (a1 _ hid)) hid

/-- Along an evaluation of an elementary command, the condition holds between
    the source and the result. -/
theorem exactCond_of_eval {m : Command} {s t : CodeState} (h : Eval m s t) :
    Elementary m → ExactCond s t := by
  induction h with
  | skip _ => intro _; exact exactCond_refl _
  | seq _ _ ih1 ih2 => intro hm; exact exactCond_trans (ih1 hm.1) (ih2 hm.2)
  | delete _ _ heq =>
      intro _
      subst heq
      exact ⟨fun _ h => h, fun _ h hn => absurd h hn,
        fun r hr _ => (List.mem_filter.mp hr).1⟩
  | @add σ S s s' _ _ _ _ _ heq hcap =>
      intro _
      subst heq
      refine ⟨fun x hx => List.mem_append_left _ hx, ?_, ?_⟩
      · intro x hx hns
        have hx' : x ∈ s.used ++ [canonicalMint s.used] := hx
        rcases List.mem_append.mp hx' with h | h
        · exact absurd h hns
        · rw [List.mem_singleton.mp h]
          exact ⟨hcap, fun y hy => List.mem_append_left _
            (List.contains_iff_mem.mp (canonicalMint_least s.used y hy))⟩
      · intro r hr hid
        have hr' : r ∈ s.rows ++ [(⟨canonicalMint s.used, σ, S⟩ : Row)] := hr
        rcases List.mem_append.mp hr' with h | h
        · exact h
        · rw [List.mem_singleton.mp h] at hid
          exact absurd (List.contains_iff_mem.mpr hid) (canonicalMint_fresh s.used)
  | puncture _ heq =>
      intro _
      subst heq
      exact ⟨fun _ h => h, fun _ h hn => absurd h hn,
        fun r hr _ => (List.mem_filter.mp hr).1⟩
  | @extend delta adds s s' _ heq _ =>
      intro hm
      have hadds : adds = [] := hm.2
      subst hadds
      subst heq
      refine ⟨fun x hx => List.mem_append_left _ hx, ?_, ?_⟩
      · intro x hx hns
        have hx' : x ∈ s.used ++ ([] : List Nat) := hx
        rw [List.append_nil] at hx'
        exact absurd hx' hns
      · intro r hr _
        have hr' : r ∈ s.rows ++ ([] : List Row) := hr
        rw [List.append_nil] at hr'
        exact hr'
  | graft _ _ _ _ _ _ _ _ _ _ => intro hm; exact False.elim hm
  | rebase _ _ _ _ => intro hm; exact False.elim hm
  | hadamard _ _ => intro hm; exact False.elim hm
  | hadamardSplit _ _ _ _ => intro hm; exact False.elim hm
  | peel _ _ _ _ _ => intro hm; exact False.elim hm
  | cnotSwap _ _ => intro hm; exact False.elim hm
  | split _ _ _ _ _ _ => intro hm; exact False.elim hm
  | relabel _ _ => intro hm; exact False.elim hm
  | decouple _ _ _ _ _ _ => intro hm; exact False.elim hm

theorem mem_of_equiv_rows {t c : CodeState} (h : t ≡ c) (r : Row) : r ∈ t.rows ↔ r ∈ c.rows := by
  rw [← row_contains_iff_mem, ← row_contains_iff_mem]
  exact h.2.1 r

theorem mem_of_equiv_used {t c : CodeState} (h : t ≡ c) (x : Nat) : x ∈ t.used ↔ x ∈ c.used := by
  rw [← List.contains_iff_mem, ← List.contains_iff_mem]
  exact h.2.2 x

/-- Necessity: a state `≡` to `c` reached from `s` by an elementary command
    forces the condition between `s` and `c`. -/
theorem exact_reach_necessary {m : Command} {s t c : CodeState} (hm : Elementary m)
    (h : Eval m s t) (heq : t ≡ c) : ExactCond s c := by
  obtain ⟨a, b, d⟩ := exactCond_of_eval h hm
  refine ⟨fun x hx => (mem_of_equiv_used heq x).mp (a x hx), ?_, ?_⟩
  · intro x hx hns
    obtain ⟨hlt, hlow⟩ := b x ((mem_of_equiv_used heq x).mpr hx) hns
    exact ⟨hlt, fun y hy => (mem_of_equiv_used heq y).mp (hlow y hy)⟩
  · intro r hr hid
    exact d r ((mem_of_equiv_rows heq r).mpr hr) hid

/-! ### Combinations over a sublist of rows -/

theorem pointCombine_false_of_not_contains (q : Nat) :
    ∀ (sups : List (List Nat)) (cs : List Bool), (∀ S ∈ sups, S.contains q = false) →
      pointCombine sups cs q = false
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | S :: ss, true :: cs, h => by
      show (S.contains q != pointCombine ss cs q) = false
      rw [h S (List.Mem.head _),
        pointCombine_false_of_not_contains q ss cs (fun T hT => h T (List.mem_cons_of_mem _ hT))]
      rfl
  | _ :: ss, false :: cs, h =>
      pointCombine_false_of_not_contains q ss cs (fun T hT => h T (List.mem_cons_of_mem _ hT))

/-- Entrywise sum of two coefficient lists. -/
def xorCoeff : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a != b) :: xorCoeff as bs
  | _, _ => []

theorem xorCoeff_length : ∀ (a b : List Bool), a.length = b.length →
    (xorCoeff a b).length = a.length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: as, _ :: bs, h => by
      show (xorCoeff as bs).length + 1 = as.length + 1
      rw [xorCoeff_length as bs (Nat.succ.inj h)]

theorem bne_cancel_left (c x y : Bool) : ((c != x) != (c != y)) = (x != y) := by
  cases c <;> cases x <;> cases y <;> rfl

theorem bne_assoc' (c x y : Bool) : ((c != x) != y) = (c != (x != y)) := by
  cases c <;> cases x <;> cases y <;> rfl

theorem bne_left_comm' (c x y : Bool) : (x != (c != y)) = (c != (x != y)) := by
  cases c <;> cases x <;> cases y <;> rfl

theorem pointCombine_xorCoeff (q : Nat) :
    ∀ (sups : List (List Nat)) (a b : List Bool), a.length = sups.length →
      b.length = sups.length →
      pointCombine sups (xorCoeff a b) q = (pointCombine sups a q != pointCombine sups b q)
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, h => by cases h
  | S :: ss, x :: as, y :: bs, ha, hb => by
      have ih := pointCombine_xorCoeff q ss as bs (Nat.succ.inj ha) (Nat.succ.inj hb)
      cases x <;> cases y
      · exact ih
      · show (S.contains q != pointCombine ss (xorCoeff as bs) q) =
          (pointCombine ss as q != (S.contains q != pointCombine ss bs q))
        rw [ih, bne_left_comm']
      · show (S.contains q != pointCombine ss (xorCoeff as bs) q) =
          ((S.contains q != pointCombine ss as q) != pointCombine ss bs q)
        rw [ih, bne_assoc']
      · show pointCombine ss (xorCoeff as bs) q =
          ((S.contains q != pointCombine ss as q) != (S.contains q != pointCombine ss bs q))
        rw [ih, bne_cancel_left]

theorem pointCombine_zero_coeffs (q : Nat) :
    ∀ (sups : List (List Nat)), pointCombine sups (List.replicate sups.length false) q = false
  | [] => rfl
  | _ :: ss => pointCombine_zero_coeffs q ss

/-- A coefficient list that selects one row of the list. -/
theorem pointCombine_unit : ∀ (L : List Row) (r : Row), r ∈ L →
    ∃ e : List Bool, e.length = L.length ∧
      ∀ q, pointCombine (L.map Row.support) e q = r.support.contains q
  | [], _, h => by cases h
  | x :: L, r, h => by
      rcases List.mem_cons.mp h with hx | hx
      · refine ⟨true :: List.replicate L.length false, by simp, ?_⟩
        intro q
        show (x.support.contains q !=
          pointCombine (L.map Row.support) (List.replicate L.length false) q) = _
        have hz := pointCombine_zero_coeffs q (L.map Row.support)
        rw [List.length_map] at hz
        rw [hz, hx]
        cases x.support.contains q <;> rfl
      · obtain ⟨e, hl, he⟩ := pointCombine_unit L r hx
        exact ⟨false :: e, by simp [hl], fun q => he q⟩

/-- A combination of rows of `L1` is a combination of rows of any list that
    contains them. -/
theorem pointCombine_of_subset (L2 : List Row) :
    ∀ (L1 : List Row) (cs : List Bool), (∀ r ∈ L1, r ∈ L2) →
      ∃ cs' : List Bool, cs'.length = L2.length ∧
        ∀ q, pointCombine (L2.map Row.support) cs' q = pointCombine (L1.map Row.support) cs q
  | [], _, _ => by
      refine ⟨List.replicate L2.length false, by simp, ?_⟩
      intro q
      have hz := pointCombine_zero_coeffs q (L2.map Row.support)
      rw [List.length_map] at hz
      rw [hz]
      rfl
  | _ :: _, [], _ => by
      refine ⟨List.replicate L2.length false, by simp, ?_⟩
      intro q
      have hz := pointCombine_zero_coeffs q (L2.map Row.support)
      rw [List.length_map] at hz
      rw [hz]
      rfl
  | r :: L1, true :: cs, h => by
      obtain ⟨c1, hl1, h1⟩ := pointCombine_of_subset L2 L1 cs
        (fun x hx => h x (List.mem_cons_of_mem _ hx))
      obtain ⟨e, hle, he⟩ := pointCombine_unit L2 r (h r (List.Mem.head _))
      refine ⟨xorCoeff e c1, by rw [xorCoeff_length e c1 (by rw [hle, hl1]), hle], ?_⟩
      intro q
      rw [pointCombine_xorCoeff q _ e c1 (by rw [hle, List.length_map])
        (by rw [hl1, List.length_map]), he q, h1 q]
      rfl
  | _ :: L1, false :: cs, h =>
      pointCombine_of_subset L2 L1 cs (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ### Well-formedness does not depend on the namespace beyond the supports -/

/-- A well-formed display stays well-formed over any duplicate-free namespace
    that contains its supports, with any history that contains its
    identifiers. -/
theorem wf_reframe (s : CodeState) (Q' u' : List Nat) (hwf : EncodingWellFormed s)
    (hQ' : Q'.Nodup) (hsup : ∀ row ∈ s.rows, ∀ q ∈ row.support, q ∈ Q')
    (hids : ∀ row ∈ s.rows, row.id ∈ u') : EncodingWellFormed ⟨Q', s.rows, u'⟩ := by
  have hsubQ := supports_subset_of_wf hwf
  obtain ⟨_, hidnd, _, _, hnd, hsort, hI1, hI2⟩ := hwf
  refine ⟨hQ', hidnd, ?_, ?_, hnd, hsort, hI1, ?_⟩
  · rw [List.all_eq_true]
    intro id hid
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hid
    exact List.contains_iff_mem.mpr (hids row hrow)
  · rw [List.all_eq_true]
    intro row hrow
    rw [List.all_eq_true]
    intro q hq
    exact List.contains_iff_mem.mpr (hsup row hrow q hq)
  · intro row hrow
    rw [independentGenerator_iff ⟨Q', s.rows, u'⟩ hidnd row hrow]
    intro hspan
    apply (independentGenerator_iff s hidnd row hrow).mp (hI2 row hrow)
    obtain ⟨cs, hl, hpt⟩ := (inSpanRows_rowVector_iff Q' _ row).mp hspan
    refine (inSpanRows_rowVector_iff s.Q _ row).mpr ⟨cs, hl, ?_⟩
    intro q _
    rcases Decidable.em (q ∈ Q') with hq | hq
    · exact hpt q hq
    · have hrowq : row.support.contains q = false := by
        cases hc : row.support.contains q with
        | false => rfl
        | true => exact absurd (hsup row hrow q (List.contains_iff_mem.mp hc)) hq
      rw [hrowq]
      apply pointCombine_false_of_not_contains
      intro S hS
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hS
      have hpm : p ∈ s.rows := (List.mem_filter.mp hp).1
      cases hc : p.support.contains q with
      | false => rfl
      | true => exact absurd (hsup p hpm q (List.contains_iff_mem.mp hc)) hq

/-! ### Atomic steps that keep the display -/

/-- Extend by one qubit outside the namespace, keeping rows and history. -/
theorem extend_one (s : CodeState) (q : Nat) (hwf : EncodingWellFormed s) (hq : q ∉ s.Q) :
    ∃ Q1 : List Nat, (∀ x, x ∈ Q1 ↔ (x ∈ s.Q ∨ x = q)) ∧
      Eval (.extend [q] []) s ⟨Q1, s.rows, s.used⟩ ∧
      EncodingWellFormed ⟨Q1, s.rows, s.used⟩ := by
  have hQ : s.Q.Nodup := hwf.1
  have hnd1 : (s.Q ++ [q]).Nodup := nodup_append_singleton s.Q q hQ hq
  have herase : (s.Q ++ [q]).eraseDups = s.Q ++ [q] := eraseDups_of_nodup _ hnd1
  have hperm : (sortNat ((s.Q ++ [q]).eraseDups)).Perm (s.Q ++ [q]) := by
    rw [herase]; exact sortNat_perm _
  have hnd2 : (sortNat ((s.Q ++ [q]).eraseDups)).Nodup := hperm.nodup_iff.mpr hnd1
  have hmem : ∀ x, x ∈ sortNat ((s.Q ++ [q]).eraseDups) ↔ (x ∈ s.Q ∨ x = q) := by
    intro x
    rw [hperm.mem_iff, List.mem_append, List.mem_singleton]
  have hc : s.Q.contains q = false := by
    cases h : s.Q.contains q with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp h) hq
  have hwf1 : EncodingWellFormed ⟨sortNat ((s.Q ++ [q]).eraseDups), s.rows, s.used⟩ :=
    wf_reframe s _ s.used hwf hnd2
      (fun row hrow x hx => (hmem x).mpr (Or.inl (supports_subset_of_wf hwf row hrow x hx)))
      (ids_subset_used_of_wf hwf)
  have hok : extend_ok s [q] [] := by
    refine ⟨?_, by simp, (fun _ h => by cases h), ?_⟩
    · intro x hx
      rw [List.mem_singleton.mp hx, hc]
      exact Bool.false_ne_true
    · simp [extendRun, hq]
  have hst : (⟨sortNat ((s.Q ++ [q]).eraseDups), s.rows, s.used⟩ : CodeState) =
      extendState s [q] [] := by
    simp [extendState, extendMintedRows, mintFresh]
  exact ⟨_, hmem, Eval.extend hok hst (fun _ h => by cases h), hwf1⟩

/-- Mint one identifier and retire it: extend by a scratch qubit, add the
    `X`-check on it, and puncture it. Namespace and rows are unchanged as
    sets, and the history gains exactly the canonical mint. -/
theorem burn_one (s : CodeState) (hwf : EncodingWellFormed s)
    (hcap : canonicalMint s.used < totalIdentifiers) :
    ∃ m t, Elementary m ∧ Eval m s t ∧ EncodingWellFormed t ∧
      (∀ q, q ∈ t.Q ↔ q ∈ s.Q) ∧ (∀ r, r ∈ t.rows ↔ r ∈ s.rows) ∧
      (∀ x, x ∈ t.used ↔ (x ∈ s.used ∨ x = canonicalMint s.used)) := by
  have hqs : canonicalMint s.Q ∉ s.Q :=
    fun h => canonicalMint_fresh s.Q (List.contains_iff_mem.mpr h)
  obtain ⟨Q1, hmem1, hev1, hwf1⟩ := extend_one s (canonicalMint s.Q) hwf hqs
  have hnot : ∀ row ∈ s.rows, row.support.contains (canonicalMint s.Q) = false := by
    intro row hrow
    cases hc : row.support.contains (canonicalMint s.Q) with
    | false => rfl
    | true =>
        exact absurd (supports_subset_of_wf hwf row hrow _ (List.contains_iff_mem.mp hc)) hqs
  have hev2 : Eval (.addStab Sector.X [canonicalMint s.Q]) ⟨Q1, s.rows, s.used⟩
      (addState ⟨Q1, s.rows, s.used⟩ Sector.X [canonicalMint s.Q]) := by
    refine Eval.add ?_ (by simp) (by simp) ?_ ?_ rfl hcap
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact (hmem1 _).mpr (Or.inr rfl)
    · intro row hrow _
      show (if row.support.contains (canonicalMint s.Q) then 0 + 1 else 0) % 2 = 0
      rw [hnot row hrow]
      rfl
    · intro hspan
      obtain ⟨cs, _, hpt⟩ := (inSpanRows_rowVector_iff Q1 _ _).mp hspan
      have h1 := hpt (canonicalMint s.Q) ((hmem1 _).mpr (Or.inr rfl))
      rw [pointCombine_false_of_not_contains] at h1
      · have h2 : ([canonicalMint s.Q].contains (canonicalMint s.Q)) = true :=
          List.contains_iff_mem.mpr (List.mem_singleton.mpr rfl)
        have h3 : false = [canonicalMint s.Q].contains (canonicalMint s.Q) := h1
        rw [h2] at h3
        cases h3
      · intro S hS
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hS
        exact hnot p (List.mem_filter.mp hp).1
  have hwf2 := wf_of_eval_all hev2 hwf1
  have hq2 : canonicalMint s.Q ∈ (addState ⟨Q1, s.rows, s.used⟩ Sector.X [canonicalMint s.Q]).Q :=
    (hmem1 _).mpr (Or.inr rfl)
  have hev3 := eval_puncture_of_wf _ (canonicalMint s.Q) hwf2 hq2
  refine ⟨.seq (.extend [canonicalMint s.Q] []) (.seq (.addStab Sector.X [canonicalMint s.Q])
      (.puncture (canonicalMint s.Q))), _, ⟨⟨rfl, rfl⟩, trivial, trivial⟩,
    Eval.seq hev1 (Eval.seq hev2 hev3), wf_punctureState _ _ hwf2 hq2, ?_, ?_, ?_⟩
  · intro q
    show q ∈ Q1.filter (fun qa => qa ≠ canonicalMint s.Q) ↔ q ∈ s.Q
    rw [List.mem_filter, hmem1]
    constructor
    · rintro ⟨h | h, hne⟩
      · exact h
      · exact absurd h (of_decide_eq_true hne)
    · intro h
      exact ⟨Or.inl h, decide_eq_true (fun e => hqs (e ▸ h))⟩
  · intro r
    show r ∈ (s.rows ++ [(⟨canonicalMint s.used, Sector.X, [canonicalMint s.Q]⟩ : Row)]).filter
      (fun row => ¬ row.support.contains (canonicalMint s.Q)) ↔ r ∈ s.rows
    rw [List.mem_filter, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨h | h, hne⟩
      · exact h
      · rw [h] at hne
        have h2 : ([canonicalMint s.Q].contains (canonicalMint s.Q)) = true :=
          List.contains_iff_mem.mpr (List.mem_singleton.mpr rfl)
        exact absurd h2 (of_decide_eq_true hne)
    · intro h
      refine ⟨Or.inl h, decide_eq_true ?_⟩
      rw [hnot r h]
      exact Bool.false_ne_true
  · intro x
    show x ∈ s.used ++ [canonicalMint s.used] ↔ _
    rw [List.mem_append, List.mem_singleton]

/-- A row of a well-formed target can be added to any well-formed state on
    the target's namespace whose rows are target rows other than it, when its
    identifier is the canonical mint. -/
theorem add_target_row (s c2 : CodeState) (r : Row) (hwf : EncodingWellFormed s)
    (h2 : EncodingWellFormed c2) (hQ : ∀ q, q ∈ s.Q ↔ q ∈ c2.Q)
    (hrows : ∀ r' ∈ s.rows, r' ∈ c2.rows) (hr : r ∈ c2.rows)
    (hid : r.id = canonicalMint s.used) (hcap : canonicalMint s.used < totalIdentifiers) :
    Eval (.addStab r.sector r.support) s (addState s r.sector r.support) := by
  have hfresh : ∀ r' ∈ s.rows, r'.id ≠ r.id := by
    intro r' hr' he
    have hin := ids_subset_used_of_wf hwf r' hr'
    rw [he, hid] at hin
    exact canonicalMint_fresh s.used (List.contains_iff_mem.mpr hin)
  have hI1 : I1 c2 := h2.2.2.2.2.2.2.1
  have hI2 : I2 c2 := h2.2.2.2.2.2.2.2
  refine Eval.add ?_ (support_nodup_of_wf h2 hr)
    (of_decide_eq_true (List.all_eq_true.mp h2.2.2.2.2.2.1 r hr)) ?_ ?_ rfl hcap
  · intro q hq
    exact (hQ q).mpr (supports_subset_of_wf h2 r hr q hq)
  · intro row hrow hsec
    have hrow2 := hrows row hrow
    cases hs : r.sector with
    | X =>
        rw [hs] at hsec
        exact hI1 r row hr hrow2 hs hsec
    | Z =>
        rw [hs] at hsec
        rw [supportIntersectionSize_comm _ _ (support_nodup_of_wf h2 hr)
          (support_nodup_of_wf h2 hrow2)]
        exact hI1 row r hrow2 hr hsec hs
  · intro hspan
    apply (independentGenerator_iff c2 h2.2.1 r hr).mp (hI2 r hr)
    obtain ⟨cs, _, hpt⟩ := (inSpanRows_rowVector_iff s.Q _ _).mp hspan
    obtain ⟨cs', hl', hsub⟩ := pointCombine_of_subset
      (c2.rows.filter (fun r' => r'.sector = r.sector ∧ r'.id ≠ r.id))
      (sectorRows s r.sector) cs (by
        intro r' hr'
        obtain ⟨hmem, hsec⟩ := (mem_sectorRows_iff s r.sector r').mp hr'
        exact List.mem_filter.mpr ⟨hrows r' hmem, decide_eq_true ⟨hsec, hfresh r' hmem⟩⟩)
    refine (inSpanRows_rowVector_iff c2.Q _ r).mpr ⟨cs', hl', ?_⟩
    intro q hq
    rw [hsub q]
    exact hpt q ((hQ q).mpr hq)

/-! ### The phases -/

theorem row_mem_em (a : Row) (l : List Row) : a ∈ l ∨ a ∉ l := by
  cases h : l.contains a with
  | true => exact Or.inl ((row_contains_iff_mem l a).mp h)
  | false =>
      refine Or.inr (fun hm => ?_)
      rw [(row_contains_iff_mem l a).mpr hm] at h
      cases h

theorem row_mem_and_not_em (a : Row) (l keep : List Row) :
    (a ∈ l ∧ a ∉ keep) ∨ ¬ (a ∈ l ∧ a ∉ keep) := by
  rcases row_mem_em a l with h1 | h1
  · rcases row_mem_em a keep with h2 | h2
    · exact Or.inr (fun h => h.2 h2)
    · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (fun h => h1 h.1)

/-- Delete the rows of `L` that are displayed and are not in `keep`. -/
theorem delete_unshared (keep : List Row) :
    ∀ (L : List Row) (s : CodeState), EncodingWellFormed s →
      ∃ m t, Elementary m ∧ Eval m s t ∧ EncodingWellFormed t ∧ t.Q = s.Q ∧
        t.used = s.used ∧ ∀ r, r ∈ t.rows ↔ (r ∈ s.rows ∧ (r ∈ keep ∨ r ∉ L))
  | [], s, hwf =>
      ⟨.skip, s, trivial, Eval.skip s, hwf, rfl, rfl,
        fun r => ⟨fun h => ⟨h, Or.inr (fun h' => by cases h')⟩, fun h => h.1⟩⟩
  | a :: L, s, hwf => by
      rcases row_mem_and_not_em a s.rows keep with hdel | hdel
      · obtain ⟨ha, hak⟩ := hdel
        have hev : Eval (.delete a.id) s (deleteState s a.id) :=
          Eval.delete ⟨a, ha, rfl⟩ (hwf.2.2.2.2.2.2.2 a ha) rfl
        have hrows : ∀ r, r ∈ (deleteState s a.id).rows ↔ (r ∈ s.rows ∧ r ≠ a) := by
          intro r
          show r ∈ s.rows.filter (fun row => row.id ≠ a.id) ↔ _
          rw [List.mem_filter]
          constructor
          · rintro ⟨hr, hne⟩
            exact ⟨hr, fun e => of_decide_eq_true hne (congrArg Row.id e)⟩
          · rintro ⟨hr, hne⟩
            exact ⟨hr, decide_eq_true (fun e => hne (eq_of_id_eq_of_nodup hwf.2.1 hr ha e))⟩
        obtain ⟨m, t, hm, hev2, hwft, hQ, hu, hmem⟩ :=
          delete_unshared keep L (deleteState s a.id) (wf_deleteState s a.id hwf)
        refine ⟨.seq (.delete a.id) m, t, ⟨trivial, hm⟩, Eval.seq hev hev2, hwft, hQ, hu, ?_⟩
        intro r
        rw [hmem r, hrows r]
        constructor
        · rintro ⟨⟨hr, hne⟩, hk | hk⟩
          · exact ⟨hr, Or.inl hk⟩
          · refine ⟨hr, Or.inr ?_⟩
            intro h'
            rcases List.mem_cons.mp h' with e | e
            · exact hne e
            · exact hk e
        · rintro ⟨hr, hk | hk⟩
          · exact ⟨⟨hr, fun e => hak (e ▸ hk)⟩, Or.inl hk⟩
          · exact ⟨⟨hr, fun e => hk (e ▸ List.Mem.head _)⟩,
              Or.inr (fun h' => hk (List.mem_cons_of_mem _ h'))⟩
      · obtain ⟨m, t, hm, hev, hwft, hQ, hu, hmem⟩ := delete_unshared keep L s hwf
        refine ⟨m, t, hm, hev, hwft, hQ, hu, ?_⟩
        intro r
        rw [hmem r]
        constructor
        · rintro ⟨hr, hk | hk⟩
          · exact ⟨hr, Or.inl hk⟩
          · rcases row_mem_em r keep with hrk | hrk
            · exact ⟨hr, Or.inl hrk⟩
            · refine ⟨hr, Or.inr ?_⟩
              intro h'
              rcases List.mem_cons.mp h' with e | e
              · exact hdel ⟨e ▸ hr, e ▸ hrk⟩
              · exact hk e
        · rintro ⟨hr, hk | hk⟩
          · exact ⟨hr, Or.inl hk⟩
          · exact ⟨hr, Or.inr (fun h' => hk (List.mem_cons_of_mem _ h'))⟩

/-- Extend by the qubits of `L` that are not in the namespace. -/
theorem extend_missing :
    ∀ (L : List Nat) (s : CodeState), EncodingWellFormed s →
      ∃ m t, Elementary m ∧ Eval m s t ∧ EncodingWellFormed t ∧ t.rows = s.rows ∧
        t.used = s.used ∧ ∀ q, q ∈ t.Q ↔ (q ∈ s.Q ∨ q ∈ L)
  | [], s, hwf =>
      ⟨.skip, s, trivial, Eval.skip s, hwf, rfl, rfl,
        fun q => ⟨fun h => Or.inl h, fun h => h.elim id (fun h' => by cases h')⟩⟩
  | a :: L, s, hwf => by
      rcases Decidable.em (a ∈ s.Q) with ha | ha
      · obtain ⟨m, t, hm, hev, hwft, hr, hu, hmem⟩ := extend_missing L s hwf
        refine ⟨m, t, hm, hev, hwft, hr, hu, ?_⟩
        intro q
        rw [hmem q]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
        · rintro (h | h)
          · exact Or.inl h
          · rcases List.mem_cons.mp h with e | e
            · exact Or.inl (e ▸ ha)
            · exact Or.inr e
      · obtain ⟨Q1, hmem1, hev1, hwf1⟩ := extend_one s a hwf ha
        obtain ⟨m, t, hm, hev, hwft, hr, hu, hmem⟩ := extend_missing L ⟨Q1, s.rows, s.used⟩ hwf1
        refine ⟨.seq (.extend [a] []) m, t, ⟨⟨rfl, rfl⟩, hm⟩, Eval.seq hev1 hev, hwft, hr, hu, ?_⟩
        intro q
        rw [hmem q]
        show (q ∈ Q1 ∨ q ∈ L) ↔ _
        rw [hmem1 q]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr (h ▸ List.Mem.head _)
          · exact Or.inr (List.mem_cons_of_mem _ h)
        · rintro (h | h)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.mp h with e | e
            · exact Or.inl (Or.inr e)
            · exact Or.inr e

/-- Puncture the qubits of `L` that are in the namespace and not in `keep`,
    when no displayed row leaves `keep`. -/
theorem puncture_extra (keep : List Nat) :
    ∀ (L : List Nat) (s : CodeState), EncodingWellFormed s →
      (∀ r ∈ s.rows, ∀ q ∈ r.support, q ∈ keep) →
      ∃ m t, Elementary m ∧ Eval m s t ∧ EncodingWellFormed t ∧ t.used = s.used ∧
        (∀ r, r ∈ t.rows ↔ r ∈ s.rows) ∧
        ∀ q, q ∈ t.Q ↔ (q ∈ s.Q ∧ (q ∈ keep ∨ q ∉ L))
  | [], s, hwf, _ =>
      ⟨.skip, s, trivial, Eval.skip s, hwf, rfl, fun _ => Iff.rfl,
        fun q => ⟨fun h => ⟨h, Or.inr (fun h' => by cases h')⟩, fun h => h.1⟩⟩
  | a :: L, s, hwf, hsup => by
      rcases Decidable.em (a ∈ s.Q ∧ a ∉ keep) with hp | hp
      · obtain ⟨ha, hak⟩ := hp
        have hrows : ∀ r, r ∈ (punctureState s a).rows ↔ r ∈ s.rows := by
          intro r
          show r ∈ s.rows.filter (fun row => ¬ row.support.contains a) ↔ _
          rw [List.mem_filter]
          constructor
          · exact fun h => h.1
          · intro hr
            refine ⟨hr, decide_eq_true ?_⟩
            intro hc
            exact hak (hsup r hr a (List.contains_iff_mem.mp hc))
        have hQp : ∀ q, q ∈ (punctureState s a).Q ↔ (q ∈ s.Q ∧ q ≠ a) := by
          intro q
          show q ∈ s.Q.filter (fun qa => qa ≠ a) ↔ _
          rw [List.mem_filter]
          constructor
          · exact fun h => ⟨h.1, of_decide_eq_true h.2⟩
          · exact fun h => ⟨h.1, decide_eq_true h.2⟩
        obtain ⟨m, t, hm, hev, hwft, hu, hr, hmem⟩ :=
          puncture_extra keep L (punctureState s a) (wf_punctureState s a hwf ha)
            (fun r hr' q hq => hsup r ((hrows r).mp hr') q hq)
        refine ⟨.seq (.puncture a) m, t, ⟨trivial, hm⟩,
          Eval.seq (eval_puncture_of_wf s a hwf ha) hev, hwft, hu, ?_, ?_⟩
        · intro r
          rw [hr r, hrows r]
        · intro q
          rw [hmem q, hQp q]
          constructor
          · rintro ⟨⟨hq, hne⟩, hk | hk⟩
            · exact ⟨hq, Or.inl hk⟩
            · refine ⟨hq, Or.inr ?_⟩
              intro h'
              rcases List.mem_cons.mp h' with e | e
              · exact hne e
              · exact hk e
          · rintro ⟨hq, hk | hk⟩
            · exact ⟨⟨hq, fun e => hak (e ▸ hk)⟩, Or.inl hk⟩
            · exact ⟨⟨hq, fun e => hk (e ▸ List.Mem.head _)⟩,
                Or.inr (fun h' => hk (List.mem_cons_of_mem _ h'))⟩
      · obtain ⟨m, t, hm, hev, hwft, hu, hr, hmem⟩ := puncture_extra keep L s hwf hsup
        refine ⟨m, t, hm, hev, hwft, hu, hr, ?_⟩
        intro q
        rw [hmem q]
        constructor
        · rintro ⟨hq, hk | hk⟩
          · exact ⟨hq, Or.inl hk⟩
          · rcases Decidable.em (q ∈ keep) with hqk | hqk
            · exact ⟨hq, Or.inl hqk⟩
            · refine ⟨hq, Or.inr ?_⟩
              intro h'
              rcases List.mem_cons.mp h' with e | e
              · exact hp ⟨e ▸ hq, e ▸ hqk⟩
              · exact hk e
        · rintro ⟨hq, hk | hk⟩
          · exact ⟨hq, Or.inl hk⟩
          · exact ⟨hq, Or.inr (fun h' => hk (List.mem_cons_of_mem _ h'))⟩

/-! ### The mint loop -/

theorem exists_of_all_false {α : Type} (p : α → Bool) :
    ∀ l : List α, l.all p = false → ∃ x ∈ l, p x = false
  | [], h => by cases h
  | a :: l, h => by
      cases hp : p a with
      | false => exact ⟨a, List.Mem.head _, hp⟩
      | true =>
          have h' : l.all p = false := by
            have : (p a && l.all p) = false := h
            rw [hp] at this
            exact this
          obtain ⟨x, hx, hpx⟩ := exists_of_all_false p l h'
          exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

/-- After the canonical mint enters a larger history, the next mint is
    larger. -/
theorem canonicalMint_lt_of_mem (u u' : List Nat) (hsub : ∀ z, z ∈ u → z ∈ u')
    (hx : canonicalMint u ∈ u') : canonicalMint u < canonicalMint u' := by
  rcases Nat.lt_or_ge (canonicalMint u) (canonicalMint u') with h | h
  · exact h
  · have hfresh := canonicalMint_fresh u'
    rcases Nat.lt_or_ge (canonicalMint u') (canonicalMint u) with h' | h'
    · exact absurd (List.contains_iff_mem.mpr
        (hsub _ (List.contains_iff_mem.mp (canonicalMint_least u _ h')))) hfresh
    · have e : canonicalMint u' = canonicalMint u := Nat.le_antisymm h h'
      rw [e] at hfresh
      exact absurd (List.contains_iff_mem.mpr hx) hfresh

theorem mint_fuel_step (a b n N : Nat) (h : a < b) (h2 : N ≤ a + (n + 1)) : N ≤ b + n := by
  omega

theorem mint_fuel_zero (a y N : Nat) (h : a ≤ y) (h1 : y < N) (h2 : N ≤ a + 0) : False := by
  omega

/-- From a state on the target's namespace whose rows are the target rows
    with identifiers in its history, mint the remaining identifiers in order:
    add the target row that carries the mint, or mint and retire it. -/
theorem mint_loop (c1 c2 : CodeState) (h2 : EncodingWellFormed c2) (hcond : ExactCond c1 c2) :
    ∀ (n : Nat) (s : CodeState), EncodingWellFormed s → (∀ q, q ∈ s.Q ↔ q ∈ c2.Q) →
      (∀ r ∈ s.rows, r ∈ c2.rows) → (∀ r ∈ c2.rows, r.id ∈ s.used → r ∈ s.rows) →
      (∀ x ∈ s.used, x ∈ c2.used) → (∀ x ∈ c1.used, x ∈ s.used) →
      totalIdentifiers ≤ canonicalMint s.used + n →
      ∃ m t, Elementary m ∧ Eval m s t ∧ (t ≡ c2) := by
  intro n
  induction n with
  | zero =>
      intro s hwf hQ hrows hback hused hc1 hn
      cases hall : c2.used.all (fun x => s.used.contains x) with
      | true =>
          rw [List.all_eq_true] at hall
          refine ⟨.skip, s, trivial, Eval.skip s, ?_, ?_, ?_⟩
          · intro q
            rw [List.contains_iff_mem, List.contains_iff_mem]
            exact hQ q
          · intro r
            rw [row_contains_iff_mem, row_contains_iff_mem]
            exact ⟨hrows r, fun hr => hback r hr (List.contains_iff_mem.mp
              (hall _ (ids_subset_used_of_wf h2 r hr)))⟩
          · intro x
            rw [List.contains_iff_mem, List.contains_iff_mem]
            exact ⟨hused x, fun hx => List.contains_iff_mem.mp (hall x hx)⟩
      | false =>
          obtain ⟨y, hy, hys⟩ := exists_of_all_false _ _ hall
          have hys' : y ∉ s.used := fun h => by
            rw [List.contains_iff_mem.mpr h] at hys
            cases hys
          obtain ⟨hlt, _⟩ := hcond.2.1 y hy (fun h => hys' (hc1 y h))
          have hle : canonicalMint s.used ≤ y := by
            rcases Nat.lt_or_ge y (canonicalMint s.used) with h | h
            · exact absurd (List.contains_iff_mem.mp (canonicalMint_least s.used y h)) hys'
            · exact h
          exact (mint_fuel_zero _ y _ hle hlt hn).elim
  | succ n ih =>
      intro s hwf hQ hrows hback hused hc1 hn
      cases hall : c2.used.all (fun x => s.used.contains x) with
      | true =>
          rw [List.all_eq_true] at hall
          refine ⟨.skip, s, trivial, Eval.skip s, ?_, ?_, ?_⟩
          · intro q
            rw [List.contains_iff_mem, List.contains_iff_mem]
            exact hQ q
          · intro r
            rw [row_contains_iff_mem, row_contains_iff_mem]
            exact ⟨hrows r, fun hr => hback r hr (List.contains_iff_mem.mp
              (hall _ (ids_subset_used_of_wf h2 r hr)))⟩
          · intro x
            rw [List.contains_iff_mem, List.contains_iff_mem]
            exact ⟨hused x, fun hx => List.contains_iff_mem.mp (hall x hx)⟩
      | false =>
          obtain ⟨y, hy, hys⟩ := exists_of_all_false _ _ hall
          have hys' : y ∉ s.used := fun h => by
            rw [List.contains_iff_mem.mpr h] at hys
            cases hys
          obtain ⟨hlt, hlow⟩ := hcond.2.1 y hy (fun h => hys' (hc1 y h))
          have hle : canonicalMint s.used ≤ y := by
            rcases Nat.lt_or_ge y (canonicalMint s.used) with h | h
            · exact absurd (List.contains_iff_mem.mp (canonicalMint_least s.used y h)) hys'
            · exact h
          have hcap : canonicalMint s.used < totalIdentifiers := Nat.lt_of_le_of_lt hle hlt
          have hxc2 : canonicalMint s.used ∈ c2.used := by
            rcases Nat.lt_or_ge (canonicalMint s.used) y with h | h
            · exact hlow _ h
            · have e : canonicalMint s.used = y := Nat.le_antisymm hle h
              rw [e]
              exact hy
          cases hfind : c2.rows.find? (fun r => r.id == canonicalMint s.used) with
          | some r =>
              have hr : r ∈ c2.rows := List.mem_of_find?_eq_some hfind
              have hid : r.id = canonicalMint s.used := by
                have := List.find?_some hfind
                exact Nat.eq_of_beq_eq_true this
              have hev := add_target_row s c2 r hwf h2 hQ hrows hr hid hcap
              have hnew : (⟨canonicalMint s.used, r.sector, r.support⟩ : Row) = r := by
                rw [← hid]
              have hrows' : ∀ r' ∈ (addState s r.sector r.support).rows, r' ∈ c2.rows := by
                intro r' hr'
                have h' : r' ∈ s.rows ++ [(⟨canonicalMint s.used, r.sector, r.support⟩ : Row)] :=
                  hr'
                rcases List.mem_append.mp h' with h | h
                · exact hrows r' h
                · rw [List.mem_singleton.mp h, hnew]
                  exact hr
              have hback' : ∀ r' ∈ c2.rows, r'.id ∈ (addState s r.sector r.support).used →
                  r' ∈ (addState s r.sector r.support).rows := by
                intro r' hr' hid'
                have h' : r'.id ∈ s.used ++ [canonicalMint s.used] := hid'
                show r' ∈ s.rows ++ [(⟨canonicalMint s.used, r.sector, r.support⟩ : Row)]
                rcases List.mem_append.mp h' with h | h
                · exact List.mem_append_left _ (hback r' hr' h)
                · have e : r' = r := eq_of_id_eq_of_nodup h2.2.1 hr' hr
                    ((List.mem_singleton.mp h).trans hid.symm)
                  rw [e, hnew]
                  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
              have hused' : ∀ x ∈ (addState s r.sector r.support).used, x ∈ c2.used := by
                intro x hx
                have h' : x ∈ s.used ++ [canonicalMint s.used] := hx
                rcases List.mem_append.mp h' with h | h
                · exact hused x h
                · rw [List.mem_singleton.mp h]
                  exact hxc2
              have hstep : canonicalMint s.used <
                  canonicalMint (addState s r.sector r.support).used :=
                canonicalMint_lt_of_mem s.used _ (fun z hz => List.mem_append_left _ hz)
                  (List.mem_append_right _ (List.mem_singleton.mpr rfl))
              obtain ⟨m, t, hm, hev2, heq⟩ := ih (addState s r.sector r.support)
                (wf_of_eval_all hev hwf) hQ hrows' hback' hused'
                (fun x hx => List.mem_append_left _ (hc1 x hx)) (mint_fuel_step _ _ n _ hstep hn)
              exact ⟨.seq (.addStab r.sector r.support) m, t, ⟨trivial, hm⟩,
                Eval.seq hev hev2, heq⟩
          | none =>
              obtain ⟨mb, tb, hmb, hevb, hwfb, hQb, hrb, hub⟩ := burn_one s hwf hcap
              have hnone := List.find?_eq_none.mp hfind
              have hstep : canonicalMint s.used < canonicalMint tb.used :=
                canonicalMint_lt_of_mem s.used _ (fun z hz => (hub z).mpr (Or.inl hz))
                  ((hub _).mpr (Or.inr rfl))
              obtain ⟨m, t, hm, hev2, heq⟩ := ih tb hwfb
                (fun q => (hQb q).trans (hQ q))
                (fun r hr => hrows r ((hrb r).mp hr))
                (by
                  intro r hr hid
                  rcases (hub r.id).mp hid with h | h
                  · exact (hrb r).mpr (hback r hr h)
                  · exact absurd (by rw [h]; exact Nat.beq_refl _) (hnone r hr))
                (by
                  intro x hx
                  rcases (hub x).mp hx with h | h
                  · exact hused x h
                  · rw [h]
                    exact hxc2)
                (fun x hx => (hub x).mpr (Or.inl (hc1 x hx))) (mint_fuel_step _ _ n _ hstep hn)
              exact ⟨.seq mb m, t, ⟨hmb, hm⟩, Eval.seq hevb hev2, heq⟩

/-! ### The characterization -/

/-- Sufficiency: under the condition, an elementary command evaluates `c1`
    to a state `≡` to `c2`. -/
theorem exact_reach_sufficient (c1 c2 : CodeState) (h1 : EncodingWellFormed c1)
    (h2 : EncodingWellFormed c2) (hcond : ExactCond c1 c2) :
    ∃ m t, Elementary m ∧ Eval m c1 t ∧ (t ≡ c2) := by
  obtain ⟨ma, a, hma, heva, hwfa, hQa, hua, hra⟩ := delete_unshared c2.rows c1.rows c1 h1
  obtain ⟨mb, b, hmb, hevb, hwfb, hrb, hub, hQb⟩ := extend_missing c2.Q a hwfa
  have hsupb : ∀ r ∈ b.rows, ∀ q ∈ r.support, q ∈ c2.Q := by
    intro r hr q hq
    rw [hrb] at hr
    rcases ((hra r).mp hr).2 with hk | hk
    · exact supports_subset_of_wf h2 r hk q hq
    · exact absurd ((hra r).mp hr).1 hk
  obtain ⟨mc, c, hmc, hevc, hwfc, huc, hrc, hQc⟩ := puncture_extra c2.Q b.Q b hwfb hsupb
  have hrows : ∀ r, r ∈ c.rows ↔ (r ∈ c1.rows ∧ r ∈ c2.rows) := by
    intro r
    rw [hrc r, hrb, hra r]
    constructor
    · rintro ⟨hr, hk | hk⟩
      · exact ⟨hr, hk⟩
      · exact absurd hr hk
    · exact fun h => ⟨h.1, Or.inl h.2⟩
  have hused : c.used = c1.used := by rw [huc, hub, hua]
  have hQ : ∀ q, q ∈ c.Q ↔ q ∈ c2.Q := by
    intro q
    rw [hQc q]
    constructor
    · rintro ⟨hq, hk | hk⟩
      · exact hk
      · exact absurd hq hk
    · exact fun h => ⟨(hQb q).mpr (Or.inr h), Or.inl h⟩
  obtain ⟨md, t, hmd, hevd, heq⟩ := mint_loop c1 c2 h2 hcond totalIdentifiers c hwfc hQ
    (fun r hr => ((hrows r).mp hr).2)
    (by
      intro r hr hid
      rw [hused] at hid
      exact (hrows r).mpr ⟨hcond.2.2 r hr hid, hr⟩)
    (by
      intro x hx
      rw [hused] at hx
      exact hcond.1 x hx)
    (by
      intro x hx
      rw [hused]
      exact hx)
    (Nat.le_add_left _ _)
  exact ⟨.seq ma (.seq mb (.seq mc md)), t, ⟨hma, hmb, hmc, hmd⟩,
    Eval.seq heva (Eval.seq hevb (Eval.seq hevc hevd)), heq⟩

/-- §4.59, Theorem 4: for well-formed `c1` and `c2`, an elementary command
    evaluates `c1` to a state `≡` to `c2` exactly when `ExactCond c1 c2`. -/
theorem exact_reach_iff (c1 c2 : CodeState) (h1 : EncodingWellFormed c1)
    (h2 : EncodingWellFormed c2) :
    (∃ m t, Elementary m ∧ Eval m c1 t ∧ (t ≡ c2)) ↔ ExactCond c1 c2 :=
  ⟨fun ⟨_, _, hm, hev, heq⟩ => exact_reach_necessary hm hev heq,
    exact_reach_sufficient c1 c2 h1 h2⟩

end CodeCalculus
