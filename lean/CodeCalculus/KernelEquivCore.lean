import CodeCalculus.KernelDecision

namespace CodeCalculus

/-!
# Observational equivalence on the kernel fragment: the run and span toolkit

`spec/OPERATIONAL_SEMANTICS.md` §4.73 and §4.78. This module
prepares the mechanization of Theorem 8 (`KernelEquivDecision.lean`).

* **Total runs.** `kRes s l` is the state that the atoms `l` reach from `s`
  when every premise is ignored. On a well-formed state, a command's
  derivations are exactly the pairs with `KRunOK s l` and `t = kRes s l`
  (`eval_kAtoms_iff`).
* **Agreement on one input.** `KAgree l₁ l₂ s` says that on `s` both runs fail
  or both succeed with `≡`-equal results. `CmdEquiv` on kernel commands is
  agreement on every well-formed input (`cmdEquiv_iff_kAgree`), agreement is
  decidable for each input (`≡` has a Boolean test, `equivB_iff`), and it
  respects `≡` between well-formed inputs (`kAgree_of_equiv`).
* **Spans as predicates.** `InSpanF Q R f` says that some combination of the
  rows `R` equals the qubit predicate `f` on `Q`. The toolkit proves the
  closure facts (zero, membership, sums, monotonicity, transitivity), the
  split of a combination over `A ++ B`, and the disjointness of the spans of
  two disjoint parts of an independent family (`inSpanF_disjoint`).
* **Parity.** The overlap parity `|a ∩ b| mod 2` is linear in `b` qubit by
  qubit (`cnt_xor_mod`, `cnt_combo_even`).
-/

/-! ## Total runs -/

/-- The state the atoms reach when every premise is ignored. -/
def kRes : CodeState → List KAtom → CodeState
  | s, [] => s
  | s, KAtom.del r :: l => kRes (deleteState s r) l
  | s, KAtom.add σ S :: l => kRes (addState s σ S) l

theorem kRes_append : ∀ (l l' : List KAtom) (s : CodeState),
    kRes s (l ++ l') = kRes (kRes s l) l'
  | [], _, _ => rfl
  | KAtom.del r :: l, l', s => kRes_append l l' (deleteState s r)
  | KAtom.add σ S :: l, l', s => kRes_append l l' (addState s σ S)

theorem kRes_Q : ∀ (l : List KAtom) (s : CodeState), (kRes s l).Q = s.Q
  | [], _ => rfl
  | KAtom.del r :: l, s => kRes_Q l (deleteState s r)
  | KAtom.add σ S :: l, s => kRes_Q l (addState s σ S)

/-- The premise of one atom. -/
def AtomOK : CodeState → KAtom → Prop
  | s, KAtom.del r => DisplayedGenerator r s
  | s, KAtom.add σ S => AddPremises s σ S

theorem kRunOK_append : ∀ (l l' : List KAtom) (s : CodeState),
    KRunOK s (l ++ l') ↔ KRunOK s l ∧ KRunOK (kRes s l) l'
  | [], _, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | KAtom.del r :: l, l', s => by
      show (DisplayedGenerator r s ∧ KRunOK (deleteState s r) (l ++ l')) ↔
        (DisplayedGenerator r s ∧ KRunOK (deleteState s r) l) ∧ _
      rw [kRunOK_append l l' (deleteState s r)]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
  | KAtom.add σ S :: l, l', s => by
      show (AddPremises s σ S ∧ KRunOK (addState s σ S) (l ++ l')) ↔
        (AddPremises s σ S ∧ KRunOK (addState s σ S) l) ∧ _
      rw [kRunOK_append l l' (addState s σ S)]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

/-- A run that is not admitted fails at a first atom. -/
theorem kRunOK_first_failure : ∀ (l : List KAtom) (s : CodeState), ¬ KRunOK s l →
    ∃ pre a post, l = pre ++ a :: post ∧ ¬ AtomOK (kRes s pre) a
  | [], _, h => absurd trivial h
  | KAtom.del r :: l, s, h => by
      by_cases hd : DisplayedGenerator r s
      · obtain ⟨pre, a, post, he, hf⟩ :=
          kRunOK_first_failure l (deleteState s r) (fun hl => h ⟨hd, hl⟩)
        exact ⟨KAtom.del r :: pre, a, post, by rw [he]; rfl, hf⟩
      · exact ⟨[], KAtom.del r, l, rfl, hd⟩
  | KAtom.add σ S :: l, s, h => by
      by_cases hp : AddPremises s σ S
      · obtain ⟨pre, a, post, he, hf⟩ :=
          kRunOK_first_failure l (addState s σ S) (fun hl => h ⟨hp, hl⟩)
        exact ⟨KAtom.add σ S :: pre, a, post, by rw [he]; rfl, hf⟩
      · exact ⟨[], KAtom.add σ S, l, rfl, hp⟩

/-- A run through an atom whose premise fails is not admitted. -/
theorem not_kRunOK_of_atom {s : CodeState} {pre post : List KAtom} {a : KAtom}
    (h : ¬ AtomOK (kRes s pre) a) : ¬ KRunOK s (pre ++ a :: post) := by
  intro hr
  have h2 := ((kRunOK_append pre (a :: post) s).mp hr).2
  cases a with
  | del r => exact h h2.1
  | add σ S => exact h h2.1

theorem eval_ofAtoms_kRes : ∀ (l : List KAtom) (s : CodeState), EncodingWellFormed s →
    ∀ t, (Eval (ofAtoms (l.map KAtom.toCmd)) s t ↔ KRunOK s l ∧ t = kRes s l)
  | [], s, _, t => by
      show Eval Command.skip s t ↔ True ∧ t = s
      constructor
      · intro h
        cases h
        exact ⟨trivial, rfl⟩
      · rintro ⟨_, rfl⟩
        exact Eval.skip t
  | KAtom.del r :: l, s, hwf, t => by
      show Eval (Command.seq (Command.delete r) (ofAtoms (l.map KAtom.toCmd))) s t ↔
        (DisplayedGenerator r s ∧ KRunOK (deleteState s r) l) ∧ t = kRes (deleteState s r) l
      rw [eval_seq_iff]
      constructor
      · rintro ⟨u, h1, h2⟩
        obtain ⟨hd, rfl⟩ := (eval_delete_iff_of_wf hwf).mp h1
        obtain ⟨hr, ht⟩ := (eval_ofAtoms_kRes l _ (wf_deleteState s r hwf) t).mp h2
        exact ⟨⟨hd, hr⟩, ht⟩
      · rintro ⟨⟨hd, hr⟩, ht⟩
        exact ⟨_, (eval_delete_iff_of_wf hwf).mpr ⟨hd, rfl⟩,
          (eval_ofAtoms_kRes l _ (wf_deleteState s r hwf) t).mpr ⟨hr, ht⟩⟩
  | KAtom.add σ S :: l, s, hwf, t => by
      show Eval (Command.seq (Command.addStab σ S) (ofAtoms (l.map KAtom.toCmd))) s t ↔
        (AddPremises s σ S ∧ KRunOK (addState s σ S) l) ∧ t = kRes (addState s σ S) l
      rw [eval_seq_iff]
      constructor
      · rintro ⟨u, h1, h2⟩
        obtain ⟨hp, rfl⟩ := eval_add_iff_premises.mp h1
        obtain ⟨hr, ht⟩ :=
          (eval_ofAtoms_kRes l _ (wf_addState_of_premises hwf hp) t).mp h2
        exact ⟨⟨hp, hr⟩, ht⟩
      · rintro ⟨⟨hp, hr⟩, ht⟩
        exact ⟨_, eval_add_iff_premises.mpr ⟨hp, rfl⟩,
          (eval_ofAtoms_kRes l _ (wf_addState_of_premises hwf hp) t).mpr ⟨hr, ht⟩⟩

/-- On a well-formed input, a kernel command's derivations are the admitted
    run and its total result. -/
theorem eval_kAtoms_iff {m : Command} (hk : KernelCmd m) {s : CodeState}
    (hwf : EncodingWellFormed s) (t : CodeState) :
    Eval m s t ↔ KRunOK s (kAtoms m) ∧ t = kRes s (kAtoms m) := by
  rw [eval_iff_kAtoms hk]
  exact eval_ofAtoms_kRes _ s hwf t

theorem kernelCmd_kAtoms (l : List KAtom) : KernelCmd (ofAtoms (l.map KAtom.toCmd)) :=
  kernelCmd_ofAtoms (fun a ha => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    cases x with
    | del r => exact KernelCmd.delete r
    | add σ S => exact KernelCmd.addStab σ S)

/-! ## A Boolean test for `≡` -/

/-- The Boolean form of `≡`. -/
def equivB (a b : CodeState) : Bool :=
  a.Q.all (fun q => b.Q.contains q) && b.Q.all (fun q => a.Q.contains q) &&
  a.rows.all (fun r => b.rows.contains r) && b.rows.all (fun r => a.rows.contains r) &&
  a.used.all (fun x => b.used.contains x) && b.used.all (fun x => a.used.contains x)

theorem equivB_iff (a b : CodeState) : equivB a b = true ↔ (a ≡ b) := by
  unfold equivB
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine codeStateEquiv_of_mem (fun q => ⟨fun h => ?_, fun h => ?_⟩)
      (fun r => ⟨fun h => ?_, fun h => ?_⟩) (fun x => ⟨fun h => ?_, fun h => ?_⟩)
    · exact List.contains_iff_mem.mp (h1 q h)
    · exact List.contains_iff_mem.mp (h2 q h)
    · exact (rows_contains_iff _ _).mp (h3 r h)
    · exact (rows_contains_iff _ _).mp (h4 r h)
    · exact List.contains_iff_mem.mp (h5 x h)
    · exact List.contains_iff_mem.mp (h6 x h)
  · intro he
    refine ⟨⟨⟨⟨⟨fun q h => ?_, fun q h => ?_⟩, fun r h => ?_⟩, fun r h => ?_⟩,
      fun x h => ?_⟩, fun x h => ?_⟩
    · exact List.contains_iff_mem.mpr ((codeStateEquiv_Q_mem he q).mp h)
    · exact List.contains_iff_mem.mpr ((codeStateEquiv_Q_mem he q).mpr h)
    · exact (rows_contains_iff _ _).mpr ((codeStateEquiv_rows_mem he r).mp h)
    · exact (rows_contains_iff _ _).mpr ((codeStateEquiv_rows_mem he r).mpr h)
    · exact List.contains_iff_mem.mpr ((codeStateEquiv_used_mem he x).mp h)
    · exact List.contains_iff_mem.mpr ((codeStateEquiv_used_mem he x).mpr h)

instance (a b : CodeState) : Decidable (a ≡ b) := decidable_of_iff _ (equivB_iff a b)

/-- Span membership is decidable, through its Boolean test. -/
instance inSpanRowsDecidable (Q : List Nat) (rows : List Row) (t : List Bool) :
    Decidable (inSpanRows Q rows t) :=
  decidable_of_iff _ (inSpanRowsBool_iff Q rows t)

/-! ## Agreement on one input -/

/-- The two atom lists agree on the input `s`: both runs fail, or both are
    admitted with `≡`-equal results. -/
def KAgree (l1 l2 : List KAtom) (s : CodeState) : Prop :=
  (KRunOK s l1 ↔ KRunOK s l2) ∧ (KRunOK s l1 → KRunOK s l2 → (kRes s l1 ≡ kRes s l2))

instance (l1 l2 : List KAtom) (s : CodeState) : Decidable (KAgree l1 l2 s) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem kAgree_symm {l1 l2 : List KAtom} {s : CodeState} (h : KAgree l1 l2 s) :
    KAgree l2 l1 s :=
  ⟨h.1.symm, fun h2 h1 => codeStateEquiv_symm (h.2 h1 h2)⟩

/-- `CmdEquiv` on kernel commands is agreement on every well-formed input. -/
theorem cmdEquiv_iff_kAgree {m1 m2 : Command} (hk1 : KernelCmd m1) (hk2 : KernelCmd m2) :
    CmdEquiv m1 m2 ↔ ∀ s, EncodingWellFormed s → KAgree (kAtoms m1) (kAtoms m2) s := by
  constructor
  · intro h s hs
    have e1 := eval_kAtoms_iff hk1 hs
    have e2 := eval_kAtoms_iff hk2 hs
    refine ⟨⟨fun h1 => ?_, fun h2 => ?_⟩, fun h1 h2 => ?_⟩
    · obtain ⟨t, ht⟩ := (h s hs).1.mp ⟨_, (e1 _).mpr ⟨h1, rfl⟩⟩
      exact ((e2 t).mp ht).1
    · obtain ⟨t, ht⟩ := (h s hs).1.mpr ⟨_, (e2 _).mpr ⟨h2, rfl⟩⟩
      exact ((e1 t).mp ht).1
    · exact (h s hs).2 _ _ ((e1 _).mpr ⟨h1, rfl⟩) ((e2 _).mpr ⟨h2, rfl⟩)
  · intro h s hs
    have e1 := eval_kAtoms_iff hk1 hs
    have e2 := eval_kAtoms_iff hk2 hs
    refine ⟨⟨fun ⟨t, ht⟩ => ⟨_, (e2 _).mpr ⟨(h s hs).1.mp ((e1 t).mp ht).1, rfl⟩⟩,
      fun ⟨t, ht⟩ => ⟨_, (e1 _).mpr ⟨(h s hs).1.mpr ((e2 t).mp ht).1, rfl⟩⟩⟩,
      fun t1 t2 h1 h2 => ?_⟩
    obtain ⟨r1, rfl⟩ := (e1 t1).mp h1
    obtain ⟨r2, rfl⟩ := (e2 t2).mp h2
    exact (h s hs).2 r1 r2

/-- An admitted run transfers to an `≡`-equal well-formed input, with an
    `≡`-equal result. -/
theorem kRun_of_equiv {l : List KAtom} {u u' : CodeState} (hu : EncodingWellFormed u)
    (hu' : EncodingWellFormed u') (he : u ≡ u') (h : KRunOK u l) :
    KRunOK u' l ∧ (kRes u l ≡ kRes u' l) := by
  obtain ⟨t', ht', het⟩ := kernelCmd_eval_respects (kernelCmd_kAtoms l) hu hu' he
    ((eval_ofAtoms_kRes l u hu _).mpr ⟨h, rfl⟩)
  obtain ⟨h', rfl⟩ := (eval_ofAtoms_kRes l u' hu' t').mp ht'
  exact ⟨h', het⟩

/-- Agreement respects `≡` between well-formed inputs. -/
theorem kAgree_of_equiv {l1 l2 : List KAtom} {u u' : CodeState} (hu : EncodingWellFormed u)
    (hu' : EncodingWellFormed u') (he : u ≡ u') (h : KAgree l1 l2 u) : KAgree l1 l2 u' := by
  have he' := codeStateEquiv_symm he
  refine ⟨⟨fun h1 => ?_, fun h2 => ?_⟩, fun h1 h2 => ?_⟩
  · exact (kRun_of_equiv hu hu' he (h.1.mp (kRun_of_equiv hu' hu he' h1).1)).1
  · exact (kRun_of_equiv hu hu' he (h.1.mpr (kRun_of_equiv hu' hu he' h2).1)).1
  · obtain ⟨a1, e1⟩ := kRun_of_equiv hu' hu he' h1
    obtain ⟨a2, e2⟩ := kRun_of_equiv hu' hu he' h2
    exact codeStateEquiv_trans e1 (codeStateEquiv_trans (h.2 a1 a2) (codeStateEquiv_symm e2))

/-! ## Spans as qubit predicates -/

/-- Some combination of the rows `R` equals `f` on every qubit of `Q`. -/
def InSpanF (Q : List Nat) (R : List Row) (f : Nat → Bool) : Prop :=
  ∃ c : List Bool, ∀ q ∈ Q, comboAt R c q = f q

/-- The predicate of a row's support. -/
def rowF (ρ : Row) : Nat → Bool := fun q => ρ.support.contains q

/-- Coefficients padded or cut to the length of the rows. -/
def fixc : List Row → List Bool → List Bool
  | [], _ => []
  | _ :: rs, [] => false :: fixc rs []
  | _ :: rs, b :: cs => b :: fixc rs cs

theorem fixc_length : ∀ (R : List Row) (c : List Bool), (fixc R c).length = R.length
  | [], _ => rfl
  | _ :: rs, [] => by
      show (fixc rs []).length + 1 = rs.length + 1
      rw [fixc_length rs []]
  | _ :: rs, _ :: cs => by
      show (fixc rs cs).length + 1 = rs.length + 1
      rw [fixc_length rs cs]

theorem comboAt_nil_coeffs : ∀ (R : List Row) (q : Nat), comboAt R [] q = false
  | [], _ => rfl
  | _ :: _, _ => rfl

theorem comboAt_fixc : ∀ (R : List Row) (c : List Bool) (q : Nat),
    comboAt R (fixc R c) q = comboAt R c q
  | [], _, _ => rfl
  | _ :: rs, [], q => by
      show comboAt rs (fixc rs []) q = false
      rw [comboAt_fixc rs [] q, comboAt_nil_coeffs]
  | _ :: rs, true :: cs, q => by
      show (_ != comboAt rs (fixc rs cs) q) = (_ != comboAt rs cs q)
      rw [comboAt_fixc rs cs q]
  | _ :: rs, false :: cs, q => comboAt_fixc rs cs q

theorem inSpanRows_iff_inSpanF (Q : List Nat) (R : List Row) (x : Row) :
    inSpanRows Q R (rowVector Q x) ↔ InSpanF Q R (rowF x) := by
  rw [inSpanRows_rowVector_iff_comboAt]
  constructor
  · rintro ⟨c, _, h⟩
    exact ⟨c, h⟩
  · rintro ⟨c, h⟩
    exact ⟨fixc R c, fixc_length R c, fun q hq => by rw [comboAt_fixc]; exact h q hq⟩

theorem inSpanF_congr {Q : List Nat} {R : List Row} {f g : Nat → Bool}
    (hfg : ∀ q ∈ Q, f q = g q) (h : InSpanF Q R f) : InSpanF Q R g :=
  let ⟨c, hc⟩ := h
  ⟨c, fun q hq => (hc q hq).trans (hfg q hq)⟩

theorem inSpanF_zero (Q : List Nat) (R : List Row) : InSpanF Q R (fun _ => false) :=
  ⟨[], fun q _ => comboAt_nil_coeffs R q⟩

theorem comboAt_zipWith : ∀ (R : List Row) (c d : List Bool), c.length = R.length →
    d.length = R.length → ∀ q,
    comboAt R (List.zipWith (· != ·) c d) q = (comboAt R c q != comboAt R d q)
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, hc, _, _ => by cases hc
  | _ :: _, _ :: _, [], _, hd, _ => by cases hd
  | ρ :: rs, b :: cs, e :: ds, hc, hd, q => by
      have hc' : cs.length = rs.length := Nat.succ.inj hc
      have hd' : ds.length = rs.length := Nat.succ.inj hd
      have ih := comboAt_zipWith rs cs ds hc' hd' q
      cases b <;> cases e
      · show comboAt rs (List.zipWith (· != ·) cs ds) q = (comboAt rs cs q != comboAt rs ds q)
        exact ih
      · show (ρ.support.contains q != comboAt rs (List.zipWith (· != ·) cs ds) q) =
          (comboAt rs cs q != (ρ.support.contains q != comboAt rs ds q))
        rw [ih]
        cases ρ.support.contains q <;> cases comboAt rs cs q <;> cases comboAt rs ds q <;> rfl
      · show (ρ.support.contains q != comboAt rs (List.zipWith (· != ·) cs ds) q) =
          ((ρ.support.contains q != comboAt rs cs q) != comboAt rs ds q)
        rw [ih]
        cases ρ.support.contains q <;> cases comboAt rs cs q <;> cases comboAt rs ds q <;> rfl
      · show comboAt rs (List.zipWith (· != ·) cs ds) q =
          ((ρ.support.contains q != comboAt rs cs q) != (ρ.support.contains q != comboAt rs ds q))
        rw [ih]
        cases ρ.support.contains q <;> cases comboAt rs cs q <;> cases comboAt rs ds q <;> rfl

theorem inSpanF_xor {Q : List Nat} {R : List Row} {f g : Nat → Bool}
    (hf : InSpanF Q R f) (hg : InSpanF Q R g) : InSpanF Q R (fun q => f q != g q) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨List.zipWith (· != ·) (fixc R c) (fixc R d), fun q hq => ?_⟩
  rw [comboAt_zipWith R _ _ (fixc_length R c) (fixc_length R d), comboAt_fixc, comboAt_fixc,
    hc q hq, hd q hq]

theorem inSpanF_of_mem (Q : List Nat) {R : List Row} {ρ : Row} (h : ρ ∈ R) :
    InSpanF Q R (rowF ρ) := by
  induction R with
  | nil => cases h
  | cons r rs ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · refine ⟨[true], fun q _ => ?_⟩
      show (ρ.support.contains q != comboAt rs [] q) = ρ.support.contains q
      rw [comboAt_nil_coeffs]
      cases ρ.support.contains q <;> rfl
    · obtain ⟨c, hc⟩ := ih h'
      exact ⟨false :: c, fun q hq => hc q hq⟩

/-- Spans are transitive: a combination of rows each in the span of `R'` is in
    the span of `R'`. -/
theorem inSpanF_trans {Q : List Nat} {R R' : List Row}
    (h : ∀ ρ ∈ R, InSpanF Q R' (rowF ρ)) : ∀ f, InSpanF Q R f → InSpanF Q R' f := by
  induction R with
  | nil =>
    rintro f ⟨c, hc⟩
    exact inSpanF_congr (fun q hq => by rw [← hc q hq]; rfl) (inSpanF_zero Q R')
  | cons r rs ih =>
    rintro f ⟨c, hc⟩
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem r hx))
    cases c with
    | nil => exact inSpanF_congr (fun q hq => by rw [← hc q hq]; rfl) (inSpanF_zero Q R')
    | cons b cs =>
      cases b with
      | false => exact ih' f ⟨cs, fun q hq => hc q hq⟩
      | true =>
        exact inSpanF_congr (fun q hq => hc q hq)
          (inSpanF_xor (h r List.mem_cons_self) (ih' _ ⟨cs, fun _ _ => rfl⟩))

theorem inSpanF_mono {Q : List Nat} {R R' : List Row} (h : ∀ ρ ∈ R, ρ ∈ R')
    {f : Nat → Bool} (hf : InSpanF Q R f) : InSpanF Q R' f :=
  inSpanF_trans (fun ρ hρ => inSpanF_of_mem Q (h ρ hρ)) f hf

theorem inSpanF_nil {Q : List Nat} {f : Nat → Bool} (h : InSpanF Q [] f) :
    ∀ q ∈ Q, f q = false :=
  let ⟨_, hc⟩ := h
  fun q hq => (hc q hq).symm

/-- A combination over `ρ :: R` uses `ρ` or not. -/
theorem inSpanF_cons_cases {Q : List Nat} {ρ : Row} {R : List Row} {f : Nat → Bool}
    (h : InSpanF Q (ρ :: R) f) :
    InSpanF Q R f ∨ InSpanF Q R (fun q => f q != rowF ρ q) := by
  obtain ⟨c, hc⟩ := h
  cases c with
  | nil => exact Or.inl (inSpanF_congr (fun q hq => hc q hq) (inSpanF_zero Q R))
  | cons b cs =>
    cases b with
    | false => exact Or.inl ⟨cs, fun q hq => hc q hq⟩
    | true =>
      refine Or.inr ⟨cs, fun q hq => ?_⟩
      have h1 : (ρ.support.contains q != comboAt R cs q) = f q := hc q hq
      show comboAt R cs q = (f q != ρ.support.contains q)
      rw [← h1]
      cases ρ.support.contains q <;> cases comboAt R cs q <;> rfl

theorem comboAt_append : ∀ (A B : List Row) (c : List Bool), c.length = (A ++ B).length →
    ∀ q, comboAt (A ++ B) c q = (comboAt A (c.take A.length) q != comboAt B (c.drop A.length) q)
  | [], B, c, _, q => by
      show comboAt B c q = (false != comboAt B c q)
      cases comboAt B c q <;> rfl
  | _ :: _, _, [], hc, _ => by cases hc
  | ρ :: A, B, b :: cs, hc, q => by
      have hc' : cs.length = (A ++ B).length := Nat.succ.inj hc
      have ih := comboAt_append A B cs hc' q
      cases b with
      | false => exact ih
      | true =>
        show (ρ.support.contains q != comboAt (A ++ B) cs q) =
          ((ρ.support.contains q != comboAt A (cs.take A.length) q) !=
            comboAt B (cs.drop A.length) q)
        rw [ih]
        cases ρ.support.contains q <;> cases comboAt A (cs.take A.length) q <;>
          cases comboAt B (cs.drop A.length) q <;> rfl

/-- A combination over `A ++ B` splits into a combination over `A` and one
    over `B`. -/
theorem inSpanF_append_split {Q : List Nat} {A B : List Row} {f : Nat → Bool}
    (h : InSpanF Q (A ++ B) f) :
    ∃ g, InSpanF Q A g ∧ InSpanF Q B (fun q => f q != g q) := by
  obtain ⟨c, hc⟩ := h
  have hsplit := comboAt_append A B (fixc (A ++ B) c) (fixc_length _ c)
  refine ⟨comboAt A ((fixc (A ++ B) c).take A.length), ⟨_, fun _ _ => rfl⟩,
    ⟨(fixc (A ++ B) c).drop A.length, fun q hq => ?_⟩⟩
  have h1 := hc q hq
  rw [← comboAt_fixc, hsplit q] at h1
  show _ = (f q != _)
  rw [← h1]
  cases comboAt A ((fixc (A ++ B) c).take A.length) q <;>
    cases comboAt B ((fixc (A ++ B) c).drop A.length) q <;> rfl

/-! ## Independent families -/

/-- Every row of `P` lies outside the span of any rows of `P` with other
    identifiers. -/
def IndepF (Q : List Nat) (P : List Row) : Prop :=
  ∀ ρ ∈ P, ∀ R : List Row, (∀ x ∈ R, x ∈ P ∧ x.id ≠ ρ.id) → ¬ InSpanF Q R (rowF ρ)

/-- Two disjoint parts of an independent family span only the zero predicate
    in common. -/
theorem inSpanF_disjoint {Q : List Nat} {P : List Row} (hP : IndepF Q P) :
    ∀ (A B : List Row), (∀ x ∈ A, x ∈ P) → (∀ x ∈ B, x ∈ P) →
      (∀ a ∈ A, ∀ b ∈ B, a.id ≠ b.id) → (A.map Row.id).Nodup →
      ∀ f, InSpanF Q A f → InSpanF Q B f → ∀ q ∈ Q, f q = false := by
  intro A
  induction A with
  | nil => intro _ _ _ _ _ f hA _; exact inSpanF_nil hA
  | cons ρ A ih =>
    intro B hAP hBP hdis hnd f hA hB
    have hnd' := List.nodup_cons.mp hnd
    have ih' := ih B (fun x hx => hAP x (List.mem_cons_of_mem _ hx)) hBP
      (fun a ha b hb => hdis a (List.mem_cons_of_mem _ ha) b hb) hnd'.2
    rcases inSpanF_cons_cases hA with h1 | h1
    · exact ih' f h1 hB
    · exfalso
      refine hP ρ (hAP ρ List.mem_cons_self) (A ++ B) (fun x hx => ?_) ?_
      · rcases List.mem_append.mp hx with hx | hx
        · refine ⟨hAP x (List.mem_cons_of_mem _ hx), fun he => hnd'.1 ?_⟩
          exact List.mem_map.mpr ⟨x, hx, he⟩
        · exact ⟨hBP x hx, fun he => hdis ρ List.mem_cons_self x hx he.symm⟩
      · have h2 := inSpanF_xor (inSpanF_mono (fun x hx => List.mem_append_left B hx) h1)
          (inSpanF_mono (fun x hx => List.mem_append_right A hx) hB)
        refine inSpanF_congr (fun q _ => ?_) h2
        cases f q <;> cases rowF ρ q <;> rfl

/-- The same-sector rows of a well-formed state form an independent family. -/
theorem indepF_of_wf {s : CodeState} (hwf : EncodingWellFormed s) (σ : Sector) :
    IndepF s.Q (sectorRows s σ) := by
  intro ρ hρ R hR hspan
  obtain ⟨hρs, hsec⟩ := List.mem_filter.mp hρ
  have hI := hwf.2.2.2.2.2.2.2 ρ hρs
  unfold IndependentGenerator at hI
  rw [rowById_of_mem s hwf.2.1 ρ hρs] at hI
  apply hI
  rw [inSpanRows_iff_inSpanF]
  refine inSpanF_mono (fun x hx => ?_) hspan
  obtain ⟨hxP, hxid⟩ := hR x hx
  obtain ⟨hxs, hxsec⟩ := List.mem_filter.mp hxP
  refine List.mem_filter.mpr ⟨hxs, decide_eq_true ⟨?_, hxid⟩⟩
  rw [of_decide_eq_true hxsec, of_decide_eq_true hsec]

/-- I2 from the predicate form of independence. -/
theorem i2_of_inSpanF {v : CodeState} (hnd : (v.rows.map Row.id).Nodup)
    (h : ∀ ρ ∈ v.rows, ∀ R : List Row,
      (∀ x ∈ R, x ∈ v.rows ∧ x.sector = ρ.sector ∧ x.id ≠ ρ.id) →
      ¬ InSpanF v.Q R (rowF ρ)) : I2 v := by
  intro ρ hρ
  unfold IndependentGenerator
  rw [rowById_of_mem v hnd ρ hρ]
  show ¬ inSpanRows v.Q _ (rowVector v.Q ρ)
  rw [inSpanRows_iff_inSpanF]
  refine h ρ hρ _ (fun x hx => ?_)
  obtain ⟨hxv, hp⟩ := List.mem_filter.mp hx
  exact ⟨hxv, (of_decide_eq_true hp).1, (of_decide_eq_true hp).2⟩

/-! ## Parity -/

/-- The number of qubits of `a` where `f` holds. -/
def cnt (a : List Nat) (f : Nat → Bool) : Nat := (a.filter f).length

theorem cnt_cons (q : Nat) (a : List Nat) (f : Nat → Bool) :
    cnt (q :: a) f = cnt a f + (f q).toNat := by
  unfold cnt
  cases h : f q with
  | true => rw [List.filter_cons_of_pos h, List.length_cons]; rfl
  | false =>
    rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true)]
    rfl

theorem cnt_congr {a : List Nat} {f g : Nat → Bool} (h : ∀ q ∈ a, f q = g q) :
    cnt a f = cnt a g := by
  unfold cnt
  rw [List.filter_congr h]

theorem supportIntersectionSize_eq_cnt (a b : List Nat) :
    supportIntersectionSize a b = cnt a (fun q => b.contains q) :=
  supportIntersectionSize_eq_length_filter a b

theorem mod_two_add_cases (x : Nat) : x % 2 = 0 ∨ x % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem xor_toNat_mod (x y : Nat) (b e : Bool) :
    ((x + y) % 2 + (b != e).toNat % 2) % 2 = (x + b.toNat + (y + e.toNat)) % 2 := by
  cases b <;> cases e
  · change ((x + y) % 2 + 0 % 2) % 2 = (x + 0 + (y + 0)) % 2
    omega
  · change ((x + y) % 2 + 1 % 2) % 2 = (x + 0 + (y + 1)) % 2
    omega
  · change ((x + y) % 2 + 1 % 2) % 2 = (x + 1 + (y + 0)) % 2
    omega
  · change ((x + y) % 2 + 0 % 2) % 2 = (x + 1 + (y + 1)) % 2
    omega

/-- Overlap parity is additive in the predicate. -/
theorem cnt_xor_mod (f g : Nat → Bool) : ∀ a : List Nat,
    cnt a (fun q => f q != g q) % 2 = (cnt a f + cnt a g) % 2
  | [] => rfl
  | q :: a => by
      rw [cnt_cons, cnt_cons, cnt_cons, Nat.add_mod, cnt_xor_mod f g a]
      exact xor_toNat_mod _ _ _ _

theorem cnt_combo_even (a : List Nat) :
    ∀ (R : List Row) (c : List Bool), (∀ ρ ∈ R, cnt a (rowF ρ) % 2 = 0) →
      cnt a (comboAt R c) % 2 = 0
  | [], _, _ => by
      show cnt a (fun _ => false) % 2 = 0
      unfold cnt
      rw [filter_const_false]
      rfl
  | _ :: _, [], _ => by
      show cnt a (fun _ => false) % 2 = 0
      unfold cnt
      rw [filter_const_false]
      rfl
  | ρ :: R, true :: cs, h => by
      show cnt a (fun q => rowF ρ q != comboAt R cs q) % 2 = 0
      rw [cnt_xor_mod, Nat.add_mod, h ρ List.mem_cons_self,
        cnt_combo_even a R cs (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  | _ :: R, false :: cs, h => cnt_combo_even a R cs (fun x hx => h x (List.mem_cons_of_mem _ hx))

end CodeCalculus
