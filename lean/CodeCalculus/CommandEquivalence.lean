import CodeCalculus.KernelObligations
import CodeCalculus.WellFormedness
import CodeCalculus.WellFormedBool
import CodeCalculus.FixtureEvalReplay

namespace CodeCalculus

/-!
# Observational equivalence of commands

`spec/OPERATIONAL_SEMANTICS.md` §1b and §4.66.

Two commands are observationally equivalent, `CmdEquiv m₁ m₂`, when on every
well-formed input state either both have no derivation, or both have one and
the two results are `≡`-equal. The observation is the full presentation
equality `≡` of `State.lean` (namespace, labeled rows, and `used`, each as a
set). Partiality counts: equivalent commands fail on the same inputs.

`CmdAgree m₁ m₂` is the finer, representation-level relation: on every
well-formed input the two commands derive exactly the same result states.
By determinism it implies `CmdEquiv`. Every positive law below is proved at
the `CmdAgree` level.

What is here:

* `CmdEquiv` is an equivalence relation, and it is a congruence for `seq` on
  the right of a kernel command (`cmdEquiv_seq_right`). Congruence on the left
  needs `≡`-invariance of the right factor's evaluation, which is not proved
  here.
* Soundness of the mechanized equational laws for `CmdAgree`, hence for
  `CmdEquiv`: skip identity on both sides, sequencing associativity, and
  order-independent deletion of two rows (§4.8, §4.15).
* Refutations, on concrete well-formed states, of the laws that are not
  `CmdEquiv` laws: add-then-delete is not `skip` (§4.9, `used` grows),
  deletion does not commute with addition (§4.10 Case 3, fixture `W8`, and
  the mint-binding case), and opposite-sector additions do not commute
  (§4.10 Case 2).
* A failure law: any two commands with no derivation on any well-formed
  state are equivalent (`cmdEquiv_of_neverDefined`), with two instances
  (`delete r; delete r` and `addStab σ []`) that no existing law relates.
* The flattening normal form of the kernel fragment: every command agrees
  with the right-nested sequence of its non-`skip`, non-`seq` atoms
  (`cmdAgree_ofAtoms_atoms`).

What is not here: a completeness theorem for any set of laws, which is open.
The decision procedure for `CmdEquiv` on the kernel fragment is in
`KernelEquivDecision.lean` (§4.73 Theorem 8, §4.78).
-/

/-! ## The relations -/

/-- Observational equivalence of commands over well-formed inputs, observed
    up to `≡`. -/
def CmdEquiv (m1 m2 : Command) : Prop :=
  ∀ s, EncodingWellFormed s →
    ((∃ t, Eval m1 s t) ↔ (∃ t, Eval m2 s t)) ∧
    ∀ t1 t2, Eval m1 s t1 → Eval m2 s t2 → (t1 ≡ t2)

/-- Representation-level agreement over well-formed inputs: the same result
    states, literally. -/
def CmdAgree (m1 m2 : Command) : Prop :=
  ∀ s, EncodingWellFormed s → ∀ t, Eval m1 s t ↔ Eval m2 s t

theorem cmdEquiv_of_cmdAgree {m1 m2 : Command} (h : CmdAgree m1 m2) :
    CmdEquiv m1 m2 :=
  fun s hs =>
    ⟨⟨fun ⟨t, ht⟩ => ⟨t, (h s hs t).mp ht⟩, fun ⟨t, ht⟩ => ⟨t, (h s hs t).mpr ht⟩⟩,
     fun t1 t2 h1 h2 =>
       codeStateEquiv_of_eq (eval_deterministic m2 s t1 t2 ((h s hs t1).mp h1) h2)⟩

theorem cmdAgree_refl (m : Command) : CmdAgree m m :=
  fun _ _ _ => Iff.rfl

theorem cmdAgree_symm {m1 m2 : Command} (h : CmdAgree m1 m2) : CmdAgree m2 m1 :=
  fun s hs t => (h s hs t).symm

theorem cmdAgree_trans {m1 m2 m3 : Command} (h12 : CmdAgree m1 m2)
    (h23 : CmdAgree m2 m3) : CmdAgree m1 m3 :=
  fun s hs t => (h12 s hs t).trans (h23 s hs t)

theorem cmdEquiv_refl (m : Command) : CmdEquiv m m :=
  cmdEquiv_of_cmdAgree (cmdAgree_refl m)

theorem cmdEquiv_symm {m1 m2 : Command} (h : CmdEquiv m1 m2) : CmdEquiv m2 m1 :=
  fun s hs =>
    ⟨(h s hs).1.symm, fun t1 t2 h1 h2 => codeStateEquiv_symm ((h s hs).2 t2 t1 h2 h1)⟩

theorem cmdEquiv_trans {m1 m2 m3 : Command} (h12 : CmdEquiv m1 m2)
    (h23 : CmdEquiv m2 m3) : CmdEquiv m1 m3 := by
  intro s hs
  refine ⟨(h12 s hs).1.trans (h23 s hs).1, fun t1 t3 h1 h3 => ?_⟩
  obtain ⟨t2, h2⟩ := (h12 s hs).1.mp ⟨t1, h1⟩
  exact codeStateEquiv_trans ((h12 s hs).2 t1 t2 h1 h2) ((h23 s hs).2 t2 t3 h2 h3)

/-! ## The kernel fragment and well-formedness along it -/

/-- The kernel fragment: `C-SKIP`, `C-DELETE-CHECK`, `C-ADD-CHECK`, and
    `C-SEQUENCE` over them. -/
inductive KernelCmd : Command → Prop where
  | skip : KernelCmd Command.skip
  | delete (r : Nat) : KernelCmd (Command.delete r)
  | addStab (sector : Sector) (support : List Nat) :
      KernelCmd (Command.addStab sector support)
  | seq {a b : Command} : KernelCmd a → KernelCmd b → KernelCmd (Command.seq a b)

/-- Kernel commands preserve well-formedness (§4.7). -/
theorem kernelCmd_preserves_wf {m : Command} (hk : KernelCmd m) :
    ∀ {s t : CodeState}, Eval m s t → EncodingWellFormed s → EncodingWellFormed t := by
  induction hk with
  | skip =>
      intro s t h hwf
      cases h
      exact hwf
  | delete r =>
      intro s t h hwf
      cases h with
      | delete _ _ heq => exact heq ▸ wf_deleteState s r hwf
  | addStab sector support =>
      intro s t h hwf
      cases h with
      | add hsub hnd hsrt hcomm hspan heq _ =>
          exact heq ▸ wf_addState s sector support hwf hsub hnd hsrt hcomm hspan
  | seq _ _ iha ihb =>
      intro s t h hwf
      cases h with
      | seq h1 h2 => exact ihb h2 (iha h1 hwf)

/-! ## Congruence for `seq` -/

theorem eval_seq_iff (a b : Command) (s t : CodeState) :
    Eval (Command.seq a b) s t ↔ ∃ u, Eval a s u ∧ Eval b u t :=
  ⟨fun h => by cases h with | seq h1 h2 => exact ⟨_, h1, h2⟩,
   fun ⟨_, h1, h2⟩ => Eval.seq h1 h2⟩

/-- `CmdAgree` is a congruence for `seq` on the left factor. -/
theorem cmdAgree_seq_left {a a' : Command} (b : Command) (h : CmdAgree a a') :
    CmdAgree (Command.seq a b) (Command.seq a' b) := by
  intro s hs t
  rw [eval_seq_iff, eval_seq_iff]
  exact ⟨fun ⟨u, h1, h2⟩ => ⟨u, (h s hs u).mp h1, h2⟩,
         fun ⟨u, h1, h2⟩ => ⟨u, (h s hs u).mpr h1, h2⟩⟩

/-- `CmdAgree` is a congruence for `seq` on the right of a kernel command. -/
theorem cmdAgree_seq_right {a : Command} (ha : KernelCmd a) {b b' : Command}
    (h : CmdAgree b b') : CmdAgree (Command.seq a b) (Command.seq a b') := by
  intro s hs t
  rw [eval_seq_iff, eval_seq_iff]
  exact ⟨fun ⟨u, h1, h2⟩ => ⟨u, h1, (h u (kernelCmd_preserves_wf ha h1 hs) t).mp h2⟩,
         fun ⟨u, h1, h2⟩ => ⟨u, h1, (h u (kernelCmd_preserves_wf ha h1 hs) t).mpr h2⟩⟩

/-- `CmdEquiv` is a congruence for `seq` on the right of a kernel command. -/
theorem cmdEquiv_seq_right {a : Command} (ha : KernelCmd a) {b b' : Command}
    (h : CmdEquiv b b') : CmdEquiv (Command.seq a b) (Command.seq a b') := by
  intro s hs
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨t, ht⟩
    obtain ⟨u, h1, h2⟩ := (eval_seq_iff a b s t).mp ht
    obtain ⟨t', h2'⟩ := (h u (kernelCmd_preserves_wf ha h1 hs)).1.mp ⟨t, h2⟩
    exact ⟨t', Eval.seq h1 h2'⟩
  · rintro ⟨t, ht⟩
    obtain ⟨u, h1, h2⟩ := (eval_seq_iff a b' s t).mp ht
    obtain ⟨t', h2'⟩ := (h u (kernelCmd_preserves_wf ha h1 hs)).1.mpr ⟨t, h2⟩
    exact ⟨t', Eval.seq h1 h2'⟩
  · intro t1 t2 h1 h2
    obtain ⟨u1, h1a, h1b⟩ := (eval_seq_iff a b s t1).mp h1
    obtain ⟨u2, h2a, h2b⟩ := (eval_seq_iff a b' s t2).mp h2
    have hu : u1 = u2 := eval_deterministic a s u1 u2 h1a h2a
    subst hu
    exact (h u1 (kernelCmd_preserves_wf ha h1a hs)).2 t1 t2 h1b h2b

/-! ## Sound laws -/

/-- Skip identity on the left (`OBL-SKIP-IDENTITY`). -/
theorem cmdAgree_skip_seq (m : Command) : CmdAgree (Command.seq Command.skip m) m := by
  intro s _ t
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h1
        exact h2
  · intro h
    exact Eval.seq (Eval.skip s) h

/- The right skip identity `eval_seq_skip_iff` is in `Gate6WellFormedness.lean`. -/

/-- Skip identity on the right (`OBL-SKIP-IDENTITY`). -/
theorem cmdAgree_seq_skip (m : Command) : CmdAgree (Command.seq m Command.skip) m :=
  fun s _ t => eval_seq_skip_iff (m := m) (s := s) (t := t)

/-- Sequencing associativity (`OBL-SEQUENCE-ASSOCIATIVITY`, §4.8). -/
theorem cmdAgree_seq_assoc (m1 m2 m3 : Command) :
    CmdAgree (Command.seq (Command.seq m1 m2) m3) (Command.seq m1 (Command.seq m2 m3)) :=
  fun s _ t => ⟨seq_assoc_fwd m1 m2 m3 s t, seq_assoc_bwd m1 m2 m3 s t⟩

/-- In a well-formed state a displayed row is independent (I2). -/
theorem independentGenerator_of_wf {s : CodeState} {r : Nat} (hwf : EncodingWellFormed s)
    (hd : DisplayedGenerator r s) : IndependentGenerator r s := by
  obtain ⟨row, hmem, hid⟩ := hd
  exact hid ▸ hwf.2.2.2.2.2.2.2 row hmem

/-- On a well-formed state, deletion applies exactly when the row is displayed. -/
theorem eval_delete_iff_of_wf {s t : CodeState} {r : Nat} (hwf : EncodingWellFormed s) :
    Eval (Command.delete r) s t ↔ DisplayedGenerator r s ∧ t = deleteState s r := by
  constructor
  · intro h
    cases h with
    | delete hd _ heq => exact ⟨hd, heq⟩
  · rintro ⟨hd, heq⟩
    exact Eval.delete hd (independentGenerator_of_wf hwf hd) heq

theorem displayed_deleteState_iff {s : CodeState} {r1 r2 : Nat} :
    DisplayedGenerator r2 (deleteState s r1) ↔ DisplayedGenerator r2 s ∧ r2 ≠ r1 := by
  constructor
  · rintro ⟨row, hmem, hid⟩
    have hm := List.mem_filter.mp hmem
    have hne : row.id ≠ r1 := of_decide_eq_true hm.2
    exact ⟨⟨row, hm.1, hid⟩, fun h => hne (hid.trans h)⟩
  · rintro ⟨⟨row, hmem, hid⟩, hne⟩
    have hne' : row.id ≠ r1 := fun h => hne (hid.symm.trans h)
    exact ⟨row, List.mem_filter.mpr ⟨hmem, decide_eq_true hne'⟩, hid⟩

theorem eval_delete_delete_swap {r1 r2 : Nat} {s t : CodeState} (hwf : EncodingWellFormed s)
    (h : Eval (Command.seq (Command.delete r1) (Command.delete r2)) s t) :
    Eval (Command.seq (Command.delete r2) (Command.delete r1)) s t := by
  obtain ⟨u, h1, h2⟩ := (eval_seq_iff _ _ s t).mp h
  obtain ⟨hd1, hu⟩ := (eval_delete_iff_of_wf hwf).mp h1
  subst hu
  obtain ⟨hd2, ht⟩ := (eval_delete_iff_of_wf (wf_deleteState s r1 hwf)).mp h2
  subst ht
  obtain ⟨hd2s, hne⟩ := displayed_deleteState_iff.mp hd2
  refine Eval.seq ((eval_delete_iff_of_wf hwf).mpr ⟨hd2s, rfl⟩) ?_
  refine (eval_delete_iff_of_wf (wf_deleteState s r2 hwf)).mpr
    ⟨displayed_deleteState_iff.mpr ⟨hd1, fun h => hne h.symm⟩, ?_⟩
  exact delete_delete_comm s r1 r2

/-- Order-independent deletion of two rows (`OBL-ORDER-INDEPENDENT-DELETION`,
    §4.15; the delete/delete case of §4.10): unconditional, both sectors. -/
theorem cmdAgree_delete_delete (r1 r2 : Nat) :
    CmdAgree (Command.seq (Command.delete r1) (Command.delete r2))
      (Command.seq (Command.delete r2) (Command.delete r1)) :=
  fun _ hwf _ => ⟨eval_delete_delete_swap hwf, eval_delete_delete_swap hwf⟩

/-! ## The failure law -/

/-- A command with no derivation on any well-formed state. -/
def NeverDefined (m : Command) : Prop :=
  ∀ s, EncodingWellFormed s → ∀ t, ¬ Eval m s t

/-- Any two never-defined commands are equivalent. No law of §4.8–§4.18
    concludes this, since each of them relates commands with the same atoms. -/
theorem cmdEquiv_of_neverDefined {m1 m2 : Command} (h1 : NeverDefined m1)
    (h2 : NeverDefined m2) : CmdEquiv m1 m2 :=
  fun s hs =>
    ⟨⟨fun ⟨t, ht⟩ => absurd ht (h1 s hs t), fun ⟨t, ht⟩ => absurd ht (h2 s hs t)⟩,
     fun t1 _ ht1 _ => absurd ht1 (h1 s hs t1)⟩

/-- Deleting the same identifier twice never has a derivation. -/
theorem neverDefined_delete_twice (r : Nat) :
    NeverDefined (Command.seq (Command.delete r) (Command.delete r)) := by
  intro s _ t h
  obtain ⟨u, h1, h2⟩ := (eval_seq_iff _ _ s t).mp h
  cases h1 with
  | delete _ _ hu =>
      cases h2 with
      | delete hd _ _ =>
          subst hu
          exact (displayed_deleteState_iff.mp hd).2 rfl

/-- Adding the empty support never has a derivation: its vector is zero, which
    lies in every span. -/
theorem neverDefined_addStab_nil (sector : Sector) :
    NeverDefined (Command.addStab sector []) := by
  intro s _ t h
  cases h with
  | add _ _ _ _ hspan _ _ =>
      apply hspan
      refine ⟨List.replicate ((sectorRows s sector).map (rowVector s.Q)).length false,
        ?_, ?_⟩
      · rw [List.length_replicate, List.length_map]
      · rw [combineRows_zero_coeffs]
        exact (rowVector_eq_replicate_of_disjoint s.Q _ (fun _ _ hq => by cases hq)).symm

/-- An instance of the failure law that the existing laws do not derive. -/
theorem cmdEquiv_delete_twice_addStab_nil (r : Nat) (sector : Sector) :
    CmdEquiv (Command.seq (Command.delete r) (Command.delete r)) (Command.addStab sector []) :=
  cmdEquiv_of_neverDefined (neverDefined_delete_twice r) (neverDefined_addStab_nil sector)

/-! ## Laws that are not `CmdEquiv` laws -/

/-- One qubit, no rows, nothing used. -/
def equivProbeOne : CodeState := { Q := [0], rows := [], used := [] }

/-- Two qubits, no rows, nothing used. -/
def equivProbeTwo : CodeState := { Q := [0, 1], rows := [], used := [] }

theorem equivProbeOne_wf : EncodingWellFormed equivProbeOne :=
  encodingWellFormed_of_bool (by decide)

theorem equivProbeTwo_wf : EncodingWellFormed equivProbeTwo :=
  encodingWellFormed_of_bool (by decide)

/-- Add-then-delete of the minted row is not `skip` (§4.9): the minted
    identifier stays in `used`, so the observation under `≡` differs. -/
theorem not_cmdEquiv_add_delete_skip :
    ¬ CmdEquiv (Command.seq (Command.addStab Sector.X [0]) (Command.delete 0)) Command.skip := by
  intro h
  obtain ⟨hdef, hres⟩ := h equivProbeOne equivProbeOne_wf
  obtain ⟨t, ht⟩ := hdef.mpr ⟨equivProbeOne, Eval.skip equivProbeOne⟩
  have hu : t.used = [canonicalMint []] := by
    obtain ⟨u, h1, h2⟩ := (eval_seq_iff _ _ _ t).mp ht
    cases h1 with
    | add _ _ _ _ _ hu _ =>
        cases h2 with
        | delete _ _ htu =>
            subst hu
            subst htu
            rfl
  have hc := ((hres t equivProbeOne ht (Eval.skip equivProbeOne)).2.2 0)
  rw [hu] at hc
  exact absurd (hc.mp (by decide)) (by decide)

/-- Deletion does not commute with addition (§4.10 Case 3, fixture `W8`):
    `delete 0; addStab Z [1]` applies to the `W8` state, and the other order
    does not. -/
theorem not_cmdEquiv_delete_add_W8 :
    ¬ CmdEquiv (Command.seq (Command.delete 0) (Command.addStab Sector.Z [1]))
      (Command.seq (Command.addStab Sector.Z [1]) (Command.delete 0)) := by
  intro h
  exact fixture_W8_no_eval
    ((h fixture_W8_initial fixture_W8_initial_wf).1.mp ⟨_, fixture_W8_other_order_eval⟩)

/-- The mint-binding case: a literal identifier in a deletion names the row an
    earlier addition minted when the input's mint equals it, so
    `addStab X [0]; delete 0` applies on the empty one-qubit state while
    `delete 0; addStab X [0]` does not. -/
theorem not_cmdEquiv_add_delete_minted :
    ¬ CmdEquiv (Command.seq (Command.addStab Sector.X [0]) (Command.delete 0))
      (Command.seq (Command.delete 0) (Command.addStab Sector.X [0])) := by
  intro h
  have hadd : Eval (Command.addStab Sector.X [0]) equivProbeOne
      (addState equivProbeOne Sector.X [0]) :=
    Eval.add (by decide) (by decide) (by decide) (by decide)
      (not_inSpanRows_of_bool (by decide)) rfl (by decide)
  have hdel : Eval (Command.delete 0) (addState equivProbeOne Sector.X [0])
      (deleteState (addState equivProbeOne Sector.X [0]) 0) :=
    Eval.delete (by decide) (independentGenerator_of_bool (by decide)) rfl
  obtain ⟨t, ht⟩ := (h equivProbeOne equivProbeOne_wf).1.mp ⟨_, Eval.seq hadd hdel⟩
  obtain ⟨u, h1, _⟩ := (eval_seq_iff _ _ _ t).mp ht
  cases h1 with
  | delete hd _ _ =>
      obtain ⟨row, hmem, _⟩ := hd
      change row ∈ ([] : List Row) at hmem
      exact nomatch hmem

/-- Opposite-sector additions do not commute (§4.10 Case 2): both orders apply
    on the empty two-qubit state, and the identifier-to-sector assignment
    swaps. -/
theorem not_cmdEquiv_add_add :
    ¬ CmdEquiv (Command.seq (Command.addStab Sector.X [0, 1]) (Command.addStab Sector.Z [0, 1]))
      (Command.seq (Command.addStab Sector.Z [0, 1]) (Command.addStab Sector.X [0, 1])) := by
  intro h
  have hxz : Eval (Command.seq (Command.addStab Sector.X [0, 1]) (Command.addStab Sector.Z [0, 1]))
      equivProbeTwo (addState (addState equivProbeTwo Sector.X [0, 1]) Sector.Z [0, 1]) :=
    Eval.seq
      (Eval.add (by decide) (by decide) (by decide) (by decide)
        (not_inSpanRows_of_bool (by decide)) rfl (by decide))
      (Eval.add (by decide) (by decide) (by decide) (by decide)
        (not_inSpanRows_of_bool (by decide)) rfl (by decide))
  have hzx : Eval (Command.seq (Command.addStab Sector.Z [0, 1]) (Command.addStab Sector.X [0, 1]))
      equivProbeTwo (addState (addState equivProbeTwo Sector.Z [0, 1]) Sector.X [0, 1]) :=
    Eval.seq
      (Eval.add (by decide) (by decide) (by decide) (by decide)
        (not_inSpanRows_of_bool (by decide)) rfl (by decide))
      (Eval.add (by decide) (by decide) (by decide) (by decide)
        (not_inSpanRows_of_bool (by decide)) rfl (by decide))
  have hc := ((h equivProbeTwo equivProbeTwo_wf).2 _ _ hxz hzx).2.1
    ⟨canonicalMint [], Sector.X, [0, 1]⟩
  exact absurd (hc.mp (by decide)) (by decide)

/-! ## The flattening normal form -/

/-- The atoms of a command: its non-`skip`, non-`seq` subterms, left to right. -/
def atoms : Command → List Command
  | Command.skip => []
  | Command.seq a b => atoms a ++ atoms b
  | m => [m]

/-- The right-nested sequence of a list of atoms, closed by `skip`. -/
def ofAtoms : List Command → Command
  | [] => Command.skip
  | a :: as => Command.seq a (ofAtoms as)

theorem eval_ofAtoms_append (l1 l2 : List Command) :
    ∀ s t, Eval (ofAtoms (l1 ++ l2)) s t ↔
      ∃ u, Eval (ofAtoms l1) s u ∧ Eval (ofAtoms l2) u t := by
  induction l1 with
  | nil =>
      intro s t
      constructor
      · intro h
        exact ⟨s, Eval.skip s, h⟩
      · rintro ⟨u, hu, h⟩
        cases hu
        exact h
  | cons a as ih =>
      intro s t
      constructor
      · intro h
        obtain ⟨v, ha, hrest⟩ := (eval_seq_iff a (ofAtoms (as ++ l2)) s t).mp h
        obtain ⟨u, h1, h2⟩ := (ih v t).mp hrest
        exact ⟨u, Eval.seq ha h1, h2⟩
      · rintro ⟨u, hu, h2⟩
        obtain ⟨v, ha, hrest⟩ := (eval_seq_iff a (ofAtoms as) s u).mp hu
        exact Eval.seq ha ((ih v t).mpr ⟨u, hrest, h2⟩)

/-- Every command derives exactly what the sequence of its atoms derives, on
    every input state. -/
theorem eval_iff_ofAtoms_atoms (m : Command) :
    ∀ s t, Eval m s t ↔ Eval (ofAtoms (atoms m)) s t := by
  induction m
  case skip => exact fun _ _ => Iff.rfl
  case seq a b iha ihb =>
      intro s t
      show _ ↔ Eval (ofAtoms (atoms a ++ atoms b)) s t
      rw [eval_ofAtoms_append, eval_seq_iff]
      exact ⟨fun ⟨u, h1, h2⟩ => ⟨u, (iha s u).mp h1, (ihb u t).mp h2⟩,
             fun ⟨u, h1, h2⟩ => ⟨u, (iha s u).mpr h1, (ihb u t).mpr h2⟩⟩
  all_goals exact fun s t => (eval_seq_skip_iff (s := s) (t := t)).symm

/-- The flattening normal form: a command agrees with the sequence of its
    atoms. Together with `cmdAgree_delete_delete` and the congruences, two
    kernel commands whose atom lists differ by reordering adjacent deletions
    agree. -/
theorem cmdAgree_ofAtoms_atoms (m : Command) : CmdAgree m (ofAtoms (atoms m)) :=
  fun s _ t => eval_iff_ofAtoms_atoms m s t

theorem cmdEquiv_ofAtoms_atoms (m : Command) : CmdEquiv m (ofAtoms (atoms m)) :=
  cmdEquiv_of_cmdAgree (cmdAgree_ofAtoms_atoms m)

end CodeCalculus
