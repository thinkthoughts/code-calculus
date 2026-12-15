import CodeCalculus.CommandEquivalence
import CodeCalculus.Reachability
import CodeCalculus.SplitHadamard
import CodeCalculus.ConstructorRank
import CodeCalculus.SplitCommand

namespace CodeCalculus

/-!
# Congruence, derivability, and completeness of the command laws

`spec/OPERATIONAL_SEMANTICS.md` §4.69. This module continues
`CommandEquivalence.lean`.

What is here:

* **Congruence on the left.** Kernel evaluation respects `≡` on well-formed
  states (`kernelCmd_eval_respects`): the canonical mint reads `used` as a
  set, and span membership reads the namespace and the rows as sets. Hence
  `CmdEquiv` is a congruence for `seq` on both sides of kernel commands
  (`cmdEquiv_seq_left`, `cmdEquiv_seq`).
* **The derivation system.** `LawDerivable` closes the mechanized laws (skip
  identity, associativity, deletion commutation, the failure law) under
  equivalence and congruence. It is sound for `CmdEquiv`
  (`cmdEquiv_of_lawDerivable`), and every derivable pair is either a pair of
  never-defined commands or agrees and has the same sequence of additions
  (`lawInvariant_of_lawDerivable`).
* **A missing law, so completeness is refuted.** Two opposite-sector
  additions whose minted rows a later context is forced to retire commute
  (`cmdAgree_retiredSwap`), but the derivation system cannot show it
  (`not_lawDerivable_retiredSwap`), so the laws are not complete for
  `CmdEquiv` on the kernel fragment (`lawDerivable_not_complete`). The
  instance is a case of the semantic schema `cmdAgree_retiredSwap_schema`;
  retirement after the context reads the rows does not suffice
  (`not_cmdEquiv_lateSwap`).
* **Sub-fragments where the laws are complete and `CmdEquiv` is decidable.**
  On deletion-only commands the normal form is the set of deleted
  identifiers, or failure when an identifier repeats
  (`cmdEquiv_deleteOnly_iff`, `deleteOnlyEquivB_iff`,
  `lawDerivable_of_cmdEquiv_deleteOnly`). On addition-only commands the
  normal form is the list of additions itself, or failure
  (`atoms_eq_of_cmdEquiv_addOnly`, `addOnlyEquivB_iff`,
  `lawDerivable_of_cmdEquiv_addOnly`).

What is not here: a decision procedure for `CmdEquiv` on the whole kernel
fragment, and an axiomatization that is complete for it.
-/

/-! ## Membership in the observed lists -/

theorem rows_contains_iff (l : List Row) (r : Row) : l.contains r = true ↔ r ∈ l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.contains_cons, Bool.or_eq_true, ih, List.mem_cons, row_beq_iff]

theorem codeStateEquiv_Q_mem {a b : CodeState} (h : a ≡ b) (q : Nat) : q ∈ a.Q ↔ q ∈ b.Q := by
  have := h.1 q
  rw [List.contains_iff_mem, List.contains_iff_mem] at this
  exact this

theorem codeStateEquiv_rows_mem {a b : CodeState} (h : a ≡ b) (r : Row) :
    r ∈ a.rows ↔ r ∈ b.rows := by
  have := h.2.1 r
  rw [rows_contains_iff, rows_contains_iff] at this
  exact this

theorem codeStateEquiv_used_mem {a b : CodeState} (h : a ≡ b) (x : Nat) :
    x ∈ a.used ↔ x ∈ b.used := by
  have := h.2.2 x
  rw [List.contains_iff_mem, List.contains_iff_mem] at this
  exact this

theorem codeStateEquiv_of_mem {a b : CodeState} (hQ : ∀ q, q ∈ a.Q ↔ q ∈ b.Q)
    (hR : ∀ r, r ∈ a.rows ↔ r ∈ b.rows) (hU : ∀ x, x ∈ a.used ↔ x ∈ b.used) : a ≡ b :=
  ⟨fun q => by rw [List.contains_iff_mem, List.contains_iff_mem]; exact hQ q,
   fun r => by rw [rows_contains_iff, rows_contains_iff]; exact hR r,
   fun x => by rw [List.contains_iff_mem, List.contains_iff_mem]; exact hU x⟩

/-! ## The canonical mint reads `used` as a set -/

theorem canonicalMint_congr {a b : List Nat} (h : ∀ x, x ∈ a ↔ x ∈ b) :
    canonicalMint a = canonicalMint b := by
  rcases Nat.lt_trichotomy (canonicalMint a) (canonicalMint b) with hlt | heq | hgt
  · exfalso
    have hb := List.contains_iff_mem.mp (canonicalMint_least b _ hlt)
    exact canonicalMint_fresh a (List.contains_iff_mem.mpr ((h _).mpr hb))
  · exact heq
  · exfalso
    have ha := List.contains_iff_mem.mp (canonicalMint_least a _ hgt)
    exact canonicalMint_fresh b (List.contains_iff_mem.mpr ((h _).mp ha))

/-! ## Span membership, qubit by qubit -/

/-- The parity at qubit `q` of the combination of `rows` with coefficients
    `c`; it follows the recursion of `combineRows`. -/
def comboAt : List Row → List Bool → Nat → Bool
  | [], _, _ => false
  | r :: rs, true :: cs, q => (r.support.contains q != comboAt rs cs q)
  | _ :: rs, false :: cs, q => comboAt rs cs q
  | _ :: _, [], _ => false

theorem xorVec_map_map_nat (f g : Nat → Bool) : ∀ L : List Nat,
    xorVec (L.map f) (L.map g) = L.map (fun q => f q != g q)
  | [] => rfl
  | q :: L => by
      show (f q != g q) :: xorVec (L.map f) (L.map g) = _
      rw [xorVec_map_map_nat f g L]
      rfl

/-- A combination of row vectors is the qubitwise parity. -/
theorem combineRows_rowVector_eq_map (Q : List Nat) :
    ∀ (rows : List Row) (c : List Bool),
      combineRows Q.length (rows.map (rowVector Q)) c = Q.map (comboAt rows c)
  | [], c => by
      show List.replicate Q.length false = Q.map (fun _ => false)
      rw [map_const_false]
  | r :: rs, [] => by
      show List.replicate Q.length false = Q.map (fun _ => false)
      rw [map_const_false]
  | r :: rs, true :: cs => by
      show xorVec (rowVector Q r) (combineRows Q.length (rs.map (rowVector Q)) cs) = _
      rw [combineRows_rowVector_eq_map Q rs cs]
      exact xorVec_map_map_nat _ _ Q
  | r :: rs, false :: cs => combineRows_rowVector_eq_map Q rs cs

theorem inSpanRows_rowVector_iff_comboAt (Q : List Nat) (rows : List Row) (x : Row) :
    inSpanRows Q rows (rowVector Q x) ↔
      ∃ c : List Bool, c.length = rows.length ∧
        ∀ q ∈ Q, comboAt rows c q = x.support.contains q := by
  unfold inSpanRows
  constructor
  · rintro ⟨c, hc, heq⟩
    rw [combineRows_rowVector_eq_map] at heq
    exact ⟨c, hc, List.map_inj_left.mp heq⟩
  · rintro ⟨c, hc, heq⟩
    refine ⟨c, hc, ?_⟩
    rw [combineRows_rowVector_eq_map]
    exact List.map_inj_left.mpr heq

/-- Span membership of a row vector survives restricting the namespace. -/
theorem inSpanRows_rowVector_of_subset {Q Q' : List Nat} {rows : List Row} {x : Row}
    (hQ : ∀ q ∈ Q', q ∈ Q) (h : inSpanRows Q rows (rowVector Q x)) :
    inSpanRows Q' rows (rowVector Q' x) := by
  obtain ⟨c, hc, heq⟩ := (inSpanRows_rowVector_iff_comboAt Q rows x).mp h
  exact (inSpanRows_rowVector_iff_comboAt Q' rows x).mpr ⟨c, hc, fun q hq => heq q (hQ q hq)⟩

theorem inSpanRows_zero_vec (Q : List Nat) (rows : List Row) :
    inSpanRows Q rows (List.replicate Q.length false) := by
  refine ⟨List.replicate rows.length false, by simp, ?_⟩
  rw [show List.replicate rows.length false =
      List.replicate (rows.map (rowVector Q)).length false by rw [List.length_map],
    combineRows_zero_coeffs]

/-- Span membership is monotone in the set of rows. -/
theorem inSpanRows_mono_mem (Q : List Nat) {rows rows' : List Row}
    (h : ∀ r ∈ rows, r ∈ rows') : ∀ v, inSpanRows Q rows v → inSpanRows Q rows' v := by
  induction rows with
  | nil =>
    rintro v ⟨c, _, heq⟩
    rw [← heq]
    exact inSpanRows_zero_vec Q rows'
  | cons r rs ih =>
    rintro v ⟨c, hc, heq⟩
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem r hx))
    cases c with
    | nil => cases hc
    | cons b cs =>
      have hcs : cs.length = rs.length := by simpa using hc
      cases b with
      | false => exact ih' v ⟨cs, hcs, heq⟩
      | true =>
        rw [← heq]
        exact inSpanRows_xor Q rows' (inSpanRows_of_mem Q (h r (List.mem_cons_self)))
          (ih' _ ⟨cs, hcs, rfl⟩)

theorem comboAt_eq_false_of_fresh {q : Nat} :
    ∀ (rows : List Row) (c : List Bool), (∀ r ∈ rows, q ∉ r.support) → comboAt rows c q = false
  | [], _, _ => rfl
  | r :: rs, [], _ => rfl
  | r :: rs, true :: cs, h => by
      show (r.support.contains q != comboAt rs cs q) = false
      rw [comboAt_eq_false_of_fresh rs cs (fun x hx => h x (List.mem_cons_of_mem r hx))]
      have : r.support.contains q = false := by
        cases hc : r.support.contains q with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp hc) (h r List.mem_cons_self)
      rw [this]
      rfl
  | r :: rs, false :: cs, h =>
      comboAt_eq_false_of_fresh rs cs (fun x hx => h x (List.mem_cons_of_mem r hx))

/-- A row touching a qubit that no other row touches is outside their span. -/
theorem not_inSpanRows_of_fresh {Q : List Nat} {rows : List Row} {x : Row} {q : Nat}
    (hq : q ∈ Q) (hx : q ∈ x.support) (hrows : ∀ r ∈ rows, q ∉ r.support) :
    ¬ inSpanRows Q rows (rowVector Q x) := by
  intro h
  obtain ⟨c, _, heq⟩ := (inSpanRows_rowVector_iff_comboAt Q rows x).mp h
  have h1 := heq q hq
  rw [comboAt_eq_false_of_fresh rows c hrows, List.contains_iff_mem.mpr hx] at h1
  cases h1

/-! ## Kernel evaluation respects `≡` -/

theorem sectorRows_mem_of_equiv {u u' : CodeState} (he : u ≡ u') (σ : Sector) :
    ∀ r ∈ sectorRows u' σ, r ∈ sectorRows u σ := by
  intro r hr
  obtain ⟨hm, hs⟩ := List.mem_filter.mp hr
  exact List.mem_filter.mpr ⟨(codeStateEquiv_rows_mem he r).mpr hm, hs⟩

theorem eval_delete_respects {u u' t : CodeState} {r : Nat} (hwf' : EncodingWellFormed u')
    (he : u ≡ u') (h : Eval (Command.delete r) u t) :
    ∃ t', Eval (Command.delete r) u' t' ∧ (t ≡ t') := by
  cases h with
  | delete hd _ heq =>
    obtain ⟨row, hmem, hid⟩ := hd
    refine ⟨deleteState u' r, (eval_delete_iff_of_wf hwf').mpr
      ⟨⟨row, (codeStateEquiv_rows_mem he row).mp hmem, hid⟩, rfl⟩, ?_⟩
    subst heq
    refine codeStateEquiv_of_mem (fun q => codeStateEquiv_Q_mem he q) (fun x => ?_)
      (fun x => codeStateEquiv_used_mem he x)
    show x ∈ u.rows.filter _ ↔ x ∈ u'.rows.filter _
    rw [List.mem_filter, List.mem_filter, codeStateEquiv_rows_mem he]

theorem eval_add_respects {u u' t : CodeState} {σ : Sector} {S : List Nat}
    (he : u ≡ u') (h : Eval (Command.addStab σ S) u t) :
    ∃ t', Eval (Command.addStab σ S) u' t' ∧ (t ≡ t') := by
  cases h with
  | add hsub hnd hsrt hcomm hspan heq hcap =>
    have hm : canonicalMint u'.used = canonicalMint u.used :=
      (canonicalMint_congr (codeStateEquiv_used_mem he)).symm
    refine ⟨addState u' σ S, Eval.add (fun q hq => (codeStateEquiv_Q_mem he q).mp (hsub q hq))
      hnd hsrt (fun row hrow hs => hcomm row ((codeStateEquiv_rows_mem he row).mpr hrow) hs)
      ?_ rfl (by rw [hm]; exact hcap), ?_⟩
    · intro hin
      apply hspan
      rw [hm] at hin
      have h1 := inSpanRows_mono_mem u'.Q (sectorRows_mem_of_equiv he σ) _ hin
      exact inSpanRows_rowVector_of_subset (fun q hq => (codeStateEquiv_Q_mem he q).mp hq) h1
    · subst heq
      refine codeStateEquiv_of_mem (fun q => codeStateEquiv_Q_mem he q) (fun x => ?_) (fun x => ?_)
      · show x ∈ u.rows ++ [⟨canonicalMint u.used, σ, S⟩] ↔
          x ∈ u'.rows ++ [⟨canonicalMint u'.used, σ, S⟩]
        rw [hm, List.mem_append, List.mem_append, codeStateEquiv_rows_mem he]
      · show x ∈ u.used ++ [canonicalMint u.used] ↔ x ∈ u'.used ++ [canonicalMint u'.used]
        rw [hm, List.mem_append, List.mem_append, codeStateEquiv_used_mem he]

/-- Kernel evaluation respects `≡` on well-formed states: an `≡`-equal input
    evaluates, to an `≡`-equal result. -/
theorem kernelCmd_eval_respects {b : Command} (hb : KernelCmd b) :
    ∀ {u u' t : CodeState}, EncodingWellFormed u → EncodingWellFormed u' → (u ≡ u') →
      Eval b u t → ∃ t', Eval b u' t' ∧ (t ≡ t') := by
  induction hb with
  | skip =>
    intro u u' t _ _ he h
    cases h
    exact ⟨u', Eval.skip u', he⟩
  | delete r =>
    intro u u' t _ hwf' he h
    exact eval_delete_respects hwf' he h
  | addStab σ S =>
    intro u u' t _ _ he h
    exact eval_add_respects he h
  | seq ha hb iha ihb =>
    intro u u' t hwf hwf' he h
    obtain ⟨v, h1, h2⟩ := (eval_seq_iff _ _ u t).mp h
    obtain ⟨v', h1', he1⟩ := iha hwf hwf' he h1
    obtain ⟨t', h2', he2⟩ := ihb (kernelCmd_preserves_wf ha h1 hwf)
      (kernelCmd_preserves_wf ha h1' hwf') he1 h2
    exact ⟨t', Eval.seq h1' h2', he2⟩

/-- `CmdEquiv` is a congruence for `seq` on the left factor, among kernel
    commands. -/
theorem cmdEquiv_seq_left {a a' b : Command} (ha : KernelCmd a) (ha' : KernelCmd a')
    (hb : KernelCmd b) (h : CmdEquiv a a') :
    CmdEquiv (Command.seq a b) (Command.seq a' b) := by
  intro s hs
  have fwd : ∀ {x y : Command}, KernelCmd x → KernelCmd y → CmdEquiv x y →
      ∀ t, Eval (Command.seq x b) s t →
        ∃ t', Eval (Command.seq y b) s t' ∧ (t ≡ t') := by
    intro x y hx hy hxy t ht
    obtain ⟨u, h1, h2⟩ := (eval_seq_iff _ _ s t).mp ht
    obtain ⟨u', h1'⟩ := (hxy s hs).1.mp ⟨u, h1⟩
    have hu := (hxy s hs).2 u u' h1 h1'
    obtain ⟨t', h2', het⟩ := kernelCmd_eval_respects hb (kernelCmd_preserves_wf hx h1 hs)
      (kernelCmd_preserves_wf hy h1' hs) hu h2
    exact ⟨t', Eval.seq h1' h2', het⟩
  refine ⟨⟨fun ⟨t, ht⟩ => ?_, fun ⟨t, ht⟩ => ?_⟩, fun t1 t2 h1 h2 => ?_⟩
  · obtain ⟨t', ht', _⟩ := fwd ha ha' h t ht
    exact ⟨t', ht'⟩
  · obtain ⟨t', ht', _⟩ := fwd ha' ha (cmdEquiv_symm h) t ht
    exact ⟨t', ht'⟩
  · obtain ⟨t', ht', het⟩ := fwd ha ha' h t1 h1
    rw [eval_deterministic _ s t' t2 ht' h2] at het
    exact het

/-- `CmdEquiv` is a congruence for `seq` among kernel commands. -/
theorem cmdEquiv_seq {a a' b b' : Command} (ha : KernelCmd a) (ha' : KernelCmd a')
    (hb : KernelCmd b) (hab : CmdEquiv a a') (hbb : CmdEquiv b b') :
    CmdEquiv (Command.seq a b) (Command.seq a' b') :=
  cmdEquiv_trans (cmdEquiv_seq_left ha ha' hb hab) (cmdEquiv_seq_right ha' hbb)

/-! ## The derivation system -/

/-- An atom that is an addition. -/
def isAddAtom : Command → Bool
  | Command.addStab _ _ => true
  | _ => false

/-- The additions of a command, left to right. -/
def addAtoms (m : Command) : List Command := (atoms m).filter isAddAtom

/-- Equalities derivable from the mechanized laws: equivalence, congruence
    for `seq` (on the right of a kernel command), skip identity on both sides
    (`OBL-SKIP-IDENTITY`), associativity (§4.8), commutation of two deletions
    (§4.15), and the failure law (§4.66). -/
inductive LawDerivable : Command → Command → Prop where
  | refl (m : Command) : LawDerivable m m
  | symm {m1 m2 : Command} : LawDerivable m1 m2 → LawDerivable m2 m1
  | trans {m1 m2 m3 : Command} :
      LawDerivable m1 m2 → LawDerivable m2 m3 → LawDerivable m1 m3
  | seqLeft {a a' : Command} (b : Command) :
      LawDerivable a a' → LawDerivable (Command.seq a b) (Command.seq a' b)
  | seqRight {a b b' : Command} :
      KernelCmd a → LawDerivable b b' → LawDerivable (Command.seq a b) (Command.seq a b')
  | skipSeq (m : Command) : LawDerivable (Command.seq Command.skip m) m
  | seqSkip (m : Command) : LawDerivable (Command.seq m Command.skip) m
  | assoc (m1 m2 m3 : Command) :
      LawDerivable (Command.seq (Command.seq m1 m2) m3) (Command.seq m1 (Command.seq m2 m3))
  | deleteDelete (r1 r2 : Nat) :
      LawDerivable (Command.seq (Command.delete r1) (Command.delete r2))
        (Command.seq (Command.delete r2) (Command.delete r1))
  | failure {m1 m2 : Command} :
      NeverDefined m1 → NeverDefined m2 → LawDerivable m1 m2

theorem neverDefined_of_cmdAgree {m1 m2 : Command} (h : CmdAgree m1 m2)
    (h1 : NeverDefined m1) : NeverDefined m2 :=
  fun s hs t ht => h1 s hs t ((h s hs t).mpr ht)

theorem neverDefined_seq_left {a : Command} (b : Command) (h : NeverDefined a) :
    NeverDefined (Command.seq a b) := by
  intro s hs t ht
  obtain ⟨u, h1, _⟩ := (eval_seq_iff _ _ s t).mp ht
  exact h s hs u h1

theorem neverDefined_seq_right {a b : Command} (ha : KernelCmd a) (h : NeverDefined b) :
    NeverDefined (Command.seq a b) := by
  intro s hs t ht
  obtain ⟨u, h1, h2⟩ := (eval_seq_iff _ _ s t).mp ht
  exact h u (kernelCmd_preserves_wf ha h1 hs) t h2

/-- What every derivable pair satisfies: both commands never defined, or
    agreement together with the same sequence of additions. -/
def LawInvariant (m1 m2 : Command) : Prop :=
  (NeverDefined m1 ∧ NeverDefined m2) ∨ (CmdAgree m1 m2 ∧ addAtoms m1 = addAtoms m2)

theorem lawInvariant_of_lawDerivable {m1 m2 : Command} (h : LawDerivable m1 m2) :
    LawInvariant m1 m2 := by
  induction h with
  | refl m => exact Or.inr ⟨cmdAgree_refl m, rfl⟩
  | symm _ ih =>
    rcases ih with ⟨h1, h2⟩ | ⟨h, ha⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨cmdAgree_symm h, ha.symm⟩
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨h1, h2⟩ | ⟨h12, ha12⟩ <;> rcases ih2 with ⟨h2', h3⟩ | ⟨h23, ha23⟩
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inl ⟨h1, neverDefined_of_cmdAgree h23 h2⟩
    · exact Or.inl ⟨neverDefined_of_cmdAgree (cmdAgree_symm h12) h2', h3⟩
    · exact Or.inr ⟨cmdAgree_trans h12 h23, ha12.trans ha23⟩
  | seqLeft b _ ih =>
    rcases ih with ⟨h1, h2⟩ | ⟨h, ha⟩
    · exact Or.inl ⟨neverDefined_seq_left b h1, neverDefined_seq_left b h2⟩
    · refine Or.inr ⟨cmdAgree_seq_left b h, ?_⟩
      show (atoms _ ++ atoms b).filter isAddAtom = (atoms _ ++ atoms b).filter isAddAtom
      rw [List.filter_append, List.filter_append]
      exact congrArg (· ++ _) ha
  | seqRight hk _ ih =>
    rcases ih with ⟨h1, h2⟩ | ⟨h, ha⟩
    · exact Or.inl ⟨neverDefined_seq_right hk h1, neverDefined_seq_right hk h2⟩
    · refine Or.inr ⟨cmdAgree_seq_right hk h, ?_⟩
      show (atoms _ ++ atoms _).filter isAddAtom = (atoms _ ++ atoms _).filter isAddAtom
      rw [List.filter_append, List.filter_append]
      exact congrArg (_ ++ ·) ha
  | skipSeq m => exact Or.inr ⟨cmdAgree_skip_seq m, rfl⟩
  | seqSkip m =>
    refine Or.inr ⟨cmdAgree_seq_skip m, ?_⟩
    show (atoms m ++ []).filter isAddAtom = _
    rw [List.append_nil]
    rfl
  | assoc m1 m2 m3 =>
    refine Or.inr ⟨cmdAgree_seq_assoc m1 m2 m3, ?_⟩
    show ((atoms m1 ++ atoms m2) ++ atoms m3).filter isAddAtom =
      (atoms m1 ++ (atoms m2 ++ atoms m3)).filter isAddAtom
    rw [List.append_assoc]
  | deleteDelete r1 r2 => exact Or.inr ⟨cmdAgree_delete_delete r1 r2, rfl⟩
  | failure h1 h2 => exact Or.inl ⟨h1, h2⟩

theorem cmdEquiv_of_lawInvariant {m1 m2 : Command} (h : LawInvariant m1 m2) :
    CmdEquiv m1 m2 := by
  rcases h with ⟨h1, h2⟩ | ⟨h, _⟩
  · exact cmdEquiv_of_neverDefined h1 h2
  · exact cmdEquiv_of_cmdAgree h

/-- Soundness of the derivation system for `CmdEquiv`. -/
theorem cmdEquiv_of_lawDerivable {m1 m2 : Command} (h : LawDerivable m1 m2) :
    CmdEquiv m1 m2 :=
  cmdEquiv_of_lawInvariant (lawInvariant_of_lawDerivable h)

/-! ## The flattening normal form is derivable -/

theorem kernelCmd_ofAtoms : ∀ {l : List Command}, (∀ a ∈ l, KernelCmd a) → KernelCmd (ofAtoms l)
  | [], _ => KernelCmd.skip
  | a :: _, h => KernelCmd.seq (h a List.mem_cons_self)
      (kernelCmd_ofAtoms (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem kernelCmd_of_mem_atoms {m : Command} (hk : KernelCmd m) : ∀ a ∈ atoms m, KernelCmd a := by
  induction hk with
  | skip => intro a ha; cases ha
  | delete r =>
    intro a ha
    rw [show atoms (Command.delete r) = [Command.delete r] from rfl, List.mem_singleton] at ha
    exact ha ▸ KernelCmd.delete r
  | addStab σ S =>
    intro a ha
    rw [show atoms (Command.addStab σ S) = [Command.addStab σ S] from rfl,
      List.mem_singleton] at ha
    exact ha ▸ KernelCmd.addStab σ S
  | seq _ _ iha ihb =>
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact iha a h
    · exact ihb a h

theorem lawDerivable_ofAtoms_append (l2 : List Command) :
    ∀ {l1 : List Command}, (∀ a ∈ l1, KernelCmd a) →
      LawDerivable (Command.seq (ofAtoms l1) (ofAtoms l2)) (ofAtoms (l1 ++ l2))
  | [], _ => LawDerivable.skipSeq _
  | a :: as, h =>
      LawDerivable.trans (LawDerivable.assoc a (ofAtoms as) (ofAtoms l2))
        (LawDerivable.seqRight (h a List.mem_cons_self)
          (lawDerivable_ofAtoms_append l2 (fun x hx => h x (List.mem_cons_of_mem a hx))))

/-- Every kernel command is derivably equal to the sequence of its atoms. -/
theorem lawDerivable_ofAtoms_atoms {m : Command} (hk : KernelCmd m) :
    LawDerivable m (ofAtoms (atoms m)) := by
  induction hk with
  | skip => exact LawDerivable.refl _
  | delete r => exact LawDerivable.symm (LawDerivable.seqSkip _)
  | addStab σ S => exact LawDerivable.symm (LawDerivable.seqSkip _)
  | @seq a b ha hb iha ihb =>
    show LawDerivable _ (ofAtoms (atoms a ++ atoms b))
    exact LawDerivable.trans (LawDerivable.seqLeft b iha)
      (LawDerivable.trans
        (LawDerivable.seqRight (kernelCmd_ofAtoms (kernelCmd_of_mem_atoms ha)) ihb)
        (lawDerivable_ofAtoms_append _ (kernelCmd_of_mem_atoms ha)))

/-- Two kernel commands with the same atoms are derivably equal. -/
theorem lawDerivable_of_atoms_eq {m1 m2 : Command} (h1 : KernelCmd m1) (h2 : KernelCmd m2)
    (h : atoms m1 = atoms m2) : LawDerivable m1 m2 :=
  LawDerivable.trans (lawDerivable_ofAtoms_atoms h1)
    (h ▸ LawDerivable.symm (lawDerivable_ofAtoms_atoms h2))

/-! ## A missing law: retired opposite-sector additions commute

Two additions in opposite sectors commute when the rows they mint are both
retired before anything reads them, and the context forces that
retirement. Here the context deletes identifiers `0` and `1` and then adds
`Z [0]` and `X [1]`; the later additions anticommute with `X [0]` and
`Z [1]`, so evaluation succeeds only when the two deletions removed exactly
the two minted rows, that is, when the two mints were `0` and `1`. Both
orders then reach the same state. -/

/-- Retire identifiers `0` and `1`, then run `T`. -/
def retireThen (T : Command) : Command :=
  Command.seq (Command.delete 0) (Command.seq (Command.delete 1) T)

/-- The forcing context. -/
def retiredTail : Command :=
  retireThen (Command.seq (Command.addStab Sector.Z [0]) (Command.addStab Sector.X [1]))

/-- `addStab X [0]; addStab Z [1]; retiredTail`. -/
def retiredSwapLeft : Command :=
  Command.seq (Command.addStab Sector.X [0])
    (Command.seq (Command.addStab Sector.Z [1]) retiredTail)

/-- `addStab Z [1]; addStab X [0]; retiredTail`. -/
def retiredSwapRight : Command :=
  Command.seq (Command.addStab Sector.Z [1])
    (Command.seq (Command.addStab Sector.X [0]) retiredTail)

/-- The context forces retirement: a row `X [0]` or `Z [1]` present before it
    must carry identifier `0` or `1`. -/
theorem retiredTail_forces {w t : CodeState} (i : Nat) (h : Eval retiredTail w t)
    (hi : (⟨i, Sector.X, [0]⟩ : Row) ∈ w.rows ∨ (⟨i, Sector.Z, [1]⟩ : Row) ∈ w.rows) :
    i = 0 ∨ i = 1 := by
  cases Nat.decEq i 0 with
  | isTrue h0 => exact Or.inl h0
  | isFalse h0 =>
  cases Nat.decEq i 1 with
  | isTrue h1 => exact Or.inr h1
  | isFalse h1 =>
  exfalso
  obtain ⟨w1, hd0, h'⟩ := (eval_seq_iff _ _ w t).mp h
  obtain ⟨w2, hd1, h''⟩ := (eval_seq_iff _ _ w1 t).mp h'
  obtain ⟨w3, hz, hx⟩ := (eval_seq_iff _ _ w2 t).mp h''
  cases hd0 with
  | delete _ _ e1 =>
  cases hd1 with
  | delete _ _ e2 =>
  subst e1 e2
  have hmem : ∀ row : Row, row.id = i → row ∈ w.rows →
      row ∈ (deleteState (deleteState w 0) 1).rows := by
    intro row hid hrow
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hrow, ?_⟩, ?_⟩
    · exact decide_eq_true (by rw [hid]; exact h0)
    · exact decide_eq_true (by rw [hid]; exact h1)
  cases hz with
  | add _ _ _ hcz _ ez _ =>
  rcases hi with hX | hZ
  · have := hcz ⟨i, Sector.X, [0]⟩ (hmem _ rfl hX) rfl
    exact absurd (show supportIntersectionSize [0] [0] % 2 = 0 from this) (by decide)
  · subst ez
    cases hx with
    | add _ _ _ hcx _ _ _ =>
    have := hcx ⟨i, Sector.Z, [1]⟩ (List.mem_append_left _ (hmem _ rfl hZ)) rfl
    exact absurd (show supportIntersectionSize [1] [1] % 2 = 0 from this) (by decide)

theorem retireThen_transfer {T : Command} {u v t : CodeState} (hwf : EncodingWellFormed v)
    (hd0 : DisplayedGenerator 0 v) (hd1 : DisplayedGenerator 1 (deleteState v 0))
    (heq : deleteState (deleteState v 0) 1 = deleteState (deleteState u 0) 1)
    (h : Eval (retireThen T) u t) : Eval (retireThen T) v t := by
  obtain ⟨w1, e0, h'⟩ := (eval_seq_iff _ _ u t).mp h
  obtain ⟨w2, e1, hrest⟩ := (eval_seq_iff _ _ w1 t).mp h'
  cases e0 with
  | delete _ _ e0 =>
  cases e1 with
  | delete _ _ e1 =>
  subst e0 e1
  refine Eval.seq ((eval_delete_iff_of_wf hwf).mpr ⟨hd0, rfl⟩)
    (Eval.seq ((eval_delete_iff_of_wf (wf_deleteState v 0 hwf)).mpr ⟨hd1, rfl⟩) ?_)
  rw [heq]
  exact hrest

/-- One direction of the swap, for either orientation of the two additions and
    any continuation `T` after the retirement. -/
theorem retiredSwap_fwd {σ τ : Sector} {A B : List Nat} {T : Command}
    (hτ : τ = oppositeSector σ)
    (hAB : supportIntersectionSize A B % 2 = 0)
    (hforce : ∀ {w t' : CodeState} (i : Nat), Eval (retireThen T) w t' →
      ((⟨i, σ, A⟩ : Row) ∈ w.rows ∨ (⟨i, τ, B⟩ : Row) ∈ w.rows) → i = 0 ∨ i = 1)
    {s t : CodeState} (hwf : EncodingWellFormed s)
    (h : Eval (Command.seq (Command.addStab σ A)
      (Command.seq (Command.addStab τ B) (retireThen T))) s t) :
    Eval (Command.seq (Command.addStab τ B)
      (Command.seq (Command.addStab σ A) (retireThen T))) s t := by
  have hne : σ ≠ τ := by rw [hτ]; cases σ <;> decide
  obtain ⟨u1, h1, hr⟩ := (eval_seq_iff _ _ s t).mp h
  obtain ⟨u2, h2, h3⟩ := (eval_seq_iff _ _ u1 t).mp hr
  cases h1 with
  | add hsub1 hnd1 hsrt1 hcomm1 hspan1 e1 hcap1 =>
  subst e1
  cases h2 with
  | add hsub2 hnd2 hsrt2 hcomm2 hspan2 e2 hcap2 =>
  subst e2
  -- the two mints
  obtain ⟨a, hA⟩ : ∃ a, canonicalMint s.used = a := ⟨_, rfl⟩
  obtain ⟨b, hB⟩ : ∃ b, canonicalMint (s.used ++ [canonicalMint s.used]) = b := ⟨_, rfl⟩
  have hrowsU : (addState (addState s σ A) τ B).rows = s.rows ++ [⟨a, σ, A⟩] ++ [⟨b, τ, B⟩] := by
    show s.rows ++ [⟨canonicalMint s.used, σ, A⟩] ++
      [⟨canonicalMint (s.used ++ [canonicalMint s.used]), τ, B⟩] = _
    rw [hB, hA]
  have hrowsV : (addState (addState s τ B) σ A).rows = s.rows ++ [⟨a, τ, B⟩] ++ [⟨b, σ, A⟩] := by
    show s.rows ++ [⟨canonicalMint s.used, τ, B⟩] ++
      [⟨canonicalMint (s.used ++ [canonicalMint s.used]), σ, A⟩] = _
    rw [hB, hA]
  have ha := hforce a h3 (Or.inl (by rw [hrowsU]; simp))
  have hb := hforce b h3 (Or.inr (by rw [hrowsU]; simp))
  have hab : a ≠ b := by
    rw [← hA, ← hB]
    intro heq
    apply canonicalMint_fresh (s.used ++ [canonicalMint s.used])
    rw [← heq]
    exact List.contains_iff_mem.mpr (List.mem_append_right _ (List.mem_singleton_self _))
  have hcases : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab
  -- the reordered additions
  have hv1 : Eval (Command.addStab τ B) s (addState s τ B) := by
    refine Eval.add hsub2 hnd2 hsrt2 (fun row hrow hs => hcomm2 row
      (List.mem_append_left _ hrow) hs) ?_ rfl hcap1
    rw [← sectorRows_addState_other s σ τ A hne]
    exact hspan2
  have hv2 : Eval (Command.addStab σ A) (addState s τ B) (addState (addState s τ B) σ A) := by
    refine Eval.add hsub1 hnd1 hsrt1 ?_ ?_ rfl hcap2
    · intro row hrow hs
      rcases List.mem_append.mp hrow with hrow | hrow
      · exact hcomm1 row hrow hs
      · rw [List.mem_singleton.mp hrow]
        exact hAB
    · rw [sectorRows_addState_other s τ σ B (Ne.symm hne)]
      exact hspan1
  have hwf2 : EncodingWellFormed (addState (addState s τ B) σ A) :=
    kernelCmd_preserves_wf (KernelCmd.seq (KernelCmd.addStab τ B) (KernelCmd.addStab σ A))
      (Eval.seq hv1 hv2) hwf
  have hdisp : ∀ i, i = 0 ∨ i = 1 → DisplayedGenerator i (addState (addState s τ B) σ A) := by
    intro i hi
    show ∃ row, row ∈ (addState (addState s τ B) σ A).rows ∧ row.id = i
    rw [hrowsV]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hi with rfl | rfl
    · exact ⟨⟨0, τ, B⟩, by simp, rfl⟩
    · exact ⟨⟨1, σ, A⟩, by simp, rfl⟩
    · exact ⟨⟨0, σ, A⟩, by simp, rfl⟩
    · exact ⟨⟨1, τ, B⟩, by simp, rfl⟩
  refine Eval.seq hv1 (Eval.seq hv2 (retireThen_transfer hwf2 (hdisp 0 (Or.inl rfl))
    (displayed_deleteState_iff.mpr ⟨hdisp 1 (Or.inr rfl), by decide⟩) ?_ h3))
  unfold deleteState
  rw [hrowsV, hrowsU]
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [List.filter_append, addState]

/-- The semantic retired-addition schema (opposite sectors, mechanized for the
    literals `0` and `1`): two opposite-sector additions with even overlap
    commute in front of `retireThen T` whenever, on every input, a row they
    could have minted that is present when the retirement starts carries
    identifier `0` or `1`. The side condition quantifies over all states, as
    the failure law's does. -/
theorem cmdAgree_retiredSwap_schema {σ τ : Sector} {A B : List Nat} {T : Command}
    (hτ : τ = oppositeSector σ)
    (hAB : supportIntersectionSize A B % 2 = 0) (hBA : supportIntersectionSize B A % 2 = 0)
    (hforce : ∀ {w t' : CodeState} (i : Nat), Eval (retireThen T) w t' →
      ((⟨i, σ, A⟩ : Row) ∈ w.rows ∨ (⟨i, τ, B⟩ : Row) ∈ w.rows) → i = 0 ∨ i = 1) :
    CmdAgree
      (Command.seq (Command.addStab σ A) (Command.seq (Command.addStab τ B) (retireThen T)))
      (Command.seq (Command.addStab τ B) (Command.seq (Command.addStab σ A) (retireThen T))) := by
  have hσ : σ = oppositeSector τ := by rw [hτ, oppositeSector_involutive]
  intro s hs t
  exact ⟨retiredSwap_fwd hτ hAB hforce hs,
    retiredSwap_fwd hσ hBA (fun i h hi => hforce i h hi.symm) hs⟩

/-- The missing law: the two orders agree on every well-formed state. -/
theorem cmdAgree_retiredSwap : CmdAgree retiredSwapLeft retiredSwapRight :=
  cmdAgree_retiredSwap_schema (σ := Sector.X) (τ := Sector.Z)
    (T := Command.seq (Command.addStab Sector.Z [0]) (Command.addStab Sector.X [1]))
    rfl (by decide) (by decide) (fun i h hi => retiredTail_forces i h hi)

theorem cmdEquiv_retiredSwap : CmdEquiv retiredSwapLeft retiredSwapRight :=
  cmdEquiv_of_cmdAgree cmdAgree_retiredSwap

theorem kernelCmd_retiredTail : KernelCmd retiredTail :=
  KernelCmd.seq (KernelCmd.delete 0) (KernelCmd.seq (KernelCmd.delete 1)
    (KernelCmd.seq (KernelCmd.addStab _ _) (KernelCmd.addStab _ _)))

theorem kernelCmd_retiredSwapLeft : KernelCmd retiredSwapLeft :=
  KernelCmd.seq (KernelCmd.addStab _ _) (KernelCmd.seq (KernelCmd.addStab _ _) kernelCmd_retiredTail)

theorem kernelCmd_retiredSwapRight : KernelCmd retiredSwapRight :=
  KernelCmd.seq (KernelCmd.addStab _ _) (KernelCmd.seq (KernelCmd.addStab _ _) kernelCmd_retiredTail)

/-- The missing law is not vacuous: both sides evaluate on the empty
    two-qubit state. -/
theorem retiredSwapLeft_defined : ∃ t, Eval retiredSwapLeft equivProbeTwo t :=
  ⟨_, Eval.seq
    (Eval.add (by decide) (by decide) (by decide) (by decide)
      (not_inSpanRows_of_bool (by decide)) rfl (by decide))
    (Eval.seq
      (Eval.add (by decide) (by decide) (by decide) (by decide)
        (not_inSpanRows_of_bool (by decide)) rfl (by decide))
      (Eval.seq (Eval.delete (by decide) (independentGenerator_of_bool (by decide)) rfl)
        (Eval.seq (Eval.delete (by decide) (independentGenerator_of_bool (by decide)) rfl)
          (Eval.seq
            (Eval.add (by decide) (by decide) (by decide) (by decide)
              (not_inSpanRows_of_bool (by decide)) rfl (by decide))
            (Eval.add (by decide) (by decide) (by decide) (by decide)
              (not_inSpanRows_of_bool (by decide)) rfl (by decide))))))⟩

theorem not_neverDefined_retiredSwapLeft : ¬ NeverDefined retiredSwapLeft := by
  intro h
  obtain ⟨t, ht⟩ := retiredSwapLeft_defined
  exact h equivProbeTwo equivProbeTwo_wf t ht

theorem addAtoms_retiredSwap_ne : addAtoms retiredSwapLeft ≠ addAtoms retiredSwapRight := by
  have hl : addAtoms retiredSwapLeft = [Command.addStab Sector.X [0], Command.addStab Sector.Z [1],
      Command.addStab Sector.Z [0], Command.addStab Sector.X [1]] := rfl
  have hr : addAtoms retiredSwapRight = [Command.addStab Sector.Z [1], Command.addStab Sector.X [0],
      Command.addStab Sector.Z [0], Command.addStab Sector.X [1]] := rfl
  rw [hl, hr]
  intro h
  injection h with h
  injection h with h
  cases h

/-- The derivation system does not derive the missing law. -/
theorem not_lawDerivable_retiredSwap : ¬ LawDerivable retiredSwapLeft retiredSwapRight := by
  intro h
  rcases lawInvariant_of_lawDerivable h with ⟨hnd, _⟩ | ⟨_, ha⟩
  · exact not_neverDefined_retiredSwapLeft hnd
  · exact addAtoms_retiredSwap_ne ha

/-- Completeness of the mechanized laws for `CmdEquiv` on the kernel fragment
    is refuted: `retiredSwapLeft ≅ retiredSwapRight` holds and is not
    derivable. -/
theorem lawDerivable_not_complete :
    ¬ ∀ m1 m2 : Command, KernelCmd m1 → KernelCmd m2 → CmdEquiv m1 m2 → LawDerivable m1 m2 :=
  fun h => not_lawDerivable_retiredSwap
    (h _ _ kernelCmd_retiredSwapLeft kernelCmd_retiredSwapRight cmdEquiv_retiredSwap)

/-! ## The deletion-only fragment

Normal form: the set of deleted identifiers when no identifier repeats, and
failure otherwise. `CmdEquiv` is decidable, and the laws (deletion
commutation, the structural laws, and the failure law) are complete. -/

/-- Commands built from `skip`, `delete`, and `seq`. -/
inductive DeleteOnly : Command → Prop where
  | skip : DeleteOnly Command.skip
  | delete (r : Nat) : DeleteOnly (Command.delete r)
  | seq {a b : Command} : DeleteOnly a → DeleteOnly b → DeleteOnly (Command.seq a b)

/-- The identifiers a command deletes, left to right. -/
def deletedIds : Command → List Nat
  | Command.delete r => [r]
  | Command.seq a b => deletedIds a ++ deletedIds b
  | _ => []

theorem kernelCmd_of_deleteOnly {m : Command} (h : DeleteOnly m) : KernelCmd m := by
  induction h with
  | skip => exact KernelCmd.skip
  | delete r => exact KernelCmd.delete r
  | seq _ _ iha ihb => exact KernelCmd.seq iha ihb

theorem atoms_of_deleteOnly {m : Command} (h : DeleteOnly m) :
    atoms m = (deletedIds m).map Command.delete := by
  induction h with
  | skip => rfl
  | delete r => rfl
  | @seq a b _ _ iha ihb =>
    show atoms a ++ atoms b = (deletedIds a ++ deletedIds b).map Command.delete
    rw [iha, ihb, List.map_append]

theorem displayed_iff_mem_ids {s : CodeState} {r : Nat} :
    DisplayedGenerator r s ↔ r ∈ s.rows.map Row.id :=
  ⟨fun ⟨row, hm, hid⟩ => List.mem_map.mpr ⟨row, hm, hid⟩,
   fun h => let ⟨row, hm, hid⟩ := List.mem_map.mp h; ⟨row, hm, hid⟩⟩

theorem displayed_deleteAll_iff {s : CodeState} {r : Nat} (l : List Nat) :
    DisplayedGenerator r (deleteAll s l) ↔ DisplayedGenerator r s ∧ r ∉ l := by
  constructor
  · rintro ⟨row, hm, hid⟩
    obtain ⟨hm', hnot⟩ := (mem_deleteAll_rows l s row).mp hm
    refine ⟨⟨row, hm', hid⟩, ?_⟩
    rw [← hid]
    exact hnot
  · rintro ⟨⟨row, hm, hid⟩, hnot⟩
    refine ⟨row, (mem_deleteAll_rows l s row).mpr ⟨hm, ?_⟩, hid⟩
    rw [hid]
    exact hnot

theorem deleteAll_append (l1 l2 : List Nat) :
    ∀ s, deleteAll s (l1 ++ l2) = deleteAll (deleteAll s l1) l2 := by
  induction l1 with
  | nil => intro s; rfl
  | cons r rest ih => intro s; exact ih (deleteState s r)

/-- Deletion-only evaluation: it applies exactly when no identifier repeats
    and every identifier is displayed, and it deletes them all. -/
theorem eval_deleteOnly_iff {m : Command} (hm : DeleteOnly m) :
    ∀ {s t : CodeState}, EncodingWellFormed s →
      (Eval m s t ↔ (deletedIds m).Nodup ∧ (∀ r ∈ deletedIds m, DisplayedGenerator r s) ∧
        t = deleteAll s (deletedIds m)) := by
  induction hm with
  | skip =>
    intro s t _
    constructor
    · intro h
      cases h
      refine And.intro List.nodup_nil (And.intro (fun r hr => ?_) rfl)
      cases hr
    · intro h
      rw [h.2.2]
      exact Eval.skip s
  | delete r =>
    intro s t hwf
    rw [eval_delete_iff_of_wf hwf]
    constructor
    · rintro ⟨hd, rfl⟩
      exact ⟨List.pairwise_singleton _ r, fun r' hr' => (List.mem_singleton.mp hr') ▸ hd, rfl⟩
    · rintro ⟨_, hd, rfl⟩
      exact ⟨hd r (List.mem_singleton_self r), rfl⟩
  | @seq a b _ _ iha ihb =>
    intro s t hwf
    rw [eval_seq_iff]
    show _ ↔ (deletedIds a ++ deletedIds b).Nodup ∧
      (∀ r ∈ deletedIds a ++ deletedIds b, DisplayedGenerator r s) ∧
      t = deleteAll s (deletedIds a ++ deletedIds b)
    rw [List.nodup_append, deleteAll_append]
    constructor
    · rintro ⟨u, h1, h2⟩
      obtain ⟨hn1, hd1, rfl⟩ := (iha hwf).mp h1
      obtain ⟨hn2, hd2, rfl⟩ := (ihb (wf_deleteAll _ s hwf)).mp h2
      refine ⟨⟨hn1, hn2, fun x hx y hy hxy => ?_⟩, fun r hr => ?_, rfl⟩
      · exact ((displayed_deleteAll_iff _).mp (hd2 y hy)).2 (hxy ▸ hx)
      · rcases List.mem_append.mp hr with hr | hr
        · exact hd1 r hr
        · exact ((displayed_deleteAll_iff _).mp (hd2 r hr)).1
    · rintro ⟨⟨hn1, hn2, hdis⟩, hd, rfl⟩
      refine ⟨deleteAll s (deletedIds a),
        (iha hwf).mpr ⟨hn1, fun r hr => hd r (List.mem_append_left _ hr), rfl⟩,
        (ihb (wf_deleteAll _ s hwf)).mpr ⟨hn2, fun r hr => (displayed_deleteAll_iff _).mpr
          ⟨hd r (List.mem_append_right _ hr), fun hr' => hdis r hr' r hr rfl⟩, rfl⟩⟩

/-! ### A well-formed state displaying a given list of identifiers -/

/-- Rows `⟨r, X, [j]⟩` on consecutive qubits. -/
def probeRows : List Nat → Nat → List Row
  | [], _ => []
  | r :: rs, j => ⟨r, Sector.X, [j]⟩ :: probeRows rs (j + 1)

/-- One `X` row per identifier, each on its own qubit. -/
def probeState (L : List Nat) : CodeState :=
  { Q := List.range L.length, rows := probeRows L 0, used := L }

theorem probeRows_ids : ∀ (L : List Nat) (j : Nat), (probeRows L j).map Row.id = L
  | [], _ => rfl
  | r :: rs, j => by
      show r :: (probeRows rs (j + 1)).map Row.id = r :: rs
      rw [probeRows_ids rs (j + 1)]

theorem probeRows_mem : ∀ (L : List Nat) (j : Nat) (row : Row), row ∈ probeRows L j →
    row.sector = Sector.X ∧ ∃ i, row.support = [i] ∧ j ≤ i ∧ i < j + L.length
  | [], _, _, h => nomatch h
  | r :: rs, j, row, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨rfl, j, rfl, Nat.le_refl j, by simp⟩
      · obtain ⟨hs, i, hi, hji, hlt⟩ := probeRows_mem rs (j + 1) row h
        exact ⟨hs, i, hi, by omega, by simp; omega⟩

theorem probeRows_support_inj : ∀ (L : List Nat) (j : Nat) (r1 r2 : Row),
    r1 ∈ probeRows L j → r2 ∈ probeRows L j → r1.support = r2.support → r1 = r2
  | [], _, _, _, h, _, _ => nomatch h
  | r :: rs, j, r1, r2, h1, h2, hs => by
      rcases List.mem_cons.mp h1 with rfl | h1 <;> rcases List.mem_cons.mp h2 with rfl | h2
      · rfl
      · obtain ⟨_, i, hi, hji, _⟩ := probeRows_mem rs (j + 1) r2 h2
        rw [hi] at hs
        have : j = i := List.singleton_inj.mp hs
        omega
      · obtain ⟨_, i, hi, hji, _⟩ := probeRows_mem rs (j + 1) r1 h1
        rw [hi] at hs
        have : i = j := List.singleton_inj.mp hs
        omega
      · exact probeRows_support_inj rs (j + 1) r1 r2 h1 h2 hs

theorem find?_id_eq {rows : List Row} (hnd : (rows.map Row.id).Nodup) {x : Row}
    (hx : x ∈ rows) : rows.find? (fun row => decide (row.id = x.id)) = some x := by
  induction rows with
  | nil => exact nomatch hx
  | cons y ys ih =>
    have hnd' := List.nodup_cons.mp hnd
    cases hp : decide (y.id = x.id) with
    | true =>
      simp only [List.find?_cons, hp]
      have hid : y.id = x.id := of_decide_eq_true hp
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact absurd (hid ▸ List.mem_map.mpr ⟨x, hx, rfl⟩) hnd'.1
    | false =>
      simp only [List.find?_cons, hp]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd (decide_eq_true rfl) (by rw [hp]; exact Bool.false_ne_true)
      · exact ih hnd'.2 hx

theorem probeState_wf {L : List Nat} (hL : L.Nodup) : EncodingWellFormed (probeState L) := by
  have hids : (probeState L).rows.map Row.id = L := probeRows_ids L 0
  have hmem := probeRows_mem L 0
  refine ⟨nodup_range_cf _, by rw [hids]; exact hL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hids]
    exact List.all_eq_true.mpr (fun x hx => List.contains_iff_mem.mpr hx)
  · refine List.all_eq_true.mpr (fun row hrow => ?_)
    obtain ⟨_, i, hi, _, hlt⟩ := hmem row hrow
    rw [hi]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact List.contains_iff_mem.mpr (List.mem_range.mpr (by omega))
  · refine List.all_eq_true.mpr (fun row hrow => ?_)
    obtain ⟨_, i, hi, _, _⟩ := hmem row hrow
    rw [hi]
    exact decide_eq_true (List.pairwise_singleton _ i)
  · refine List.all_eq_true.mpr (fun row hrow => ?_)
    obtain ⟨_, i, hi, _, _⟩ := hmem row hrow
    rw [hi]
    exact decide_eq_true (List.pairwise_singleton _ i)
  · intro rX rZ _ hZ _ hsZ
    rw [(hmem rZ hZ).1] at hsZ
    cases hsZ
  · intro row hrow
    have hfind : rowById (probeState L) row.id = some row := find?_id_eq (by rw [hids]; exact hL) hrow
    unfold IndependentGenerator
    rw [hfind]
    obtain ⟨_, i, hi, _, hlt⟩ := hmem row hrow
    refine not_inSpanRows_of_fresh (q := i) (List.mem_range.mpr (by simpa using hlt))
      (by rw [hi]; exact List.mem_singleton_self i) ?_
    intro r hr hir
    obtain ⟨hr, hne⟩ := List.mem_filter.mp hr
    have hne' : r.id ≠ row.id := (of_decide_eq_true hne).2
    obtain ⟨_, i', hi', _, _⟩ := hmem r hr
    rw [hi', List.mem_singleton] at hir
    apply hne'
    rw [probeRows_support_inj L 0 r row hr hrow (by rw [hi', hi, hir])]

theorem displayed_probeState_iff {L : List Nat} {r : Nat} :
    DisplayedGenerator r (probeState L) ↔ r ∈ L := by
  rw [displayed_iff_mem_ids]
  show r ∈ (probeRows L 0).map Row.id ↔ r ∈ L
  rw [probeRows_ids]

/-! ### Normal form, decision, completeness -/

theorem neverDefined_deleteOnly_iff {m : Command} (hm : DeleteOnly m) :
    NeverDefined m ↔ ¬ (deletedIds m).Nodup := by
  constructor
  · intro h hn
    exact h _ (probeState_wf hn) _ ((eval_deleteOnly_iff hm (probeState_wf hn)).mpr
      ⟨hn, fun r hr => displayed_probeState_iff.mpr hr, rfl⟩)
  · intro hn s hs t ht
    exact hn ((eval_deleteOnly_iff hm hs).mp ht).1

/-- Two identifier lists with the same members. -/
def SameIds (l1 l2 : List Nat) : Prop := (∀ r ∈ l1, r ∈ l2) ∧ (∀ r ∈ l2, r ∈ l1)

instance (l1 l2 : List Nat) : Decidable (SameIds l1 l2) :=
  inferInstanceAs (Decidable ((∀ r ∈ l1, r ∈ l2) ∧ (∀ r ∈ l2, r ∈ l1)))

theorem contains_eq_of_sameIds {l1 l2 : List Nat} (hs : SameIds l1 l2) (x : Nat) :
    l1.contains x = l2.contains x := by
  cases hc : l2.contains x with
  | true => exact List.contains_iff_mem.mpr (hs.2 x (List.contains_iff_mem.mp hc))
  | false =>
    cases hc1 : l1.contains x with
    | false => rfl
    | true =>
      have := List.contains_iff_mem.mpr (hs.1 x (List.contains_iff_mem.mp hc1))
      rw [hc] at this
      cases this

theorem cmdAgree_deleteOnly_of_sameIds {m1 m2 : Command} (h1 : DeleteOnly m1)
    (h2 : DeleteOnly m2) (hn1 : (deletedIds m1).Nodup) (hn2 : (deletedIds m2).Nodup)
    (hs : SameIds (deletedIds m1) (deletedIds m2)) : CmdAgree m1 m2 := by
  intro s hwf t
  rw [eval_deleteOnly_iff h1 hwf, eval_deleteOnly_iff h2 hwf]
  have heq : deleteAll s (deletedIds m1) = deleteAll s (deletedIds m2) := by
    apply GlobalHadamard.codeState_ext
    · rw [deleteAll_Q, deleteAll_Q]
    · rw [deleteAll_rows, deleteAll_rows]
      apply List.filter_congr
      intro row _
      rw [contains_eq_of_sameIds hs]
    · rw [deleteAll_used, deleteAll_used]
  constructor
  · rintro ⟨_, hd, rfl⟩
    exact ⟨hn2, fun r hr => hd r (hs.2 r hr), heq⟩
  · rintro ⟨_, hd, rfl⟩
    exact ⟨hn1, fun r hr => hd r (hs.1 r hr), heq.symm⟩

/-- The normal-form theorem of the deletion-only fragment. -/
theorem cmdEquiv_deleteOnly_iff {m1 m2 : Command} (h1 : DeleteOnly m1) (h2 : DeleteOnly m2) :
    CmdEquiv m1 m2 ↔ (¬ (deletedIds m1).Nodup ∧ ¬ (deletedIds m2).Nodup) ∨
      ((deletedIds m1).Nodup ∧ (deletedIds m2).Nodup ∧
        SameIds (deletedIds m1) (deletedIds m2)) := by
  constructor
  · intro h
    -- evaluation on the probe of one side transfers to the other
    have probe : ∀ {x y : Command}, DeleteOnly x → DeleteOnly y → CmdEquiv x y →
        (deletedIds x).Nodup → (deletedIds y).Nodup ∧ ∀ r ∈ deletedIds y, r ∈ deletedIds x := by
      intro x y hx hy hxy hn
      have hwf := probeState_wf hn
      obtain ⟨t, ht⟩ := (hxy _ hwf).1.mp ⟨_, (eval_deleteOnly_iff hx hwf).mpr
        ⟨hn, fun r hr => displayed_probeState_iff.mpr hr, rfl⟩⟩
      obtain ⟨hny, hdy, _⟩ := (eval_deleteOnly_iff hy hwf).mp ht
      exact ⟨hny, fun r hr => displayed_probeState_iff.mp (hdy r hr)⟩
    by_cases hn1 : (deletedIds m1).Nodup
    · obtain ⟨hn2, h21⟩ := probe h1 h2 h hn1
      obtain ⟨_, h12⟩ := probe h2 h1 (cmdEquiv_symm h) hn2
      exact Or.inr ⟨hn1, hn2, h12, h21⟩
    · refine Or.inl ⟨hn1, fun hn2 => hn1 (probe h2 h1 (cmdEquiv_symm h) hn2).1⟩
  · rintro (⟨hn1, hn2⟩ | ⟨hn1, hn2, hs⟩)
    · exact cmdEquiv_of_neverDefined ((neverDefined_deleteOnly_iff h1).mpr hn1)
        ((neverDefined_deleteOnly_iff h2).mpr hn2)
    · exact cmdEquiv_of_cmdAgree (cmdAgree_deleteOnly_of_sameIds h1 h2 hn1 hn2 hs)

/-- The decision procedure on the deletion-only fragment. -/
def deleteOnlyEquivB (m1 m2 : Command) : Bool :=
  decide ((¬ (deletedIds m1).Nodup ∧ ¬ (deletedIds m2).Nodup) ∨
    ((deletedIds m1).Nodup ∧ (deletedIds m2).Nodup ∧ SameIds (deletedIds m1) (deletedIds m2)))

theorem deleteOnlyEquivB_iff {m1 m2 : Command} (h1 : DeleteOnly m1) (h2 : DeleteOnly m2) :
    deleteOnlyEquivB m1 m2 = true ↔ CmdEquiv m1 m2 := by
  unfold deleteOnlyEquivB
  rw [decide_eq_true_iff, cmdEquiv_deleteOnly_iff h1 h2]

/-- `CmdEquiv` is decidable on the deletion-only fragment. -/
def cmdEquivDeleteOnlyDecidable {m1 m2 : Command} (h1 : DeleteOnly m1) (h2 : DeleteOnly m2) :
    Decidable (CmdEquiv m1 m2) :=
  decidable_of_iff _ (deleteOnlyEquivB_iff h1 h2)

/-- Remove the first occurrence of an identifier (a choice-free `List.erase`
    for `Nat`). -/
def dropId (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: l => if b = a then l else b :: dropId a l

theorem perm_cons_dropId {a : Nat} : ∀ {l : List Nat}, a ∈ l → l.Perm (a :: dropId a l)
  | [], h => nomatch h
  | b :: l, h => by
      unfold dropId
      cases Nat.decEq b a with
      | isTrue hb =>
        rw [ite_eq_left hb, hb]
      | isFalse hb =>
        rw [ite_eq_right hb]
        have ha : a ∈ l := by
          rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hb
          · exact h
        exact List.Perm.trans (List.Perm.cons b (perm_cons_dropId ha)) (List.Perm.swap a b _)

theorem dropId_sublist (a : Nat) : ∀ l : List Nat, (dropId a l).Sublist l
  | [] => List.Sublist.slnil
  | b :: l => by
      unfold dropId
      cases Nat.decEq b a with
      | isTrue hb => rw [ite_eq_left hb]; exact List.Sublist.cons b (List.Sublist.refl l)
      | isFalse hb => rw [ite_eq_right hb]; exact List.Sublist.cons_cons b (dropId_sublist a l)

theorem mem_dropId_iff {a x : Nat} : ∀ {l : List Nat}, l.Nodup →
    (x ∈ dropId a l ↔ x ≠ a ∧ x ∈ l)
  | [], _ => ⟨fun h => (nomatch h), fun h => (nomatch h.2)⟩
  | b :: l, hn => by
      have hn' := List.nodup_cons.mp hn
      unfold dropId
      cases Nat.decEq b a with
      | isTrue hb =>
        rw [ite_eq_left hb]
        subst hb
        constructor
        · intro hx
          exact ⟨fun h => hn'.1 (h ▸ hx), List.mem_cons_of_mem _ hx⟩
        · rintro ⟨hne, hx⟩
          rcases List.mem_cons.mp hx with h | h
          · exact absurd h hne
          · exact h
      | isFalse hb =>
        rw [ite_eq_right hb, List.mem_cons, List.mem_cons, mem_dropId_iff hn'.2]
        constructor
        · rintro (h | ⟨hne, h⟩)
          · exact ⟨h ▸ hb, Or.inl h⟩
          · exact ⟨hne, Or.inr h⟩
        · rintro ⟨hne, h | h⟩
          · exact Or.inl h
          · exact Or.inr ⟨hne, h⟩

theorem perm_of_sameIds : ∀ {l1 l2 : List Nat}, l1.Nodup → l2.Nodup → SameIds l1 l2 →
    l1.Perm l2
  | [], [], _, _, _ => List.Perm.nil
  | [], x :: _, _, _, hs => nomatch hs.2 x List.mem_cons_self
  | x :: xs, l2, hn1, hn2, hs => by
      have hx : x ∈ l2 := hs.1 x List.mem_cons_self
      have hn1' := List.nodup_cons.mp hn1
      refine List.Perm.trans (List.Perm.cons x (perm_of_sameIds hn1'.2
        (hn2.sublist (dropId_sublist x l2)) ⟨?_, ?_⟩)) (perm_cons_dropId hx).symm
      · intro r hr
        refine (mem_dropId_iff hn2).mpr ⟨fun h => hn1'.1 (h ▸ hr), ?_⟩
        exact hs.1 r (List.mem_cons_of_mem x hr)
      · intro r hr
        obtain ⟨hne, hr2⟩ := (mem_dropId_iff hn2).mp hr
        rcases List.mem_cons.mp (hs.2 r hr2) with h | h
        · exact absurd h hne
        · exact h

theorem lawDerivable_perm_deletes {l1 l2 : List Nat} (h : l1.Perm l2) :
    LawDerivable (ofAtoms (l1.map Command.delete)) (ofAtoms (l2.map Command.delete)) := by
  induction h with
  | nil => exact LawDerivable.refl _
  | cons x _ ih => exact LawDerivable.seqRight (KernelCmd.delete x) ih
  | swap x y l =>
    exact LawDerivable.trans (LawDerivable.symm (LawDerivable.assoc _ _ _))
      (LawDerivable.trans (LawDerivable.seqLeft _ (LawDerivable.deleteDelete y x))
        (LawDerivable.assoc _ _ _))
  | trans _ _ ih1 ih2 => exact LawDerivable.trans ih1 ih2

/-- Completeness on the deletion-only fragment: every `CmdEquiv` is
    derivable from the laws. -/
theorem lawDerivable_of_cmdEquiv_deleteOnly {m1 m2 : Command} (h1 : DeleteOnly m1)
    (h2 : DeleteOnly m2) (h : CmdEquiv m1 m2) : LawDerivable m1 m2 := by
  rcases (cmdEquiv_deleteOnly_iff h1 h2).mp h with ⟨hn1, hn2⟩ | ⟨hn1, hn2, hs⟩
  · exact LawDerivable.failure ((neverDefined_deleteOnly_iff h1).mpr hn1)
      ((neverDefined_deleteOnly_iff h2).mpr hn2)
  · refine LawDerivable.trans (lawDerivable_ofAtoms_atoms (kernelCmd_of_deleteOnly h1)) ?_
    refine LawDerivable.trans ?_
      (LawDerivable.symm (lawDerivable_ofAtoms_atoms (kernelCmd_of_deleteOnly h2)))
    rw [atoms_of_deleteOnly h1, atoms_of_deleteOnly h2]
    exact lawDerivable_perm_deletes (perm_of_sameIds hn1 hn2 hs)

/-! ## The addition-only fragment

Normal form: the list of additions itself, or failure. Every minted row
survives, and its identifier records its position, so two addition-only
commands that are both defined somewhere are equivalent only when their
addition lists coincide. The laws are complete: the structural laws and the
failure law suffice. -/

/-- Commands built from `skip`, `addStab`, and `seq`. -/
inductive AddOnly : Command → Prop where
  | skip : AddOnly Command.skip
  | addStab (σ : Sector) (S : List Nat) : AddOnly (Command.addStab σ S)
  | seq {a b : Command} : AddOnly a → AddOnly b → AddOnly (Command.seq a b)

/-- The additions of a command, as (sector, support) pairs, left to right. -/
def addPairs : Command → List (Sector × List Nat)
  | Command.addStab σ S => [(σ, S)]
  | Command.seq a b => addPairs a ++ addPairs b
  | _ => []

/-- The atoms of a list of additions. -/
def addCmds (l : List (Sector × List Nat)) : List Command :=
  l.map (fun p => Command.addStab p.1 p.2)

theorem kernelCmd_of_addOnly {m : Command} (h : AddOnly m) : KernelCmd m := by
  induction h with
  | skip => exact KernelCmd.skip
  | addStab σ S => exact KernelCmd.addStab σ S
  | seq _ _ iha ihb => exact KernelCmd.seq iha ihb

theorem atoms_of_addOnly {m : Command} (h : AddOnly m) : atoms m = addCmds (addPairs m) := by
  induction h with
  | skip => rfl
  | addStab σ S => rfl
  | @seq a b _ _ iha ihb =>
    show atoms a ++ atoms b = (addPairs a ++ addPairs b).map _
    rw [iha, ihb, List.map_append]
    rfl

theorem kernelCmd_ofAtoms_addCmds : ∀ l : List (Sector × List Nat), KernelCmd (ofAtoms (addCmds l))
  | [] => KernelCmd.skip
  | (σ, S) :: l => KernelCmd.seq (KernelCmd.addStab σ S) (kernelCmd_ofAtoms_addCmds l)

/-- An addition run keeps every row it starts with. -/
theorem addRun_rows_mono : ∀ (l : List (Sector × List Nat)) {u t : CodeState},
    Eval (ofAtoms (addCmds l)) u t → ∀ r ∈ u.rows, r ∈ t.rows
  | [], u, t, h => by
      cases h
      exact fun r hr => hr
  | (σ, S) :: l, u, t, h => by
      obtain ⟨v, h1, h2⟩ := (eval_seq_iff _ _ u t).mp h
      cases h1 with
      | add _ _ _ _ _ e _ =>
        subst e
        exact fun r hr => addRun_rows_mono l h2 r (List.mem_append_left _ hr)

theorem eq_of_mem_of_id_eq : ∀ {rows : List Row}, (rows.map Row.id).Nodup →
    ∀ {x y : Row}, x ∈ rows → y ∈ rows → x.id = y.id → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | z :: zs, hnd, x, y, hx, hy, hid => by
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd (by rw [hid]; exact List.mem_map.mpr ⟨y, hy', rfl⟩) hnd'.1
      · exact absurd (by rw [← hid]; exact List.mem_map.mpr ⟨x, hx', rfl⟩) hnd'.1
      · exact eq_of_mem_of_id_eq hnd'.2 hx' hy' hid

theorem not_eval_skip_addRun {s t1 t2 : CodeState} (hwf : EncodingWellFormed s)
    {σ : Sector} {S : List Nat} {l : List (Sector × List Nat)}
    (h1 : Eval Command.skip s t1) (h2 : Eval (ofAtoms (addCmds ((σ, S) :: l))) s t2)
    (he : t1 ≡ t2) : False := by
  cases h1
  obtain ⟨v, hv, hrest⟩ := (eval_seq_iff _ _ _ _).mp h2
  cases hv with
  | add _ _ _ _ _ e _ =>
    subst e
    have hmem := addRun_rows_mono l hrest ⟨canonicalMint s.used, σ, S⟩
      (List.mem_append_right _ (List.mem_singleton_self _))
    have hs := (codeStateEquiv_rows_mem he _).mpr hmem
    exact canonicalMint_fresh s.used
      (List.all_eq_true.mp hwf.2.2.1 _ (List.mem_map.mpr ⟨_, hs, rfl⟩))

/-- Two addition runs from one well-formed state with `≡`-equal results run
    the same additions. -/
theorem addPairs_eq_of_equiv : ∀ (l1 l2 : List (Sector × List Nat)) {s t1 t2 : CodeState},
    EncodingWellFormed s → Eval (ofAtoms (addCmds l1)) s t1 →
      Eval (ofAtoms (addCmds l2)) s t2 → (t1 ≡ t2) → l1 = l2
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], (_, _) :: _, _, _, _, hwf, h1, h2, he => (not_eval_skip_addRun hwf h1 h2 he).elim
  | (_, _) :: _, [], _, _, _, hwf, h1, h2, he =>
      (not_eval_skip_addRun hwf h2 h1 (codeStateEquiv_symm he)).elim
  | (σ, S) :: l1, (σ', S') :: l2, s, t1, t2, hwf, h1, h2, he => by
      obtain ⟨v1, hv1, hr1⟩ := (eval_seq_iff _ _ _ _).mp h1
      obtain ⟨v2, hv2, hr2⟩ := (eval_seq_iff _ _ _ _).mp h2
      have hwf1 := kernelCmd_preserves_wf (KernelCmd.addStab σ S) hv1 hwf
      have hwf2 := kernelCmd_preserves_wf (KernelCmd.addStab σ' S') hv2 hwf
      cases hv1 with
      | add _ _ _ _ _ e1 _ =>
      cases hv2 with
      | add _ _ _ _ _ e2 _ =>
      subst e1 e2
      have hx := (codeStateEquiv_rows_mem he _).mp (addRun_rows_mono l1 hr1 _
        (List.mem_append_right _ (List.mem_singleton_self (⟨canonicalMint s.used, σ, S⟩ : Row))))
      have hy := addRun_rows_mono l2 hr2 _
        (List.mem_append_right _ (List.mem_singleton_self (⟨canonicalMint s.used, σ', S'⟩ : Row)))
      have hwft := kernelCmd_preserves_wf (kernelCmd_ofAtoms_addCmds l2) hr2 hwf2
      have heq := eq_of_mem_of_id_eq hwft.2.1 hx hy rfl
      injection heq with _ hσ hS
      subst hσ hS
      rw [addPairs_eq_of_equiv l1 l2 hwf1 hr1 hr2 he]

theorem addPairs_eq_of_cmdEquiv {m1 m2 : Command} (h1 : AddOnly m1) (h2 : AddOnly m2)
    (h : CmdEquiv m1 m2) {s t : CodeState} (hs : EncodingWellFormed s) (ht : Eval m1 s t) :
    addPairs m1 = addPairs m2 := by
  obtain ⟨t2, ht2⟩ := (h s hs).1.mp ⟨t, ht⟩
  have he := (h s hs).2 t t2 ht ht2
  have e1 := (eval_iff_ofAtoms_atoms m1 s t).mp ht
  have e2 := (eval_iff_ofAtoms_atoms m2 s t2).mp ht2
  rw [atoms_of_addOnly h1] at e1
  rw [atoms_of_addOnly h2] at e2
  exact addPairs_eq_of_equiv _ _ hs e1 e2 he

theorem cmdAgree_of_addPairs_eq {m1 m2 : Command} (h1 : AddOnly m1) (h2 : AddOnly m2)
    (h : addPairs m1 = addPairs m2) : CmdAgree m1 m2 := by
  have ha : atoms m1 = atoms m2 := by rw [atoms_of_addOnly h1, atoms_of_addOnly h2, h]
  refine cmdAgree_trans (cmdAgree_ofAtoms_atoms m1) ?_
  rw [ha]
  exact cmdAgree_symm (cmdAgree_ofAtoms_atoms m2)

/-- The normal-form theorem of the addition-only fragment. -/
theorem cmdEquiv_addOnly_iff {m1 m2 : Command} (h1 : AddOnly m1) (h2 : AddOnly m2) :
    CmdEquiv m1 m2 ↔ addPairs m1 = addPairs m2 ∨ (NeverDefined m1 ∧ NeverDefined m2) := by
  constructor
  · intro h
    cases decEq (addPairs m1) (addPairs m2) with
    | isTrue heq => exact Or.inl heq
    | isFalse hne =>
      exact Or.inr ⟨fun s hs t ht => hne (addPairs_eq_of_cmdEquiv h1 h2 h hs ht),
        fun s hs t ht => hne (addPairs_eq_of_cmdEquiv h2 h1 (cmdEquiv_symm h) hs ht).symm⟩
  · rintro (heq | ⟨hn1, hn2⟩)
    · exact cmdEquiv_of_cmdAgree (cmdAgree_of_addPairs_eq h1 h2 heq)
    · exact cmdEquiv_of_neverDefined hn1 hn2

/-- Completeness on the addition-only fragment: every `CmdEquiv` is derivable
    from the structural laws and the failure law. -/
theorem lawDerivable_of_cmdEquiv_addOnly {m1 m2 : Command} (h1 : AddOnly m1)
    (h2 : AddOnly m2) (h : CmdEquiv m1 m2) : LawDerivable m1 m2 := by
  cases decEq (addPairs m1) (addPairs m2) with
  | isTrue heq =>
    exact lawDerivable_of_atoms_eq (kernelCmd_of_addOnly h1) (kernelCmd_of_addOnly h2)
      (by rw [atoms_of_addOnly h1, atoms_of_addOnly h2, heq])
  | isFalse hne =>
    exact LawDerivable.failure (fun s hs t ht => hne (addPairs_eq_of_cmdEquiv h1 h2 h hs ht))
      (fun s hs t ht => hne (addPairs_eq_of_cmdEquiv h2 h1 (cmdEquiv_symm h) hs ht).symm)

/-! ### Deciding failure: the empty probe

An addition list that evaluates on some well-formed state evaluates on the
empty state over the qubits `0, …, N-1` that bound its supports, with
`used = []`: that state has fewer rows to commute with and to span, and its
mints are no larger. -/

/-- One more than the largest qubit any support mentions. -/
def qubitBound (l : List (Sector × List Nat)) : Nat :=
  (l.flatMap (fun p => p.2)).foldl (fun a y => max a y) 0 + 1

theorem lt_qubitBound {l : List (Sector × List Nat)} {p : Sector × List Nat} (hp : p ∈ l)
    {q : Nat} (hq : q ∈ p.2) : q < qubitBound l :=
  Nat.lt_succ_of_le (le_foldl_max _ q (List.mem_flatMap.mpr ⟨p, hp, hq⟩) 0)

/-- The empty probe of an addition list. -/
def addProbe (l : List (Sector × List Nat)) : CodeState :=
  { Q := List.range (qubitBound l), rows := [], used := [] }

theorem addProbe_wf (l : List (Sector × List Nat)) : EncodingWellFormed (addProbe l) := by
  refine ⟨nodup_range_cf _, List.nodup_nil, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro _ _ h
    cases h
  · intro _ h
    cases h

theorem canonicalMint_eq_of {U : List Nat} {m : Nat} (hlt : ∀ n, n < m → n ∈ U) (hm : m ∉ U) :
    canonicalMint U = m := by
  rcases Nat.lt_trichotomy (canonicalMint U) m with h | h | h
  · exact absurd (List.contains_iff_mem.mpr (hlt _ h)) (canonicalMint_fresh U)
  · exact h
  · exact absurd (List.contains_iff_mem.mp (canonicalMint_least U m h)) hm

theorem canonicalMint_range (k : Nat) : canonicalMint (List.range k) = k :=
  canonicalMint_eq_of (fun _ hn => List.mem_range.mpr hn)
    (fun h => Nat.lt_irrefl k (List.mem_range.mp h))

theorem canonicalMint_lt_next (U : List Nat) :
    canonicalMint U < canonicalMint (U ++ [canonicalMint U]) := by
  rcases Nat.lt_trichotomy (canonicalMint U) (canonicalMint (U ++ [canonicalMint U]))
    with h | h | h
  · exact h
  · exfalso
    apply canonicalMint_fresh (U ++ [canonicalMint U])
    rw [← h]
    exact List.contains_iff_mem.mpr (List.mem_append_right _ (List.mem_singleton_self _))
  · exfalso
    apply canonicalMint_fresh (U ++ [canonicalMint U])
    exact List.contains_iff_mem.mpr
      (List.mem_append_left _ (List.contains_iff_mem.mp (canonicalMint_least U _ h)))

/-- Span membership is monotone along a support-preserving map of rows. -/
theorem inSpanRows_mono_support (Q : List Nat) {rows rows' : List Row}
    (h : ∀ r ∈ rows, ∃ r' ∈ rows', r'.support = r.support) :
    ∀ v, inSpanRows Q rows v → inSpanRows Q rows' v := by
  induction rows with
  | nil =>
    rintro v ⟨c, _, heq⟩
    rw [← heq]
    exact inSpanRows_zero_vec Q rows'
  | cons r rs ih =>
    rintro v ⟨c, hc, heq⟩
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem r hx))
    cases c with
    | nil => cases hc
    | cons b cs =>
      have hcs : cs.length = rs.length := by simpa using hc
      cases b with
      | false => exact ih' v ⟨cs, hcs, heq⟩
      | true =>
        rw [← heq]
        obtain ⟨r', hr', hsup⟩ := h r List.mem_cons_self
        have hvec : rowVector Q r = rowVector Q r' := by
          unfold rowVector
          rw [hsup]
        show inSpanRows Q rows' (xorVec (rowVector Q r) _)
        rw [hvec]
        exact inSpanRows_xor Q rows' (inSpanRows_of_mem Q hr') (ih' _ ⟨cs, hcs, rfl⟩)

/-- The simulation of an addition run by the empty probe. -/
theorem addRun_probe : ∀ (l : List (Sector × List Nat)) (N k : Nat) {u v t : CodeState},
    (∀ p ∈ l, ∀ q ∈ p.2, q < N) → v.Q = List.range N → v.used = List.range k →
    k ≤ canonicalMint u.used →
    (∀ r ∈ v.rows, (∃ r' ∈ u.rows, r'.sector = r.sector ∧ r'.support = r.support) ∧
      ∀ q ∈ r.support, q < N) →
    Eval (ofAtoms (addCmds l)) u t → ∃ t', Eval (ofAtoms (addCmds l)) v t'
  | [], _, _, _, v, _, _, _, _, _, _, _ => ⟨v, Eval.skip v⟩
  | (σ, S) :: l, N, k, u, v, t, hb, hQ, hU, hk, hrows, h => by
      obtain ⟨u1, h1, h2⟩ := (eval_seq_iff _ _ u t).mp h
      cases h1 with
      | add hsub hnd hsrt hcomm hspan e hcap =>
      subst e
      have hS : ∀ q ∈ S, q < N := hb (σ, S) List.mem_cons_self
      have hmint : canonicalMint v.used = k := by rw [hU]; exact canonicalMint_range k
      have hv : Eval (Command.addStab σ S) v (addState v σ S) := by
        refine Eval.add (fun q hq => by rw [hQ]; exact List.mem_range.mpr (hS q hq)) hnd hsrt
          ?_ ?_ rfl (by rw [hmint]; exact Nat.lt_of_le_of_lt hk hcap)
        · intro row hrow hs
          obtain ⟨⟨r', hr', hsec, hsup⟩, _⟩ := hrows row hrow
          rw [← hsup]
          exact hcomm r' hr' (by rw [hsec]; exact hs)
        · intro hin
          apply hspan
          -- move from the probe namespace to `u.Q`
          obtain ⟨c, hc, heq⟩ := (inSpanRows_rowVector_iff_comboAt _ _ _).mp hin
          have hin' : inSpanRows u.Q (sectorRows v σ)
              (rowVector u.Q ⟨canonicalMint u.used, σ, S⟩) := by
            refine (inSpanRows_rowVector_iff_comboAt _ _ _).mpr ⟨c, hc, fun q _ => ?_⟩
            rcases Nat.lt_or_ge q N with hqN | hqN
            · exact heq q (by rw [hQ]; exact List.mem_range.mpr hqN)
            · have hnot : q ∉ S := fun hq => Nat.lt_irrefl q (Nat.lt_of_lt_of_le (hS q hq) hqN)
              rw [comboAt_eq_false_of_fresh (sectorRows v σ) c (fun r hr hq =>
                Nat.lt_irrefl q (Nat.lt_of_lt_of_le ((hrows r (List.mem_filter.mp hr).1).2 q hq)
                  hqN))]
              cases hcq : S.contains q with
              | false => rfl
              | true => exact absurd (List.contains_iff_mem.mp hcq) hnot
          refine inSpanRows_mono_support u.Q (fun r hr => ?_) _ hin'
          obtain ⟨hrv, hsr⟩ := List.mem_filter.mp hr
          obtain ⟨⟨r', hr', hsec, hsup⟩, _⟩ := hrows r hrv
          exact ⟨r', List.mem_filter.mpr ⟨hr', by rw [hsec]; exact hsr⟩, hsup⟩
      obtain ⟨t', ht'⟩ := addRun_probe l N (k + 1) (u := addState u σ S) (v := addState v σ S)
        (fun p hp => hb p (List.mem_cons_of_mem _ hp)) hQ
        (by show v.used ++ [canonicalMint v.used] = _; rw [hmint, hU, List.range_succ])
        (Nat.lt_of_le_of_lt hk (canonicalMint_lt_next u.used))
        (fun r hr => by
          rcases List.mem_append.mp hr with hr | hr
          · obtain ⟨⟨r', hr', hsec, hsup⟩, hlt⟩ := hrows r hr
            exact ⟨⟨r', List.mem_append_left _ hr', hsec, hsup⟩, hlt⟩
          · rw [List.mem_singleton.mp hr]
            exact ⟨⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩, hS⟩)
        h2
      exact ⟨t', Eval.seq hv ht'⟩

/-- An addition list evaluates somewhere exactly when it evaluates on its
    empty probe. -/
theorem exists_eval_iff_probe (l : List (Sector × List Nat)) :
    (∃ s t, EncodingWellFormed s ∧ Eval (ofAtoms (addCmds l)) s t) ↔
      ∃ t, Eval (ofAtoms (addCmds l)) (addProbe l) t := by
  constructor
  · rintro ⟨s, t, _, h⟩
    exact addRun_probe l (qubitBound l) 0 (fun p hp q hq => lt_qubitBound hp hq) rfl rfl
      (Nat.zero_le _) (fun _ h => nomatch h) h
  · rintro ⟨t, h⟩
    exact ⟨_, t, addProbe_wf l, h⟩

/-! ### A decidable test for one addition run -/

/-- The premises of `C-ADD-CHECK`. -/
def AddPremises (s : CodeState) (σ : Sector) (S : List Nat) : Prop :=
  (∀ q ∈ S, q ∈ s.Q) ∧ S.Nodup ∧ S.Pairwise (· ≤ ·) ∧
  (∀ row ∈ s.rows, row.sector = oppositeSector σ →
    supportIntersectionSize S row.support % 2 = 0) ∧
  ¬ inSpanRows s.Q (sectorRows s σ) (rowVector s.Q ⟨canonicalMint s.used, σ, S⟩) ∧
  canonicalMint s.used < totalIdentifiers

instance (s : CodeState) (σ : Sector) (S : List Nat) : Decidable (AddPremises s σ S) :=
  have : Decidable (inSpanRows s.Q (sectorRows s σ) (rowVector s.Q ⟨canonicalMint s.used, σ, S⟩)) :=
    decidable_of_iff _ (inSpanRowsBool_iff _ _ _)
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem eval_add_iff_premises {s t : CodeState} {σ : Sector} {S : List Nat} :
    Eval (Command.addStab σ S) s t ↔ AddPremises s σ S ∧ t = addState s σ S := by
  constructor
  · intro h
    cases h with
    | add hsub hnd hsrt hcomm hspan e hcap => exact ⟨⟨hsub, hnd, hsrt, hcomm, hspan, hcap⟩, e⟩
  · rintro ⟨⟨hsub, hnd, hsrt, hcomm, hspan, hcap⟩, e⟩
    exact Eval.add hsub hnd hsrt hcomm hspan e hcap

/-- A run of additions succeeds. -/
def AddRunOK : CodeState → List (Sector × List Nat) → Prop
  | _, [] => True
  | s, (σ, S) :: l => AddPremises s σ S ∧ AddRunOK (addState s σ S) l

instance addRunOKDecidable : (s : CodeState) → (l : List (Sector × List Nat)) →
    Decidable (AddRunOK s l)
  | _, [] => isTrue trivial
  | s, (σ, S) :: l =>
      have := addRunOKDecidable (addState s σ S) l
      inferInstanceAs (Decidable (AddPremises s σ S ∧ AddRunOK (addState s σ S) l))

theorem addRunOK_iff : ∀ (l : List (Sector × List Nat)) (s : CodeState),
    AddRunOK s l ↔ ∃ t, Eval (ofAtoms (addCmds l)) s t
  | [], s => ⟨fun _ => ⟨s, Eval.skip s⟩, fun _ => trivial⟩
  | (σ, S) :: l, s => by
      show AddPremises s σ S ∧ AddRunOK (addState s σ S) l ↔ _
      rw [addRunOK_iff l (addState s σ S)]
      constructor
      · rintro ⟨hp, t, ht⟩
        exact ⟨t, Eval.seq (eval_add_iff_premises.mpr ⟨hp, rfl⟩) ht⟩
      · rintro ⟨t, ht⟩
        obtain ⟨u, h1, h2⟩ := (eval_seq_iff _ _ s t).mp ht
        obtain ⟨hp, rfl⟩ := eval_add_iff_premises.mp h1
        exact ⟨hp, t, h2⟩

/-- Failure of an addition-only command is decided by its empty probe. -/
theorem neverDefined_addOnly_iff {m : Command} (h : AddOnly m) :
    NeverDefined m ↔ ¬ AddRunOK (addProbe (addPairs m)) (addPairs m) := by
  have hev : ∀ s t, Eval m s t ↔ Eval (ofAtoms (addCmds (addPairs m))) s t := by
    intro s t
    rw [← atoms_of_addOnly h]
    exact eval_iff_ofAtoms_atoms m s t
  rw [addRunOK_iff]
  constructor
  · rintro hnd ⟨t, ht⟩
    exact hnd _ (addProbe_wf _) t ((hev _ _).mpr ht)
  · intro hp s hs t ht
    exact hp ((exists_eval_iff_probe _).mp ⟨s, t, hs, (hev s t).mp ht⟩)

/-- The decision procedure on the addition-only fragment. -/
def addOnlyEquivB (m1 m2 : Command) : Bool :=
  decide (addPairs m1 = addPairs m2) ||
    (!decide (AddRunOK (addProbe (addPairs m1)) (addPairs m1)) &&
      !decide (AddRunOK (addProbe (addPairs m2)) (addPairs m2)))

theorem addOnlyEquivB_iff {m1 m2 : Command} (h1 : AddOnly m1) (h2 : AddOnly m2) :
    addOnlyEquivB m1 m2 = true ↔ CmdEquiv m1 m2 := by
  rw [cmdEquiv_addOnly_iff h1 h2, neverDefined_addOnly_iff h1, neverDefined_addOnly_iff h2]
  unfold addOnlyEquivB
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
    decide_eq_true_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]

/-- `CmdEquiv` is decidable on the addition-only fragment. -/
def cmdEquivAddOnlyDecidable {m1 m2 : Command} (h1 : AddOnly m1) (h2 : AddOnly m2) :
    Decidable (CmdEquiv m1 m2) :=
  decidable_of_iff _ (addOnlyEquivB_iff h1 h2)

/-! ## Retirement alone is not enough (continuing the missing law)

The schema needs the retirement to happen before the context reads the
minted rows. Retiring every minted row somewhere in the context, on every
input, does not suffice: below, the context deletes one minted row, reads
the other with an addition, and only then deletes it. Every run of the left
command retires both minted rows, the right command never applies, and the
left one applies on the empty two-qubit state. -/

/-- `delete 0; addStab Z [0]; delete 1; addStab Z [1]`. -/
def lateTail : Command :=
  Command.seq (Command.delete 0) (Command.seq (Command.addStab Sector.Z [0])
    (Command.seq (Command.delete 1) (Command.addStab Sector.Z [1])))

/-- `addStab X [0]; addStab X [1]; lateTail`. -/
def lateLeft : Command :=
  Command.seq (Command.addStab Sector.X [0]) (Command.seq (Command.addStab Sector.X [1]) lateTail)

/-- `addStab X [1]; addStab X [0]; lateTail`. -/
def lateRight : Command :=
  Command.seq (Command.addStab Sector.X [1]) (Command.seq (Command.addStab Sector.X [0]) lateTail)

theorem lateLeft_defined : ∃ t, Eval lateLeft equivProbeTwo t :=
  ⟨_, Eval.seq
    (Eval.add (by decide) (by decide) (by decide) (by decide)
      (not_inSpanRows_of_bool (by decide)) rfl (by decide))
    (Eval.seq
      (Eval.add (by decide) (by decide) (by decide) (by decide)
        (not_inSpanRows_of_bool (by decide)) rfl (by decide))
      (Eval.seq (Eval.delete (by decide) (independentGenerator_of_bool (by decide)) rfl)
        (Eval.seq
          (Eval.add (by decide) (by decide) (by decide) (by decide)
            (not_inSpanRows_of_bool (by decide)) rfl (by decide))
          (Eval.seq (Eval.delete (by decide) (independentGenerator_of_bool (by decide)) rfl)
            (Eval.add (by decide) (by decide) (by decide) (by decide)
              (not_inSpanRows_of_bool (by decide)) rfl (by decide))))))⟩

/-- Every run of `lateLeft` mints `0` and then `1`, so `lateTail` deletes both
    minted rows. -/
theorem lateLeft_retires {s t : CodeState} (h : Eval lateLeft s t) :
    canonicalMint s.used = 0 ∧ canonicalMint (s.used ++ [canonicalMint s.used]) = 1 := by
  obtain ⟨u1, h1, h'⟩ := (eval_seq_iff _ _ s t).mp h
  obtain ⟨u2, h2, h''⟩ := (eval_seq_iff _ _ u1 t).mp h'
  obtain ⟨u3, h3, h'''⟩ := (eval_seq_iff _ _ u2 t).mp h''
  obtain ⟨u4, h4, h''''⟩ := (eval_seq_iff _ _ u3 t).mp h'''
  obtain ⟨u5, h5, h6⟩ := (eval_seq_iff _ _ u4 t).mp h''''
  cases h1 with
  | add _ _ _ _ _ e1 _ =>
  cases h2 with
  | add _ _ _ _ _ e2 _ =>
  cases h3 with
  | delete _ _ e3 =>
  cases h4 with
  | add _ _ _ hc4 _ e4 _ =>
  cases h5 with
  | delete _ _ e5 =>
  cases h6 with
  | add _ _ _ hc6 _ _ _ =>
  subst e1 e2 e3 e4 e5
  have hlt := canonicalMint_lt_next s.used
  have ha : canonicalMint s.used = 0 := by
    cases Nat.decEq (canonicalMint s.used) 0 with
    | isTrue h0 => exact h0
    | isFalse h0 =>
      exfalso
      have := hc4 ⟨canonicalMint s.used, Sector.X, [0]⟩
        (List.mem_filter.mpr ⟨List.mem_append_left _
          (List.mem_append_right _ (List.mem_singleton_self _)), decide_eq_true h0⟩) rfl
      exact absurd (show supportIntersectionSize [0] [0] % 2 = 0 from this) (by decide)
  refine ⟨ha, ?_⟩
  cases Nat.decEq (canonicalMint (s.used ++ [canonicalMint s.used])) 1 with
  | isTrue h1 => exact h1
  | isFalse h1 =>
    exfalso
    have h0 : canonicalMint (s.used ++ [canonicalMint s.used]) ≠ 0 :=
      Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
    have := hc6 ⟨canonicalMint (s.used ++ [canonicalMint s.used]), Sector.X, [1]⟩
      (List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_filter.mpr
        ⟨List.mem_append_right _ (List.mem_singleton_self _), decide_eq_true h0⟩),
        decide_eq_true h1⟩) rfl
    exact absurd (show supportIntersectionSize [1] [1] % 2 = 0 from this) (by decide)

/-- `lateRight` never applies: its `X [0]` row is minted second, so it cannot
    carry identifier `0`, and it meets `addStab Z [0]` with odd overlap. -/
theorem neverDefined_lateRight : NeverDefined lateRight := by
  intro s _ t h
  obtain ⟨u1, h1, h'⟩ := (eval_seq_iff _ _ s t).mp h
  obtain ⟨u2, h2, h''⟩ := (eval_seq_iff _ _ u1 t).mp h'
  obtain ⟨u3, h3, h'''⟩ := (eval_seq_iff _ _ u2 t).mp h''
  obtain ⟨u4, h4, _⟩ := (eval_seq_iff _ _ u3 t).mp h'''
  cases h1 with
  | add _ _ _ _ _ e1 _ =>
  cases h2 with
  | add _ _ _ _ _ e2 _ =>
  cases h3 with
  | delete _ _ e3 =>
  cases h4 with
  | add _ _ _ hc4 _ _ _ =>
  subst e1 e2 e3
  have h0 : canonicalMint (s.used ++ [canonicalMint s.used]) ≠ 0 :=
    Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (canonicalMint_lt_next s.used))
  have := hc4 ⟨canonicalMint (s.used ++ [canonicalMint s.used]), Sector.X, [0]⟩
    (List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_singleton_self _),
      decide_eq_true h0⟩) rfl
  exact absurd (show supportIntersectionSize [0] [0] % 2 = 0 from this) (by decide)

/-- Retirement on every input does not make two additions commute. -/
theorem not_cmdEquiv_lateSwap : ¬ CmdEquiv lateLeft lateRight := by
  intro h
  obtain ⟨t, ht⟩ := lateLeft_defined
  obtain ⟨t', ht'⟩ := (h equivProbeTwo equivProbeTwo_wf).1.mp ⟨t, ht⟩
  exact neverDefined_lateRight equivProbeTwo equivProbeTwo_wf t' ht'

end CodeCalculus
