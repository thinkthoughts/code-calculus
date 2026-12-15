import CodeCalculus.EquivalenceLaws

namespace CodeCalculus

/-!
# Deciding failure on the whole kernel fragment

`spec/OPERATIONAL_SEMANTICS.md` §4.73. This module continues
`EquivalenceLaws.lean`.

A kernel command (`C-SKIP`, `C-DELETE-CHECK`, `C-ADD-CHECK`, `C-SEQUENCE`) is
never-defined when it has no derivation on any well-formed state. §4.69.6
left this `open` on the whole fragment: a literal deletion names an input row
or a row an earlier addition minted, depending on the input's `used`. Here it
is decided by finitely many probes.

* **Binding classes.** Let `M` bound the deleted literals. The binding of
  every literal, and the identifier of every mint below `M`, depend on `used`
  only through `used ∩ [0, M)`. The probes are indexed by the subsets `U` of
  `[0, M)` (`filtersOf`).
* **Generic probes.** The probe `genProbe QA U` displays one `X` row per
  identifier of `U`, each on its own fresh qubit above the qubits `[0, QA)`
  the additions touch, with `used = U` (`genProbe_wf`).
* **Simulation.** If a kernel atom list runs on a well-formed state `s`, it
  runs on the probe of `s`'s class (`kRun_sim`). The invariant `Sim` relates
  the two runs: every probe row is either a generic row on a private qubit or
  has a row of `s` with the same sector and support; every literal displayed
  in `s` is displayed in the probe; the two `used` lists agree below `M`; and
  the probe's mints above `M` are consecutive and never exceed those of `s`,
  so the capacity premise transfers. A combination of probe rows equal to a
  new support uses no generic row, since the support misses every private
  qubit (`comboAt_drop_private`).
* **Decision.** `NeverDefined m` holds exactly when no probe of the class
  family admits the run (`neverDefined_kernel_iff`); the test
  `kernelDefinedB` is a Boolean computation, so `NeverDefined` is decidable on
  the kernel fragment (`neverDefinedKernelDecidable`).

What is not here: a decision procedure for `CmdEquiv` on the whole kernel
fragment. It is in `KernelEquivDecision.lean` (§4.73 Theorem 8, §4.78).
-/

/-! ## Kernel atoms as data -/

/-- A kernel atom: a literal deletion or an addition. -/
inductive KAtom where
  | del (r : Nat)
  | add (σ : Sector) (S : List Nat)
  deriving DecidableEq

def KAtom.toCmd : KAtom → Command
  | KAtom.del r => Command.delete r
  | KAtom.add σ S => Command.addStab σ S

/-- The kernel atoms of a command, left to right. -/
def kAtoms : Command → List KAtom
  | Command.delete r => [KAtom.del r]
  | Command.addStab σ S => [KAtom.add σ S]
  | Command.seq a b => kAtoms a ++ kAtoms b
  | _ => []

theorem atoms_eq_kAtoms {m : Command} (hk : KernelCmd m) :
    atoms m = (kAtoms m).map KAtom.toCmd := by
  induction hk with
  | skip => rfl
  | delete r => rfl
  | addStab σ S => rfl
  | @seq a b _ _ iha ihb =>
    show atoms a ++ atoms b = (kAtoms a ++ kAtoms b).map KAtom.toCmd
    rw [iha, ihb, List.map_append]

theorem eval_iff_kAtoms {m : Command} (hk : KernelCmd m) (s t : CodeState) :
    Eval m s t ↔ Eval (ofAtoms ((kAtoms m).map KAtom.toCmd)) s t := by
  rw [← atoms_eq_kAtoms hk]
  exact eval_iff_ofAtoms_atoms m s t

/-- The deleted literals of an atom list. -/
def kLits : List KAtom → List Nat
  | [] => []
  | KAtom.del r :: l => r :: kLits l
  | KAtom.add _ _ :: l => kLits l

/-- The qubits the additions of an atom list touch. -/
def kQubits : List KAtom → List Nat
  | [] => []
  | KAtom.del _ :: l => kQubits l
  | KAtom.add _ S :: l => S ++ kQubits l

/-! ## A decidable run predicate -/

/-- The premises of every atom along the run, on the states the run visits. -/
def KRunOK : CodeState → List KAtom → Prop
  | _, [] => True
  | s, KAtom.del r :: l => DisplayedGenerator r s ∧ KRunOK (deleteState s r) l
  | s, KAtom.add σ S :: l => AddPremises s σ S ∧ KRunOK (addState s σ S) l

def kRunOKDecidable : (s : CodeState) → (l : List KAtom) → Decidable (KRunOK s l)
  | _, [] => isTrue trivial
  | s, KAtom.del r :: l =>
      have := kRunOKDecidable (deleteState s r) l
      have : Decidable (DisplayedGenerator r s) :=
        decidable_of_iff _ displayed_iff_mem_ids.symm
      inferInstanceAs (Decidable (DisplayedGenerator r s ∧ KRunOK (deleteState s r) l))
  | s, KAtom.add σ S :: l =>
      have := kRunOKDecidable (addState s σ S) l
      inferInstanceAs (Decidable (AddPremises s σ S ∧ KRunOK (addState s σ S) l))

instance (s : CodeState) (l : List KAtom) : Decidable (KRunOK s l) := kRunOKDecidable s l

theorem wf_addState_of_premises {s : CodeState} {σ : Sector} {S : List Nat}
    (hwf : EncodingWellFormed s) (hp : AddPremises s σ S) :
    EncodingWellFormed (addState s σ S) :=
  wf_addState s σ S hwf hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1

/-- On a well-formed state, the run predicate is evaluation. -/
theorem kRunOK_iff : ∀ (l : List KAtom) (s : CodeState), EncodingWellFormed s →
    (KRunOK s l ↔ ∃ t, Eval (ofAtoms (l.map KAtom.toCmd)) s t)
  | [], s, _ => ⟨fun _ => ⟨s, Eval.skip s⟩, fun _ => trivial⟩
  | KAtom.del r :: l, s, hwf => by
      show DisplayedGenerator r s ∧ KRunOK (deleteState s r) l ↔
        ∃ t, Eval (Command.seq (Command.delete r) (ofAtoms (l.map KAtom.toCmd))) s t
      rw [kRunOK_iff l (deleteState s r) (wf_deleteState s r hwf)]
      constructor
      · rintro ⟨hd, t, ht⟩
        exact ⟨t, Eval.seq ((eval_delete_iff_of_wf hwf).mpr ⟨hd, rfl⟩) ht⟩
      · rintro ⟨t, ht⟩
        obtain ⟨u, h1, h2⟩ := (eval_seq_iff _ _ s t).mp ht
        obtain ⟨hd, rfl⟩ := (eval_delete_iff_of_wf hwf).mp h1
        exact ⟨hd, t, h2⟩
  | KAtom.add σ S :: l, s, hwf => by
      show AddPremises s σ S ∧ KRunOK (addState s σ S) l ↔
        ∃ t, Eval (Command.seq (Command.addStab σ S) (ofAtoms (l.map KAtom.toCmd))) s t
      constructor
      · rintro ⟨hp, hrest⟩
        obtain ⟨t, ht⟩ := (kRunOK_iff l _ (wf_addState_of_premises hwf hp)).mp hrest
        exact ⟨t, Eval.seq (eval_add_iff_premises.mpr ⟨hp, rfl⟩) ht⟩
      · rintro ⟨t, ht⟩
        obtain ⟨u, h1, h2⟩ := (eval_seq_iff _ _ s t).mp ht
        obtain ⟨hp, rfl⟩ := eval_add_iff_premises.mp h1
        exact ⟨hp, (kRunOK_iff l _ (wf_addState_of_premises hwf hp)).mpr ⟨t, h2⟩⟩

/-! ## The binding classes -/

/-- Every sublist of a list obtained by filtering it, enumerated. -/
def filtersOf : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => (filtersOf l).flatMap (fun f => [f, a :: f])

theorem filter_mem_filtersOf (p : Nat → Bool) : ∀ l : List Nat, l.filter p ∈ filtersOf l
  | [] => List.mem_singleton_self _
  | a :: l => by
      refine List.mem_flatMap.mpr ⟨l.filter p, filter_mem_filtersOf p l, ?_⟩
      cases hp : p a with
      | true =>
        rw [List.filter_cons_of_pos hp]
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
      | false =>
        rw [List.filter_cons_of_neg (by rw [hp]; exact Bool.false_ne_true)]
        exact List.mem_cons_self

theorem mem_filtersOf : ∀ (l f : List Nat), f ∈ filtersOf l →
    (∀ x ∈ f, x ∈ l) ∧ (l.Nodup → f.Nodup)
  | [], f, h => by
      rw [List.mem_singleton.mp h]
      exact ⟨fun _ hx => (nomatch hx), fun _ => List.nodup_nil⟩
  | a :: l, f, h => by
      obtain ⟨g, hg, hf⟩ := List.mem_flatMap.mp h
      obtain ⟨hsub, hnd⟩ := mem_filtersOf l g hg
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨fun x hx => List.mem_cons_of_mem a (hsub x hx),
          fun hl => hnd (List.nodup_cons.mp hl).2⟩
      · rw [List.mem_singleton.mp hf]
        refine ⟨fun x hx => ?_, fun hl => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hsub x hx)
        · have hl' := List.nodup_cons.mp hl
          exact List.nodup_cons.mpr ⟨fun ha => hl'.1 (hsub a ha), hnd hl'.2⟩

/-! ## The generic probe -/

/-- One `X` row per identifier of `U`, on the fresh qubits `QA, QA+1, …`,
    over the namespace `[0, QA + |U|)`, with `used = U`. -/
def genProbe (QA : Nat) (U : List Nat) : CodeState :=
  { Q := List.range (QA + U.length), rows := probeRows U QA, used := U }

theorem genProbe_wf (QA : Nat) {U : List Nat} (hU : U.Nodup) :
    EncodingWellFormed (genProbe QA U) := by
  have hids : (genProbe QA U).rows.map Row.id = U := probeRows_ids U QA
  have hmem := probeRows_mem U QA
  refine ⟨nodup_range_cf _, by rw [hids]; exact hU, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hids]
    exact List.all_eq_true.mpr (fun x hx => List.contains_iff_mem.mpr hx)
  · refine List.all_eq_true.mpr (fun row hrow => ?_)
    obtain ⟨_, i, hi, _, hlt⟩ := hmem row hrow
    rw [hi]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact List.contains_iff_mem.mpr (List.mem_range.mpr hlt)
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
    have hfind : rowById (genProbe QA U) row.id = some row :=
      find?_id_eq (by rw [hids]; exact hU) hrow
    unfold IndependentGenerator
    rw [hfind]
    obtain ⟨_, i, hi, _, hlt⟩ := hmem row hrow
    refine not_inSpanRows_of_fresh (q := i) (List.mem_range.mpr hlt)
      (by rw [hi]; exact List.mem_singleton_self i) ?_
    intro r hr hir
    obtain ⟨hr, hne⟩ := List.mem_filter.mp hr
    have hne' : r.id ≠ row.id := (of_decide_eq_true hne).2
    obtain ⟨_, i', hi', _, _⟩ := hmem r hr
    rw [hi', List.mem_singleton] at hir
    apply hne'
    rw [probeRows_support_inj U QA r row hr hrow (by rw [hi', hi, hir])]

/-! ## The simulation invariant -/

/-- A row all of whose qubits lie below `QA`. -/
def LowRow (QA : Nat) (ρ : Row) : Prop := ∀ q ∈ ρ.support, q < QA

/-- A generic probe row: an `X` row on one qubit at or above `QA` that no
    other row of the state touches. -/
def GenRow (QA : Nat) (v : CodeState) (ρ : Row) : Prop :=
  ρ.sector = Sector.X ∧ ∃ i, ρ.support = [i] ∧ QA ≤ i ∧ i ∈ v.Q ∧
    ∀ ρ' ∈ v.rows, i ∈ ρ'.support → ρ' = ρ

/-- A minted probe row: low, and matched by a row of `s` with the same sector
    and support whose identifier agrees below `M` and stays at or above `M`
    otherwise. -/
def MintRow (M QA : Nat) (s : CodeState) (ρ : Row) : Prop :=
  LowRow QA ρ ∧ ∃ r' ∈ s.rows, r'.sector = ρ.sector ∧ r'.support = ρ.support ∧
    (ρ.id < M → r'.id = ρ.id) ∧ (M ≤ ρ.id → M ≤ r'.id)

/-- The probe state `v` simulates the state `s`. -/
structure Sim (M QA : Nat) (s v : CodeState) : Prop where
  hQ : ∃ NQ, v.Q = List.range NQ ∧ QA ≤ NQ
  rows : ∀ ρ ∈ v.rows, GenRow QA v ρ ∨ MintRow M QA s ρ
  disp : ∀ r, r < M → DisplayedGenerator r s → DisplayedGenerator r v
  low : ∀ x, x < M → (x ∈ v.used ↔ x ∈ s.used)
  high : ∃ k, (∀ x, M ≤ x → (x ∈ v.used ↔ x < M + k)) ∧
    M + k ≤ canonicalMint (s.used ++ List.range M)

/-! ### The mints -/

theorem all_lt_mem_of_le_mint {W : List Nat} {M : Nat} (h : M ≤ canonicalMint W) :
    ∀ x, x < M → x ∈ W :=
  fun x hx => List.contains_iff_mem.mp (canonicalMint_least W x (Nat.lt_of_lt_of_le hx h))

theorem mint_append_range_eq {W : List Nat} {M : Nat} (h : M ≤ canonicalMint W) :
    canonicalMint (W ++ List.range M) = canonicalMint W :=
  canonicalMint_congr (fun x =>
    ⟨fun hx => (List.mem_append.mp hx).elim id
        (fun hr => all_lt_mem_of_le_mint h x (List.mem_range.mp hr)),
     fun hx => List.mem_append_left _ hx⟩)

theorem mint_low_eq {M : Nat} {V W : List Nat} (hlow : ∀ x, x < M → (x ∈ V ↔ x ∈ W))
    (h : canonicalMint W < M) : canonicalMint V = canonicalMint W :=
  canonicalMint_eq_of
    (fun n hn => (hlow n (Nat.lt_trans hn h)).mpr
      (List.contains_iff_mem.mp (canonicalMint_least W n hn)))
    (fun hm => canonicalMint_fresh W (List.contains_iff_mem.mpr ((hlow _ h).mp hm)))

theorem mint_high_eq {M k : Nat} {V W : List Nat} (hlow : ∀ x, x < M → (x ∈ V ↔ x ∈ W))
    (hhigh : ∀ x, M ≤ x → (x ∈ V ↔ x < M + k)) (h : M ≤ canonicalMint W) :
    canonicalMint V = M + k := by
  refine canonicalMint_eq_of (fun n hn => ?_)
    (fun hm => Nat.lt_irrefl _ ((hhigh _ (Nat.le_add_right M k)).mp hm))
  rcases Nat.lt_or_ge n M with hnM | hnM
  · exact (hlow n hnM).mpr (all_lt_mem_of_le_mint h n hnM)
  · exact (hhigh n hnM).mpr hn

theorem mint_range_ge (W : List Nat) (M : Nat) : M ≤ canonicalMint (W ++ List.range M) := by
  refine Nat.le_of_not_lt (fun h => canonicalMint_fresh (W ++ List.range M) ?_)
  exact List.contains_iff_mem.mpr (List.mem_append_right _ (List.mem_range.mpr h))

theorem nodup_of_nodup_map_id : ∀ {l : List Row}, (l.map Row.id).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | r :: rs, h => by
      have h' := List.nodup_cons.mp h
      exact List.nodup_cons.mpr
        ⟨fun hr => h'.1 (List.mem_map.mpr ⟨r, hr, rfl⟩), nodup_of_nodup_map_id h'.2⟩

/-! ### Dropping the private rows from a combination -/

/-- Decidable form of `LowRow`. -/
def lowB (QA : Nat) (ρ : Row) : Bool := ρ.support.all (fun q => decide (q < QA))

theorem lowRow_of_lowB {QA : Nat} {ρ : Row} (h : lowB QA ρ = true) : LowRow QA ρ :=
  fun q hq => of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem lowB_of_lowRow {QA : Nat} {ρ : Row} (h : LowRow QA ρ) : lowB QA ρ = true :=
  List.all_eq_true.mpr (fun q hq => decide_eq_true (h q hq))

/-- A combination equal to a target that vanishes above `QA` uses no row on a
    private qubit above `QA`. -/
theorem comboAt_drop_private (QA : Nat) (Q : List Nat) :
    ∀ (rows : List Row) (c : List Bool) (f : Nat → Bool), rows.Nodup →
      (∀ ρ ∈ rows, LowRow QA ρ ∨ ∃ i, ρ.support = [i] ∧ QA ≤ i ∧ i ∈ Q ∧
        ∀ ρ' ∈ rows, i ∈ ρ'.support → ρ' = ρ) →
      (∀ q ∈ Q, QA ≤ q → f q = false) →
      c.length = rows.length →
      (∀ q ∈ Q, comboAt rows c q = f q) →
      ∃ c', c'.length = (rows.filter (lowB QA)).length ∧
        ∀ q ∈ Q, comboAt (rows.filter (lowB QA)) c' q = f q
  | [], _, f, _, _, _, _, heq => ⟨[], rfl, fun q hq => heq q hq⟩
  | _ :: _, [], _, _, _, _, hc, _ => by cases hc
  | ρ :: rs, b :: cs, f, hnd, hrows, hf, hc, heq => by
      have hnd' := List.nodup_cons.mp hnd
      have hcs : cs.length = rs.length := by simpa using hc
      have hrs : ∀ ρ' ∈ rs, LowRow QA ρ' ∨ ∃ i, ρ'.support = [i] ∧ QA ≤ i ∧ i ∈ Q ∧
          ∀ ρ'' ∈ rs, i ∈ ρ''.support → ρ'' = ρ' := by
        intro ρ' hρ'
        rcases hrows ρ' (List.mem_cons_of_mem _ hρ') with hl | ⟨i, hi, hQi, hiQ, hpriv⟩
        · exact Or.inl hl
        · exact Or.inr ⟨i, hi, hQi, hiQ, fun ρ'' h'' => hpriv ρ'' (List.mem_cons_of_mem _ h'')⟩
      cases hlow : lowB QA ρ with
      | true =>
        have hρlow := lowRow_of_lowB hlow
        let f' : Nat → Bool := fun q => f q != (b && ρ.support.contains q)
        have heq' : ∀ q ∈ Q, comboAt rs cs q = f' q := by
          intro q hq
          have h1 := heq q hq
          cases b with
          | true =>
            change (ρ.support.contains q != comboAt rs cs q) = f q at h1
            show comboAt rs cs q = (f q != (true && ρ.support.contains q))
            rw [← h1]
            cases ρ.support.contains q <;> cases comboAt rs cs q <;> rfl
          | false =>
            change comboAt rs cs q = f q at h1
            show comboAt rs cs q = (f q != (false && ρ.support.contains q))
            rw [h1]
            cases f q <;> rfl
        have hf' : ∀ q ∈ Q, QA ≤ q → f' q = false := by
          intro q hq hqa
          show (f q != (b && ρ.support.contains q)) = false
          have hnc : ρ.support.contains q = false := by
            cases hcq : ρ.support.contains q with
            | false => rfl
            | true =>
              exact absurd (hρlow q (List.contains_iff_mem.mp hcq)) (Nat.not_lt_of_le hqa)
          rw [hf q hq hqa, hnc]
          cases b <;> rfl
        obtain ⟨c', hc', heq''⟩ := comboAt_drop_private QA Q rs cs f' hnd'.2 hrs hf' hcs heq'
        refine ⟨b :: c', ?_, fun q hq => ?_⟩
        · rw [List.filter_cons_of_pos hlow]
          simp [hc']
        · rw [List.filter_cons_of_pos hlow]
          have h2 := heq'' q hq
          cases b with
          | true =>
            show (ρ.support.contains q != comboAt (rs.filter (lowB QA)) c' q) = f q
            rw [h2]
            show (ρ.support.contains q != (f q != (true && ρ.support.contains q))) = f q
            cases ρ.support.contains q <;> cases f q <;> rfl
          | false =>
            show comboAt (rs.filter (lowB QA)) c' q = f q
            rw [h2]
            show (f q != (false && ρ.support.contains q)) = f q
            cases f q <;> rfl
      | false =>
        rcases hrows ρ List.mem_cons_self with hl | ⟨i, hi, hQi, hiQ, hpriv⟩
        · rw [lowB_of_lowRow hl] at hlow
          cases hlow
        · have hfresh : ∀ r ∈ rs, i ∉ r.support := by
            intro r hr hir
            have := hpriv r (List.mem_cons_of_mem _ hr) hir
            subst this
            exact hnd'.1 hr
          have hb : b = false := by
            have h1 := heq i hiQ
            rw [hf i hiQ hQi] at h1
            cases b with
            | false => rfl
            | true =>
              change (ρ.support.contains i != comboAt rs cs i) = false at h1
              rw [comboAt_eq_false_of_fresh rs cs hfresh, hi] at h1
              have : [i].contains i = true := List.contains_iff_mem.mpr (List.mem_singleton_self i)
              rw [this] at h1
              cases h1
          subst hb
          rw [List.filter_cons_of_neg (by rw [hlow]; exact Bool.false_ne_true)]
          exact comboAt_drop_private QA Q rs cs f hnd'.2 hrs hf hcs (fun q hq => heq q hq)

/-! ### The two steps -/

theorem sim_delete {M QA : Nat} {s v : CodeState} {r : Nat} (hsim : Sim M QA s v)
    (hr : r < M) (hd : DisplayedGenerator r s) :
    DisplayedGenerator r v ∧ Sim M QA (deleteState s r) (deleteState v r) := by
  refine ⟨hsim.disp r hr hd, ⟨hsim.hQ, fun ρ hρ => ?_, fun x hx hdx => ?_, hsim.low, hsim.high⟩⟩
  · obtain ⟨hρv, hne⟩ := List.mem_filter.mp hρ
    have hne' : ρ.id ≠ r := of_decide_eq_true hne
    rcases hsim.rows ρ hρv with ⟨hsec, i, hi, hQi, hiQ, hpriv⟩ | ⟨hl, r', hr', hsec, hsup, hid1, hid2⟩
    · exact Or.inl ⟨hsec, i, hi, hQi, hiQ, fun ρ' h' => hpriv ρ' (List.mem_filter.mp h').1⟩
    · refine Or.inr ⟨hl, r', List.mem_filter.mpr ⟨hr', decide_eq_true ?_⟩, hsec, hsup, hid1, hid2⟩
      intro hr'r
      rcases Nat.lt_or_ge ρ.id M with hlt | hge
      · exact hne' ((hid1 hlt).symm.trans hr'r)
      · exact Nat.lt_irrefl r (Nat.lt_of_lt_of_le hr (hr'r ▸ hid2 hge))
  · obtain ⟨hdx', hxr⟩ := displayed_deleteState_iff.mp hdx
    exact displayed_deleteState_iff.mpr ⟨hsim.disp x hx hdx', hxr⟩

theorem sim_add {M QA : Nat} {s v : CodeState} {σ : Sector} {S : List Nat}
    (hsim : Sim M QA s v) (hv : EncodingWellFormed v) (hS : ∀ q ∈ S, q < QA)
    (hp : AddPremises s σ S) :
    AddPremises v σ S ∧ Sim M QA (addState s σ S) (addState v σ S) := by
  obtain ⟨NQ, hQ, hQA⟩ := hsim.hQ
  obtain ⟨k, hhigh, hk⟩ := hsim.high
  obtain ⟨hsub, hnd, hsrt, hcomm, hspan, hcap⟩ := hp
  -- the two mints
  have hab : (canonicalMint s.used < M ∧ canonicalMint v.used = canonicalMint s.used) ∨
      (M ≤ canonicalMint s.used ∧ canonicalMint v.used = M + k ∧
        M + k ≤ canonicalMint s.used) := by
    rcases Nat.lt_or_ge (canonicalMint s.used) M with h | h
    · exact Or.inl ⟨h, mint_low_eq hsim.low h⟩
    · exact Or.inr ⟨h, mint_high_eq hsim.low hhigh h, by rw [← mint_append_range_eq h]; exact hk⟩
  have hab_le : canonicalMint v.used ≤ canonicalMint s.used := by
    rcases hab with ⟨_, he⟩ | ⟨_, he, hle⟩
    · exact Nat.le_of_eq he
    · rw [he]; exact hle
  have hqv : ∀ q, q < QA → q ∈ v.Q := fun q hq => by
    rw [hQ]; exact List.mem_range.mpr (Nat.lt_of_lt_of_le hq hQA)
  refine ⟨⟨fun q hq => hqv q (hS q hq), hnd, hsrt, ?_, ?_, Nat.lt_of_le_of_lt hab_le hcap⟩, ?_⟩
  · -- commutation
    intro row hrow hs
    rcases hsim.rows row hrow with ⟨_, i, hi, hQi, _, _⟩ | ⟨_, r', hr', hsec, hsup, _, _⟩
    · rw [hi, supportIntersectionSize_eq_zero S [i] (fun q hq hqi => by
        rw [List.mem_singleton.mp hqi] at hq
        exact Nat.lt_irrefl i (Nat.lt_of_lt_of_le (hS i hq) hQi))]
    · rw [← hsup]
      exact hcomm r' hr' (by rw [hsec]; exact hs)
  · -- independence
    intro hin
    apply hspan
    obtain ⟨c, hc, heq⟩ := (inSpanRows_rowVector_iff_comboAt _ _ _).mp hin
    have hndv : (sectorRows v σ).Nodup :=
      (nodup_of_nodup_map_id hv.2.1).filter _
    obtain ⟨c', hc', heq'⟩ := comboAt_drop_private QA v.Q (sectorRows v σ) c
      (fun q => S.contains q) hndv
      (fun ρ hρ => by
        have hρv := (List.mem_filter.mp hρ).1
        rcases hsim.rows ρ hρv with ⟨_, i, hi, hQi, hiQ, hpriv⟩ | ⟨hl, _⟩
        · exact Or.inr ⟨i, hi, hQi, hiQ, fun ρ' h' => hpriv ρ' (List.mem_filter.mp h').1⟩
        · exact Or.inl hl)
      (fun q _ hqa => by
        cases hcq : S.contains q with
        | false => rfl
        | true =>
          exact absurd (hS q (List.contains_iff_mem.mp hcq)) (Nat.not_lt_of_le hqa))
      hc heq
    have hlowrows : ∀ ρ ∈ (sectorRows v σ).filter (lowB QA),
        ∃ r' ∈ sectorRows s σ, r'.support = ρ.support := by
      intro ρ hρ
      obtain ⟨hρs, hlb⟩ := List.mem_filter.mp hρ
      obtain ⟨hρv, hsecρ⟩ := List.mem_filter.mp hρs
      rcases hsim.rows ρ hρv with ⟨_, i, hi, hQi, _, _⟩ | ⟨_, r', hr', hsec, hsup, _, _⟩
      · have := lowRow_of_lowB hlb i (by rw [hi]; exact List.mem_singleton_self i)
        exact absurd this (Nat.not_lt_of_le hQi)
      · refine ⟨r', List.mem_filter.mpr ⟨hr', ?_⟩, hsup⟩
        rw [hsec]
        exact hsecρ
    refine inSpanRows_mono_support s.Q hlowrows _
      ((inSpanRows_rowVector_iff_comboAt _ _ _).mpr ⟨c', hc', fun q hq => ?_⟩)
    rcases Nat.lt_or_ge q QA with hqa | hqa
    · exact heq' q (hqv q hqa)
    · rw [comboAt_eq_false_of_fresh _ c' (fun ρ hρ hqρ =>
        Nat.lt_irrefl q (Nat.lt_of_lt_of_le
          (lowRow_of_lowB (List.mem_filter.mp hρ).2 q hqρ) hqa))]
      show false = S.contains q
      cases hcq : S.contains q with
      | false => rfl
      | true => exact absurd (hS q (List.contains_iff_mem.mp hcq)) (Nat.not_lt_of_le hqa)
  · -- the invariant after the step
    have hnewS : (⟨canonicalMint s.used, σ, S⟩ : Row) ∈ (addState s σ S).rows :=
      List.mem_append_right _ (List.mem_singleton_self _)
    refine ⟨⟨NQ, hQ, hQA⟩, fun ρ hρ => ?_, fun x hx hdx => ?_, fun x hx => ?_, ?_⟩
    · rcases List.mem_append.mp hρ with hρ | hρ
      · rcases hsim.rows ρ hρ with ⟨hsec, i, hi, hQi, hiQ, hpriv⟩ |
          ⟨hl, r', hr', hsec, hsup, hid1, hid2⟩
        · refine Or.inl ⟨hsec, i, hi, hQi, hiQ, fun ρ' h' hiρ' => ?_⟩
          rcases List.mem_append.mp h' with h' | h'
          · exact hpriv ρ' h' hiρ'
          · rw [List.mem_singleton.mp h'] at hiρ'
            exact absurd (hS i hiρ') (Nat.not_lt_of_le hQi)
        · exact Or.inr ⟨hl, r', List.mem_append_left _ hr', hsec, hsup, hid1, hid2⟩
      · rw [List.mem_singleton.mp hρ]
        refine Or.inr ⟨hS, _, hnewS, rfl, rfl, fun hlt => ?_, fun hge => ?_⟩
        · rcases hab with ⟨_, he⟩ | ⟨_, he, _⟩
          · exact he.symm
          · have hlt' : canonicalMint v.used < M := hlt
            rw [he] at hlt'
            exact absurd hlt' (Nat.not_lt_of_le (Nat.le_add_right M k))
        · rcases hab with ⟨_, he⟩ | ⟨h, _, _⟩
          · show M ≤ canonicalMint s.used
            rw [← he]; exact hge
          · exact h
    · obtain ⟨row, hrow, hid⟩ := hdx
      rcases List.mem_append.mp hrow with hrow | hrow
      · obtain ⟨row', hrow', hid'⟩ := hsim.disp x hx ⟨row, hrow, hid⟩
        exact ⟨row', List.mem_append_left _ hrow', hid'⟩
      · rw [List.mem_singleton.mp hrow] at hid
        refine ⟨⟨canonicalMint v.used, σ, S⟩,
          List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        show canonicalMint v.used = x
        rcases hab with ⟨_, he⟩ | ⟨h, _, _⟩
        · rw [he]; exact hid
        · have hid' : canonicalMint s.used = x := hid
          exact absurd hx (by rw [← hid']; exact Nat.not_lt_of_le h)
    · show x ∈ v.used ++ [canonicalMint v.used] ↔ x ∈ s.used ++ [canonicalMint s.used]
      rw [List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton, hsim.low x hx]
      rcases hab with ⟨_, he⟩ | ⟨h, he, _⟩
      · rw [he]
      · rw [he]
        constructor
        · rintro (h1 | h1)
          · exact Or.inl h1
          · exact absurd hx (by rw [h1]; exact Nat.not_lt_of_le (Nat.le_add_right M k))
        · rintro (h1 | h1)
          · exact Or.inl h1
          · exact absurd hx (by rw [h1]; exact Nat.not_lt_of_le h)
    · rcases hab with ⟨h, he⟩ | ⟨h, he, hle⟩
      · refine ⟨k, fun x hx => ?_, ?_⟩
        · show x ∈ v.used ++ [canonicalMint v.used] ↔ _
          rw [List.mem_append, List.mem_singleton, ← hhigh x hx]
          constructor
          · rintro (h1 | h1)
            · exact h1
            · rw [h1, he] at hx
              exact absurd h (Nat.not_lt_of_le hx)
          · exact Or.inl
        · show M + k ≤ canonicalMint ((s.used ++ [canonicalMint s.used]) ++ List.range M)
          rw [canonicalMint_congr (b := s.used ++ List.range M) (fun x => by
            simp only [List.mem_append, List.mem_singleton, List.mem_range]
            constructor
            · rintro ((h1 | h1) | h1)
              · exact Or.inl h1
              · exact Or.inr (h1 ▸ h)
              · exact Or.inr h1
            · rintro (h1 | h1)
              · exact Or.inl (Or.inl h1)
              · exact Or.inr h1)]
          exact hk
      · refine ⟨k + 1, fun x hx => ?_, ?_⟩
        · show x ∈ v.used ++ [canonicalMint v.used] ↔ _
          rw [List.mem_append, List.mem_singleton, hhigh x hx, he, Nat.add_succ]
          constructor
          · rintro (h1 | h1)
            · exact Nat.lt_succ_of_lt h1
            · rw [h1]; exact Nat.lt_succ_self _
          · intro h1
            rcases Nat.lt_or_ge x (M + k) with h2 | h2
            · exact Or.inl h2
            · exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ h1) h2)
        · show M + (k + 1) ≤ canonicalMint ((s.used ++ [canonicalMint s.used]) ++ List.range M)
          have hb : canonicalMint (s.used ++ List.range M) = canonicalMint s.used :=
            mint_append_range_eq h
          have hlt := canonicalMint_lt_next (s.used ++ List.range M)
          rw [hb] at hlt
          rw [canonicalMint_congr (b := (s.used ++ List.range M) ++ [canonicalMint s.used])
            (fun x => by
              simp only [List.mem_append, List.mem_singleton]
              constructor
              · rintro ((h1 | h1) | h1)
                · exact Or.inl (Or.inl h1)
                · exact Or.inr h1
                · exact Or.inl (Or.inr h1)
              · rintro ((h1 | h1) | h1)
                · exact Or.inl (Or.inl h1)
                · exact Or.inr h1
                · exact Or.inl (Or.inr h1))]
          exact Nat.lt_of_le_of_lt hle hlt

/-! ### The run -/

theorem kRun_sim {M QA : Nat} : ∀ (l : List KAtom) {s v : CodeState},
    (∀ r ∈ kLits l, r < M) → (∀ q ∈ kQubits l, q < QA) →
    EncodingWellFormed v → Sim M QA s v → KRunOK s l → KRunOK v l
  | [], _, _, _, _, _, _, _ => trivial
  | KAtom.del r :: l, s, v, hL, hQb, hv, hsim, ⟨hd, hrest⟩ => by
      obtain ⟨hdv, hsim'⟩ := sim_delete hsim (hL r List.mem_cons_self) hd
      exact ⟨hdv, kRun_sim l (fun r' h => hL r' (List.mem_cons_of_mem _ h)) hQb
        (wf_deleteState v r hv) hsim' hrest⟩
  | KAtom.add σ S :: l, s, v, hL, hQb, hv, hsim, ⟨hp, hrest⟩ => by
      obtain ⟨hpv, hsim'⟩ := sim_add hsim hv (fun q hq => hQb q (List.mem_append_left _ hq)) hp
      exact ⟨hpv, kRun_sim l hL (fun q hq => hQb q (List.mem_append_right _ hq))
        (wf_addState_of_premises hv hpv) hsim' hrest⟩

/-- The binding class of a state: its used identifiers below `M`. -/
def bindingClass (M : Nat) (s : CodeState) : List Nat :=
  (List.range M).filter (fun x => s.used.contains x)

theorem sim_genProbe (M QA : Nat) {s : CodeState} (hs : EncodingWellFormed s) :
    Sim M QA s (genProbe QA (bindingClass M s)) := by
  have hmemU : ∀ x, x ∈ bindingClass M s ↔ x < M ∧ x ∈ s.used := by
    intro x
    unfold bindingClass
    rw [List.mem_filter, List.mem_range, List.contains_iff_mem]
  refine ⟨⟨_, rfl, Nat.le_add_right _ _⟩, fun ρ hρ => ?_, fun r hr hd => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨hsec, i, hi, hQi, hlt⟩ := probeRows_mem _ QA ρ hρ
    refine Or.inl ⟨hsec, i, hi, hQi, List.mem_range.mpr hlt, fun ρ' h' hi' => ?_⟩
    obtain ⟨_, i', hi'', _, _⟩ := probeRows_mem _ QA ρ' h'
    rw [hi'', List.mem_singleton] at hi'
    exact probeRows_support_inj _ QA ρ' ρ h' hρ (by rw [hi'', hi, hi'])
  · obtain ⟨row, hrow, hid⟩ := hd
    have hru : r ∈ bindingClass M s :=
      (hmemU r).mpr ⟨hr, hid ▸ ids_subset_used_of_wf hs row hrow⟩
    refine displayed_iff_mem_ids.mpr ?_
    show r ∈ (probeRows (bindingClass M s) QA).map Row.id
    rw [probeRows_ids]
    exact hru
  · show x ∈ bindingClass M s ↔ x ∈ s.used
    rw [hmemU]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  · refine ⟨0, fun x hx => ?_, mint_range_ge s.used M⟩
    show x ∈ bindingClass M s ↔ x < M + 0
    rw [hmemU, Nat.add_zero]
    exact ⟨fun h => h.1, fun h => absurd hx (Nat.not_le_of_lt h)⟩

/-! ## The decision -/

/-- Some probe of the class family admits the run of the atoms. -/
def kernelDefinedB (m : Command) : Bool :=
  (filtersOf (List.range (bound (kLits (kAtoms m))))).any
    (fun U => decide (KRunOK (genProbe (bound (kQubits (kAtoms m))) U) (kAtoms m)))

/-- A kernel command has a derivation on some well-formed state exactly when
    one of its finitely many generic probes admits it. -/
theorem exists_eval_iff_kernelDefinedB {m : Command} (hk : KernelCmd m) :
    (∃ s t, EncodingWellFormed s ∧ Eval m s t) ↔ kernelDefinedB m = true := by
  constructor
  · rintro ⟨s, t, hs, h⟩
    have hrun : KRunOK s (kAtoms m) :=
      (kRunOK_iff _ s hs).mpr ⟨t, (eval_iff_kAtoms hk s t).mp h⟩
    refine List.any_eq_true.mpr ⟨bindingClass _ s, filter_mem_filtersOf _ _, decide_eq_true ?_⟩
    exact kRun_sim (kAtoms m) (fun r hr => mem_lt_bound _ r hr)
      (fun q hq => mem_lt_bound _ q hq)
      (genProbe_wf _ ((mem_filtersOf _ _ (filter_mem_filtersOf _ _)).2 (nodup_range_cf _)))
      (sim_genProbe _ _ hs) hrun
  · intro h
    obtain ⟨U, hU, hrun⟩ := List.any_eq_true.mp h
    have hwf := genProbe_wf (bound (kQubits (kAtoms m)))
      ((mem_filtersOf _ U hU).2 (nodup_range_cf _))
    obtain ⟨t, ht⟩ := (kRunOK_iff _ _ hwf).mp (of_decide_eq_true hrun)
    exact ⟨_, t, hwf, (eval_iff_kAtoms hk _ t).mpr ht⟩

/-- Failure is decided on the whole kernel fragment. -/
theorem neverDefined_kernel_iff {m : Command} (hk : KernelCmd m) :
    NeverDefined m ↔ kernelDefinedB m = false := by
  constructor
  · intro hnd
    cases hb : kernelDefinedB m with
    | false => rfl
    | true =>
      obtain ⟨s, t, hs, h⟩ := (exists_eval_iff_kernelDefinedB hk).mpr hb
      exact absurd h (hnd s hs t)
  · intro hb s hs t h
    rw [(exists_eval_iff_kernelDefinedB hk).mp ⟨s, t, hs, h⟩] at hb
    cases hb

def neverDefinedKernelDecidable {m : Command} (hk : KernelCmd m) : Decidable (NeverDefined m) :=
  decidable_of_iff _ (neverDefined_kernel_iff hk).symm

/-! ## Instances -/

/-- A mixed command that is never-defined, which neither earlier fragment
    covers: the first `delete 0` needs `0 ∈ used`, so the addition mints
    another identifier and the second `delete 0` finds no row. -/
def deleteAddDelete : Command :=
  Command.seq (Command.delete 0)
    (Command.seq (Command.addStab Sector.X [0]) (Command.delete 0))

theorem neverDefined_deleteAddDelete : NeverDefined deleteAddDelete :=
  (neverDefined_kernel_iff
    (KernelCmd.seq (KernelCmd.delete 0)
      (KernelCmd.seq (KernelCmd.addStab Sector.X [0]) (KernelCmd.delete 0)))).mpr (by decide)

/-- The literal deletion binds to the minted row on the class `used ∩ [0,1) = ∅`. -/
theorem not_neverDefined_addDelete :
    ¬ NeverDefined (Command.seq (Command.addStab Sector.X [0]) (Command.delete 0)) := by
  rw [neverDefined_kernel_iff (KernelCmd.seq (KernelCmd.addStab Sector.X [0])
    (KernelCmd.delete 0))]
  decide

/-- The test reproduces `neverDefined_lateRight` of §4.69.3. -/
theorem kernelDefinedB_lateRight : kernelDefinedB lateRight = false := by decide

/-- The test reproduces `not_neverDefined_retiredSwapLeft` of §4.69.3. -/
theorem kernelDefinedB_retiredSwapLeft : kernelDefinedB retiredSwapLeft = true := by decide

end CodeCalculus
