import CodeCalculus.ExactReachability
import CodeCalculus.KernelPermutation
import CodeCalculus.ExactDistance
import CodeCalculus.ExactPeel
import CodeCalculus.Locality
import CodeCalculus.WellFormedBool
import CodeCalculus.EvalWellFormedness

namespace CodeCalculus

open CodeCalculus.Locality

/-!
# Constrained reachability

Mechanizes part of `spec/OPERATIONAL_SEMANTICS.md` §4.77.

A path is an evaluation of a command built by `C-SEQUENCE` from atomic moves.
`Along φ m s t` says that `m` evaluates `s` to `t` and that every state the
evaluation visits, the two endpoints included, satisfies `φ`. Constrained
reachability `ConstrainedReach F φ c1 c2` is the existence of such a path for
a command of the fragment `F` that ends at a state agreeing with `c2` on
display (`SameDisplay`, the relation `≃` of §4.59).

* `along_forward`, `along_backward`: a predicate preserved by every move of a
  fragment, or reflected by every move, holds along every path of the
  fragment from (to) a state that satisfies it.
* `kernel_valley_reach`: if deletions preserve `φ` and additions reflect it,
  the delete-all-then-add-all path of §4.17 stays inside `φ`.
* `kernel_k_ge_reach`, `kernel_w_le_reach`, `elementary_w_le_reach`: the
  constraints `k ≥ k0` and `w ≤ w0` do not restrict reachability.
* `along_kernel_k_frozen`: under `k = k0` throughout, a kernel path does not
  move. `k_le_zero_counterexample` is a reachable pair that is not reachable
  under `k ≤ 0`.
* `along_add_then_delete`: every add-then-delete kernel path between two
  states of distance at least `t0` stays at distance at least `t0`.
* `lowWeight_persists`: along a kernel path whose states all have
  σ-distance at least `t0`, every σ-stabilizer of weight below `t0` stays a
  σ-stabilizer. `distance_counterexample` is a reachable pair that is not
  reachable under `d ≥ 2`.

No result here establishes non-reachability by search: the negative results
are proved for every command of the fragment.
-/

/-! ## Paths and the predicate along them -/

/-- A command whose head is not `C-SEQUENCE`. -/
def AtomicCmd : Command → Prop
  | .seq _ _ => False
  | _ => True

/-- `m` evaluates `s` to `t`, and every state the evaluation visits satisfies
    `φ`: both endpoints of each atomic move, and the intermediate state of
    each `C-SEQUENCE`. -/
inductive Along (φ : CodeState → Prop) : Command → CodeState → CodeState → Prop where
  | atom {m : Command} {s t : CodeState} :
      AtomicCmd m → Eval m s t → φ s → φ t → Along φ m s t
  | seq {m1 m2 : Command} {s u t : CodeState} :
      Along φ m1 s u → Along φ m2 u t → Along φ (.seq m1 m2) s t

theorem Along.eval {φ : CodeState → Prop} {m : Command} {s t : CodeState}
    (h : Along φ m s t) : Eval m s t := by
  induction h with
  | atom _ he _ _ => exact he
  | seq _ _ ih1 ih2 => exact Eval.seq ih1 ih2

theorem Along.src {φ : CodeState → Prop} {m : Command} {s t : CodeState}
    (h : Along φ m s t) : φ s := by
  induction h with
  | atom _ _ hs _ => exact hs
  | seq _ _ ih1 _ => exact ih1

theorem Along.tgt {φ : CodeState → Prop} {m : Command} {s t : CodeState}
    (h : Along φ m s t) : φ t := by
  induction h with
  | atom _ _ _ ht => exact ht
  | seq _ _ _ ih2 => exact ih2

theorem Along.mono {φ ψ : CodeState → Prop} (hφψ : ∀ c, φ c → ψ c) {m : Command}
    {s t : CodeState} (h : Along φ m s t) : Along ψ m s t := by
  induction h with
  | atom ha he hs ht => exact Along.atom ha he (hφψ _ hs) (hφψ _ ht)
  | seq _ _ ih1 ih2 => exact Along.seq ih1 ih2

/-- Constrained reachability `c1 ⇝_φ c2` over the fragment `F`, up to
    agreement on display. -/
def ConstrainedReach (F : Command → Prop) (φ : CodeState → Prop) (c1 c2 : CodeState) : Prop :=
  ∃ m t, F m ∧ Along φ m c1 t ∧ EncodingWellFormed t ∧ SameDisplay t c2

/-- The kernel fragment: `C-SKIP`, `C-DELETE-CHECK`, `C-ADD-CHECK`, and
    `C-SEQUENCE`. -/
abbrev KernelFrag : Command → Prop := Uses true true false false

theorem graftFree_of_elementary : ∀ m : Command, Elementary m → GraftFree m
  | .skip, _ => trivial
  | .delete _, _ => trivial
  | .addStab _ _, _ => trivial
  | .puncture _, _ => trivial
  | .extend _ _, _ => trivial
  | .seq a b, h => ⟨graftFree_of_elementary a h.1, graftFree_of_elementary b h.2⟩
  | .graft _ _ _, h => False.elim h
  | .peel _ _ _, h => False.elim h
  | .hadamard _, h => False.elim h
  | .rebase _ _, h => False.elim h
  | .cnotSwap _, h => False.elim h
  | .split _ _, h => False.elim h
  | .relabel _, h => False.elim h
  | .decouple _ _ _ _ _ _, h => False.elim h

theorem graftFree_of_uses {del add punct ext : Bool} (m : Command)
    (h : Uses del add punct ext m) : GraftFree m :=
  graftFree_of_elementary m (uses_elementary m h)

/-! ## Invariant and co-invariant predicates -/

/-- If every atomic move of the fragment preserves `φ` on well-formed states,
    then `φ` holds along every path of the fragment from a well-formed state
    that satisfies it. -/
theorem along_forward {del add punct ext : Bool} (φ : CodeState → Prop)
    (hstep : ∀ m s t, Uses del add punct ext m → AtomicCmd m → Eval m s t →
      EncodingWellFormed s → φ s → φ t) :
    ∀ m : Command, ∀ {s t : CodeState}, Uses del add punct ext m → Eval m s t →
      EncodingWellFormed s → φ s → Along φ m s t := by
  intro m
  induction m with
  | seq m1 m2 ih1 ih2 =>
      intro s t hm h hwf hφ
      cases h with
      | seq h1 h2 =>
          have a1 := ih1 hm.1 h1 hwf hφ
          have hwf' := wf_of_eval (graftFree_of_uses _ hm.1) h1 hwf
          exact Along.seq a1 (ih2 hm.2 h2 hwf' a1.tgt)
  | _ =>
      intro s t hm h hwf hφ
      exact Along.atom trivial h hφ (hstep _ _ _ hm trivial h hwf hφ)

/-- If every atomic move of the fragment reflects `φ` on well-formed states,
    then `φ` holds along every path of the fragment from a well-formed state
    to a state that satisfies it. -/
theorem along_backward {del add punct ext : Bool} (φ : CodeState → Prop)
    (hstep : ∀ m s t, Uses del add punct ext m → AtomicCmd m → Eval m s t →
      EncodingWellFormed s → φ t → φ s) :
    ∀ m : Command, ∀ {s t : CodeState}, Uses del add punct ext m → Eval m s t →
      EncodingWellFormed s → φ t → Along φ m s t := by
  intro m
  induction m with
  | seq m1 m2 ih1 ih2 =>
      intro s t hm h hwf hφ
      cases h with
      | seq h1 h2 =>
          have hwf' := wf_of_eval (graftFree_of_uses _ hm.1) h1 hwf
          have a2 := ih2 hm.2 h2 hwf' hφ
          exact Along.seq (ih1 hm.1 h1 hwf a2.src) a2
  | _ =>
      intro s t hm h hwf hφ
      exact Along.atom trivial h (hstep _ _ _ hm trivial h hwf hφ) hφ

/-! ## Display invariance of the structural parameters -/

theorem length_eq_of_nodup_mem_iff :
    ∀ (l1 l2 : List Nat), l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) →
      l1.length = l2.length
  | [], l2, _, _, h => by
      cases l2 with
      | nil => rfl
      | cons b l2 => exact absurd ((h b).mpr (List.mem_cons_self ..)) List.not_mem_nil
  | a :: l1, l2, h1, h2, h => by
      have ha : a ∈ l2 := (h a).mp (List.mem_cons_self ..)
      have hnd := List.nodup_cons.mp h1
      have hlen := length_filter_ne_of_nodup_mem h2 ha
      have hsub : (l2.filter (fun x => x ≠ a)).Nodup := h2.sublist List.filter_sublist
      have hmem : ∀ x, x ∈ l1 ↔ x ∈ l2.filter (fun x => x ≠ a) := by
        intro x
        rw [List.mem_filter]
        constructor
        · intro hx
          refine ⟨(h x).mp (List.mem_cons_of_mem _ hx), ?_⟩
          have : x ≠ a := fun e => hnd.1 (e ▸ hx)
          simpa using this
        · rintro ⟨hx, hne⟩
          have hne' : x ≠ a := by simpa using hne
          rcases List.mem_cons.mp ((h x).mpr hx) with e | e
          · exact absurd e hne'
          · exact e
      have := length_eq_of_nodup_mem_iff l1 _ hnd.2 hsub hmem
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      simp only [List.length_cons]
      omega

/-- `k` reads only the namespace size and the number of displayed rows, so it
    is invariant under agreement on display. -/
theorem stateK_of_sameDisplay {t c : CodeState} (ht : EncodingWellFormed t)
    (hc : EncodingWellFormed c) (h : SameDisplay t c) : stateK t = stateK c := by
  have e1 := stateK_add_rows_length t ht
  have e2 := stateK_add_rows_length c hc
  have hQ := length_eq_of_nodup_mem_iff t.Q c.Q ht.1 hc.1 h.1
  have hr : t.rows.length = c.rows.length := by
    have := congrArg List.length h.2
    simpa using this
  omega

/-- `w` reads only the displayed supports. -/
theorem maxWeight_of_sameDisplay {t c : CodeState} (h : SameDisplay t c) :
    maxWeight t = maxWeight c := by
  have e : ∀ s : CodeState,
      maxWeight s = maxOf (fun p : Sector × List Nat => p.2.length) (s.rows.map display) := by
    intro s
    rw [maxOf_map]
    rfl
  rw [e t, e c, h.2]

/-! ## The delete-all-then-add-all path -/

/-- If deletions preserve `φ` and additions reflect it on well-formed states,
    the path of §4.17 (delete every row, then add the target's rows) stays
    inside `φ`. -/
theorem kernel_valley_reach (φ : CodeState → Prop)
    (hdel : ∀ r s t, Eval (.delete r) s t → EncodingWellFormed s → φ s → φ t)
    (hadd : ∀ σ S s t, Eval (.addStab σ S) s t → EncodingWellFormed s → φ t → φ s)
    (c1 c2 : CodeState) (h1 : EncodingWellFormed c1) (h2 : EncodingWellFormed c2)
    (hQ : ∀ q, q ∈ c1.Q ↔ q ∈ c2.Q)
    (hcap : c1.used.length + c2.rows.length ≤ totalIdentifiers)
    (hφ1 : φ c1)
    (hφ2 : ∀ t, EncodingWellFormed t → SameDisplay t c2 → φ t) :
    ConstrainedReach KernelFrag φ c1 c2 := by
  obtain ⟨md, hmd, hed⟩ := delete_all_reach c1.rows.length c1 (Nat.le_refl _) h1
  obtain ⟨ma, t, hma, hea, hwf, hQt, hdisp, _⟩ :=
    add_all_reach c2 h2 c2.rows [] ⟨c1.Q, [], c1.used⟩ rfl (wf_rowless c1.Q c1.used h1.1)
      (fun q => hQ q) rfl hcap
  have hsame : SameDisplay t c2 := ⟨fun q => by rw [hQt]; exact hQ q, hdisp⟩
  have ad := along_forward φ (del := true) (add := false) (punct := false) (ext := false)
    (by
      intro m s u hm _ he hwf hs
      cases m with
      | skip => cases he; exact hs
      | delete r => exact hdel r s u he hwf hs
      | addStab _ _ => exact Bool.noConfusion (hm : false = true)
      | puncture _ => exact Bool.noConfusion (hm : false = true)
      | extend _ _ => exact Bool.noConfusion (hm.1 : false = true)
      | seq _ _ => exact False.elim (by assumption)
      | _ => exact False.elim hm)
    md hmd hed h1 hφ1
  have aa := along_backward φ (del := false) (add := true) (punct := false) (ext := false)
    (by
      intro m s u hm _ he hwf hs
      cases m with
      | skip => cases he; exact hs
      | addStab σ S => exact hadd σ S s u he hwf hs
      | delete _ => exact Bool.noConfusion (hm : false = true)
      | puncture _ => exact Bool.noConfusion (hm : false = true)
      | extend _ _ => exact Bool.noConfusion (hm.1 : false = true)
      | seq _ _ => exact False.elim (by assumption)
      | _ => exact False.elim hm)
    ma hma hea (wf_rowless c1.Q c1.used h1.1) (hφ2 t hwf hsame)
  have huses : KernelFrag (.seq md ma) := ⟨uses_mono_del md hmd, uses_mono_add ma hma⟩
  exact ⟨_, t, huses, Along.seq ad aa, hwf, hsame⟩
where
  uses_mono_del : ∀ m : Command, Uses true false false false m → Uses true true false false m
    | .skip, _ => trivial
    | .delete _, _ => rfl
    | .seq a b, h => ⟨uses_mono_del a h.1, uses_mono_del b h.2⟩
    | .addStab _ _, h => Bool.noConfusion (h : false = true)
    | .puncture _, h => Bool.noConfusion (h : false = true)
    | .extend _ _, h => Bool.noConfusion (h.1 : false = true)
    | .graft _ _ _, h => False.elim h
    | .peel _ _ _, h => False.elim h
    | .hadamard _, h => False.elim h
    | .rebase _ _, h => False.elim h
    | .cnotSwap _, h => False.elim h
    | .split _ _, h => False.elim h
    | .relabel _, h => False.elim h
    | .decouple _ _ _ _ _ _, h => False.elim h
  uses_mono_add : ∀ m : Command, Uses false true false false m → Uses true true false false m
    | .skip, _ => trivial
    | .addStab _ _, _ => rfl
    | .seq a b, h => ⟨uses_mono_add a h.1, uses_mono_add b h.2⟩
    | .delete _, h => Bool.noConfusion (h : false = true)
    | .puncture _, h => Bool.noConfusion (h : false = true)
    | .extend _ _, h => Bool.noConfusion (h.1 : false = true)
    | .graft _ _ _, h => False.elim h
    | .peel _ _ _, h => False.elim h
    | .hadamard _, h => False.elim h
    | .rebase _ _, h => False.elim h
    | .cnotSwap _, h => False.elim h
    | .split _ _, h => False.elim h
    | .relabel _, h => False.elim h
    | .decouple _ _ _ _ _ _, h => False.elim h

/-! ## Structural constraints -/

/-- `k ≥ k0` does not restrict kernel reachability: between two well-formed
    states on the same namespace with `k ≥ k0`, under the capacity bound,
    there is a kernel path all of whose states have `k ≥ k0`. -/
theorem kernel_k_ge_reach (k0 : Nat) (c1 c2 : CodeState)
    (h1 : EncodingWellFormed c1) (h2 : EncodingWellFormed c2)
    (hQ : ∀ q, q ∈ c1.Q ↔ q ∈ c2.Q)
    (hcap : c1.used.length + c2.rows.length ≤ totalIdentifiers)
    (hk1 : k0 ≤ stateK c1) (hk2 : k0 ≤ stateK c2) :
    ConstrainedReach KernelFrag (fun c => EncodingWellFormed c ∧ k0 ≤ stateK c) c1 c2 := by
  apply kernel_valley_reach _ _ _ c1 c2 h1 h2 hQ hcap ⟨h1, hk1⟩
  · intro t ht hs
    exact ⟨ht, (stateK_of_sameDisplay ht h2 hs) ▸ hk2⟩
  · intro r s t he hwf ⟨_, hk⟩
    have hwft := wf_of_eval (m := .delete r) trivial he hwf
    exact ⟨hwft, by rw [stateK_delete_of_eval he hwf (ranksFit_of_wf s hwf)]; omega⟩
  · intro σ S s t he hwf ⟨hwft, hk⟩
    exact ⟨hwf, by rw [stateK_add_of_eval he hwf (ranksFit_of_wf t hwft)]; omega⟩

/-- `w ≤ w0` does not restrict kernel reachability. -/
theorem kernel_w_le_reach (w0 : Nat) (c1 c2 : CodeState)
    (h1 : EncodingWellFormed c1) (h2 : EncodingWellFormed c2)
    (hQ : ∀ q, q ∈ c1.Q ↔ q ∈ c2.Q)
    (hcap : c1.used.length + c2.rows.length ≤ totalIdentifiers)
    (hw1 : maxWeight c1 ≤ w0) (hw2 : maxWeight c2 ≤ w0) :
    ConstrainedReach KernelFrag (fun c => maxWeight c ≤ w0) c1 c2 := by
  apply kernel_valley_reach _ _ _ c1 c2 h1 h2 hQ hcap hw1
  · intro t _ hs
    rw [maxWeight_of_sameDisplay hs]; exact hw2
  · intro r s t he _ hs
    exact Nat.le_trans (maxWeight_delete he).2 hs
  · intro σ S s t he _ ht
    rw [maxWeight_add he] at ht
    exact Nat.le_trans (Nat.le_max_left _ _) ht

/-! ## `w ≤ w0` over the elementary fragment -/

/-- Puncturing removes rows, so it does not raise `w`. -/
theorem maxWeight_punctureState_le (s : CodeState) (q : Nat) :
    maxWeight (punctureState s q) ≤ maxWeight s :=
  maxOf_le_of_subset _ (fun _ h => (List.mem_filter.mp h).1)

/-- `E-EXTEND` with no added row keeps the displayed rows. -/
theorem maxWeight_extendState_nil (s : CodeState) (delta : List Nat) :
    maxWeight (extendState s delta []) = maxWeight s := by
  simp [maxWeight, dispMax, extendState, extendMintedRows]

/-- `w ≤ w0` does not restrict elementary reachability: the four-phase path of
    §4.59, Theorem 1, stays inside it. -/
theorem elementary_w_le_reach (w0 : Nat) (c1 c2 : CodeState)
    (h1 : EncodingWellFormed c1) (h2 : EncodingWellFormed c2)
    (hcap : c1.used.length + c2.rows.length ≤ totalIdentifiers)
    (hw1 : maxWeight c1 ≤ w0) (hw2 : maxWeight c2 ≤ w0) :
    ConstrainedReach Elementary (fun c => maxWeight c ≤ w0) c1 c2 := by
  obtain ⟨md, hmd, hed⟩ := delete_all_reach c1.rows.length c1 (Nat.le_refl _) h1
  obtain ⟨mp, hmp, hep⟩ := puncture_all_reach c1.Q.length c1.Q c1.used (Nat.le_refl _) h1.1
  obtain ⟨me, Q', hme, hee, hndQ', hmemQ'⟩ :=
    extend_all_reach c2.Q [] c1.used List.Pairwise.nil h2.1 (fun _ _ h => by cases h)
  obtain ⟨ma, t, hma, hea, hwf, hQ, hdisp, _⟩ :=
    add_all_reach c2 h2 c2.rows [] ⟨Q', [], c1.used⟩ rfl (wf_rowless Q' c1.used hndQ')
      (fun q => by rw [hmemQ' q]; simp) rfl hcap
  have hsame : SameDisplay t c2 := by
    refine ⟨?_, hdisp⟩
    intro q
    rw [hQ, hmemQ' q]
    simp
  -- one step lemma for the three phases without additions
  have hfwd : ∀ (pd pp pe : Bool) (m : Command) (s u : CodeState),
      Uses pd false pp pe m → AtomicCmd m → Eval m s u → EncodingWellFormed s →
      maxWeight s ≤ w0 → maxWeight u ≤ w0 := by
    intro pd pp pe m s u hm _ he _ hs
    cases m with
    | skip => cases he; exact hs
    | delete _ => exact Nat.le_trans (maxWeight_delete he).2 hs
    | puncture q =>
        cases he with
        | puncture _ heq => rw [heq]; exact Nat.le_trans (maxWeight_punctureState_le s q) hs
    | extend delta adds =>
        obtain ⟨_, _, hadds⟩ := hm
        subst hadds
        cases he with
        | extend _ heq _ => rw [heq, maxWeight_extendState_nil]; exact hs
    | addStab _ _ => exact Bool.noConfusion (hm : false = true)
    | seq _ _ => exact False.elim (by assumption)
    | _ => exact False.elim hm
  have ad := along_forward (fun c => maxWeight c ≤ w0) (hfwd true false false) md hmd hed h1 hw1
  have hwfd : EncodingWellFormed ⟨c1.Q, [], c1.used⟩ := wf_rowless c1.Q c1.used h1.1
  have ap := along_forward (fun c => maxWeight c ≤ w0) (hfwd false true false) mp hmp hep hwfd
    ad.tgt
  have hwfp : EncodingWellFormed ⟨[], [], c1.used⟩ := wf_rowless [] c1.used List.Pairwise.nil
  have ae := along_forward (fun c => maxWeight c ≤ w0) (hfwd false false true) me hme hee hwfp
    ap.tgt
  have aa := along_backward (fun c => maxWeight c ≤ w0) (del := false) (add := true)
    (punct := false) (ext := false)
    (by
      intro m s u hm _ he _ hs
      cases m with
      | skip => cases he; exact hs
      | addStab σ S =>
          rw [maxWeight_add he] at hs
          exact Nat.le_trans (Nat.le_max_left _ _) hs
      | delete _ => exact Bool.noConfusion (hm : false = true)
      | puncture _ => exact Bool.noConfusion (hm : false = true)
      | extend _ _ => exact Bool.noConfusion (hm.1 : false = true)
      | seq _ _ => exact False.elim (by assumption)
      | _ => exact False.elim hm)
    ma hma hea (wf_rowless Q' c1.used hndQ') (by rw [maxWeight_of_sameDisplay hsame]; exact hw2)
  refine ⟨.seq md (.seq mp (.seq me ma)), t,
    ⟨uses_elementary _ hmd, uses_elementary _ hmp, uses_elementary _ hme,
      uses_elementary _ hma⟩,
    Along.seq ad (Along.seq ap (Along.seq ae aa)), hwf, hsame⟩

/-! ## `k` held fixed: kernel paths do not move -/

/-- Every atomic kernel move other than `C-SKIP` changes `k` by one, so a
    kernel path along which `k` is constant is the identity. -/
theorem along_kernel_k_frozen (k0 : Nat) :
    ∀ {m : Command} {s t : CodeState}, Along (fun c => stateK c = k0) m s t →
      KernelFrag m → EncodingWellFormed s → t = s := by
  intro m s t h
  induction h with
  | @atom m s t _ he hs ht =>
      intro hm hwf
      cases m with
      | skip => cases he; rfl
      | delete r =>
          have := stateK_delete_of_eval he hwf (ranksFit_of_wf s hwf)
          omega
      | addStab σ S =>
          have hwft := wf_of_eval (m := .addStab σ S) trivial he hwf
          have := stateK_add_of_eval he hwf (ranksFit_of_wf t hwft)
          omega
      | puncture _ => exact Bool.noConfusion (hm : false = true)
      | extend _ _ => exact Bool.noConfusion (hm.1 : false = true)
      | seq _ _ => exact False.elim (by assumption)
      | _ => exact False.elim hm
  | seq h1 _ ih1 ih2 =>
      intro hm hwf
      have e1 := ih1 hm.1 hwf
      subst e1
      exact ih2 hm.2 hwf

/-! ## Distance: the add-then-delete order -/

theorem ExtNat.le_trans_cr {a b c : ExtNat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;>
    first
    | exact True.intro
    | exact absurd h1 id
    | exact absurd h2 id
    | exact Nat.le_trans h1 h2
    | exact h1
    | exact h2

/-- Both sector distances are at least `t0`, read in `ℕ ∪ {+∞}`: a state with
    no σ-logical (`k = 0` for a well-formed state) satisfies it for every
    `t0`. -/
def DistAtLeast (t0 : Nat) (c : CodeState) : Prop :=
  ∀ σ : Sector, ExtNat.finite t0 ≤ exactDistanceExt σ c

/-- Additions do not lower the distance and deletions do not raise it, so an
    add-then-delete kernel path between two states of distance at least `t0`
    stays at distance at least `t0`. -/
theorem along_add_then_delete (t0 : Nat) {m1 m2 : Command} {s t : CodeState}
    (hm1 : Uses false true false false m1) (hm2 : Uses true false false false m2)
    (h : Eval (.seq m1 m2) s t) (hwf : EncodingWellFormed s)
    (hs : DistAtLeast t0 s) (ht : DistAtLeast t0 t) :
    Along (DistAtLeast t0) (.seq m1 m2) s t := by
  cases h with
  | seq h1 h2 =>
      have a1 := along_forward (DistAtLeast t0) (del := false) (add := true) (punct := false)
        (ext := false)
        (by
          intro m a b hm _ he _ ha σ
          cases m with
          | skip => cases he; exact ha σ
          | addStab _ _ => exact ExtNat.le_trans_cr (ha σ) (exactDistanceExt_add_le he σ)
          | delete _ => exact Bool.noConfusion (hm : false = true)
          | puncture _ => exact Bool.noConfusion (hm : false = true)
          | extend _ _ => exact Bool.noConfusion (hm.1 : false = true)
          | seq _ _ => exact False.elim (by assumption)
          | _ => exact False.elim hm)
        m1 hm1 h1 hwf hs
      have hwf' := wf_of_eval (graftFree_of_uses _ hm1) h1 hwf
      have a2 := along_backward (DistAtLeast t0) (del := true) (add := false) (punct := false)
        (ext := false)
        (by
          intro m a b hm _ he _ hb σ
          cases m with
          | skip => cases he; exact hb σ
          | delete _ => exact ExtNat.le_trans_cr (hb σ) (exactDistanceExt_delete_le he σ)
          | addStab _ _ => exact Bool.noConfusion (hm : false = true)
          | puncture _ => exact Bool.noConfusion (hm : false = true)
          | extend _ _ => exact Bool.noConfusion (hm.1 : false = true)
          | seq _ _ => exact False.elim (by assumption)
          | _ => exact False.elim hm)
        m2 hm2 h2 hwf' ht
      exact Along.seq a1 a2

/-! ## Distance: low-weight stabilizers persist -/

theorem minWeight?_exists_le_of_mem {v : List Bool} :
    ∀ vs : List (List Bool), v ∈ vs → ∃ d, minWeight? vs = some d ∧ d ≤ weight v
  | [], h => absurd h List.not_mem_nil
  | w :: vs, h => by
      rw [minWeight?_cons]
      rcases List.mem_cons.mp h with e | h'
      · subst e
        cases minWeight? vs with
        | none => exact ⟨weight v, rfl, Nat.le_refl _⟩
        | some m => exact ⟨min (weight v) m, rfl, Nat.min_le_left _ _⟩
      · obtain ⟨d, hd, hle⟩ := minWeight?_exists_le_of_mem vs h'
        rw [hd]
        exact ⟨min (weight w) d, rfl, Nat.le_trans (Nat.min_le_right _ _) hle⟩

/-- A σ-logical of weight `w` bounds the σ-distance by `w`. -/
theorem exactDistanceExt_le_of_logical {s : CodeState} {σ : Sector} {v : List Bool}
    (hv : v ∈ logicalVectors s σ) : exactDistanceExt σ s ≤ ExtNat.finite (weight v) := by
  obtain ⟨d, hd, hle⟩ := minWeight?_exists_le_of_mem _ hv
  show ExtNat.le (ExtNat.ofOption (minWeight? (logicalVectors s σ))) _
  rw [hd]
  exact hle

/-- A vector in the span of the σ-rows of a well-formed state is orthogonal
    to every row of the opposite sector. -/
theorem dotPar_even_of_span_opposite {s : CodeState} (hwf : EncodingWellFormed s) {σ : Sector}
    {v : List Bool} (hv : inSpanRows s.Q (sectorRows s σ) v) {r : Row}
    (hr : r ∈ s.rows) (hrs : r.sector = oppositeSector σ) :
    dotPar v (rowVector s.Q r) % 2 = 0 := by
  rw [dotPar_comm]
  apply dotPar_even_of_inSpanRows s.Q (sectorRows s σ) (rowVector s.Q r) v hv
  intro p hp
  have hpm := (List.mem_filter.mp hp).1
  have hps : p.sector = σ := of_decide_eq_true (List.mem_filter.mp hp).2
  have hsupQ := supports_subset_of_wf hwf
  have hnd : ∀ x ∈ s.rows, x.support.Nodup := fun x hx =>
    of_decide_eq_true (List.all_eq_true.mp hwf.2.2.2.2.1 x hx)
  cases hσ : σ with
  | X =>
      -- p is an X row, r is a Z row
      rw [hσ] at hps hrs
      have h := hwf.2.2.2.2.2.2.1 p r hpm hr hps hrs
      rw [supportIntersectionSize_eq_dotPar_rowVector s.Q p r hwf.1 (hnd p hpm)
        (fun x hx => hsupQ p hpm x hx), dotPar_comm] at h
      exact h
  | Z =>
      rw [hσ] at hps hrs
      have h := hwf.2.2.2.2.2.2.1 r p hr hpm hrs hps
      rw [supportIntersectionSize_eq_dotPar_rowVector s.Q r p hwf.1 (hnd r hr)
        (fun x hx => hsupQ r hr x hx)] at h
      exact h

/-- One kernel deletion along which the σ-distance stays at least `t0` keeps
    every σ-stabilizer of weight below `t0`. -/
theorem lowWeight_delete (t0 : Nat) (σ : Sector) {r : Nat} {s t : CodeState}
    (he : Eval (.delete r) s t) (hwf : EncodingWellFormed s)
    (hd : ExtNat.finite t0 ≤ exactDistanceExt σ t)
    (v : List Bool) (hlen : v.length = s.Q.length) (hw : weight v < t0)
    (hv : inSpanRows s.Q (sectorRows s σ) v) : inSpanRows t.Q (sectorRows t σ) v := by
  have ht := eval_delete_eq he
  subst ht
  cases hb : inSpanRowsBool s.Q (sectorRows (deleteState s r) σ) v with
  | true => exact (exact_inSpanRowsBool_iff _ _ _).mp hb
  | false =>
      exfalso
      have hlog : v ∈ logicalVectors (deleteState s r) σ := by
        unfold logicalVectors
        refine List.mem_filter.mpr ⟨(exact_mem_allBoolLists _ _).mpr hlen, ?_⟩
        unfold isLogicalBool
        rw [Bool.and_eq_true]
        refine ⟨List.all_eq_true.mpr ?_, by
          show (!inSpanRowsBool s.Q (sectorRows (deleteState s r) σ) v) = true
          rw [hb]; rfl⟩
        intro x hx
        have hxm := (List.mem_filter.mp (List.mem_filter.mp hx).1).1
        have hxs : x.sector = oppositeSector σ := of_decide_eq_true (List.mem_filter.mp hx).2
        have := dotPar_even_of_span_opposite hwf hv hxm hxs
        show (dotPar v (rowVector s.Q x) % 2 == 0) = true
        rw [this]; rfl
      have hle := ExtNat.le_trans_cr hd (exactDistanceExt_le_of_logical hlog)
      exact absurd (hle : t0 ≤ weight v) (Nat.not_le.mpr hw)

/-- Along a kernel path whose states all have σ-distance at least `t0`, every
    σ-stabilizer of weight below `t0` stays a σ-stabilizer. -/
theorem lowWeight_persists (t0 : Nat) (σ : Sector) :
    ∀ {m : Command} {s t : CodeState},
      Along (fun c => ExtNat.finite t0 ≤ exactDistanceExt σ c) m s t →
      KernelFrag m → EncodingWellFormed s →
      t.Q = s.Q ∧ ∀ v : List Bool, v.length = s.Q.length → weight v < t0 →
        inSpanRows s.Q (sectorRows s σ) v → inSpanRows t.Q (sectorRows t σ) v := by
  intro m s t h
  induction h with
  | @atom m s t _ he _ ht =>
      intro hm hwf
      cases m with
      | skip => cases he; exact ⟨rfl, fun _ _ _ hv => hv⟩
      | delete r =>
          refine ⟨by rw [eval_delete_eq he]; rfl, ?_⟩
          intro v hlen hw hv
          exact lowWeight_delete t0 σ he hwf ht v hlen hw hv
      | addStab σ' S =>
          have e := eval_add_eq he
          subst e
          exact ⟨rfl, fun v _ _ hv =>
            inSpanRows_of_sublist s.Q (sectorRows_addState_sublist s σ' S σ) v hv⟩
      | puncture _ => exact Bool.noConfusion (hm : false = true)
      | extend _ _ => exact Bool.noConfusion (hm.1 : false = true)
      | seq _ _ => exact False.elim (by assumption)
      | _ => exact False.elim hm
  | seq h1 _ ih1 ih2 =>
      intro hm hwf
      obtain ⟨hQ1, hv1⟩ := ih1 hm.1 hwf
      have hwf' := wf_of_eval (graftFree_of_uses _ hm.1) h1.eval hwf
      obtain ⟨hQ2, hv2⟩ := ih2 hm.2 hwf'
      refine ⟨hQ2.trans hQ1, ?_⟩
      intro v hlen hw hv
      have hlen' : v.length = _ := hlen.trans (congrArg List.length hQ1.symm)
      exact hv2 v hlen' hw (hQ1 ▸ hv1 v hlen hw hv)

/-! ## Two counterexamples on one qubit -/

/-- The one-qubit state with the single check `X₀`. -/
def oneQubitX : CodeState := ⟨[0], [⟨0, .X, [0]⟩], [0]⟩

/-- The one-qubit state with the single check `Z₀`. -/
def oneQubitZ : CodeState := ⟨[0], [⟨0, .Z, [0]⟩], [0]⟩

theorem wf_oneQubitX : EncodingWellFormed oneQubitX := (wellFormedBool_iff _).mp (by decide)
theorem wf_oneQubitZ : EncodingWellFormed oneQubitZ := (wellFormedBool_iff _).mp (by decide)

theorem not_sameDisplay_X_Z (s : CodeState) (h : s = oneQubitX) :
    ¬ SameDisplay s oneQubitZ := by
  subst h
  intro hs
  have := hs.2
  simp [oneQubitX, oneQubitZ, display] at this

/-- The pair is reachable by a kernel path with no constraint. -/
theorem oneQubit_reachable : ConstrainedReach KernelFrag (fun _ => True) oneQubitX oneQubitZ :=
  kernel_valley_reach _ (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    _ _ wf_oneQubitX wf_oneQubitZ (fun _ => Iff.rfl) (by decide) trivial
    (fun _ _ _ => trivial)

/-- Under `k ≤ 0` the pair is not reachable: both endpoints have `k = 0`, and
    no kernel path with `k ≤ 0` throughout leaves `X₀`. -/
theorem k_le_zero_counterexample :
    stateK oneQubitX = 0 ∧ stateK oneQubitZ = 0 ∧
      ¬ ConstrainedReach KernelFrag (fun c => stateK c ≤ 0) oneQubitX oneQubitZ := by
  have hkX : stateK oneQubitX = 0 :=
    Nat.add_right_cancel (stateK_add_rows_length _ wf_oneQubitX : stateK oneQubitX + 1 = 0 + 1)
  have hkZ : stateK oneQubitZ = 0 :=
    Nat.add_right_cancel (stateK_add_rows_length _ wf_oneQubitZ : stateK oneQubitZ + 1 = 0 + 1)
  refine ⟨hkX, hkZ, ?_⟩
  rintro ⟨m, t, hm, ha, _, hs⟩
  have ha' : Along (fun c => stateK c = 0) m oneQubitX t :=
    Along.mono (fun _ h => Nat.le_zero.mp h) ha
  exact not_sameDisplay_X_Z t (along_kernel_k_frozen 0 ha' hm wf_oneQubitX) hs

theorem exactDistanceExt_oneQubitX (σ : Sector) : exactDistanceExt σ oneQubitX = .inf := by
  cases σ <;> decide

theorem exactDistanceExt_oneQubitZ (σ : Sector) : exactDistanceExt σ oneQubitZ = .inf := by
  cases σ <;> decide

/-- Under `d ≥ 2` the pair is not reachable, although both endpoints have no
    logical (`d = +∞`): `X₀` is an `X`-stabilizer of weight one, so it stays
    an `X`-stabilizer along every kernel path with `d_X ≥ 2`
    (`lowWeight_persists`), and `Z₀` has no `X`-stabilizer. -/
theorem distance_counterexample :
    DistAtLeast 2 oneQubitX ∧ DistAtLeast 2 oneQubitZ ∧
      ¬ ConstrainedReach KernelFrag (DistAtLeast 2) oneQubitX oneQubitZ := by
  refine ⟨fun σ => by rw [exactDistanceExt_oneQubitX]; exact True.intro,
    fun σ => by rw [exactDistanceExt_oneQubitZ]; exact True.intro, ?_⟩
  rintro ⟨m, t, hm, ha, _, hs⟩
  have ha' : Along (fun c => ExtNat.finite 2 ≤ exactDistanceExt Sector.X c) m oneQubitX t :=
    Along.mono (fun _ h => h Sector.X) ha
  obtain ⟨hQ, hpers⟩ := lowWeight_persists 2 Sector.X ha' hm wf_oneQubitX
  have hin : inSpanRows t.Q (sectorRows t Sector.X) [true] :=
    hpers [true] rfl (by decide) ⟨[true], rfl, by decide⟩
  -- the rows of `t` display as those of `Z₀`: one `Z` row, so no `X` row
  obtain ⟨Q, rows, used⟩ := t
  have hd : rows.map display = [(Sector.Z, [0])] := hs.2
  have hQ0 : Q = [0] := hQ
  match rows, hd, hin with
  | [], hd', _ => cases hd'
  | r :: [], hd', hin' =>
      have hr : r.sector = Sector.Z := congrArg Prod.fst (List.cons.inj hd').1
      have hnil : sectorRows ⟨Q, [r], used⟩ Sector.X = [] := by
        apply filter_eq_nil_of_forall_not
        intro x hx
        rw [List.mem_singleton.mp hx]
        intro hx'
        have hX : r.sector = Sector.X := of_decide_eq_true hx'
        rw [hr] at hX
        exact Sector.noConfusion hX
      rw [hnil, hQ0] at hin'
      obtain ⟨cs, _, hc⟩ := hin'
      cases cs <;> exact Bool.noConfusion (List.cons.inj hc).1
  | _ :: _ :: _, hd', _ => cases (List.cons.inj hd').2

/-! ## The five-qubit pair -/

/-- `[[4,2,2]]` on `{0,2,3,4}` with qubit `1` fixed by `Z₁`: `k = 2`, `d = 2`. -/
def fiveA : CodeState :=
  ⟨[0, 1, 2, 3, 4], [⟨0, .X, [0, 2, 3, 4]⟩, ⟨1, .Z, [1]⟩, ⟨2, .Z, [0, 2, 3, 4]⟩], [0, 1, 2]⟩

/-- The `X`-row `{0,1,2,3,4}` and the `Z`-rows `{2,3}` and `{0,1,2,4}`:
    `k = 2`, `d = 2`. -/
def fiveB : CodeState :=
  ⟨[0, 1, 2, 3, 4], [⟨0, .X, [0, 1, 2, 3, 4]⟩, ⟨1, .Z, [2, 3]⟩, ⟨2, .Z, [0, 1, 2, 4]⟩],
    [0, 1, 2]⟩

theorem wf_fiveA : EncodingWellFormed fiveA := (wellFormedBool_iff _).mp (by decide)
theorem wf_fiveB : EncodingWellFormed fiveB := (wellFormedBool_iff _).mp (by decide)

theorem stateK_fiveA : stateK fiveA = 2 :=
  Nat.add_right_cancel (stateK_add_rows_length _ wf_fiveA : stateK fiveA + 3 = 2 + 3)

theorem stateK_fiveB : stateK fiveB = 2 :=
  Nat.add_right_cancel (stateK_add_rows_length _ wf_fiveB : stateK fiveB + 3 = 2 + 3)

theorem exactDistanceExt_fiveA (σ : Sector) : exactDistanceExt σ fiveA = .finite 2 := by
  cases σ <;> decide

theorem exactDistanceExt_fiveB (σ : Sector) : exactDistanceExt σ fiveB = .finite 2 := by
  cases σ <;> decide

/-- The row `Z₁`, as a row over the namespace of the pair. -/
def zOne : Row := ⟨0, .Z, [1]⟩

/-- §4.77, Example 2, five qubits: both endpoints have `k = 2` and `d = 2`,
    the pair is reachable on the kernel fragment, and it is not reachable under
    `d ≥ 2`. `Z₁` is a `Z`-stabilizer of weight one of `fiveA`, so it persists
    along every kernel path with `d_Z ≥ 2` (`lowWeight_persists`), and it is
    not in the `Z`-row space of `fiveB`. -/
theorem distance_counterexample_five :
    stateK fiveA = 2 ∧ stateK fiveB = 2 ∧ DistAtLeast 2 fiveA ∧ DistAtLeast 2 fiveB ∧
      ConstrainedReach KernelFrag (fun _ => True) fiveA fiveB ∧
      ¬ ConstrainedReach KernelFrag (DistAtLeast 2) fiveA fiveB := by
  refine ⟨stateK_fiveA, stateK_fiveB,
    fun σ => by rw [exactDistanceExt_fiveA]; exact Nat.le_refl 2,
    fun σ => by rw [exactDistanceExt_fiveB]; exact Nat.le_refl 2,
    kernel_valley_reach _ (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
      _ _ wf_fiveA wf_fiveB (fun _ => Iff.rfl) (by decide) trivial (fun _ _ _ => trivial),
    ?_⟩
  rintro ⟨m, t, hm, ha, _, hs⟩
  have ha' : Along (fun c => ExtNat.finite 2 ≤ exactDistanceExt Sector.Z c) m fiveA t :=
    Along.mono (fun _ h => h Sector.Z) ha
  obtain ⟨hQ, hpers⟩ := lowWeight_persists 2 Sector.Z ha' hm wf_fiveA
  have hA : inSpanRows fiveA.Q (sectorRows fiveA Sector.Z) (rowVector fiveA.Q zOne) :=
    (exact_inSpanRowsBool_iff _ _ _).mp (by decide)
  have hin := hpers (rowVector fiveA.Q zOne) (by decide) (by decide) hA
  rw [hQ] at hin
  have hB : inSpanRows fiveB.Q (sectorRows fiveB Sector.Z) (rowVector fiveB.Q zOne) :=
    inSpanRows_transfer (fun _ h => h)
      (sectorSupports_of_display Sector.Z fiveB.rows t.rows hs.2.symm) rfl hin
  have hBool : inSpanRowsBool fiveB.Q (sectorRows fiveB Sector.Z) (rowVector fiveB.Q zOne) =
      false := by decide
  rw [(exact_inSpanRowsBool_iff _ _ _).mpr hB] at hBool
  exact Bool.noConfusion hBool

end CodeCalculus
