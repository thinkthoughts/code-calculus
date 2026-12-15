import CodeCalculus.KernelBoundedLaws

namespace CodeCalculus

/-!
# Law schemata with command metavariables

`spec/OPERATIONAL_SEMANTICS.md` §4.91.4.

A *schema* with `n` command metavariables is a pair of patterns, lists of
items each of which is a fixed kernel atom or a metavariable, together with a
side condition on the atom lists that instantiate the metavariables. Atom-level
parameters (identifiers, sectors, supports) are metavariables whose condition
forces one atom, so the schemata of §4.91.2 and Theorem 3′ of §4.69.3 are
instances of this shape.

What is here:

* `Schema`, its instances, and the law set of a list of schemata
  (`Schema.laws`). A side condition in the *computable* reading
  (§4.91.4, Variant A) is a Boolean function of the instantiating atom lists.
* **Proposition 11** (`decidedSchema_complete`): under Variant A one schema
  with two metavariables, `M₁ = M₂` when `kernelEquivB` accepts the two
  instantiations, is sound and, with the system of `KernelBoundedLaws.lean`,
  complete for `≅` on the kernel fragment. Its condition reads only the atom
  lists. So Variant A does not restrict the question beyond §4.91.1.
* **The family of Theorem 9 is one sound law** (`swapLaw_sound`,
  `swapLaw_derives`): the set of pairs `(L_k, R_k)` is sound, derives every
  `L_k = R_k`, and is not `k`-bounded for any `k ≤ totalIdentifiers - 4`
  (`swapLaw_not_bounded`). §4.91.4
  writes its membership as a first-order condition (Variant B), so Theorem 9
  alone does not refute completeness under Variant B.

Nothing here uses `sorry`, an axiom, or `Classical.choice`.
-/

/-! ## Schemata -/

/-- An item of a pattern: a fixed kernel atom, or metavariable `i`. -/
inductive PatItem (n : Nat) where
  | atom (a : KAtom)
  | var (i : Fin n)

/-- The atom list of a pattern under an instantiation of its metavariables. -/
def instPat {n : Nat} (σ : Fin n → List KAtom) : List (PatItem n) → List KAtom
  | [] => []
  | PatItem.atom a :: ps => a :: instPat σ ps
  | PatItem.var i :: ps => σ i ++ instPat σ ps

/-- A schema with `n` command metavariables and a computable side condition
    on the instantiating atom lists (Variant A of §4.91.4). -/
structure Schema where
  n : Nat
  lhs : List (PatItem n)
  rhs : List (PatItem n)
  cond : (Fin n → List KAtom) → Bool

/-- The instances of a schema. -/
def Schema.inst (S : Schema) : LawSet := fun m1 m2 =>
  ∃ σ : Fin S.n → List KAtom, S.cond σ = true ∧
    m1 = cmdOf (instPat σ S.lhs) ∧ m2 = cmdOf (instPat σ S.rhs)

/-- The law set of a finite list of schemata. -/
def Schema.laws (Ss : List Schema) : LawSet := fun m1 m2 => ∃ S ∈ Ss, S.inst m1 m2

/-! ## Every kernel command is derivably its atom list -/

theorem sysDerivable_ofAtoms_append {Λ : LawSet} (l2 : List Command)
    (h2 : ∀ a ∈ l2, KernelCmd a) :
    ∀ {l1 : List Command}, (∀ a ∈ l1, KernelCmd a) →
      SysDerivable Λ (Command.seq (ofAtoms l1) (ofAtoms l2)) (ofAtoms (l1 ++ l2))
  | [], _ => SysDerivable.skipSeq (kernelCmd_ofAtoms h2)
  | a :: as, h => by
      have ha := h a List.mem_cons_self
      have has : ∀ x ∈ as, KernelCmd x := fun x hx => h x (List.mem_cons_of_mem a hx)
      exact SysDerivable.trans
        (SysDerivable.assoc ha (kernelCmd_ofAtoms has) (kernelCmd_ofAtoms h2))
        (SysDerivable.seqRight ha (sysDerivable_ofAtoms_append l2 h2 has))

theorem sysDerivable_ofAtoms_atoms {Λ : LawSet} {m : Command} (hk : KernelCmd m) :
    SysDerivable Λ m (ofAtoms (atoms m)) := by
  induction hk with
  | skip => exact SysDerivable.refl KernelCmd.skip
  | delete r => exact SysDerivable.symm (SysDerivable.seqSkip (KernelCmd.delete r))
  | addStab σ S => exact SysDerivable.symm (SysDerivable.seqSkip (KernelCmd.addStab σ S))
  | @seq a b ha hb iha ihb =>
    show SysDerivable Λ _ (ofAtoms (atoms a ++ atoms b))
    exact SysDerivable.trans (SysDerivable.seqLeft hb iha)
      (SysDerivable.trans
        (SysDerivable.seqRight (kernelCmd_ofAtoms (kernelCmd_of_mem_atoms ha)) ihb)
        (sysDerivable_ofAtoms_append _ (kernelCmd_of_mem_atoms hb) (kernelCmd_of_mem_atoms ha)))

/-- A kernel command is derivably equal to the command of its atom list. -/
theorem sysDerivable_cmdOf_kAtoms {Λ : LawSet} {m : Command} (hk : KernelCmd m) :
    SysDerivable Λ m (cmdOf (kAtoms m)) := by
  have h := sysDerivable_ofAtoms_atoms (Λ := Λ) hk
  rw [atoms_eq_kAtoms hk] at h
  exact h

/-! ## Proposition 11: Variant A is trivial -/

/-- The decided schema: two metavariables, `M₀ = M₁`, with the condition that
    `kernelEquivB` accepts their commands. The condition reads only the two
    atom lists. -/
def decidedSchema : Schema where
  n := 2
  lhs := [PatItem.var 0]
  rhs := [PatItem.var 1]
  cond := fun σ => kernelEquivB (cmdOf (σ 0)) (cmdOf (σ 1))

/-- `kernelEquivB` is a function of the two atom lists. -/
theorem kernelEquivB_kAtoms (m1 m2 : Command) :
    kernelEquivB m1 m2 = kernelEquivB (cmdOf (kAtoms m1)) (cmdOf (kAtoms m2)) := by
  unfold kernelEquivB
  rw [kAtoms_cmdOf, kAtoms_cmdOf]

theorem instPat_single {n : Nat} (σ : Fin n → List KAtom) (i : Fin n) :
    instPat σ [PatItem.var i] = σ i := List.append_nil _

theorem decidedSchema_sound : (Schema.laws [decidedSchema]).Sound := by
  rintro m1 m2 ⟨S, hS, σ, hc, rfl, rfl⟩
  have e := List.mem_singleton.mp hS
  subst e
  refine ⟨kernelCmd_cmdOf _, kernelCmd_cmdOf _, ?_⟩
  change CmdEquiv (cmdOf (σ ⟨0, by decide⟩ ++ [])) (cmdOf (σ ⟨1, by decide⟩ ++ []))
  rw [List.append_nil, List.append_nil]
  exact (cmdEquiv_kernel_iff (kernelCmd_cmdOf _) (kernelCmd_cmdOf _)).mpr hc

/-- **Proposition 11.** Under Variant A, one schema makes the system sound and
    complete for `≅` on the kernel fragment. -/
theorem decidedSchema_complete {m1 m2 : Command} (hk1 : KernelCmd m1) (hk2 : KernelCmd m2) :
    SysDerivable (Schema.laws [decidedSchema]) m1 m2 ↔ CmdEquiv m1 m2 := by
  refine ⟨fun h => (sound_of_sysDerivable decidedSchema_sound h).2.2, fun h => ?_⟩
  have hb : kernelEquivB (cmdOf (kAtoms m1)) (cmdOf (kAtoms m2)) = true := by
    rw [← kernelEquivB_kAtoms]
    exact (cmdEquiv_kernel_iff hk1 hk2).mp h
  let σ : Fin 2 → List KAtom := fun i => match i with
    | ⟨0, _⟩ => kAtoms m1
    | _ => kAtoms m2
  have hlaw : Schema.laws [decidedSchema] (cmdOf (kAtoms m1)) (cmdOf (kAtoms m2)) :=
    ⟨decidedSchema, List.mem_singleton_self _, σ, hb,
      (by show _ = cmdOf (σ 0 ++ []); rw [List.append_nil]; rfl),
      (by show _ = cmdOf (σ 1 ++ []); rw [List.append_nil]; rfl)⟩
  exact SysDerivable.trans (sysDerivable_cmdOf_kAtoms hk1)
    (SysDerivable.trans (SysDerivable.law hlaw)
      (SysDerivable.symm (sysDerivable_cmdOf_kAtoms hk2)))

/-! ## The family of Theorem 9 is one sound law -/

/-- The law whose instances are the pairs `(L_k, R_k)`. -/
def swapLaw : LawSet := fun m1 m2 => ∃ k, m1 = swapLeft k ∧ m2 = swapRight k

theorem swapLaw_sound : swapLaw.Sound := by
  rintro m1 m2 ⟨k, rfl, rfl⟩
  exact ⟨kernelCmd_swapLeft k, kernelCmd_swapRight k, cmdEquiv_swap k⟩

theorem swapLaw_derives (k : Nat) : SysDerivable swapLaw (swapLeft k) (swapRight k) :=
  SysDerivable.law ⟨k, rfl, rfl⟩

/-- By Theorem 9, the law has instances of every size. -/
theorem swapLaw_not_bounded {k : Nat} (hk : k + 4 ≤ totalIdentifiers) :
    ¬ swapLaw.Bounded k :=
  fun hb => not_sysDerivable_swap hk swapLaw_sound hb (swapLaw_derives k)

end CodeCalculus
