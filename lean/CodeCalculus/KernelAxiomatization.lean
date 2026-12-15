import CodeCalculus.KernelEquivDecision

namespace CodeCalculus

/-!
# A complete law with a decidable side condition

`spec/OPERATIONAL_SEMANTICS.md` §4.91, item 1.

Theorem 8 (`cmdEquiv_kernel_iff`) makes `CmdEquiv` decidable on the kernel
fragment. So the *decided law*, `m₁ = m₂` whenever the Boolean test
`kernelEquivB m₁ m₂` holds, is a law whose side condition is decidable. Added
to the laws of `LawDerivable`, it gives a system that is sound and complete
for `CmdEquiv` on kernel commands (`decidedLawDerivable_iff`).

The result is deliberately trivial: it shows that the question "is there a
complete set of laws with *decidable* side conditions" has a positive answer
that carries no information, once Theorem 8 holds. §4.91 records why the
meaningful question has to bound the laws instead, and refutes completeness
for every bound `k ≤ totalIdentifiers - 4` (Theorem 9, mechanized in
`KernelSwapFamily.lean` and `KernelBoundedLaws.lean` for the systems stated
there, under the capacity condition `k + 4 ≤ totalIdentifiers`). At a bound
of about `2 * totalIdentifiers` a complete bounded system exists vacuously,
since every longer command is never defined; in an idealization with
infinitely many identifiers the refutation holds for every bound.

Nothing here uses `sorry`, an axiom, or `Classical.choice`.
-/

/-- The laws of `LawDerivable`, closed under transitivity, together with the
    decided law: two kernel commands are equal when `kernelEquivB` accepts
    them. -/
inductive DecidedLawDerivable : Command → Command → Prop where
  | laws {m1 m2 : Command} : LawDerivable m1 m2 → DecidedLawDerivable m1 m2
  | decided {m1 m2 : Command} :
      KernelCmd m1 → KernelCmd m2 → kernelEquivB m1 m2 = true →
      DecidedLawDerivable m1 m2
  | trans {m1 m2 m3 : Command} :
      DecidedLawDerivable m1 m2 → DecidedLawDerivable m2 m3 →
      DecidedLawDerivable m1 m3

/-- The side condition of the decided law is a Boolean computation. -/
instance (m1 m2 : Command) : Decidable (kernelEquivB m1 m2 = true) :=
  inferInstance

/-- Soundness: every derivable equality is an observational equivalence. -/
theorem cmdEquiv_of_decidedLawDerivable {m1 m2 : Command}
    (h : DecidedLawDerivable m1 m2) : CmdEquiv m1 m2 := by
  induction h with
  | laws h => exact cmdEquiv_of_lawDerivable h
  | decided hk1 hk2 hb => exact (cmdEquiv_kernel_iff hk1 hk2).mpr hb
  | trans _ _ ih1 ih2 => exact cmdEquiv_trans ih1 ih2

/-- Completeness on the kernel fragment: one application of the decided law. -/
theorem decidedLawDerivable_of_cmdEquiv {m1 m2 : Command}
    (hk1 : KernelCmd m1) (hk2 : KernelCmd m2) (h : CmdEquiv m1 m2) :
    DecidedLawDerivable m1 m2 :=
  DecidedLawDerivable.decided hk1 hk2 ((cmdEquiv_kernel_iff hk1 hk2).mp h)

/-- The decided law, added to the laws of §4.66 and the failure law, gives a
    sound and complete system on the kernel fragment. -/
theorem decidedLawDerivable_iff {m1 m2 : Command}
    (hk1 : KernelCmd m1) (hk2 : KernelCmd m2) :
    DecidedLawDerivable m1 m2 ↔ CmdEquiv m1 m2 :=
  ⟨cmdEquiv_of_decidedLawDerivable, decidedLawDerivable_of_cmdEquiv hk1 hk2⟩

/-- The retired swap of §4.69.3, which the laws of §4.66 with the failure law
    do not derive (`not_lawDerivable_retiredSwap`), is derivable with the
    decided law. -/
theorem decidedLawDerivable_retiredSwap :
    DecidedLawDerivable retiredSwapLeft retiredSwapRight :=
  decidedLawDerivable_of_cmdEquiv kernelCmd_retiredSwapLeft kernelCmd_retiredSwapRight
    cmdEquiv_retiredSwap

end CodeCalculus
