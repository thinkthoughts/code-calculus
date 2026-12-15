import CodeCalculus.ExpandedSoundness

namespace CodeCalculus

/-!
# A translation from `Derives` to `ExtDerives`

`Soundness.lean` defines `Derives`, over a `Nat`-valued distance measure, and
`ExpandedSoundness.lean` defines `ExtDerives`, over `ExtNat = ℕ ∪ {+∞}`. This
module relates them.

* `Derives.toExt`: every derivation of `Derives` translates to a derivation
  of `ExtDerives`, over any `ExtNat`-valued measure and any seam-certificate
  policy, on the same chain. Every row of `Derives` is a row of `ExtDerives`
  with the same premises, except the two `MIN-ORDER` rows `min_le_left` and
  `min_le_right`, which in `ExtDerives` need both arguments to denote.
* The two systems read `min` differently. In `Derives` a `min` absorbs an
  argument that does not denote (`optMin`). In `ExtDerives` a `min` is strict.
  The translation `AExpr.toExt` therefore drops an argument of a `min` that
  does not denote on the chain, which is what `optMin` does to its value. On
  a term whose atoms are all inside the chain it is the literal translation
  (`AExpr.toExt_eq_literal`).
* `annTrue_toExt`: truth is preserved when the `Nat` measure is read as
  finite (`liftMeasure`).
* `derives_sound_ext`: a derivation of `Derives` over a well-formed chain is
  true, after translation, in the `ExtNat` reading with the exact distance.
  This is `ext_judgment_soundness` applied to the translated derivation, so
  one soundness theorem covers both systems.

The correspondence between the sentinel `|Q| + 1` of the `Nat` reading and
`+∞` on a common namespace is `exactDistance_le_iff_ext`
(`ExactDistance.lean`). The translation is one-way. A statement that
`Derives` does not derive a sentence says nothing about `ExtDerives`, which
has more rows; the non-derivability results of `ExpandedSoundness.lean` are
stated for `ExtDerives` directly.
-/

/-- Whether a term denotes on a chain in the `Derives` reading. It does not
    depend on the measure: a `min` denotes when either argument does. -/
def AExpr.defined (cs : List CodeState) : AExpr → Bool
  | .const _ => true
  | .atom a => (cs[a.pos]?).isSome
  | .sub x y => x.defined cs && y.defined cs
  | .add x y => x.defined cs && y.defined cs
  | .minOf x y => x.defined cs || y.defined cs

/-- The translation of terms. A `min` with exactly one argument denoting is
    translated to that argument. -/
def AExpr.toExt (cs : List CodeState) : AExpr → ExtAExpr
  | .const v => .const v
  | .atom a => .atom (.pos a.pos a.field)
  | .sub x y => .sub (x.toExt cs) (y.toExt cs)
  | .add x y => .add (x.toExt cs) (y.toExt cs)
  | .minOf x y =>
      match x.defined cs, y.defined cs with
      | true, false => x.toExt cs
      | false, true => y.toExt cs
      | _, _ => .minOf (x.toExt cs) (y.toExt cs)

/-- The literal translation of terms, with no argument dropped. -/
def AExpr.toExtLiteral : AExpr → ExtAExpr
  | .const v => .const v
  | .atom a => .atom (.pos a.pos a.field)
  | .sub x y => .sub x.toExtLiteral y.toExtLiteral
  | .add x y => .add x.toExtLiteral y.toExtLiteral
  | .minOf x y => .minOf x.toExtLiteral y.toExtLiteral

/-- Every atom of the term is a position of the chain. -/
def AExpr.inRange (cs : List CodeState) : AExpr → Bool
  | .const _ => true
  | .atom a => (cs[a.pos]?).isSome
  | .sub x y => x.inRange cs && y.inRange cs
  | .add x y => x.inRange cs && y.inRange cs
  | .minOf x y => x.inRange cs && y.inRange cs

/-- The translation of sentences. -/
def Ann.toExt (cs : List CodeState) : Ann → ExtAnn
  | .le x y => .le (x.toExt cs) (y.toExt cs)
  | .eq x y => .eq (x.toExt cs) (y.toExt cs)
  | .wf i => .wf i
  | .gen i r σ S => .gen i r σ S

theorem AExpr.defined_of_inRange (cs : List CodeState) :
    ∀ x : AExpr, x.inRange cs = true → x.defined cs = true := by
  intro x
  induction x with
  | const _ => intro _; rfl
  | atom _ => intro h; exact h
  | sub x y ihx ihy =>
      intro h
      simp only [AExpr.inRange, Bool.and_eq_true] at h
      simp only [AExpr.defined, Bool.and_eq_true]
      exact ⟨ihx h.1, ihy h.2⟩
  | add x y ihx ihy =>
      intro h
      simp only [AExpr.inRange, Bool.and_eq_true] at h
      simp only [AExpr.defined, Bool.and_eq_true]
      exact ⟨ihx h.1, ihy h.2⟩
  | minOf x y ihx ihy =>
      intro h
      simp only [AExpr.inRange, Bool.and_eq_true] at h
      simp only [AExpr.defined, Bool.or_eq_true]
      exact Or.inl (ihx h.1)

/-- On a term whose atoms are all inside the chain, the translation is the
    literal one. -/
theorem AExpr.toExt_eq_literal (cs : List CodeState) :
    ∀ x : AExpr, x.inRange cs = true → x.toExt cs = x.toExtLiteral := by
  intro x
  induction x with
  | const _ => intro _; rfl
  | atom _ => intro _; rfl
  | sub x y ihx ihy =>
      intro h
      simp only [AExpr.inRange, Bool.and_eq_true] at h
      simp only [AExpr.toExt, AExpr.toExtLiteral, ihx h.1, ihy h.2]
  | add x y ihx ihy =>
      intro h
      simp only [AExpr.inRange, Bool.and_eq_true] at h
      simp only [AExpr.toExt, AExpr.toExtLiteral, ihx h.1, ihy h.2]
  | minOf x y ihx ihy =>
      intro h
      simp only [AExpr.inRange, Bool.and_eq_true] at h
      simp only [AExpr.toExt, AExpr.toExtLiteral, AExpr.defined_of_inRange cs x h.1,
        AExpr.defined_of_inRange cs y h.2, ihx h.1, ihy h.2]

/-- `defined` is denotation in the `Derives` reading, for every measure. -/
theorem isSome_aexprValue (dMeasure : Field → CodeState → Nat) (cs : List CodeState) :
    ∀ x : AExpr, (aexprValue dMeasure cs x).isSome = x.defined cs := by
  intro x
  induction x with
  | const _ => rfl
  | atom a =>
      simp only [aexprValue, atomValue, AExpr.defined]
      cases cs[a.pos]? <;> rfl
  | sub x y ihx ihy =>
      simp only [aexprValue, AExpr.defined, ← ihx, ← ihy]
      cases aexprValue dMeasure cs x <;> cases aexprValue dMeasure cs y <;> rfl
  | add x y ihx ihy =>
      simp only [aexprValue, AExpr.defined, ← ihx, ← ihy]
      cases aexprValue dMeasure cs x <;> cases aexprValue dMeasure cs y <;> rfl
  | minOf x y ihx ihy =>
      simp only [aexprValue, AExpr.defined, ← ihx, ← ihy]
      cases aexprValue dMeasure cs x <;> cases aexprValue dMeasure cs y <;> rfl

theorem defined_of_denotes {dMeasure : Field → CodeState → Nat} {cs : List CodeState}
    {x : AExpr} (h : denotes dMeasure cs x) : x.defined cs = true := by
  obtain ⟨v, hv⟩ := h
  rw [← isSome_aexprValue dMeasure cs x, hv]
  rfl

/-- A term that denotes in the `Derives` reading has a translation that
    denotes in the `ExtDerives` reading, for every `ExtNat`-valued measure. -/
theorem extDenotes_toExt (dMeasure : ExtMeasure) (cs : List CodeState) :
    ∀ x : AExpr, x.defined cs = true → extDenotes dMeasure cs (x.toExt cs) := by
  intro x
  induction x with
  | const v => intro _; exact ⟨ExtNat.finite v, rfl⟩
  | atom a =>
      intro h
      simp only [AExpr.defined] at h
      cases hs : cs[a.pos]? with
      | none => rw [hs] at h; exact absurd h (by decide)
      | some s =>
          exact ⟨extFieldValue dMeasure a.field s, by
            simp only [AExpr.toExt, extAexprValue, extAtomValue, hs, Option.map_some]⟩
  | sub x y ihx ihy =>
      intro h
      simp only [AExpr.defined, Bool.and_eq_true] at h
      obtain ⟨a, ha⟩ := ihx h.1
      obtain ⟨b, hb⟩ := ihy h.2
      exact ⟨ExtNat.sub a b, by simp only [AExpr.toExt, extAexprValue, ha, hb]⟩
  | add x y ihx ihy =>
      intro h
      simp only [AExpr.defined, Bool.and_eq_true] at h
      obtain ⟨a, ha⟩ := ihx h.1
      obtain ⟨b, hb⟩ := ihy h.2
      exact ⟨ExtNat.add a b, by simp only [AExpr.toExt, extAexprValue, ha, hb]⟩
  | minOf x y ihx ihy =>
      intro h
      cases hx : x.defined cs <;> cases hy : y.defined cs
      · simp only [AExpr.defined, hx, hy] at h
        exact absurd h (by decide)
      · simp only [AExpr.toExt, hx, hy]
        exact ihy hy
      · simp only [AExpr.toExt, hx, hy]
        exact ihx hx
      · obtain ⟨a, ha⟩ := ihx hx
        obtain ⟨b, hb⟩ := ihy hy
        exact ⟨ExtNat.min a b, by simp only [AExpr.toExt, hx, hy, extAexprValue, ha, hb]⟩

/-- The translation of derivations: every sentence `Derives` derives on a
    chain has its translation derived by `ExtDerives` on the same chain, over
    any `ExtNat`-valued measure and any seam-certificate policy. -/
theorem Derives.toExt {dMeasure : Field → CodeState → Nat} (dMeasure' : ExtMeasure)
    (seamCert : SeamCertPolicy) {cs : List CodeState} {a : Ann}
    (h : Derives dMeasure cs a) : ExtDerives dMeasure' seamCert cs (a.toExt cs) := by
  induction h with
  | instSkip i f s t hi hj hstep =>
      exact ExtDerives.instSkip i f s t hi hj hstep
  | instDeleteN i r s t hi hj hstep =>
      exact ExtDerives.instDeleteN i r s t hi hj hstep
  | instAddN i sector support s t hi hj hstep =>
      exact ExtDerives.instAddN i sector support s t hi hj hstep
  | instGraftN i q sector ids s t hi hj hstep =>
      exact ExtDerives.instGraftN i q sector ids s t hi hj hstep
  | instDeleteK i r s t hi hj hstep =>
      exact ExtDerives.instDeleteK i r s t hi hj hstep
  | instDeleteKSub i r s t hi hj hstep =>
      exact ExtDerives.instDeleteKSub i r s t hi hj hstep
  | instAddK i sector support s t hi hj hstep =>
      exact ExtDerives.instAddK i sector support s t hi hj hstep
  | instAddKSub i sector support s t hi hj hstep =>
      exact ExtDerives.instAddKSub i sector support s t hi hj hstep
  | instGraftK i q sector ids s t hi hj hstep =>
      exact ExtDerives.instGraftK i q sector ids s t hi hj hstep
  | instSkipWF i s t hi hj hstep =>
      exact ExtDerives.instSkipWF i s t hi hj hstep
  | instDeleteWF i r s t hi hj hstep =>
      exact ExtDerives.instDeleteWF i r s t hi hj hstep
  | instAddWF i sector support s t hi hj hstep =>
      exact ExtDerives.instAddWF i sector support s t hi hj hstep
  | instGraftWF i q sector ids s t hi hj hstep =>
      exact ExtDerives.instGraftWF i q sector ids s t hi hj hstep
  | instDeleteDX i r s t hi hj hstep =>
      exact ExtDerives.instDeleteDX i r s t hi hj hstep
  | instDeleteDZ i r s t hi hj hstep =>
      exact ExtDerives.instDeleteDZ i r s t hi hj hstep
  | instDeleteD i r s t hi hj hstep =>
      exact ExtDerives.instDeleteD i r s t hi hj hstep
  | instDeleteW i r s t hi hj hstep =>
      exact ExtDerives.instDeleteW i r s t hi hj hstep
  | instDeleteR i r s t hi hj hstep =>
      exact ExtDerives.instDeleteR i r s t hi hj hstep
  | instDeleteKappa i r s t hi hj hstep =>
      exact ExtDerives.instDeleteKappa i r s t hi hj hstep
  | instAddDX i sector support s t hi hj hstep =>
      exact ExtDerives.instAddDX i sector support s t hi hj hstep
  | instAddDZ i sector support s t hi hj hstep =>
      exact ExtDerives.instAddDZ i sector support s t hi hj hstep
  | instAddD i sector support s t hi hj hstep =>
      exact ExtDerives.instAddD i sector support s t hi hj hstep
  | instAddW i sector support s t hi hj hstep =>
      exact ExtDerives.instAddW i sector support s t hi hj hstep
  | instAddR i sector support s t hi hj hstep =>
      exact ExtDerives.instAddR i sector support s t hi hj hstep
  | instAddKappa i sector support s t hi hj hstep =>
      exact ExtDerives.instAddKappa i sector support s t hi hj hstep
  | transit_le_le x y z h1 h2 ih_h1 ih_h2 =>
      exact ExtDerives.transit_le_le _ _ _ ih_h1 ih_h2
  | transit_le_eq x y z h1 h2 ih_h1 ih_h2 =>
      exact ExtDerives.transit_le_eq _ _ _ ih_h1 ih_h2
  | transit_eq_le x y z h1 h2 ih_h1 ih_h2 =>
      exact ExtDerives.transit_eq_le _ _ _ ih_h1 ih_h2
  | transit_eq_eq x y z h1 h2 ih_h1 ih_h2 =>
      exact ExtDerives.transit_eq_eq _ _ _ ih_h1 ih_h2
  | eq_sym x y h ih_h =>
      exact ExtDerives.eq_sym _ _ ih_h
  | genMint i sector support s t hi hj hstep =>
      exact ExtDerives.genMint i sector support s t hi hj hstep
  | genSkip i r σ S s t hi hj hstep h ih_h =>
      exact ExtDerives.genSkip i r σ S s t hi hj hstep ih_h
  | genDelete i r r' σ S s t hi hj hstep hsurvives h ih_h =>
      exact ExtDerives.genDelete i r r' σ S s t hi hj hstep hsurvives ih_h
  | genAdd i r σ S sector support s t hi hj hstep h ih_h =>
      exact ExtDerives.genAdd i r σ S sector support s t hi hj hstep ih_h
  | genInput r σ S s h0 hrow =>
      exact ExtDerives.genInput r σ S s h0 hrow
  | genGraft i r σ S q sector ids s t hi hj hstep hsurvives h ih_h =>
      exact ExtDerives.genGraft i r σ S q sector ids s t hi hj hstep hsurvives ih_h
  | genGraftMint i q sector ids s t row hi hj hstep hrow =>
      exact ExtDerives.genGraftMint i q sector ids s t row hi hj hstep hrow
  | genExtend i r σ S delta adds s t hi hj hstep h ih_h =>
      exact ExtDerives.genExtend i r σ S delta adds s t hi hj hstep ih_h
  | genPeel i r r_id σ S q tau s t hi hj hstep hsurvives h ih_h =>
      exact ExtDerives.genPeel i r r_id σ S q tau s t hi hj hstep hsurvives ih_h
  | genPuncture i r σ S q s t hi hj hstep hsurvives h ih_h =>
      exact ExtDerives.genPuncture i r σ S q s t hi hj hstep hsurvives ih_h
  | genHadamard i r σ S T s t hi hj hstep hglobal h ih_h =>
      exact ExtDerives.genHadamard i r σ S T s t hi hj hstep hglobal ih_h
  | genRebase i r σ S sector matrix s t hi hj hstep hsurvives h ih_h =>
      exact ExtDerives.genRebase i r σ S sector matrix s t hi hj hstep hsurvives ih_h
  | genHadamardSplit i T s t row hi hj hstep hsplit hrow =>
      exact ExtDerives.genHadamardSplit i T s t row hi hj hstep hsplit hrow
  | genRebaseMint i sector matrix s t row hi hj hstep hrow =>
      exact ExtDerives.genRebaseMint i sector matrix s t row hi hj hstep hrow
  | genExtendMint i delta adds s t row hi hj hstep hrow =>
      exact ExtDerives.genExtendMint i delta adds s t row hi hj hstep hrow
  | genCnotSwap i r σ S U s t hi hj hstep h ih_h =>
      exact ExtDerives.genCnotSwap i r σ S U s t hi hj hstep ih_h
  | genSplit i r σ S QA R s t hi hj hstep hsurvives h ih_h =>
      exact ExtDerives.genSplit i r σ S QA R s t hi hj hstep hsurvives ih_h
  | genRelabel i r σ S sig s t hi hj hstep h ih_h =>
      exact ExtDerives.genRelabel i r σ S sig s t hi hj hstep ih_h
  | genDecouple i L q A gates TX TZ s t row hi hj hstep hrow =>
      exact ExtDerives.genDecouple i L q A gates TX TZ s t row hi hj hstep hrow
  | min_le_left x y hx =>
      have dx := defined_of_denotes hx
      show ExtDerives dMeasure' seamCert cs
        (ExtAnn.le ((AExpr.minOf x y).toExt cs) (x.toExt cs))
      cases hy : y.defined cs
      · simp only [AExpr.toExt, dx, hy]
        exact ExtDerives.le_refl _ (extDenotes_toExt dMeasure' cs x dx)
      · simp only [AExpr.toExt, dx, hy]
        exact ExtDerives.min_le_left _ _ (extDenotes_toExt dMeasure' cs x dx)
          (extDenotes_toExt dMeasure' cs y hy)
  | min_le_right x y hy =>
      have dy := defined_of_denotes hy
      show ExtDerives dMeasure' seamCert cs
        (ExtAnn.le ((AExpr.minOf x y).toExt cs) (y.toExt cs))
      cases hx : x.defined cs
      · simp only [AExpr.toExt, hx, dy]
        exact ExtDerives.le_refl _ (extDenotes_toExt dMeasure' cs y dy)
      · simp only [AExpr.toExt, hx, dy]
        exact ExtDerives.min_le_right _ _ (extDenotes_toExt dMeasure' cs x hx)
          (extDenotes_toExt dMeasure' cs y dy)
  | le_min t x y h1 h2 ih1 ih2 =>
      show ExtDerives dMeasure' seamCert cs
        (ExtAnn.le (t.toExt cs) ((AExpr.minOf x y).toExt cs))
      cases hx : x.defined cs <;> cases hy : y.defined cs
      · simp only [AExpr.toExt, hx, hy]
        exact ExtDerives.le_min _ _ _ ih1 ih2
      · simp only [AExpr.toExt, hx, hy]
        exact ih2
      · simp only [AExpr.toExt, hx, hy]
        exact ih1
      · simp only [AExpr.toExt, hx, hy]
        exact ExtDerives.le_min _ _ _ ih1 ih2
  | le_refl x hx =>
      exact ExtDerives.le_refl _ (extDenotes_toExt dMeasure' cs x (defined_of_denotes hx))
  | eq_refl x hx =>
      exact ExtDerives.eq_refl _ (extDenotes_toExt dMeasure' cs x (defined_of_denotes hx))

/-! ### Truth under the finite reading of the measure -/

/-- A `Nat`-valued measure read in `ExtNat`, every value finite. -/
def liftMeasure (dMeasure : Field → CodeState → Nat) : ExtMeasure :=
  fun f s => ExtNat.finite (dMeasure f s)

theorem extFieldValue_liftMeasure (dMeasure : Field → CodeState → Nat) (f : Field)
    (s : CodeState) :
    extFieldValue (liftMeasure dMeasure) f s = ExtNat.finite (fieldValue dMeasure f s) := by
  cases f <;> rfl

/-- The value of a term in the `Derives` reading is the value of its
    translation under the finite reading of the measure. -/
theorem aexprValue_toExt (dMeasure : Field → CodeState → Nat) (cs : List CodeState) :
    ∀ (x : AExpr) (v : Nat), aexprValue dMeasure cs x = some v →
      extAexprValue (liftMeasure dMeasure) cs (x.toExt cs) = some (ExtNat.finite v) := by
  intro x
  induction x with
  | const c =>
      intro v h
      simp only [aexprValue, Option.some.injEq] at h
      subst h
      rfl
  | atom a =>
      intro v h
      simp only [aexprValue, atomValue] at h
      cases hs : cs[a.pos]? with
      | none => rw [hs] at h; exact absurd h (by simp)
      | some s =>
          rw [hs] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          simp only [AExpr.toExt, extAexprValue, extAtomValue, hs, Option.map_some,
            extFieldValue_liftMeasure]
  | sub x y ihx ihy =>
      intro v h
      simp only [aexprValue] at h
      cases hx : aexprValue dMeasure cs x with
      | none => rw [hx] at h; exact absurd h (by simp)
      | some a =>
          cases hy : aexprValue dMeasure cs y with
          | none => rw [hx, hy] at h; exact absurd h (by simp)
          | some b =>
              rw [hx, hy] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [AExpr.toExt, extAexprValue, ihx a hx, ihy b hy, ExtNat.sub]
  | add x y ihx ihy =>
      intro v h
      simp only [aexprValue] at h
      cases hx : aexprValue dMeasure cs x with
      | none => rw [hx] at h; exact absurd h (by simp)
      | some a =>
          cases hy : aexprValue dMeasure cs y with
          | none => rw [hx, hy] at h; exact absurd h (by simp)
          | some b =>
              rw [hx, hy] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [AExpr.toExt, extAexprValue, ihx a hx, ihy b hy, ExtNat.add]
  | minOf x y ihx ihy =>
      intro v h
      simp only [aexprValue] at h
      have dx := isSome_aexprValue dMeasure cs x
      have dy := isSome_aexprValue dMeasure cs y
      cases hx : aexprValue dMeasure cs x with
      | none =>
          cases hy : aexprValue dMeasure cs y with
          | none => rw [hx, hy] at h; exact absurd h (by simp [optMin])
          | some b =>
              rw [hx, hy] at h
              simp only [optMin, Option.some.injEq] at h
              subst h
              rw [hx] at dx
              rw [hy] at dy
              simp only [AExpr.toExt, ← dx, ← dy, Option.isSome_none, Option.isSome_some]
              exact ihy b hy
      | some a =>
          cases hy : aexprValue dMeasure cs y with
          | none =>
              rw [hx, hy] at h
              simp only [optMin, Option.some.injEq] at h
              subst h
              rw [hx] at dx
              rw [hy] at dy
              simp only [AExpr.toExt, ← dx, ← dy, Option.isSome_none, Option.isSome_some]
              exact ihx a hx
          | some b =>
              rw [hx, hy] at h
              simp only [optMin, Option.some.injEq] at h
              subst h
              rw [hx] at dx
              rw [hy] at dy
              simp only [AExpr.toExt, ← dx, ← dy, Option.isSome_some, extAexprValue,
                ihx a hx, ihy b hy, ExtNat.min]

/-- Truth in the `Derives` reading gives truth of the translation in the
    `ExtDerives` reading, under the finite reading of the measure. -/
theorem annTrue_toExt (dMeasure : Field → CodeState → Nat) (cs : List CodeState) :
    ∀ a : Ann, AnnTrue dMeasure cs a →
      ExtAnnTrue (liftMeasure dMeasure) cs (a.toExt cs) := by
  intro a h
  cases a with
  | le x y =>
      obtain ⟨v, w, hv, hw, hle⟩ := h
      exact ⟨ExtNat.finite v, ExtNat.finite w, aexprValue_toExt dMeasure cs x v hv,
        aexprValue_toExt dMeasure cs y w hw, hle⟩
  | eq x y =>
      obtain ⟨v, hv, hw⟩ := h
      exact ⟨ExtNat.finite v, aexprValue_toExt dMeasure cs x v hv,
        aexprValue_toExt dMeasure cs y v hw⟩
  | wf i => exact h
  | gen i r σ S => exact h

/-! ### One soundness theorem for both systems -/

/-- A derivation of `Derives` on a well-formed evaluation chain is true,
    after translation, in the `ExtNat` reading, for every measure that
    satisfies the laws of the expanded operation set. -/
theorem derives_sound_ext_of_laws {dMeasure : Field → CodeState → Nat}
    (dMeasure' : ExtMeasure) (hlaws : ExtMeasureLaws dMeasure')
    (cs : List CodeState) (hctxt : WellFormedContext cs) (hchain : Chain cs)
    {a : Ann} (h : Derives dMeasure cs a) :
    ExtModels dMeasure' cs (a.toExt cs) :=
  ext_judgment_soundness dMeasure' hlaws noSeamCert (seamCertSound_none dMeasure') cs hctxt
    hchain _ (h.toExt dMeasure' noSeamCert)

/-- The same for the exact distance, with no distance hypothesis. -/
theorem derives_sound_ext {dMeasure : Field → CodeState → Nat}
    (cs : List CodeState) (hctxt : WellFormedContext cs) (hchain : Chain cs)
    {a : Ann} (h : Derives dMeasure cs a) :
    ExtModels exactExtMeasure cs (a.toExt cs) :=
  derives_sound_ext_of_laws exactExtMeasure extMeasureLaws_exact cs hctxt hchain h

end CodeCalculus
