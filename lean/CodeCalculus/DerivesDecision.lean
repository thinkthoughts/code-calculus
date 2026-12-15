import CodeCalculus.Soundness
import CodeCalculus.DerivabilityFragment

/-!
# Deciding the order fragment of `Derives`

`Derives` (`CodeCalculus/Soundness.lean`) concludes four kinds of sentence. This
module treats the two order sentences, `Ann.le x y` and `Ann.eq x y`, and shows
that their derivability reduces to a syntactic normal form over the finitely
many instance facts of the chain.

* `Inst cs` restates the twenty-one instance rules of `Derives` whose conclusion is
  an order sentence (the `n`, `k`, distance, `w`, `r`, and `κ` cells), with the same premises.
  `Inst.derives` maps each back into `Derives`, and the completeness proof maps
  each `Derives` instance case into `Inst`, so Lean checks the restatement in
  both directions.
* `nfLe` / `nfEq` are the normal forms. `t ≤ minOf a b` holds either through
  both components (`le_min`) or as a syntactic projection of `t` (`projB`);
  `t ≤ y` for any other `y` holds through a denoting leaf `p` of `t` and the
  atom-level relation `R p y`, which is reflexivity or derivability in the
  `minOf`-free fragment of `CodeCalculus/DerivabilityFragment.lean` over the
  base facts.
* `derives_le_iff` and `derives_eq_iff`: for any list `B` whose members are
  exactly the instance facts (`BaseSpec`), derivability equals the normal form.
  This is a cut-elimination result: transitivity through `minOf` middle terms
  and through non-base terms is never needed.
* `instBase` builds such a list from a finite candidate list `cands cs`, given a
  decision procedure for `Inst`. Under that hypothesis `Derives dM cs (Ann.le x y)`
  and `Derives dM cs (Ann.eq x y)` are decidable.

The side conditions of `Derives` make derivability syntactic, not semantic:
`min_le_left x y` needs only `x` to denote, so a non-denoting component inside a
`minOf` blocks some derivations whose two sides have equal values. The normal
form keeps that syntax (`projB`, `leaves`) rather than reading terms as sets of
atoms, so `CodeCalculus/DerivabilityMeet.lean`'s canonical atom lists are not
used here.

Deciding `Inst` itself, whether two consecutive states of the chain are related
by `skip`, some `delete r`, some `addStab`, or some `graft`, is a hypothesis here
(`DecidablePred (Inst cs)`); `CodeCalculus/StepRecognition.lean` discharges it,
so the two sentences are decidable for every chain. The `Ann.wf` and `Ann.gen`
sentences, whose rules are separate (the `gen` rules carry the `W13` half), are
not covered here; `CodeCalculus/WfDecision.lean` treats `Ann.wf` and
`CodeCalculus/GenDecision.lean` treats `Ann.gen`.

No `sorry`; the module depends only on `propext` and `Quot.sound`.
-/

namespace CodeCalculus.DerivesDecision

/-! ### The order-sentence instance rules -/

/-- The twenty-one instance rules of `Derives` that conclude `Ann.le` or `Ann.eq`,
    restated with their premises. -/
inductive Inst (cs : List CodeState) : Ann → Prop where
  | instSkip (i : Nat) (f : Field) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval Command.skip s t) :
      Inst cs (Ann.eq (AExpr.atom ⟨i + 1, f⟩) (AExpr.atom ⟨i, f⟩))
  | instDeleteN (i r : Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.delete r) s t) :
      Inst cs (Ann.eq (AExpr.atom ⟨i + 1, Field.n⟩) (AExpr.atom ⟨i, Field.n⟩))
  | instAddN (i : Nat) (sector : Sector) (support : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.addStab sector support) s t) :
      Inst cs (Ann.eq (AExpr.atom ⟨i + 1, Field.n⟩) (AExpr.atom ⟨i, Field.n⟩))
  | instGraftN (i q : Nat) (sector : Sector) (ids : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.graft q sector ids) s t) :
      Inst cs (Ann.eq (AExpr.atom ⟨i + 1, Field.n⟩)
        (AExpr.sub (AExpr.atom ⟨i, Field.n⟩) (AExpr.const 1)))
  -- k cells (per-primitive rank bookkeeping, discharged by the rank-decrease
  -- lemmas of `WellFormedness.lean` under the dimension bound `RanksFit`,
  -- which `ranksFit_of_wf` derives from the context's well-formedness). Each
  -- cell has an exact additive row (`k' = k + 1`, `k = k' + 1`, the spec's
  -- form) and a truncated row (`k = k' ∸ 1`, `k' = k ∸ 1`), the latter a
  -- consequence of the former in `Nat`; both are kept because two-step `k`
  -- compositions by `TRANSITIVITY` need a shared middle term;
  -- module note).
  | instDeleteK (i r : Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.delete r) s t) :
      Inst cs (Ann.eq (AExpr.atom ⟨i + 1, Field.k⟩)
        (AExpr.add (AExpr.atom ⟨i, Field.k⟩) (AExpr.const 1)))
  | instDeleteKSub (i r : Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.delete r) s t) :
      Inst cs (Ann.eq (AExpr.atom ⟨i, Field.k⟩)
        (AExpr.sub (AExpr.atom ⟨i + 1, Field.k⟩) (AExpr.const 1)))
  | instAddK (i : Nat) (sector : Sector) (support : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.addStab sector support) s t) :
      Inst cs (Ann.eq (AExpr.atom ⟨i, Field.k⟩)
        (AExpr.add (AExpr.atom ⟨i + 1, Field.k⟩) (AExpr.const 1)))
  | instAddKSub (i : Nat) (sector : Sector) (support : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.addStab sector support) s t) :
      Inst cs (Ann.eq (AExpr.atom ⟨i + 1, Field.k⟩)
        (AExpr.sub (AExpr.atom ⟨i, Field.k⟩) (AExpr.const 1)))
  | instGraftK (i q : Nat) (sector : Sector) (ids : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.graft q sector ids) s t) :
      Inst cs (Ann.eq (AExpr.atom ⟨i + 1, Field.k⟩)
        (AExpr.atom ⟨i, Field.k⟩))
  -- distance bounds for deletion and addition (sector and full): the §4.3 and
  -- §4.5 cells, discharged by `judgment_soundness` from `MeasureMonotone`.
  | instDeleteDX (i r : Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.delete r) s t) :
      Inst cs (Ann.le (AExpr.atom ⟨i + 1, Field.dX⟩)
        (AExpr.atom ⟨i, Field.dX⟩))
  | instDeleteDZ (i r : Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.delete r) s t) :
      Inst cs (Ann.le (AExpr.atom ⟨i + 1, Field.dZ⟩)
        (AExpr.atom ⟨i, Field.dZ⟩))
  | instDeleteD (i r : Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.delete r) s t) :
      Inst cs (Ann.le (AExpr.atom ⟨i + 1, Field.d⟩)
        (AExpr.atom ⟨i, Field.d⟩))
  | instAddDX (i : Nat) (sector : Sector) (support : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.addStab sector support) s t) :
      Inst cs (Ann.le (AExpr.atom ⟨i, Field.dX⟩)
        (AExpr.atom ⟨i + 1, Field.dX⟩))
  | instAddDZ (i : Nat) (sector : Sector) (support : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.addStab sector support) s t) :
      Inst cs (Ann.le (AExpr.atom ⟨i, Field.dZ⟩)
        (AExpr.atom ⟨i + 1, Field.dZ⟩))
  | instAddD (i : Nat) (sector : Sector) (support : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.addStab sector support) s t) :
      Inst cs (Ann.le (AExpr.atom ⟨i, Field.d⟩)
        (AExpr.atom ⟨i + 1, Field.d⟩))
  -- display-derived cells (§4.21, §4.22): `w` and `r` fall under deletion and
  -- rise under addition; `κ` does the opposite.
  | instDeleteW (i r : Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.delete r) s t) :
      Inst cs (Ann.le (AExpr.atom ⟨i + 1, Field.w⟩)
        (AExpr.atom ⟨i, Field.w⟩))
  | instAddW (i : Nat) (sector : Sector) (support : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.addStab sector support) s t) :
      Inst cs (Ann.le (AExpr.atom ⟨i, Field.w⟩)
        (AExpr.atom ⟨i + 1, Field.w⟩))
  | instDeleteR (i r : Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.delete r) s t) :
      Inst cs (Ann.le (AExpr.atom ⟨i + 1, Field.r⟩)
        (AExpr.atom ⟨i, Field.r⟩))
  | instAddR (i : Nat) (sector : Sector) (support : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.addStab sector support) s t) :
      Inst cs (Ann.le (AExpr.atom ⟨i, Field.r⟩)
        (AExpr.atom ⟨i + 1, Field.r⟩))
  | instDeleteKappa (i r : Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.delete r) s t) :
      Inst cs (Ann.le (AExpr.atom ⟨i, Field.kappa⟩)
        (AExpr.atom ⟨i + 1, Field.kappa⟩))
  | instAddKappa (i : Nat) (sector : Sector) (support : List Nat) (s t : CodeState)
      (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t)
      (hstep : Eval (Command.addStab sector support) s t) :
      Inst cs (Ann.le (AExpr.atom ⟨i + 1, Field.kappa⟩)
        (AExpr.atom ⟨i, Field.kappa⟩))

theorem Inst.derives {dM : Field → CodeState → Nat} {cs : List CodeState} {a : Ann}
    (h : Inst cs a) : Derives dM cs a := by
  cases h with
  | instSkip i f s t hi hj hs => exact Derives.instSkip i f s t hi hj hs
  | instDeleteN i r s t hi hj hs => exact Derives.instDeleteN i r s t hi hj hs
  | instAddN i σ S s t hi hj hs => exact Derives.instAddN i σ S s t hi hj hs
  | instGraftN i q σ ids s t hi hj hs => exact Derives.instGraftN i q σ ids s t hi hj hs
  | instDeleteK i r s t hi hj hs => exact Derives.instDeleteK i r s t hi hj hs
  | instDeleteKSub i r s t hi hj hs => exact Derives.instDeleteKSub i r s t hi hj hs
  | instAddK i σ S s t hi hj hs => exact Derives.instAddK i σ S s t hi hj hs
  | instAddKSub i σ S s t hi hj hs => exact Derives.instAddKSub i σ S s t hi hj hs
  | instGraftK i q σ ids s t hi hj hs => exact Derives.instGraftK i q σ ids s t hi hj hs
  | instDeleteDX i r s t hi hj hs => exact Derives.instDeleteDX i r s t hi hj hs
  | instDeleteDZ i r s t hi hj hs => exact Derives.instDeleteDZ i r s t hi hj hs
  | instDeleteD i r s t hi hj hs => exact Derives.instDeleteD i r s t hi hj hs
  | instAddDX i σ S s t hi hj hs => exact Derives.instAddDX i σ S s t hi hj hs
  | instAddDZ i σ S s t hi hj hs => exact Derives.instAddDZ i σ S s t hi hj hs
  | instAddD i σ S s t hi hj hs => exact Derives.instAddD i σ S s t hi hj hs
  | instDeleteW i r s t hi hj hs => exact Derives.instDeleteW i r s t hi hj hs
  | instAddW i σ S s t hi hj hs => exact Derives.instAddW i σ S s t hi hj hs
  | instDeleteR i r s t hi hj hs => exact Derives.instDeleteR i r s t hi hj hs
  | instAddR i σ S s t hi hj hs => exact Derives.instAddR i σ S s t hi hj hs
  | instDeleteKappa i r s t hi hj hs => exact Derives.instDeleteKappa i r s t hi hj hs
  | instAddKappa i σ S s t hi hj hs => exact Derives.instAddKappa i σ S s t hi hj hs

/-! ### Denotation -/

instance denotesDec (dM : Field → CodeState → Nat) (cs : List CodeState) (x : AExpr) :
    Decidable (denotes dM cs x) :=
  decidable_of_iff ((aexprValue dM cs x).isSome = true) (by
    unfold denotes; exact Option.isSome_iff_exists)

theorem denotes_minOf {dM : Field → CodeState → Nat} {cs : List CodeState} {a b : AExpr} :
    denotes dM cs (.minOf a b) ↔ denotes dM cs a ∨ denotes dM cs b := by
  unfold denotes
  simp only [aexprValue]
  cases aexprValue dM cs a <;> cases aexprValue dM cs b <;> simp [optMin]

/-! ### Syntax: meets, leaves, projections -/

def isMin : AExpr → Bool
  | .minOf _ _ => true
  | _ => false

/-- The non-`minOf` subterms reached by descending through `minOf`. -/
def leaves : AExpr → List AExpr
  | .minOf a b => leaves a ++ leaves b
  | e => [e]

theorem isMin_true {y : AExpr} (h : isMin y = true) : ∃ a b, y = .minOf a b := by
  cases y <;> simp [isMin] at h ⊢

theorem leaves_opq {x : AExpr} (h : isMin x = false) : leaves x = [x] := by
  cases x <;> simp_all [leaves, isMin]

theorem leaves_opaque {t p : AExpr} (h : p ∈ leaves t) : isMin p = false := by
  induction t with
  | minOf a b iha ihb =>
    simp only [leaves, List.mem_append] at h
    rcases h with h | h
    · exact iha h
    · exact ihb h
  | const v => simp [leaves] at h; subst h; rfl
  | atom v => simp [leaves] at h; subst h; rfl
  | sub a b _ _ => simp [leaves] at h; subst h; rfl
  | add a b _ _ => simp [leaves] at h; subst h; rfl

section
variable (dM : Field → CodeState → Nat) (cs : List CodeState) (B : List (Frag.Edge AExpr))

/-- `projB t y`: `t ≤ y` by reflexivity and the two projection rules only. -/
def projB : AExpr → AExpr → Bool
  | .minOf a b, y =>
      (y == .minOf a b && decide (denotes dM cs y)) || projB a y || projB b y
  | t, y => y == t && decide (denotes dM cs y)

/-- The atom-level relation: reflexivity on a denoting term, or `≤` in the
    `minOf`-free fragment over the base facts. -/
def R (p y : AExpr) : Bool :=
  (p == y && decide (denotes dM cs p)) || decide (Frag.Der B .le p y)

/-- Normal form of `t ≤ y`. -/
def nfLe (t : AExpr) : AExpr → Bool
  | .minOf a b => (nfLe t a && nfLe t b) || projB dM cs t (.minOf a b)
  | y => (leaves t).any (fun p => decide (denotes dM cs p) && R dM cs B p y)

/-- Normal form of `x = y`. -/
def nfEq (x y : AExpr) : Bool :=
  (x == y && decide (denotes dM cs x)) || decide (Frag.Der B .eq x y)

end

section
variable {dM : Field → CodeState → Nat} {cs : List CodeState} {B : List (Frag.Edge AExpr)}

theorem nfLe_opq {t y : AExpr} (hy : isMin y = false) :
    nfLe dM cs B t y = true ↔ ∃ p ∈ leaves t, denotes dM cs p ∧ R dM cs B p y = true := by
  cases y <;> simp_all [nfLe, isMin, List.any_eq_true]

theorem proj_leaves {t p : AExpr} (hp : isMin p = false) :
    projB dM cs t p = true ↔ p ∈ leaves t ∧ denotes dM cs p := by
  induction t with
  | minOf a b iha ihb =>
    have hne : p ≠ .minOf a b := by intro h; subst h; simp [isMin] at hp
    simp only [projB, leaves, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, iha, ihb, List.mem_append]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact absurd h hne
      · exact ⟨Or.inl h1, h2⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨h1, h2⟩
  | const v => simp [projB, leaves]
  | atom v => simp [projB, leaves]
  | sub a b _ _ => simp [projB, leaves]
  | add a b _ _ => simp [projB, leaves]

theorem proj_refl {t : AExpr} (h : denotes dM cs t) : projB dM cs t t = true := by
  cases t <;> simp [projB, h]

theorem proj_opq {y z : AExpr} (hy : isMin y = false) (h : projB dM cs y z = true) :
    z = y ∧ denotes dM cs z := by
  cases y with
  | minOf a b => simp [isMin] at hy
  | _ =>
    simp only [projB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact h

theorem proj_dn {t y : AExpr} (h : projB dM cs t y = true) :
    denotes dM cs y ∧ denotes dM cs t := by
  induction t with
  | minOf a b iha ihb =>
    simp only [projB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    rcases h with (⟨rfl, hd⟩ | h) | h
    · exact ⟨hd, hd⟩
    · exact ⟨(iha h).1, denotes_minOf.mpr (Or.inl (iha h).2)⟩
    · exact ⟨(ihb h).1, denotes_minOf.mpr (Or.inr (ihb h).2)⟩
  | const v => obtain ⟨rfl, hd⟩ := proj_opq rfl h; exact ⟨hd, hd⟩
  | atom v => obtain ⟨rfl, hd⟩ := proj_opq rfl h; exact ⟨hd, hd⟩
  | sub a b _ _ => obtain ⟨rfl, hd⟩ := proj_opq rfl h; exact ⟨hd, hd⟩
  | add a b _ _ => obtain ⟨rfl, hd⟩ := proj_opq rfl h; exact ⟨hd, hd⟩

theorem proj_trans {t y z : AExpr} (h1 : projB dM cs t y = true)
    (h2 : projB dM cs y z = true) : projB dM cs t z = true := by
  induction t with
  | minOf a b iha ihb =>
    simp only [projB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h1
    rcases h1 with (⟨rfl, _⟩ | h1) | h1
    · exact h2
    · simp [projB, iha h1]
    · simp [projB, ihb h1]
  | const v => obtain ⟨rfl, _⟩ := proj_opq rfl h1; exact h2
  | atom v => obtain ⟨rfl, _⟩ := proj_opq rfl h1; exact h2
  | sub a b _ _ => obtain ⟨rfl, _⟩ := proj_opq rfl h1; exact h2
  | add a b _ _ => obtain ⟨rfl, _⟩ := proj_opq rfl h1; exact h2

theorem nf_of_proj {t y : AExpr} (h : projB dM cs t y = true) : nfLe dM cs B t y = true := by
  cases hy : isMin y
  · rw [nfLe_opq hy]
    obtain ⟨hm, hd⟩ := (proj_leaves hy).mp h
    exact ⟨y, hm, hd, by simp [R, hd]⟩
  · obtain ⟨a, b, rfl⟩ := isMin_true hy
    simp [nfLe, h]

theorem nf_proj_trans {t : AExpr} :
    ∀ y z, nfLe dM cs B t y = true → projB dM cs y z = true → nfLe dM cs B t z = true := by
  intro y
  induction y with
  | minOf a b iha ihb =>
    intro z h1 h2
    have h2' := h2
    simp only [nfLe, Bool.or_eq_true, Bool.and_eq_true] at h1
    simp only [projB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h2
    rcases h1 with ⟨ha, hb⟩ | hp
    · rcases h2 with (⟨rfl, _⟩ | h2) | h2
      · simp [nfLe, ha, hb]
      · exact iha z ha h2
      · exact ihb z hb h2
    · exact nf_of_proj (proj_trans hp h2')
  | const v => intro z h1 h2; rw [(proj_opq rfl h2).1]; exact h1
  | atom v => intro z h1 h2; rw [(proj_opq rfl h2).1]; exact h1
  | sub a b _ _ => intro z h1 h2; rw [(proj_opq rfl h2).1]; exact h1
  | add a b _ _ => intro z h1 h2; rw [(proj_opq rfl h2).1]; exact h1

theorem R_trans {p y z : AExpr} (h1 : R dM cs B p y = true) (h2 : R dM cs B y z = true) :
    R dM cs B p z = true := by
  simp only [R, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2 ⊢
  rcases h1 with ⟨rfl, _⟩ | d1
  · exact h2
  · rcases h2 with ⟨rfl, _⟩ | d2
    · exact Or.inr d1
    · exact Or.inr (Frag.Der.trans d1 d2 : Frag.Der B .le p z)

theorem R_of_eqDer {y z : AExpr} (d : Frag.Der B .eq y z) : R dM cs B y z = true := by
  have hz : z ∈ Frag.verts B := Frag.mem_vset.mp (Frag.mem_verts_of_Der d).2
  simp only [R, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr (Frag.Der.trans d (Frag.Der.leRefl hz) : Frag.Der B .le y z)

theorem nf_trans_opq {t y z : AExpr} (hz : isMin z = false) (h1 : nfLe dM cs B t y = true)
    (h2 : nfLe dM cs B y z = true) : nfLe dM cs B t z = true := by
  rw [nfLe_opq hz] at h2 ⊢
  obtain ⟨p, hp, hdp, hR⟩ := h2
  have hpo := leaves_opaque hp
  have h3 := nf_proj_trans y p h1 ((proj_leaves hpo).mpr ⟨hp, hdp⟩)
  rw [nfLe_opq hpo] at h3
  obtain ⟨p', hp', hdp', hR'⟩ := h3
  exact ⟨p', hp', hdp', R_trans hR' hR⟩

theorem nf_trans {t y : AExpr} :
    ∀ z, nfLe dM cs B t y = true → nfLe dM cs B y z = true → nfLe dM cs B t z = true := by
  intro z
  induction z with
  | minOf a b iha ihb =>
    intro h1 h2
    have h2' := h2
    simp only [nfLe, Bool.or_eq_true, Bool.and_eq_true] at h2
    rcases h2 with ⟨ha, hb⟩ | hp
    · simp [nfLe, iha h1 ha, ihb h1 hb]
    · exact nf_proj_trans y _ h1 hp
  | const v => exact nf_trans_opq rfl
  | atom v => exact nf_trans_opq rfl
  | sub a b _ _ => exact nf_trans_opq rfl
  | add a b _ _ => exact nf_trans_opq rfl

end

/-! ### The base facts -/

/-- The sentence a labelled pair stands for. -/
def toAnn : Frag.Lab → AExpr → AExpr → Ann
  | .le => Ann.le
  | .eq => Ann.eq

/-- `B` lists exactly the instance facts of the chain. -/
def BaseSpec (cs : List CodeState) (B : List (Frag.Edge AExpr)) : Prop :=
  ∀ (l : Frag.Lab) (x y : AExpr), (⟨l, x, y⟩ : Frag.Edge AExpr) ∈ B ↔ Inst cs (toAnn l x y)

/-- Both sides of an instance fact denote, and neither is a meet. -/
theorem inst_props {dM : Field → CodeState → Nat} {cs : List CodeState} {a : Ann}
    (h : Inst cs a) : ∀ l x y, a = toAnn l x y →
      (denotes dM cs x ∧ isMin x = false) ∧ (denotes dM cs y ∧ isMin y = false) := by
  cases h <;> intro l x y heq <;> cases l <;> simp only [toAnn, Ann.le.injEq, Ann.eq.injEq,
    reduceCtorEq] at heq <;> obtain ⟨rfl, rfl⟩ := heq <;>
    simp_all [denotes, aexprValue, atomValue, isMin]

section
variable {dM : Field → CodeState → Nat} {cs : List CodeState} {B : List (Frag.Edge AExpr)}

theorem verts_props (hB : BaseSpec cs B) {p : AExpr} (h : p ∈ Frag.verts B) :
    denotes dM cs p ∧ isMin p = false := by
  simp only [Frag.verts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨e, he, hp⟩ := h
  have hi := (hB e.lab e.src e.dst).mp he
  have := inst_props (dM := dM) hi e.lab e.src e.dst rfl
  rcases hp with rfl | rfl
  · exact this.1
  · exact this.2

theorem der_props (hB : BaseSpec cs B) {l : Frag.Lab} {x y : AExpr} (d : Frag.Der B l x y) :
    (denotes dM cs x ∧ isMin x = false) ∧ (denotes dM cs y ∧ isMin y = false) :=
  ⟨verts_props hB (Frag.mem_vset.mp (Frag.mem_verts_of_Der d).1),
    verts_props hB (Frag.mem_vset.mp (Frag.mem_verts_of_Der d).2)⟩

theorem nf_eq_right (hB : BaseSpec cs B) {t y z : AExpr} (h1 : nfLe dM cs B t y = true)
    (h2 : nfEq dM cs B y z = true) : nfLe dM cs B t z = true := by
  simp only [nfEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  rcases h2 with ⟨rfl, _⟩ | d
  · exact h1
  · obtain ⟨⟨_, hyo⟩, ⟨_, hzo⟩⟩ := der_props (dM := dM) hB d
    rw [nfLe_opq hyo] at h1
    rw [nfLe_opq hzo]
    obtain ⟨p, hp, hdp, hR⟩ := h1
    exact ⟨p, hp, hdp, R_trans hR (R_of_eqDer d)⟩

theorem nf_eq_left (hB : BaseSpec cs B) {x y z : AExpr} (h1 : nfEq dM cs B x y = true)
    (h2 : nfLe dM cs B y z = true) : nfLe dM cs B x z = true := by
  simp only [nfEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  rcases h1 with ⟨rfl, _⟩ | d
  · exact h2
  · obtain ⟨⟨hdx, hxo⟩, ⟨_, hyo⟩⟩ := der_props (dM := dM) hB d
    have hxy : nfLe dM cs B x y = true := by
      rw [nfLe_opq hyo, leaves_opq hxo]
      exact ⟨x, List.mem_singleton_self x, hdx, R_of_eqDer d⟩
    exact nf_trans z hxy h2

theorem nfEq_trans {x y z : AExpr} (h1 : nfEq dM cs B x y = true)
    (h2 : nfEq dM cs B y z = true) : nfEq dM cs B x z = true := by
  simp only [nfEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2 ⊢
  rcases h1 with ⟨rfl, _⟩ | d1
  · exact h2
  · rcases h2 with ⟨rfl, _⟩ | d2
    · exact Or.inr d1
    · exact Or.inr (Frag.Der.trans d1 d2 : Frag.Der B .eq x z)

theorem nfEq_symm {x y : AExpr} (h : nfEq dM cs B x y = true) : nfEq dM cs B y x = true := by
  simp only [nfEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  rcases h with ⟨rfl, hd⟩ | d
  · exact Or.inl ⟨rfl, hd⟩
  · exact Or.inr (Frag.Der.eqSym d)

/-! ### Soundness of the normal form -/

theorem der_sound (hB : BaseSpec cs B) {l : Frag.Lab} {x y : AExpr} (d : Frag.Der B l x y) :
    Derives dM cs (toAnn l x y) := by
  induction d with
  | base he => exact Inst.derives ((hB _ _ _).mp he)
  | leRefl hx => exact Derives.le_refl _ (verts_props hB hx).1
  | eqRefl hx => exact Derives.eq_refl _ (verts_props hB hx).1
  | eqSym _ ih => exact Derives.eq_sym _ _ ih
  | @trans l1 l2 x y z _ _ ih1 ih2 =>
    cases l1 <;> cases l2
    · exact Derives.transit_le_le _ _ _ ih1 ih2
    · exact Derives.transit_le_eq _ _ _ ih1 ih2
    · exact Derives.transit_eq_le _ _ _ ih1 ih2
    · exact Derives.transit_eq_eq _ _ _ ih1 ih2

theorem proj_sound {t y : AExpr} (h : projB dM cs t y = true) : Derives dM cs (Ann.le t y) := by
  induction t with
  | minOf a b iha ihb =>
    simp only [projB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    rcases h with (⟨rfl, hd⟩ | h) | h
    · exact Derives.le_refl _ hd
    · exact Derives.transit_le_le _ _ _ (Derives.min_le_left a b (proj_dn h).2) (iha h)
    · exact Derives.transit_le_le _ _ _ (Derives.min_le_right a b (proj_dn h).2) (ihb h)
  | _ =>
    obtain ⟨rfl, hd⟩ := proj_opq rfl h
    exact Derives.le_refl _ hd

theorem nf_sound_opq (hB : BaseSpec cs B) {t y : AExpr} (hy : isMin y = false)
    (h : nfLe dM cs B t y = true) : Derives dM cs (Ann.le t y) := by
  rw [nfLe_opq hy] at h
  obtain ⟨p, hp, hdp, hR⟩ := h
  have h1 := proj_sound ((proj_leaves (leaves_opaque hp)).mpr ⟨hp, hdp⟩)
  simp only [R, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hR
  rcases hR with ⟨rfl, _⟩ | d
  · exact h1
  · exact Derives.transit_le_le _ _ _ h1 (der_sound (l := .le) hB d)

theorem nf_sound (hB : BaseSpec cs B) {t : AExpr} :
    ∀ y, nfLe dM cs B t y = true → Derives dM cs (Ann.le t y) := by
  intro y
  induction y with
  | minOf a b iha ihb =>
    intro h
    simp only [nfLe, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨ha, hb⟩ | hp
    · exact Derives.le_min _ _ _ (iha ha) (ihb hb)
    · exact proj_sound hp
  | _ => exact nf_sound_opq hB rfl

theorem nfEq_sound (hB : BaseSpec cs B) {x y : AExpr} (h : nfEq dM cs B x y = true) :
    Derives dM cs (Ann.eq x y) := by
  simp only [nfEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨rfl, hd⟩ | d
  · exact Derives.eq_refl _ hd
  · exact der_sound (l := .eq) hB d

/-! ### Completeness of the normal form -/

/-- What the normal form says about a sentence; `True` outside the order
    fragment. -/
def Good (dM : Field → CodeState → Nat) (cs : List CodeState) (B : List (Frag.Edge AExpr)) :
    Ann → Prop
  | .le x y => nfLe dM cs B x y = true
  | .eq x y => nfEq dM cs B x y = true
  | _ => True

theorem good_of_inst (hB : BaseSpec cs B) {a : Ann} (h : Inst cs a) : Good dM cs B a := by
  cases a with
  | le x y =>
    obtain ⟨⟨hdx, hxo⟩, ⟨_, hyo⟩⟩ := inst_props (dM := dM) h .le x y rfl
    show nfLe dM cs B x y = true
    rw [nfLe_opq hyo, leaves_opq hxo]
    refine ⟨x, List.mem_singleton_self x, hdx, ?_⟩
    simp only [R, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr (Frag.Der.base (e := ⟨.le, x, y⟩) ((hB .le x y).mpr h))
  | eq x y =>
    show nfEq dM cs B x y = true
    simp only [nfEq, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr (Frag.Der.base (e := ⟨.eq, x, y⟩) ((hB .eq x y).mpr h))
  | _ => trivial

theorem complete (hB : BaseSpec cs B) {a : Ann} (h : Derives dM cs a) : Good dM cs B a := by
  induction h
  case instSkip i f s t hi hj hs => exact good_of_inst hB (Inst.instSkip i f s t hi hj hs)
  case instDeleteN i r s t hi hj hs => exact good_of_inst hB (Inst.instDeleteN i r s t hi hj hs)
  case instAddN i σ S s t hi hj hs => exact good_of_inst hB (Inst.instAddN i σ S s t hi hj hs)
  case instGraftN i q σ ids s t hi hj hs => exact good_of_inst hB (Inst.instGraftN i q σ ids s t hi hj hs)
  case instDeleteK i r s t hi hj hs => exact good_of_inst hB (Inst.instDeleteK i r s t hi hj hs)
  case instDeleteKSub i r s t hi hj hs => exact good_of_inst hB (Inst.instDeleteKSub i r s t hi hj hs)
  case instAddK i σ S s t hi hj hs => exact good_of_inst hB (Inst.instAddK i σ S s t hi hj hs)
  case instAddKSub i σ S s t hi hj hs => exact good_of_inst hB (Inst.instAddKSub i σ S s t hi hj hs)
  case instGraftK i q σ ids s t hi hj hs => exact good_of_inst hB (Inst.instGraftK i q σ ids s t hi hj hs)
  case instDeleteDX i r s t hi hj hs => exact good_of_inst hB (Inst.instDeleteDX i r s t hi hj hs)
  case instDeleteDZ i r s t hi hj hs => exact good_of_inst hB (Inst.instDeleteDZ i r s t hi hj hs)
  case instDeleteD i r s t hi hj hs => exact good_of_inst hB (Inst.instDeleteD i r s t hi hj hs)
  case instAddDX i σ S s t hi hj hs => exact good_of_inst hB (Inst.instAddDX i σ S s t hi hj hs)
  case instAddDZ i σ S s t hi hj hs => exact good_of_inst hB (Inst.instAddDZ i σ S s t hi hj hs)
  case instAddD i σ S s t hi hj hs => exact good_of_inst hB (Inst.instAddD i σ S s t hi hj hs)
  case instDeleteW i r s t hi hj hs => exact good_of_inst hB (Inst.instDeleteW i r s t hi hj hs)
  case instAddW i σ S s t hi hj hs => exact good_of_inst hB (Inst.instAddW i σ S s t hi hj hs)
  case instDeleteR i r s t hi hj hs => exact good_of_inst hB (Inst.instDeleteR i r s t hi hj hs)
  case instAddR i σ S s t hi hj hs => exact good_of_inst hB (Inst.instAddR i σ S s t hi hj hs)
  case instDeleteKappa i r s t hi hj hs =>
    exact good_of_inst hB (Inst.instDeleteKappa i r s t hi hj hs)
  case instAddKappa i σ S s t hi hj hs =>
    exact good_of_inst hB (Inst.instAddKappa i σ S s t hi hj hs)
  case transit_le_le _ _ _ _ _ ih1 ih2 => exact nf_trans _ ih1 ih2
  case transit_le_eq _ _ _ _ _ ih1 ih2 => exact nf_eq_right hB ih1 ih2
  case transit_eq_le _ _ _ _ _ ih1 ih2 => exact nf_eq_left hB ih1 ih2
  case transit_eq_eq _ _ _ _ _ ih1 ih2 => exact nfEq_trans ih1 ih2
  case min_le_left x y hx =>
    apply nf_of_proj
    simp [projB, proj_refl hx]
  case min_le_right x y hy =>
    apply nf_of_proj
    simp [projB, proj_refl hy]
  case le_min _ _ _ _ _ ih1 ih2 =>
    show nfLe _ _ _ _ _ = true
    simp only [nfLe, Bool.or_eq_true, Bool.and_eq_true]
    exact Or.inl ⟨ih1, ih2⟩
  case le_refl x hx => exact nf_of_proj (proj_refl hx)
  case eq_refl x hx =>
    show nfEq _ _ _ _ _ = true
    simp [nfEq, hx]
  case eq_sym _ _ _ ih => exact nfEq_symm ih
  all_goals trivial

/-! ### The decision -/

theorem derives_le_iff (hB : BaseSpec cs B) (x y : AExpr) :
    Derives dM cs (Ann.le x y) ↔ nfLe dM cs B x y = true :=
  ⟨fun h => complete hB h, nf_sound hB y⟩

theorem derives_eq_iff (hB : BaseSpec cs B) (x y : AExpr) :
    Derives dM cs (Ann.eq x y) ↔ nfEq dM cs B x y = true :=
  ⟨fun h => complete hB h, nfEq_sound hB⟩

end

/-! ### A finite base from the chain -/

/-- The order-sentence instance shapes at chain position `i`. -/
def candsAt (i : Nat) : List (Frag.Edge AExpr) :=
  let at_ (p : Nat) (f : Field) : AExpr := .atom ⟨p, f⟩
  [Field.n, .k, .d, .dX, .dZ, .w, .r, .kappa].map (fun f => ⟨.eq, at_ (i + 1) f, at_ i f⟩) ++
  [⟨.eq, at_ (i + 1) .n, .sub (at_ i .n) (.const 1)⟩,
   ⟨.eq, at_ (i + 1) .k, .add (at_ i .k) (.const 1)⟩,
   ⟨.eq, at_ i .k, .sub (at_ (i + 1) .k) (.const 1)⟩,
   ⟨.eq, at_ i .k, .add (at_ (i + 1) .k) (.const 1)⟩,
   ⟨.eq, at_ (i + 1) .k, .sub (at_ i .k) (.const 1)⟩] ++
  [Field.dX, .dZ, .d, .w, .r, .kappa].flatMap
    (fun f => [⟨.le, at_ (i + 1) f, at_ i f⟩, ⟨.le, at_ i f, at_ (i + 1) f⟩])

/-- Every instance shape the chain can realize: finitely many. -/
def cands (cs : List CodeState) : List (Frag.Edge AExpr) :=
  (List.range cs.length).flatMap candsAt

theorem lt_of_getElem? {cs : List CodeState} {i : Nat} {s : CodeState}
    (h : cs[i]? = some s) : i < cs.length := by
  rcases Nat.lt_or_ge i cs.length with hl | hl
  · exact hl
  · rw [List.getElem?_eq_none_iff.mpr hl] at h; cases h

theorem lt_of_getElem?_succ {cs : List CodeState} {i : Nat} {s : CodeState}
    (h : cs[i + 1]? = some s) : i < cs.length :=
  Nat.lt_of_succ_lt (lt_of_getElem? h)

theorem mem_cands_of {cs : List CodeState} {i : Nat} {t : CodeState} {e : Frag.Edge AExpr}
    (hj : cs[i + 1]? = some t) (h : e ∈ candsAt i) : e ∈ cands cs :=
  List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (lt_of_getElem?_succ hj), h⟩

/-! Membership in `candsAt i`, shape by shape (explicit, to stay choice-free). -/

theorem memA (i : Nat) (f : Field) :
    (⟨.eq, .atom ⟨i + 1, f⟩, .atom ⟨i, f⟩⟩ : Frag.Edge AExpr) ∈ candsAt i := by
  unfold candsAt
  apply List.mem_append_left; apply List.mem_append_left
  exact List.mem_map.mpr ⟨f, by cases f <;> simp, rfl⟩

theorem memB {i : Nat} {e : Frag.Edge AExpr}
    (h : e ∈ ([⟨.eq, .atom ⟨i + 1, .n⟩, .sub (.atom ⟨i, .n⟩) (.const 1)⟩,
      ⟨.eq, .atom ⟨i + 1, .k⟩, .add (.atom ⟨i, .k⟩) (.const 1)⟩,
      ⟨.eq, .atom ⟨i, .k⟩, .sub (.atom ⟨i + 1, .k⟩) (.const 1)⟩,
      ⟨.eq, .atom ⟨i, .k⟩, .add (.atom ⟨i + 1, .k⟩) (.const 1)⟩,
      ⟨.eq, .atom ⟨i + 1, .k⟩, .sub (.atom ⟨i, .k⟩) (.const 1)⟩] : List (Frag.Edge AExpr))) :
    e ∈ candsAt i := by
  unfold candsAt
  exact List.mem_append_left _ (List.mem_append_right _ h)

theorem memC {i : Nat} {f : Field} (hf : f ∈ [Field.dX, .dZ, .d, .w, .r, .kappa])
    {e : Frag.Edge AExpr}
    (h : e ∈ ([⟨.le, .atom ⟨i + 1, f⟩, .atom ⟨i, f⟩⟩, ⟨.le, .atom ⟨i, f⟩, .atom ⟨i + 1, f⟩⟩] :
      List (Frag.Edge AExpr))) : e ∈ candsAt i := by
  unfold candsAt
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, h⟩)

theorem toAnn_eq_inv {l : Frag.Lab} {x y a b : AExpr} (h : Ann.eq a b = toAnn l x y) :
    l = .eq ∧ x = a ∧ y = b := by
  cases l <;> simp only [toAnn, Ann.eq.injEq, reduceCtorEq] at h
  exact ⟨rfl, h.1.symm, h.2.symm⟩

theorem toAnn_le_inv {l : Frag.Lab} {x y a b : AExpr} (h : Ann.le a b = toAnn l x y) :
    l = .le ∧ x = a ∧ y = b := by
  cases l <;> simp only [toAnn, Ann.le.injEq, reduceCtorEq] at h
  exact ⟨rfl, h.1.symm, h.2.symm⟩

theorem inst_mem_cands {cs : List CodeState} {a : Ann} (h : Inst cs a) :
    ∀ l x y, a = toAnn l x y → (⟨l, x, y⟩ : Frag.Edge AExpr) ∈ cands cs := by
  intro l x y heq
  cases h with
  | instSkip i f s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_eq_inv heq; exact mem_cands_of hj (memA i f)
  | instDeleteN i _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_eq_inv heq; exact mem_cands_of hj (memA i .n)
  | instAddN i _ _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_eq_inv heq; exact mem_cands_of hj (memA i .n)
  | instGraftK i _ _ _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_eq_inv heq; exact mem_cands_of hj (memA i .k)
  | instGraftN i _ _ _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_eq_inv heq; exact mem_cands_of hj (memB (.head _))
  | instDeleteK i _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_eq_inv heq; exact mem_cands_of hj (memB (.tail _ (.head _)))
  | instDeleteKSub i _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_eq_inv heq; exact mem_cands_of hj (memB (.tail _ (.tail _ (.head _))))
  | instAddK i _ _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_eq_inv heq
    exact mem_cands_of hj (memB (.tail _ (.tail _ (.tail _ (.head _)))))
  | instAddKSub i _ _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_eq_inv heq
    exact mem_cands_of hj (memB (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  | instDeleteDX i _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_le_inv heq; exact mem_cands_of hj (memC (.head _) (.head _))
  | instDeleteDZ i _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_le_inv heq; exact mem_cands_of hj (memC (.tail _ (.head _)) (.head _))
  | instDeleteD i _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_le_inv heq
    exact mem_cands_of hj (memC (.tail _ (.tail _ (.head _))) (.head _))
  | instAddDX i _ _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_le_inv heq; exact mem_cands_of hj (memC (.head _) (.tail _ (.head _)))
  | instAddDZ i _ _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_le_inv heq
    exact mem_cands_of hj (memC (.tail _ (.head _)) (.tail _ (.head _)))
  | instAddD i _ _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_le_inv heq
    exact mem_cands_of hj (memC (.tail _ (.tail _ (.head _))) (.tail _ (.head _)))
  | instDeleteW i _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_le_inv heq
    exact mem_cands_of hj (memC (.tail _ (.tail _ (.tail _ (.head _)))) (.head _))
  | instAddW i _ _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_le_inv heq
    exact mem_cands_of hj (memC (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)))
  | instDeleteR i _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_le_inv heq
    exact mem_cands_of hj (memC (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _))
  | instAddR i _ _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_le_inv heq
    exact mem_cands_of hj
      (memC (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)))
  | instDeleteKappa i _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_le_inv heq
    exact mem_cands_of hj
      (memC (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)))
  | instAddKappa i _ _ s t hi hj _ =>
    obtain ⟨rfl, rfl, rfl⟩ := toAnn_le_inv heq
    exact mem_cands_of hj
      (memC (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _))

/-- The instance facts of the chain, given a decision procedure for `Inst`. -/
def instBase (cs : List CodeState) [DecidablePred (Inst cs)] : List (Frag.Edge AExpr) :=
  (cands cs).filter (fun e => decide (Inst cs (toAnn e.lab e.src e.dst)))

theorem instBase_spec (cs : List CodeState) [DecidablePred (Inst cs)] :
    BaseSpec cs (instBase cs) := by
  intro l x y
  simp only [instBase, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨inst_mem_cands h l x y rfl, h⟩⟩

instance decLe {dM : Field → CodeState → Nat} {cs : List CodeState} [DecidablePred (Inst cs)]
    (x y : AExpr) : Decidable (Derives dM cs (Ann.le x y)) :=
  decidable_of_iff _ (derives_le_iff (instBase_spec cs) x y).symm

instance decEq {dM : Field → CodeState → Nat} {cs : List CodeState} [DecidablePred (Inst cs)]
    (x y : AExpr) : Decidable (Derives dM cs (Ann.eq x y)) :=
  decidable_of_iff _ (derives_eq_iff (instBase_spec cs) x y).symm

end CodeCalculus.DerivesDecision
