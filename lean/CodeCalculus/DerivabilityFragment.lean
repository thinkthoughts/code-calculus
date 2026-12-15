/-!
# Decidability of derivability in the `minOf`-free fragment

This module models the core of the `Derives` closure in
`CodeCalculus/Soundness.lean` that is independent of the instance rules and of
`minOf`. The model is standalone: `Der` restates those rules over an abstract
vertex type, and no theorem here links it to `Derives` itself.

* base facts `e ∈ B`, each a `≤` or `=` edge between two terms;
* reflexivity on the vertices mentioned by `B`;
* symmetry of `=`;
* transitivity, with the join of labels (`≤` absorbs, `=` only with `=`).

Within this fragment, derivability is decidable: `Der B l x y ↔ (l, x, y) ∈
iter B (cand B).length`, where `iter` is a finite saturation over the finite
candidate list `cand B` of triples built from the vertices of `B`. The
termination argument is a counting argument: the saturation chain is
monotone, and a strict increase of the (duplicate-counting) measure
`f S = |{t ∈ cand : t ∈ S}|` is forced before stability, so stability is
reached within `|cand|` steps.

What this module does **not** cover:

* the `minOf` rules (`min_le_left`, `min_le_right`, `le_min`), which make the
  closure a meet-closure; `CodeCalculus/DerivabilityMeet.lean` adds them for
  `≤`;
* the instance rules (`inst*`, `gen*`), whose premises are `Eval` facts over
  the chain; their enumeration over a finite chain is a separate argument;
* the `Nat`-truncated `sub` of `AExpr`, which is not modelled here.

The module is standalone (core Lean only, no `sorry`; it depends only on
`propext` and `Quot.sound`).
-/

namespace CodeCalculus.Frag

inductive Lab where
  | le
  | eq
  deriving DecidableEq, Repr

/-- Join of labels along a transitivity step: only `= ∘ =` stays `=`. -/
def Lab.join : Lab → Lab → Lab
  | .eq, .eq => .eq
  | _, _ => .le

variable {α : Type} [DecidableEq α]

/-- A base fact: `src ≤ dst` (label `le`) or `src = dst` (label `eq`). -/
structure Edge (α : Type) where
  lab : Lab
  src : α
  dst : α

/-- A labelled pair, the unit of the saturation. -/
abbrev Trip (α : Type) := Lab × α × α

def Edge.trip (e : Edge α) : Trip α := (e.lab, e.src, e.dst)

/-- Vertices mentioned by the base set. -/
def verts (B : List (Edge α)) : List α := B.flatMap (fun e => [e.src, e.dst])

/-- The derivability relation of the fragment. -/
inductive Der (B : List (Edge α)) : Lab → α → α → Prop where
  | base {e : Edge α} : e ∈ B → Der B e.lab e.src e.dst
  | leRefl {x : α} : x ∈ verts B → Der B .le x x
  | eqRefl {x : α} : x ∈ verts B → Der B .eq x x
  | eqSym {x y : α} : Der B .eq x y → Der B .eq y x
  | trans {l1 l2 : Lab} {x y z : α} :
      Der B l1 x y → Der B l2 y z → Der B (Lab.join l1 l2) x z

/-- Duplicate-free vertex list. -/
def vset (B : List (Edge α)) : List α := (verts B).eraseDups

/-- All triples over the vertices, both labels. -/
def cand (B : List (Edge α)) : List (Trip α) :=
  (vset B).flatMap (fun x => (vset B).flatMap (fun y => [(.le, x, y), (.eq, x, y)]))

/-- Base facts together with reflexivity on the vertices. -/
def seed (B : List (Edge α)) : List (Trip α) :=
  B.map Edge.trip ++ (vset B).flatMap (fun x => [(.le, x, x), (.eq, x, x)])

/-- One saturation step from the current set `S`. -/
def StepP (B : List (Edge α)) (S : List (Trip α)) (t : Trip α) : Prop :=
  t ∈ seed B ∨
  (∃ a ∈ S, ∃ b ∈ S, a.2.2 = b.2.1 ∧ t = (Lab.join a.1 b.1, a.2.1, b.2.2)) ∨
  (t.1 = .eq ∧ (.eq, t.2.2, t.2.1) ∈ S)

instance (B : List (Edge α)) (S : List (Trip α)) (t : Trip α) :
    Decidable (StepP B S t) := by
  unfold StepP; infer_instance

/-- The saturation: `iter 0 = ∅`, `iter (k+1)` = the candidates derivable in
one step from `iter k`. -/
def iter (B : List (Edge α)) : Nat → List (Trip α)
  | 0 => []
  | k + 1 =>
    let S := iter B k
    (cand B).filter (fun t => decide (StepP B S t))

/-! ### Basic membership facts -/

theorem mem_iter_succ (B : List (Edge α)) (k : Nat) (t : Trip α) :
    t ∈ iter B (k + 1) ↔ t ∈ cand B ∧ StepP B (iter B k) t := by
  show t ∈ (cand B).filter (fun s => decide (StepP B (iter B k) s)) ↔ _
  simp only [List.mem_filter, decide_eq_true_eq]

theorem mem_vset {B : List (Edge α)} {x : α} : x ∈ vset B ↔ x ∈ verts B := by
  unfold vset; simp

theorem src_mem_vset {B : List (Edge α)} {e : Edge α} (he : e ∈ B) : e.src ∈ vset B := by
  rw [mem_vset]; unfold verts
  exact List.mem_flatMap.mpr ⟨e, he, by simp⟩

theorem dst_mem_vset {B : List (Edge α)} {e : Edge α} (he : e ∈ B) : e.dst ∈ vset B := by
  rw [mem_vset]; unfold verts
  exact List.mem_flatMap.mpr ⟨e, he, by simp⟩

theorem mem_cand {B : List (Edge α)} {l : Lab} {x y : α}
    (hx : x ∈ vset B) (hy : y ∈ vset B) : (l, x, y) ∈ cand B := by
  unfold cand
  refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
  cases l <;> simp

theorem seed_sub_cand {B : List (Edge α)} {t : Trip α} (h : t ∈ seed B) : t ∈ cand B := by
  unfold seed at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact mem_cand (l := e.lab) (src_mem_vset he) (dst_mem_vset he)
  · obtain ⟨x, hx, ht⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact mem_cand hx hx
    · exact mem_cand hx hx

theorem mem_verts_of_Der {B : List (Edge α)} {l : Lab} {x y : α}
    (h : Der B l x y) : x ∈ vset B ∧ y ∈ vset B := by
  induction h with
  | base he => exact ⟨src_mem_vset he, dst_mem_vset he⟩
  | leRefl hx => exact ⟨mem_vset.mpr hx, mem_vset.mpr hx⟩
  | eqRefl hx => exact ⟨mem_vset.mpr hx, mem_vset.mpr hx⟩
  | eqSym _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

/-! ### Soundness: every saturated triple is derivable -/

theorem iter_sound (B : List (Edge α)) :
    ∀ k, ∀ t ∈ iter B k, Der B t.1 t.2.1 t.2.2 := by
  intro k
  induction k with
  | zero => intro t ht; simp [iter] at ht
  | succ k ih =>
    intro t ht
    obtain ⟨_, hstep⟩ := (mem_iter_succ B k t).mp ht
    rcases hstep with hseed | ⟨a, ha, b, hb, hmid, rfl⟩ | ⟨heq, hsym⟩
    · unfold seed at hseed
      rcases List.mem_append.mp hseed with h | h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact Der.base he
      · obtain ⟨x, hx, ht⟩ := List.mem_flatMap.mp h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact Der.leRefl (mem_vset.mp hx)
        · exact Der.eqRefl (mem_vset.mp hx)
    · have h1 := ih a ha
      have h2 := ih b hb
      exact Der.trans (hmid ▸ h1) h2
    · have h1 := ih _ hsym
      rw [heq]
      exact Der.eqSym h1

/-! ### Monotonicity of the saturation -/

theorem stepP_mono {B : List (Edge α)} {S S' : List (Trip α)}
    (h : ∀ t, t ∈ S → t ∈ S') (t : Trip α) (ht : StepP B S t) : StepP B S' t := by
  rcases ht with h1 | ⟨a, ha, b, hb, hm, ht⟩ | ⟨he, hs⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨a, h a ha, b, h b hb, hm, ht⟩)
  · exact Or.inr (Or.inr ⟨he, h _ hs⟩)

theorem iter_chain (B : List (Edge α)) :
    ∀ k, ∀ t, t ∈ iter B k → t ∈ iter B (k + 1) := by
  intro k
  induction k with
  | zero => intro t ht; simp [iter] at ht
  | succ k ih =>
    intro t ht
    obtain ⟨hc, hp⟩ := (mem_iter_succ B k t).mp ht
    exact (mem_iter_succ B (k + 1) t).mpr ⟨hc, stepP_mono ih t hp⟩

theorem iter_mono (B : List (Edge α)) {a b : Nat} (h : a ≤ b) :
    ∀ t, t ∈ iter B a → t ∈ iter B b := by
  induction h with
  | refl => intro t ht; exact ht
  | step _ ih => intro t ht; exact iter_chain B _ t (ih t ht)

theorem iter_sub_cand (B : List (Edge α)) :
    ∀ k, ∀ t, t ∈ iter B k → t ∈ cand B := by
  intro k t ht
  cases k with
  | zero => simp [iter] at ht
  | succ k => exact (List.mem_filter.mp ht).1

/-! ### Completeness: every derivable triple is eventually saturated -/

theorem der_complete (B : List (Edge α)) :
    ∀ {l : Lab} {x y : α}, Der B l x y → ∃ k, (l, x, y) ∈ iter B k := by
  intro l x y h
  induction h with
  | base he =>
    refine ⟨0 + 1, (mem_iter_succ B 0 _).mpr ⟨?_, Or.inl ?_⟩⟩
    · exact mem_cand (src_mem_vset he) (dst_mem_vset he)
    · unfold seed
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, he, rfl⟩))
  | leRefl hx =>
    refine ⟨0 + 1, (mem_iter_succ B 0 _).mpr ⟨mem_cand (mem_vset.mpr hx) (mem_vset.mpr hx), Or.inl ?_⟩⟩
    unfold seed
    exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨_, mem_vset.mpr hx, by simp⟩))
  | eqRefl hx =>
    refine ⟨0 + 1, (mem_iter_succ B 0 _).mpr ⟨mem_cand (mem_vset.mpr hx) (mem_vset.mpr hx), Or.inl ?_⟩⟩
    unfold seed
    exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨_, mem_vset.mpr hx, by simp⟩))
  | eqSym hxy ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨hx, hy⟩ := mem_verts_of_Der hxy
    exact ⟨k + 1, (mem_iter_succ B k _).mpr ⟨mem_cand hy hx, Or.inr (Or.inr ⟨rfl, hk⟩)⟩⟩
  | trans h1 h2 ih1 ih2 =>
    obtain ⟨k1, hk1⟩ := ih1
    obtain ⟨k2, hk2⟩ := ih2
    obtain ⟨hx, _⟩ := mem_verts_of_Der h1
    obtain ⟨_, hz⟩ := mem_verts_of_Der h2
    have ha := iter_mono B (Nat.le_max_left k1 k2) _ hk1
    have hb := iter_mono B (Nat.le_max_right k1 k2) _ hk2
    exact ⟨max k1 k2 + 1, (mem_iter_succ B (max k1 k2) _).mpr
      ⟨mem_cand hx hz, Or.inr (Or.inl ⟨_, ha, _, hb, rfl, rfl⟩)⟩⟩

/-! ### Counting and stability -/

/-- Duplicate-counting measure of a saturated set inside the candidates. -/
def meas (B : List (Edge α)) (S : List (Trip α)) : Nat :=
  ((cand B).filter (fun t => decide (t ∈ S))).length

theorem filter_len_mono {β : Type} [DecidableEq β] (C A B : List β)
    (hAB : ∀ t, t ∈ A → t ∈ B) :
    (C.filter (fun t => decide (t ∈ A))).length ≤
      (C.filter (fun t => decide (t ∈ B))).length := by
  induction C with
  | nil => simp
  | cons c cs ih =>
    simp only [List.filter_cons]
    split <;> split <;> simp_all [List.length_cons] <;> omega

theorem filter_len_strict {β : Type} [DecidableEq β] (C A B : List β)
    (hAB : ∀ t, t ∈ A → t ∈ B) (t : β) (htC : t ∈ C) (htB : t ∈ B) (htA : t ∉ A) :
    (C.filter (fun s => decide (s ∈ A))).length <
      (C.filter (fun s => decide (s ∈ B))).length := by
  induction C with
  | nil => simp at htC
  | cons c cs ih =>
    have hmono := filter_len_mono cs A B hAB
    simp only [List.filter_cons]
    rcases List.mem_cons.mp htC with htc | htcs
    · subst htc
      split <;> split <;> simp_all [List.length_cons] <;> omega
    · have ih' := ih htcs
      split <;> split <;> simp_all [List.length_cons] <;> omega

theorem meas_le (B : List (Edge α)) (S : List (Trip α)) :
    meas B S ≤ (cand B).length :=
  List.length_filter_le _ _

/-- Stability at `k`: the saturation adds nothing at step `k`. -/
def Stable (B : List (Edge α)) (k : Nat) : Prop :=
  ∀ t, t ∈ iter B k ↔ t ∈ iter B (k + 1)

/-- A list not contained in another has a witness outside it (constructive). -/
theorem exists_not_mem {β : Type} [DecidableEq β] (L M : List β)
    (h : ¬ ∀ t ∈ L, t ∈ M) : ∃ t, t ∈ L ∧ t ∉ M := by
  induction L with
  | nil => exact absurd (fun t ht => by simp at ht) h
  | cons a L ih =>
    by_cases ha : a ∈ M
    · obtain ⟨t, ht, htM⟩ := ih (fun hall => h (fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact ha
          · exact hall t ht'))
      exact ⟨t, List.mem_cons_of_mem _ ht, htM⟩
    · exact ⟨a, by simp, ha⟩

theorem exists_stable (B : List (Edge α)) :
    ∃ k, k ≤ (cand B).length ∧ Stable B k := by
  have key : ∀ j, (∃ k, k < j ∧ Stable B k) ∨ j ≤ meas B (iter B j) := by
    intro j
    induction j with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ j ih =>
      rcases ih with ⟨k, hk, hs⟩ | hle
      · exact Or.inl ⟨k, by omega, hs⟩
      · cases hb : (iter B (j + 1)).all (fun t => decide (t ∈ iter B j)) with
        | true =>
          have hsub : ∀ t ∈ iter B (j + 1), t ∈ iter B j := fun t ht =>
            of_decide_eq_true (List.all_eq_true.mp hb t ht)
          exact Or.inl ⟨j, by omega, fun t => ⟨iter_chain B j t, hsub t⟩⟩
        | false =>
          have hsub : ¬ ∀ t ∈ iter B (j + 1), t ∈ iter B j := fun hall => by
            have : (iter B (j + 1)).all (fun t => decide (t ∈ iter B j)) = true :=
              List.all_eq_true.mpr (fun t ht => decide_eq_true (hall t ht))
            rw [hb] at this
            exact Bool.false_ne_true this
          obtain ⟨t, ht1, ht2⟩ := exists_not_mem _ _ hsub
          have hlt : meas B (iter B j) < meas B (iter B (j + 1)) := by
            unfold meas
            exact filter_len_strict (cand B) (iter B j) (iter B (j + 1)) (iter_chain B j) t
              (iter_sub_cand B (j + 1) t ht1) ht1 ht2
          exact Or.inr (by omega)
  rcases key ((cand B).length + 1) with ⟨k, hk, hs⟩ | hle
  · exact ⟨k, by omega, hs⟩
  · have := meas_le B (iter B ((cand B).length + 1))
    exfalso
    omega

theorem stable_forever {B : List (Edge α)} {k : Nat} (hs : Stable B k) :
    ∀ j t, t ∈ iter B (k + j) ↔ t ∈ iter B k := by
  intro j
  induction j with
  | zero => intro t; simp
  | succ j ih =>
    intro t
    have hstep : ∀ s, StepP B (iter B (k + j)) s ↔ StepP B (iter B k) s :=
      fun s => ⟨stepP_mono (fun u hu => (ih u).1 hu) s, stepP_mono (fun u hu => (ih u).2 hu) s⟩
    have hs1 := (hs t).symm
    show t ∈ iter B (k + j + 1) ↔ t ∈ iter B k
    rw [mem_iter_succ] at hs1
    rw [mem_iter_succ]
    constructor
    · rintro ⟨hc, hp⟩
      exact hs1.mp ⟨hc, (hstep t).mp hp⟩
    · intro h
      have h' := hs1.mpr h
      exact ⟨h'.1, (hstep t).mpr h'.2⟩

/-- Derivability in the fragment is decided by the saturation at `|cand|`. -/
theorem der_iff (B : List (Edge α)) (l : Lab) (x y : α) :
    Der B l x y ↔ (l, x, y) ∈ iter B (cand B).length := by
  obtain ⟨k0, hk0n, hs⟩ := exists_stable B
  have hK : ∀ K t, k0 ≤ K → (t ∈ iter B K ↔ t ∈ iter B k0) := by
    intro K t hK
    have := stable_forever hs (K - k0) t
    rwa [Nat.add_sub_of_le hK] at this
  constructor
  · intro h
    obtain ⟨K, hKmem⟩ := der_complete B h
    have hM := iter_mono B (Nat.le_max_left K (cand B).length) _ hKmem
    have hmax : k0 ≤ max K (cand B).length :=
      Nat.le_trans hk0n (Nat.le_max_right K (cand B).length)
    exact (hK (cand B).length _ hk0n).mpr ((hK _ _ hmax).mp hM)
  · intro h
    exact iter_sound B _ _ h

/-! ### An executable saturation

`iter` always runs `|cand|` steps, and each step filters every candidate
through a quadratic search, so deciding through it is far too slow to run.
`fastStep` generates the next set from pairs of the current one, and
`fastFix` stops at the first step that adds nothing. Both are proved to give
the same members as `iter`, and the decision instance uses them. -/

theorem cand_comp {B : List (Edge α)} {t : Trip α} (h : t ∈ cand B) :
    t.2.1 ∈ vset B ∧ t.2.2 ∈ vset B := by
  unfold cand at h
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
  obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨hx, hy⟩

/-- Past the stability point every saturation step has the same members. -/
theorem iter_ge_len (B : List (Edge α)) {K : Nat} (hK : (cand B).length ≤ K) (t : Trip α) :
    t ∈ iter B K ↔ t ∈ iter B (cand B).length := by
  obtain ⟨k0, hk0, hs⟩ := exists_stable B
  have e : ∀ m, k0 ≤ m → (t ∈ iter B m ↔ t ∈ iter B k0) := by
    intro m hm
    have := stable_forever hs (m - k0) t
    rwa [Nat.add_sub_of_le hm] at this
  rw [e K (Nat.le_trans hk0 hK), e _ hk0]

theorem stable_iff_len {B : List (Edge α)} {k : Nat} (hs : Stable B k) (t : Trip α) :
    t ∈ iter B k ↔ t ∈ iter B (cand B).length := by
  have e : t ∈ iter B (max k (cand B).length) ↔ t ∈ iter B k := by
    have := stable_forever hs (max k (cand B).length - k) t
    rwa [Nat.add_sub_of_le (Nat.le_max_left _ _)] at this
  rw [← e]
  exact iter_ge_len B (Nat.le_max_right _ _) t

/-- One saturation step, generated from pairs of the current set. -/
def fastStep (B : List (Edge α)) (S : List (Trip α)) : List (Trip α) :=
  (seed B ++
    S.flatMap (fun a => S.filterMap (fun b =>
      if a.2.2 = b.2.1 then some (Lab.join a.1 b.1, a.2.1, b.2.2) else none)) ++
    (S.filter (fun a => decide (a.1 = .eq))).map (fun a => (Lab.eq, a.2.2, a.2.1))).eraseDups

theorem mem_fastStep {B : List (Edge α)} {S : List (Trip α)} (hS : ∀ u ∈ S, u ∈ cand B)
    (t : Trip α) : t ∈ fastStep B S ↔ t ∈ cand B ∧ StepP B S t := by
  unfold fastStep StepP
  rw [List.mem_eraseDups]
  simp only [List.mem_append, List.mem_flatMap, List.mem_filterMap, List.mem_filter,
    List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ((h | ⟨a, ha, b, hb, hab⟩) | ⟨a, ⟨ha, hal⟩, rfl⟩)
    · exact ⟨seed_sub_cand h, Or.inl h⟩
    · by_cases hc : a.2.2 = b.2.1
      · rw [ite_eq_left hc] at hab
        cases hab
        exact ⟨mem_cand (cand_comp (hS a ha)).1 (cand_comp (hS b hb)).2,
          Or.inr (Or.inl ⟨a, ha, b, hb, hc, rfl⟩)⟩
      · rw [ite_eq_right hc] at hab
        cases hab
    · refine ⟨mem_cand (cand_comp (hS a ha)).2 (cand_comp (hS a ha)).1, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
      obtain ⟨l, x, y⟩ := a
      simp only at hal ⊢
      subst hal
      exact ha
  · rintro ⟨_, h | ⟨a, ha, b, hb, hab, rfl⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨a, ha, b, hb, by rw [ite_eq_left hab]⟩)
    · refine Or.inr ⟨(.eq, t.2.2, t.2.1), ⟨h2, rfl⟩, ?_⟩
      obtain ⟨l, x, y⟩ := t
      simp only at h1 ⊢
      subst h1
      rfl

/-- Iterate `fastStep` from `S` until a step adds nothing, with fuel `n`. -/
def fastFix (B : List (Edge α)) : Nat → List (Trip α) → List (Trip α)
  | 0, S => S
  | n + 1, S =>
    if (fastStep B S).all (fun t => decide (t ∈ S)) then S else fastFix B n (fastStep B S)

theorem fastFix_spec (B : List (Edge α)) : ∀ (n k : Nat) (S : List (Trip α)),
    (∀ t, t ∈ S ↔ t ∈ iter B k) → (cand B).length ≤ n + k →
    ∀ t, t ∈ fastFix B n S ↔ t ∈ iter B (cand B).length := by
  intro n
  induction n with
  | zero =>
    intro k S hS hlen t
    simp only [fastFix]
    rw [hS t]
    exact iter_ge_len B (by omega) t
  | succ n ih =>
    intro k S hS hlen
    have hSc : ∀ u ∈ S, u ∈ cand B := fun u hu => iter_sub_cand B k u ((hS u).mp hu)
    have hS' : ∀ t, t ∈ fastStep B S ↔ t ∈ iter B (k + 1) := by
      intro t
      rw [mem_fastStep hSc, mem_iter_succ]
      exact and_congr_right (fun _ =>
        ⟨stepP_mono (fun u hu => (hS u).mp hu) t, stepP_mono (fun u hu => (hS u).mpr hu) t⟩)
    simp only [fastFix]
    cases hall : (fastStep B S).all (fun t => decide (t ∈ S)) with
    | true =>
      simp only [ite_true]
      have hstab : Stable B k := by
        intro t
        refine ⟨iter_chain B k t, fun h => ?_⟩
        have := List.all_eq_true.mp hall t ((hS' t).mpr h)
        exact (hS t).mp (of_decide_eq_true this)
      intro t
      rw [hS t]
      exact stable_iff_len hstab t
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact ih (k + 1) (fastStep B S) hS' (by omega)

theorem der_iff_fast (B : List (Edge α)) (l : Lab) (x y : α) :
    Der B l x y ↔ (l, x, y) ∈ fastFix B (cand B).length [] := by
  rw [der_iff, fastFix_spec B (cand B).length 0 [] (fun t => by simp [iter]) (by omega)]

instance (B : List (Edge α)) (l : Lab) (x y : α) : Decidable (Der B l x y) :=
  decidable_of_iff _ (der_iff_fast B l x y).symm

end CodeCalculus.Frag
