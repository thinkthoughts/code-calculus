import CodeCalculus.DerivabilityFragment

/-!
# Decidability of `≤`-derivability with meets (`minOf`)

This module extends `CodeCalculus/DerivabilityFragment.lean` with the `minOf`
rules of `Derives` (`min_le_left`, `min_le_right`, `le_min`). Like the fragment
module, it is a standalone model: `DerT` restates those rules, and no theorem
here links it to `Derives` itself.

* Syntax: `Tm α` is a term built from atoms and `minOf`; `Tm.sup` is its atom list.
* Derivability: `DerT B` has base edges, reflexivity on atoms, `=`-symmetry,
  label-joined transitivity, and the three meet rules. The meet projections
  carry the premise that all atoms of both arguments are vertices of `B`
  (this is the well-formedness the calculus gets from `denotes`).
* Decision: a term is decided through its canonical atom list
  `canon (vset B) t.sup`. Those lists range over a finite universe `univ B`
  (nonempty sublists of the vertex list), and the saturation of the
  fragment module is run on triples over that universe. A new `≤`-step
  implements `le_min` on lists, and the projections are seeds.
* Correctness: `DerT B .le x y ↔ (.le, canon x.sup, canon y.sup) ∈ iter`
  for atom-supported terms, proved both ways: completeness by induction on
  `DerT`, soundness by realizing each list as a fold of atoms.

Scope limits: the statement covers `≤` between terms. `=` holds between
atoms only (no rule produces `=` on a meet), and this module checks that
label only inside the saturation. The instance rules and `Nat`-truncated
`sub` are still outside this module.

The module is standalone apart from the generic filter-counting lemmas of
the fragment module. No `sorry`; the stability argument is constructive, so
the decision depends only on `propext` and `Quot.sound`.
-/

namespace CodeCalculus.Meet

inductive Lab where
  | le
  | eq
  deriving DecidableEq, Repr

def Lab.join : Lab → Lab → Lab
  | .eq, .eq => .eq
  | _, _ => .le

structure Edge (α : Type) where
  lab : Lab
  src : α
  dst : α

inductive Tm (α : Type) where
  | atom : α → Tm α
  | minOf : Tm α → Tm α → Tm α

namespace Tm

def sup {α : Type} : Tm α → List α
  | atom a => [a]
  | minOf s t => s.sup ++ t.sup

end Tm

def verts {α : Type} (B : List (Edge α)) : List α :=
  B.flatMap (fun e => [e.src, e.dst])

inductive DerT {α : Type} (B : List (Edge α)) : Lab → Tm α → Tm α → Prop where
  | base {e : Edge α} : e ∈ B → DerT B e.lab (.atom e.src) (.atom e.dst)
  | atomRefl {a : α} : a ∈ verts B → DerT B .le (.atom a) (.atom a)
  | eqRefl {a : α} : a ∈ verts B → DerT B .eq (.atom a) (.atom a)
  | eqSym {x y : Tm α} : DerT B .eq x y → DerT B .eq y x
  | trans {l1 l2 : Lab} {x y z : Tm α} :
      DerT B l1 x y → DerT B l2 y z → DerT B (Lab.join l1 l2) x z
  | minL {s t : Tm α} : (∀ z ∈ s.sup ++ t.sup, z ∈ verts B) →
      DerT B .le (.minOf s t) s
  | minR {s t : Tm α} : (∀ z ∈ s.sup ++ t.sup, z ∈ verts B) →
      DerT B .le (.minOf s t) t
  | leMin {x s t : Tm α} : DerT B .le x s → DerT B .le x t →
      DerT B .le x (.minOf s t)

/-! ### Universe and canonical lists -/

def pw {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (pw xs).flatMap (fun s => [s, x :: s])

def fold {α : Type} : α → List α → Tm α
  | a, [] => .atom a
  | a, b :: L => .minOf (.atom a) (fold b L)

def canon {α : Type} [DecidableEq α] (V L : List α) : List α :=
  V.filter (fun a => decide (a ∈ L))

def vset {α : Type} [DecidableEq α] (B : List (Edge α)) : List α :=
  (verts B).eraseDups

def univ {α : Type} [DecidableEq α] (B : List (Edge α)) : List (List α) :=
  (pw (vset B)).filter (fun L => !L.isEmpty)

def seed {α : Type} [DecidableEq α] (B : List (Edge α)) :
    List (Lab × List α × List α) :=
  B.map (fun e => (e.lab, canon (vset B) [e.src], canon (vset B) [e.dst]))
  ++ (vset B).flatMap (fun a =>
      [(Lab.le, canon (vset B) [a], canon (vset B) [a]),
       (Lab.eq, canon (vset B) [a], canon (vset B) [a])])
  ++ (univ B).flatMap (fun u => (univ B).flatMap (fun v =>
      [(Lab.le, canon (vset B) (u ++ v), u), (Lab.le, canon (vset B) (u ++ v), v)]))

def cand {α : Type} [DecidableEq α] (B : List (Edge α)) :
    List (Lab × List α × List α) :=
  (univ B).flatMap (fun u => (univ B).flatMap (fun v =>
    [(Lab.le, u, v), (Lab.eq, u, v)]))

/-- One saturation step. The fourth disjunct is `le_min` on canonical lists. -/
def StepP {α : Type} [DecidableEq α] (B : List (Edge α))
    (S : List (Lab × List α × List α)) (t : Lab × List α × List α) : Prop :=
  t ∈ seed B ∨
  (∃ a ∈ S, ∃ b ∈ S, a.2.2 = b.2.1 ∧ t = (Lab.join a.1 b.1, a.2.1, b.2.2)) ∨
  (t.1 = Lab.eq ∧ (Lab.eq, t.2.2, t.2.1) ∈ S) ∨
  (∃ a ∈ S, ∃ b ∈ S, a.1 = Lab.le ∧ b.1 = Lab.le ∧ a.2.1 = b.2.1 ∧
      t = (Lab.le, a.2.1, canon (vset B) (a.2.2 ++ b.2.2)))

instance {α : Type} [DecidableEq α] (B : List (Edge α))
    (S : List (Lab × List α × List α)) (t : Lab × List α × List α) :
    Decidable (StepP B S t) := by
  unfold StepP; infer_instance

def iter {α : Type} [DecidableEq α] (B : List (Edge α)) :
    Nat → List (Lab × List α × List α)
  | 0 => []
  | k + 1 =>
    let S := iter B k
    (cand B).filter (fun t => decide (StepP B S t))

/-! ### Basic facts about canonical lists -/

theorem mem_canon {α : Type} [DecidableEq α] (V L : List α) (x : α) :
    x ∈ canon V L ↔ x ∈ V ∧ x ∈ L := by
  unfold canon; simp [List.mem_filter]

theorem canon_congr {α : Type} [DecidableEq α] (V : List α) {L L' : List α}
    (h : ∀ x, x ∈ L ↔ x ∈ L') : canon V L = canon V L' := by
  induction V with
  | nil => rfl
  | cons x V ih =>
    unfold canon at ih ⊢
    simp only [List.filter_cons]
    have hx := h x
    by_cases hxL : x ∈ L
    · simp [hxL, hx.mp hxL, ih]
    · have hxL' : x ∉ L' := fun hh => hxL (hx.mpr hh)
      simp [hxL, hxL', ih]

theorem canon_mem_pw {α : Type} [DecidableEq α] (V L : List α) :
    canon V L ∈ pw V := by
  induction V with
  | nil => simp [canon, pw]
  | cons x V ih =>
    by_cases hx : x ∈ L
    · have e : canon (x :: V) L = x :: canon V L := by
        unfold canon; simp [List.filter_cons, hx]
      rw [e]
      unfold pw
      exact List.mem_flatMap.mpr ⟨canon V L, ih, by simp⟩
    · have e : canon (x :: V) L = canon V L := by
        unfold canon; simp [List.filter_cons, hx]
      rw [e]
      unfold pw
      exact List.mem_flatMap.mpr ⟨canon V L, ih, by simp⟩

theorem pw_sub {α : Type} (V : List α) :
    ∀ s ∈ pw V, ∀ x ∈ s, x ∈ V := by
  induction V with
  | nil => intro s hs x hx; simp [pw] at hs; subst hs; simp at hx
  | cons y V ih =>
    intro s hs x hx
    unfold pw at hs
    obtain ⟨s', hs', hs2⟩ := List.mem_flatMap.mp hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
    rcases hs2 with h | h
    · have hx' : x ∈ s' := h ▸ hx
      exact List.mem_cons_of_mem _ (ih s' hs' x hx')
    · have hx' : x ∈ y :: s' := h ▸ hx
      rcases List.mem_cons.mp hx' with h' | h'
      · simp [h']
      · exact List.mem_cons_of_mem _ (ih s' hs' x h')

theorem mem_univ {α : Type} [DecidableEq α] (B : List (Edge α)) (L : List α) :
    L ∈ univ B ↔ L ∈ pw (vset B) ∧ L ≠ [] := by
  unfold univ
  simp [List.mem_filter]

theorem univ_sub {α : Type} [DecidableEq α] (B : List (Edge α)) (L : List α)
    (hL : L ∈ univ B) : ∀ x ∈ L, x ∈ vset B :=
  pw_sub _ L ((mem_univ B L).mp hL).1

theorem canon_ne_nil_of {α : Type} [DecidableEq α] (V L : List α) (x : α)
    (hxV : x ∈ V) (hxL : x ∈ L) : canon V L ≠ [] := by
  intro h
  have hm : x ∈ canon V L := (mem_canon V L x).mpr ⟨hxV, hxL⟩
  rw [h] at hm
  simp at hm

theorem canon_mem_univ {α : Type} [DecidableEq α] (B : List (Edge α)) (L : List α)
    (x : α) (hxV : x ∈ vset B) (hxL : x ∈ L) : canon (vset B) L ∈ univ B :=
  (mem_univ B _).mpr ⟨canon_mem_pw _ _, canon_ne_nil_of _ _ x hxV hxL⟩

theorem canon_append_congr {α : Type} [DecidableEq α] (V : List α) (L L' : List α)
    (hV : ∀ x ∈ L ++ L', x ∈ V) :
    canon V (canon V L ++ canon V L') = canon V (L ++ L') := by
  apply canon_congr
  intro x
  constructor
  · intro hx
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_append_left _ ((mem_canon _ _ _).mp h).2
    · exact List.mem_append_right _ ((mem_canon _ _ _).mp h).2
  · intro hx
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_append_left _ ((mem_canon _ _ _).mpr ⟨hV x hx, h⟩)
    · exact List.mem_append_right _ ((mem_canon _ _ _).mpr ⟨hV x hx, h⟩)

/-! ### Term-level facts -/

theorem sup_fold {α : Type} (a : α) (L : List α) : (fold a L).sup = a :: L := by
  induction L generalizing a with
  | nil => rfl
  | cons b L ih => simp [fold, Tm.sup, ih]

theorem sup_exists {α : Type} (s : Tm α) : ∃ x, x ∈ s.sup := by
  induction s with
  | atom a => exact ⟨a, by simp [Tm.sup]⟩
  | minOf s t ihs iht =>
    obtain ⟨x, hx⟩ := ihs
    exact ⟨x, by simp [Tm.sup, hx]⟩

theorem src_mem_verts {α : Type} {B : List (Edge α)} {e : Edge α} (he : e ∈ B) :
    e.src ∈ verts B := by
  unfold verts
  exact List.mem_flatMap.mpr ⟨e, he, by simp⟩

theorem dst_mem_verts {α : Type} {B : List (Edge α)} {e : Edge α} (he : e ∈ B) :
    e.dst ∈ verts B := by
  unfold verts
  exact List.mem_flatMap.mpr ⟨e, he, by simp⟩

theorem mem_vset_of_verts {α : Type} [DecidableEq α] {B : List (Edge α)} {x : α}
    (hx : x ∈ verts B) : x ∈ vset B := by
  unfold vset; exact List.mem_eraseDups.mpr hx

theorem verts_of_mem_vset {α : Type} [DecidableEq α] {B : List (Edge α)} {x : α}
    (hx : x ∈ vset B) : x ∈ verts B := by
  unfold vset at hx; exact List.mem_eraseDups.mp hx

/-- Every derivable term is supported on the vertices of `B`. -/
theorem sup_verts {α : Type} {B : List (Edge α)} {l : Lab} {x y : Tm α}
    (h : DerT B l x y) :
    (∀ z ∈ x.sup, z ∈ verts B) ∧ (∀ z ∈ y.sup, z ∈ verts B) := by
  induction h with
  | base he =>
    exact ⟨fun z hz => by simp [Tm.sup] at hz; subst hz; exact src_mem_verts he,
      fun z hz => by simp [Tm.sup] at hz; subst hz; exact dst_mem_verts he⟩
  | atomRefl ha => exact ⟨fun z hz => by simp [Tm.sup] at hz; subst hz; exact ha,
      fun z hz => by simp [Tm.sup] at hz; subst hz; exact ha⟩
  | eqRefl ha => exact ⟨fun z hz => by simp [Tm.sup] at hz; subst hz; exact ha,
      fun z hz => by simp [Tm.sup] at hz; subst hz; exact ha⟩
  | eqSym _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | minL hz => exact ⟨hz, fun z h => hz z (List.mem_append_left _ h)⟩
  | minR hz => exact ⟨hz, fun z h => hz z (List.mem_append_right _ h)⟩
  | leMin _ _ ih1 ih2 =>
    exact ⟨ih1.1, fun z hz => (List.mem_append.mp hz).elim (ih1.2 z) (ih2.2 z)⟩

/-! ### Realizing lists as meets -/

theorem L1 {α : Type} {B : List (Edge α)} (a : α) (L : List α)
    (hV : ∀ y ∈ a :: L, y ∈ verts B) (x : α) (hx : x ∈ a :: L) :
    DerT B .le (fold a L) (.atom x) := by
  induction L generalizing a with
  | nil =>
    have hxa : x = a := by simpa using hx
    subst hxa
    exact DerT.atomRefl (hV x (by simp))
  | cons b L ih =>
    have hsup : ∀ z ∈ (Tm.atom a).sup ++ (fold b L).sup, z ∈ verts B := by
      intro z hz
      rw [sup_fold] at hz
      simp only [Tm.sup, List.mem_append, List.mem_singleton] at hz
      rcases hz with rfl | hz
      · exact hV _ (by simp)
      · exact hV _ (by simp [hz])
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact DerT.minL hsup
    · exact DerT.trans (DerT.minR hsup)
        (ih b (fun y hy => hV y (List.mem_cons_of_mem _ hy)) hx')

theorem L2 {α : Type} {B : List (Edge α)} (t : Tm α) (a : α) (L : List α)
    (h : ∀ y ∈ a :: L, DerT B .le t (.atom y)) : DerT B .le t (fold a L) := by
  induction L generalizing a with
  | nil => exact h a (by simp)
  | cons b L ih =>
    exact DerT.leMin (h a (by simp))
      (ih b (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem LS1 {α : Type} {B : List (Edge α)} (s : Tm α)
    (hV : ∀ y ∈ s.sup, y ∈ verts B) (x : α) (hx : x ∈ s.sup) :
    DerT B .le s (.atom x) := by
  induction s with
  | atom a =>
    have : x = a := by simpa [Tm.sup] using hx
    subst this
    exact DerT.atomRefl (hV x (by simp [Tm.sup]))
  | minOf s t ihs iht =>
    rcases List.mem_append.mp hx with h1 | h2
    · exact DerT.trans (DerT.minL (fun z hz => hV z hz)) (ihs (fun y hy => hV y
        (List.mem_append_left _ hy)) h1)
    · exact DerT.trans (DerT.minR (fun z hz => hV z hz)) (iht (fun y hy => hV y
        (List.mem_append_right _ hy)) h2)

theorem LS2 {α : Type} {B : List (Edge α)} (s : Tm α) (a : α) (L : List α)
    (hV : ∀ y ∈ a :: L, y ∈ verts B) (h : ∀ x ∈ s.sup, x ∈ a :: L) :
    DerT B .le (fold a L) s := by
  induction s with
  | atom b =>
    exact L1 a L hV b (h b (by simp [Tm.sup]))
  | minOf s t ihs iht =>
    exact DerT.leMin
      (ihs (fun x hx => h x (by simp [Tm.sup, hx])))
      (iht (fun x hx => h x (by simp [Tm.sup, hx])))

/-- Meet of two realized lists, when one list's atoms cover the other's. -/
theorem LA {α : Type} {B : List (Edge α)} (a b : α) (L K : List α)
    (hV : ∀ y ∈ a :: L, y ∈ verts B)
    (hsub : ∀ x ∈ b :: K, x ∈ a :: L) :
    DerT B .le (fold a L) (fold b K) := by
  apply LS2 (fold b K) a L hV
  intro x hx
  rw [sup_fold] at hx
  exact hsub x hx


/-! ### Duplicate-free lists and singletons -/

theorem nodup_eraseDups' {α : Type} [DecidableEq α] :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.Nodup
  | 0, l, h => by
    cases l with
    | nil => simp
    | cons a as => simp at h
  | n + 1, l, h => by
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, nodup_eraseDups' n _ ?_⟩
      · have h1 := (List.mem_eraseDups).mp hm
        obtain ⟨_, h2⟩ := List.mem_filter.mp h1
        simp at h2
      · have := List.length_filter_le (fun b => !b == a) as
        simp at h
        omega

theorem vset_nodup {α : Type} [DecidableEq α] (B : List (Edge α)) : (vset B).Nodup :=
  nodup_eraseDups' _ _ (Nat.le_refl _)

theorem canon_nil_of {α : Type} [DecidableEq α] (L : List α) :
    ∀ (V : List α), (∀ z ∈ V, z ∉ L) → canon V L = [] := by
  intro V
  induction V with
  | nil => intro _; rfl
  | cons y V ih =>
    intro h
    have hy : y ∉ L := h y (by simp)
    have hV : ∀ z ∈ V, z ∉ L := fun z hz => h z (by simp [hz])
    unfold canon at ih ⊢
    simp [List.filter_cons, hy, ih hV]

theorem canon_cons_mem {α : Type} [DecidableEq α] (y : α) (V L : List α) (h : y ∈ L) :
    canon (y :: V) L = y :: canon V L := by
  unfold canon; simp [List.filter_cons, h]

theorem canon_cons_nmem {α : Type} [DecidableEq α] (y : α) (V L : List α) (h : y ∉ L) :
    canon (y :: V) L = canon V L := by
  unfold canon; simp [List.filter_cons, h]

theorem canon_single {α : Type} [DecidableEq α] :
    ∀ (V : List α) (x : α), V.Nodup → x ∈ V → canon V [x] = [x] := by
  intro V
  induction V with
  | nil => intro x _ h; simp at h
  | cons y V ih =>
    intro x hnd hx
    rw [List.nodup_cons] at hnd
    obtain ⟨hyV, hnd'⟩ := hnd
    by_cases hy : y = x
    · subst hy
      have hV : ∀ z ∈ V, z ∉ [y] := fun z hz hz' => hyV (by
        rw [List.mem_singleton.mp hz'] at hz; exact hz)
      rw [canon_cons_mem y V [y] (List.mem_singleton_self y), canon_nil_of [y] V hV]
    · have hx' : x ∈ V := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h.symm hy
        · exact h
      have ih' := ih x hnd' hx'
      have hnot : y ∉ [x] := fun h => hy (List.mem_singleton.mp h)
      rw [canon_cons_nmem y V [x] hnot]
      exact ih'

/-! ### Saturation: membership, monotonicity and candidates -/

theorem mem_iter_succ {α : Type} [DecidableEq α] (B : List (Edge α)) (k : Nat)
    (t : Lab × List α × List α) :
    t ∈ iter B (k + 1) ↔ t ∈ cand B ∧ StepP B (iter B k) t := by
  show t ∈ (cand B).filter (fun s => decide (StepP B (iter B k) s)) ↔ _
  simp only [List.mem_filter, decide_eq_true_eq]

theorem stepP_mono {α : Type} [DecidableEq α] {B : List (Edge α)}
    {S S' : List (Lab × List α × List α)}
    (h : ∀ t, t ∈ S → t ∈ S') (t : Lab × List α × List α) (ht : StepP B S t) :
    StepP B S' t := by
  rcases ht with h1 | ⟨a, ha, b, hb, hm, ht⟩ | ⟨he, hs⟩ | ⟨a, ha, b, hb, h1, h2, h3, ht⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨a, h a ha, b, h b hb, hm, ht⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨he, h _ hs⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, h a ha, b, h b hb, h1, h2, h3, ht⟩))

theorem iter_chain {α : Type} [DecidableEq α] (B : List (Edge α)) :
    ∀ k t, t ∈ iter B k → t ∈ iter B (k + 1) := by
  intro k
  induction k with
  | zero => intro t ht; simp [iter] at ht
  | succ k ih =>
    intro t ht
    obtain ⟨hc, hp⟩ := (mem_iter_succ B k t).mp ht
    exact (mem_iter_succ B (k + 1) t).mpr ⟨hc, stepP_mono ih t hp⟩

theorem iter_mono {α : Type} [DecidableEq α] (B : List (Edge α)) {a b : Nat}
    (h : a ≤ b) : ∀ t, t ∈ iter B a → t ∈ iter B b := by
  induction h with
  | refl => intro t ht; exact ht
  | step _ ih => intro t ht; exact iter_chain B _ t (ih t ht)

theorem mem_cand_of {α : Type} [DecidableEq α] {B : List (Edge α)} (l : Lab)
    {u v : List α} (hu : u ∈ univ B) (hv : v ∈ univ B) : (l, u, v) ∈ cand B := by
  unfold cand
  refine List.mem_flatMap.mpr ⟨u, hu, List.mem_flatMap.mpr ⟨v, hv, ?_⟩⟩
  cases l <;> simp

theorem cand_comp {α : Type} [DecidableEq α] {B : List (Edge α)}
    {t : Lab × List α × List α} (h : t ∈ cand B) : t.2.1 ∈ univ B ∧ t.2.2 ∈ univ B := by
  unfold cand at h
  obtain ⟨u, hu, h1⟩ := List.mem_flatMap.mp h
  obtain ⟨v, hv, h2⟩ := List.mem_flatMap.mp h1
  have h3 : t = (Lab.le, u, v) ∨ t = (Lab.eq, u, v) := by simpa using h2
  rcases h3 with rfl | rfl
  · exact ⟨hu, hv⟩
  · exact ⟨hu, hv⟩

theorem iter_sub_cand {α : Type} [DecidableEq α] (B : List (Edge α)) :
    ∀ k t, t ∈ iter B k → t ∈ cand B := by
  intro k t ht
  cases k with
  | zero => simp [iter] at ht
  | succ k => exact ((mem_iter_succ B k t).mp ht).1

theorem exists_cons_of_ne {α : Type} (L : List α) (h : L ≠ []) : ∃ a L', L = a :: L' := by
  cases L with
  | nil => exact absurd rfl h
  | cons a L' => exact ⟨a, L', rfl⟩

theorem univ_head {α : Type} [DecidableEq α] {B : List (Edge α)} {u : List α}
    (hu : u ∈ univ B) : ∃ x, x ∈ u := by
  have hne := ((mem_univ B u).mp hu).2
  obtain ⟨a, L', h⟩ := exists_cons_of_ne u hne
  exact ⟨a, by rw [h]; simp⟩

/-- Seeds: base edges, reflexivity on vertices, and the two meet projections. -/
theorem mem_seed_base {α : Type} [DecidableEq α] {B : List (Edge α)} {e : Edge α}
    (he : e ∈ B) :
    (e.lab, canon (vset B) [e.src], canon (vset B) [e.dst]) ∈ seed B := by
  unfold seed
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))

theorem mem_seed_refl {α : Type} [DecidableEq α] {B : List (Edge α)} {a : α}
    (ha : a ∈ verts B) (l : Lab) :
    (l, canon (vset B) [a], canon (vset B) [a]) ∈ seed B := by
  unfold seed
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨a, mem_vset_of_verts ha, ?_⟩))
  cases l <;> simp

theorem mem_seed_meet_left {α : Type} [DecidableEq α] {B : List (Edge α)}
    {u v : List α} (hu : u ∈ univ B) (hv : v ∈ univ B) :
    (Lab.le, canon (vset B) (u ++ v), u) ∈ seed B := by
  unfold seed
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, List.mem_flatMap.mpr ⟨v, hv, ?_⟩⟩)
  simp

theorem mem_seed_meet_right {α : Type} [DecidableEq α] {B : List (Edge α)}
    {u v : List α} (hu : u ∈ univ B) (hv : v ∈ univ B) :
    (Lab.le, canon (vset B) (u ++ v), v) ∈ seed B := by
  unfold seed
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, List.mem_flatMap.mpr ⟨v, hv, ?_⟩⟩)
  simp

theorem seed_sub_cand {α : Type} [DecidableEq α] (B : List (Edge α))
    (t : Lab × List α × List α) (h : t ∈ seed B) : t ∈ cand B := by
  unfold seed at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact mem_cand_of e.lab
        (canon_mem_univ B _ e.src (mem_vset_of_verts (src_mem_verts he)) (by simp))
        (canon_mem_univ B _ e.dst (mem_vset_of_verts (dst_mem_verts he)) (by simp))
    · obtain ⟨a, ha, h2⟩ := List.mem_flatMap.mp h
      have hu := canon_mem_univ B [a] a ha (by simp)
      have h3 : t = (Lab.le, canon (vset B) [a], canon (vset B) [a]) ∨
          t = (Lab.eq, canon (vset B) [a], canon (vset B) [a]) := by simpa using h2
      rcases h3 with rfl | rfl
      · exact mem_cand_of _ hu hu
      · exact mem_cand_of _ hu hu
  · obtain ⟨u, hu, h2⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, h3⟩ := List.mem_flatMap.mp h2
    have h4 : t = (Lab.le, canon (vset B) (u ++ v), u) ∨
        t = (Lab.le, canon (vset B) (u ++ v), v) := by simpa using h3
    obtain ⟨x, hx⟩ := univ_head hu
    have hcan : canon (vset B) (u ++ v) ∈ univ B :=
      canon_mem_univ B _ x (univ_sub B u hu x hx) (List.mem_append_left _ hx)
    rcases h4 with rfl | rfl
    · exact mem_cand_of _ hcan hu
    · exact mem_cand_of _ hcan hv


/-! ### Completeness: derivable `≤`/`=` facts are saturated -/

theorem der_complete {α : Type} [DecidableEq α] (B : List (Edge α)) {l : Lab}
    {x y : Tm α} (h : DerT B l x y) :
    ∃ k, (l, canon (vset B) x.sup, canon (vset B) y.sup) ∈ iter B k := by
  induction h with
  | base he =>
    exact ⟨1, (mem_iter_succ B 0 _).mpr
      ⟨seed_sub_cand B _ (mem_seed_base he), Or.inl (mem_seed_base he)⟩⟩
  | atomRefl ha =>
    exact ⟨1, (mem_iter_succ B 0 _).mpr
      ⟨seed_sub_cand B _ (mem_seed_refl ha Lab.le), Or.inl (mem_seed_refl ha Lab.le)⟩⟩
  | eqRefl ha =>
    exact ⟨1, (mem_iter_succ B 0 _).mpr
      ⟨seed_sub_cand B _ (mem_seed_refl ha Lab.eq), Or.inl (mem_seed_refl ha Lab.eq)⟩⟩
  | eqSym _ ih =>
    obtain ⟨k, hk⟩ := ih
    have hc := cand_comp (iter_sub_cand B k _ hk)
    exact ⟨k + 1, (mem_iter_succ B k _).mpr
      ⟨mem_cand_of _ hc.2 hc.1, Or.inr (Or.inr (Or.inl ⟨rfl, hk⟩))⟩⟩
  | trans h1 h2 ih1 ih2 =>
    obtain ⟨k1, hk1⟩ := ih1
    obtain ⟨k2, hk2⟩ := ih2
    have ha := iter_mono B (Nat.le_max_left k1 k2) _ hk1
    have hb := iter_mono B (Nat.le_max_right k1 k2) _ hk2
    have hc := cand_comp (iter_sub_cand B _ _ ha)
    have hd := cand_comp (iter_sub_cand B _ _ hb)
    exact ⟨max k1 k2 + 1, (mem_iter_succ B _ _).mpr
      ⟨mem_cand_of _ hc.1 hd.2, Or.inr (Or.inl ⟨_, ha, _, hb, rfl, rfl⟩)⟩⟩
  | @minL s t hz =>
    have hV : ∀ z ∈ s.sup ++ t.sup, z ∈ vset B := fun z hz' => mem_vset_of_verts (hz z hz')
    obtain ⟨xs, hxs⟩ := sup_exists s
    obtain ⟨xt, hxt⟩ := sup_exists t
    have hu : canon (vset B) s.sup ∈ univ B :=
      canon_mem_univ B _ xs (hV xs (List.mem_append_left _ hxs)) hxs
    have hv : canon (vset B) t.sup ∈ univ B :=
      canon_mem_univ B _ xt (hV xt (List.mem_append_right _ hxt)) hxt
    have key : canon (vset B) (canon (vset B) s.sup ++ canon (vset B) t.sup) =
        canon (vset B) (s.sup ++ t.sup) := canon_append_congr _ _ _ hV
    have hs := mem_seed_meet_left hu hv
    rw [key] at hs
    exact ⟨1, (mem_iter_succ B 0 _).mpr ⟨seed_sub_cand B _ hs, Or.inl hs⟩⟩
  | @minR s t hz =>
    have hV : ∀ z ∈ s.sup ++ t.sup, z ∈ vset B := fun z hz' => mem_vset_of_verts (hz z hz')
    obtain ⟨xs, hxs⟩ := sup_exists s
    obtain ⟨xt, hxt⟩ := sup_exists t
    have hu : canon (vset B) s.sup ∈ univ B :=
      canon_mem_univ B _ xs (hV xs (List.mem_append_left _ hxs)) hxs
    have hv : canon (vset B) t.sup ∈ univ B :=
      canon_mem_univ B _ xt (hV xt (List.mem_append_right _ hxt)) hxt
    have key : canon (vset B) (canon (vset B) s.sup ++ canon (vset B) t.sup) =
        canon (vset B) (s.sup ++ t.sup) := canon_append_congr _ _ _ hV
    have hs := mem_seed_meet_right hu hv
    rw [key] at hs
    exact ⟨1, (mem_iter_succ B 0 _).mpr ⟨seed_sub_cand B _ hs, Or.inl hs⟩⟩
  | @leMin x s t h1 h2 ih1 ih2 =>
    obtain ⟨k1, hk1⟩ := ih1
    obtain ⟨k2, hk2⟩ := ih2
    have ha := iter_mono B (Nat.le_max_left k1 k2) _ hk1
    have hb := iter_mono B (Nat.le_max_right k1 k2) _ hk2
    have hc := cand_comp (iter_sub_cand B _ _ ha)
    have hV : ∀ z ∈ s.sup ++ t.sup, z ∈ vset B := fun z hz =>
      (List.mem_append.mp hz).elim
        (fun h => mem_vset_of_verts ((sup_verts h1).2 z h))
        (fun h => mem_vset_of_verts ((sup_verts h2).2 z h))
    obtain ⟨xs, hxs⟩ := sup_exists s
    have hmu : canon (vset B) (s.sup ++ t.sup) ∈ univ B :=
      canon_mem_univ B _ xs (hV xs (List.mem_append_left _ hxs)) (List.mem_append_left _ hxs)
    have key : canon (vset B) (canon (vset B) s.sup ++ canon (vset B) t.sup) =
        canon (vset B) (s.sup ++ t.sup) := canon_append_congr _ _ _ hV
    have hlast : (Lab.le, canon (vset B) x.sup, canon (vset B) (Tm.minOf s t).sup) =
        (Lab.le, canon (vset B) x.sup, canon (vset B) (canon (vset B) s.sup ++
          canon (vset B) t.sup)) := by
      simp only [Tm.sup]
      rw [key]
    exact ⟨max k1 k2 + 1, (mem_iter_succ B _ _).mpr
      ⟨mem_cand_of _ hc.1 hmu, Or.inr (Or.inr (Or.inr
        ⟨_, ha, _, hb, rfl, rfl, rfl, hlast⟩))⟩⟩

/-! ### Soundness: every saturated triple is derivable -/

/-- A meet seed `(le, u ∪ v, w)` with `w ∈ {u, v}` is realized by a `≤`-derivation. -/
theorem meet_seed_sound {α : Type} [DecidableEq α] (B : List (Edge α))
    (u v w : List α) (hu : u ∈ univ B) (hv : v ∈ univ B) (hw : w ∈ univ B)
    (hwuv : w = u ∨ w = v) :
    ∃ a L b K, canon (vset B) (u ++ v) = a :: L ∧ w = b :: K ∧
      DerT B Lab.le (fold a L) (fold b K) := by
  obtain ⟨x, hx⟩ := univ_head hw
  have hxV : x ∈ vset B := univ_sub B w hw x hx
  have hxuv : x ∈ u ++ v := by
    rcases hwuv with h | h
    · rw [h] at hx; exact List.mem_append_left _ hx
    · rw [h] at hx; exact List.mem_append_right _ hx
  have hne : canon (vset B) (u ++ v) ≠ [] := canon_ne_nil_of _ _ x hxV hxuv
  obtain ⟨a, L, hcan⟩ := exists_cons_of_ne _ hne
  have hwne : w ≠ [] := ((mem_univ B w).mp hw).2
  obtain ⟨b, K, hwK⟩ := exists_cons_of_ne w hwne
  refine ⟨a, L, b, K, hcan, hwK, ?_⟩
  apply LA a b L K
  · intro y hy
    rw [← hcan] at hy
    exact verts_of_mem_vset ((mem_canon _ _ _).mp hy).1
  · intro y hy
    rw [← hwK] at hy
    have hyV : y ∈ vset B := univ_sub B w hw y hy
    have hyuv : y ∈ u ++ v := by
      rcases hwuv with h | h
      · rw [h] at hy; exact List.mem_append_left _ hy
      · rw [h] at hy; exact List.mem_append_right _ hy
    rw [← hcan]
    exact (mem_canon _ _ _).mpr ⟨hyV, hyuv⟩

theorem seed_sound {α : Type} [DecidableEq α] (B : List (Edge α))
    (t : Lab × List α × List α) (h : t ∈ seed B) :
    ∃ a L b K, t.2.1 = a :: L ∧ t.2.2 = b :: K ∧ DerT B t.1 (fold a L) (fold b K) := by
  unfold seed at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      refine ⟨e.src, [], e.dst, [], ?_, ?_, ?_⟩
      · exact canon_single (vset B) e.src (vset_nodup B) (mem_vset_of_verts (src_mem_verts he))
      · exact canon_single (vset B) e.dst (vset_nodup B) (mem_vset_of_verts (dst_mem_verts he))
      · exact DerT.base he
    · obtain ⟨a, ha, h2⟩ := List.mem_flatMap.mp h
      have h3 : t = (Lab.le, canon (vset B) [a], canon (vset B) [a]) ∨
          t = (Lab.eq, canon (vset B) [a], canon (vset B) [a]) := by simpa using h2
      have hs : canon (vset B) [a] = [a] := canon_single (vset B) a (vset_nodup B) ha
      rcases h3 with rfl | rfl
      · exact ⟨a, [], a, [], hs, hs, DerT.atomRefl (verts_of_mem_vset ha)⟩
      · exact ⟨a, [], a, [], hs, hs, DerT.eqRefl (verts_of_mem_vset ha)⟩
  · obtain ⟨u, hu, h2⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, h3⟩ := List.mem_flatMap.mp h2
    have h4 : t = (Lab.le, canon (vset B) (u ++ v), u) ∨
        t = (Lab.le, canon (vset B) (u ++ v), v) := by simpa using h3
    rcases h4 with rfl | rfl
    · exact meet_seed_sound B u v u hu hv hu (Or.inl rfl)
    · exact meet_seed_sound B u v v hu hv hv (Or.inr rfl)

theorem iter_sound {α : Type} [DecidableEq α] (B : List (Edge α)) :
    ∀ k, ∀ t ∈ iter B k, ∃ a L b K,
      t.2.1 = a :: L ∧ t.2.2 = b :: K ∧ DerT B t.1 (fold a L) (fold b K) := by
  intro k
  induction k with
  | zero => intro t ht; simp [iter] at ht
  | succ k ih =>
    intro t ht
    obtain ⟨hc, hstep⟩ := (mem_iter_succ B k t).mp ht
    rcases hstep with hseed | ⟨a, ha, b, hb, hm, rfl⟩ | ⟨heq, hsym⟩ |
        ⟨a, ha, b, hb, hal, hbl, hab, rfl⟩
    · exact seed_sound B t hseed
    · obtain ⟨a1, L1, b1, K1, ha1, ha2, hda⟩ := ih a ha
      obtain ⟨c1, L2, c2, K2, hb1, hb2, hdb⟩ := ih b hb
      have hm' : b1 :: K1 = c1 :: L2 := (ha2.symm.trans hm).trans hb1
      obtain ⟨hc1, hL2⟩ := List.cons.inj hm'
      subst hc1
      subst hL2
      exact ⟨a1, L1, c2, K2, ha1, hb2, DerT.trans hda hdb⟩
    · obtain ⟨a1, L1, b1, K1, h1, h2, hd⟩ := ih _ hsym
      refine ⟨b1, K1, a1, L1, h2, h1, ?_⟩
      rw [heq]
      exact DerT.eqSym hd
    · obtain ⟨a1, La, b1, Kb, ha1, ha2, hda⟩ := ih a ha
      obtain ⟨c1, Lc, c2, Kc, hb1, hb2, hdb⟩ := ih b hb
      have hau := (cand_comp (iter_sub_cand B k a ha)).2
      have hbu := (cand_comp (iter_sub_cand B k b hb)).2
      have hcomp : c1 :: Lc = a1 :: La := (hb1.symm.trans hab.symm).trans ha1
      obtain ⟨hc1, hL⟩ := List.cons.inj hcomp
      rw [hal] at hda
      rw [hbl, hc1, hL] at hdb
      have hVb : ∀ z ∈ b1 :: Kb, z ∈ verts B := fun z hz =>
        verts_of_mem_vset (univ_sub B a.2.2 hau z (by rw [ha2]; exact hz))
      have hVc : ∀ z ∈ c2 :: Kc, z ∈ verts B := fun z hz =>
        verts_of_mem_vset (univ_sub B b.2.2 hbu z (by rw [hb2]; exact hz))
      have hb1V : b1 ∈ vset B :=
        univ_sub B a.2.2 hau b1 (by rw [ha2]; simp)
      obtain ⟨d, N, hdN⟩ := exists_cons_of_ne (canon (vset B) (a.2.2 ++ b.2.2))
        (canon_ne_nil_of _ _ b1 hb1V (List.mem_append_left _ (by rw [ha2]; simp)))
      refine ⟨a1, La, d, N, ha1, hdN, ?_⟩
      show DerT B Lab.le (fold a1 La) (fold d N)
      apply L2 (fold a1 La) d N
      intro y hy
      rw [← hdN] at hy
      obtain ⟨_, hyab⟩ := (mem_canon _ _ _).mp hy
      rcases List.mem_append.mp hyab with h1' | h2'
      · rw [ha2] at h1'
        exact DerT.trans (show DerT B Lab.le (fold a1 La) (fold b1 Kb) from hda)
          (L1 b1 Kb hVb y h1')
      · rw [hb2] at h2'
        exact DerT.trans (show DerT B Lab.le (fold a1 La) (fold c2 Kc) from hdb)
          (L1 c2 Kc hVc y h2')

/-! ### Length lemmas at the concrete element type -/

theorem mlen_mono {α : Type} [DecidableEq α] (C A B : List (Lab × List α × List α))
    (hAB : ∀ t, t ∈ A → t ∈ B) :
    (C.filter (fun t => decide (t ∈ A))).length ≤
      (C.filter (fun t => decide (t ∈ B))).length := by
  induction C with
  | nil => simp
  | cons c cs ih =>
    simp only [List.filter_cons]
    split <;> split <;> simp_all [List.length_cons] <;> omega

theorem mlen_strict {α : Type} [DecidableEq α] (C A B : List (Lab × List α × List α))
    (hAB : ∀ t, t ∈ A → t ∈ B) (t : (Lab × List α × List α)) (htC : t ∈ C) (htB : t ∈ B) (htA : t ∉ A) :
    (C.filter (fun s => decide (s ∈ A))).length <
      (C.filter (fun s => decide (s ∈ B))).length := by
  induction C with
  | nil => simp at htC
  | cons c cs ih =>
    have hmono := mlen_mono cs A B hAB
    simp only [List.filter_cons]
    rcases List.mem_cons.mp htC with htc | htcs
    · subst htc
      split <;> split <;> simp_all [List.length_cons] <;> omega
    · have ih' := ih htcs
      split <;> split <;> simp_all [List.length_cons] <;> omega

/-! ### Counting and stability -/

def Stable {α : Type} [DecidableEq α] (B : List (Edge α)) (k : Nat) : Prop :=
  ∀ t, t ∈ iter B k ↔ t ∈ iter B (k + 1)

theorem exists_stable {α : Type} [DecidableEq α] (B : List (Edge α)) :
    ∃ k, k ≤ (cand B).length ∧ Stable B k := by
  have key : ∀ j, (∃ k, k < j ∧ Stable B k) ∨
      j ≤ ((cand B).filter (fun t => decide (t ∈ iter B j))).length := by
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
          obtain ⟨t, ht1, ht2⟩ := CodeCalculus.Frag.exists_not_mem _ _ hsub
          have hlt := mlen_strict (cand B) (iter B j) (iter B (j + 1))
            (iter_chain B j) t (iter_sub_cand B (j + 1) t ht1) ht1 ht2
          exact Or.inr (by omega)
  rcases key ((cand B).length + 1) with ⟨k, hk, hs⟩ | hle
  · exact ⟨k, by omega, hs⟩
  · have := List.length_filter_le
      (fun t => decide (t ∈ iter B ((cand B).length + 1))) (cand B)
    exfalso
    omega

theorem stable_forever {α : Type} [DecidableEq α] {B : List (Edge α)} {k : Nat}
    (hs : Stable B k) : ∀ j t, t ∈ iter B (k + j) ↔ t ∈ iter B k := by
  intro j
  induction j with
  | zero => intro t; simp
  | succ j ih =>
    intro t
    have hstep : ∀ s, StepP B (iter B (k + j)) s ↔ StepP B (iter B k) s :=
      fun s => ⟨stepP_mono (fun u hu => (ih u).1 hu) s,
        stepP_mono (fun u hu => (ih u).2 hu) s⟩
    have hs1 := (hs t).symm
    rw [mem_iter_succ] at hs1
    show t ∈ iter B (k + j + 1) ↔ t ∈ iter B k
    rw [mem_iter_succ]
    constructor
    · rintro ⟨hc, hp⟩
      exact hs1.mp ⟨hc, (hstep t).mp hp⟩
    · intro h
      have h' := hs1.mpr h
      exact ⟨h'.1, (hstep t).mpr h'.2⟩

/-! ### The decision -/

theorem der_iff_le {α : Type} [DecidableEq α] (B : List (Edge α)) {x y : Tm α}
    (hx : ∀ z ∈ x.sup, z ∈ verts B) (hy : ∀ z ∈ y.sup, z ∈ verts B) :
    DerT B .le x y ↔
      (Lab.le, canon (vset B) x.sup, canon (vset B) y.sup) ∈ iter B (cand B).length := by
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
    obtain ⟨a, L, b, K, ha, hb, hd⟩ := iter_sound B _ _ h
    have hxL : canon (vset B) x.sup = a :: L := ha
    have hyK : canon (vset B) y.sup = b :: K := hb
    have h1 : DerT B .le x (fold a L) := by
      apply L2 x a L
      intro w hw
      have hw' : w ∈ canon (vset B) x.sup := by rw [hxL]; exact hw
      exact LS1 x hx w ((mem_canon _ _ _).mp hw').2
    have h2 : DerT B .le (fold b K) y := by
      apply LS2 y b K
      · intro w hw
        have hw' : w ∈ canon (vset B) y.sup := by rw [hyK]; exact hw
        exact verts_of_mem_vset ((mem_canon _ _ _).mp hw').1
      · intro w hw
        rw [← hyK]
        exact (mem_canon _ _ _).mpr ⟨mem_vset_of_verts (hy w hw), hw⟩
    exact DerT.trans (DerT.trans h1 hd) h2

instance {α : Type} [DecidableEq α] (B : List (Edge α)) (x y : Tm α) :
    Decidable (DerT B .le x y) :=
  if h : (∀ z ∈ x.sup, z ∈ verts B) ∧ (∀ z ∈ y.sup, z ∈ verts B) then
    decidable_of_iff _ (der_iff_le B h.1 h.2).symm
  else isFalse (fun d => h ⟨(sup_verts d).1, (sup_verts d).2⟩)

end CodeCalculus.Meet
