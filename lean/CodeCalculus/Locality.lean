import CodeCalculus.GraftWellFormedness
import CodeCalculus.MixSupport

/-!
# Display-derived properties: max weight, interaction radius, Tanner connectivity

`design/SCOPE.md` §3 lists three properties of a presented state that are read
off its displayed rows and never stored: the maximum stabilizer weight `w`, the
interaction radius `r` relative to a supplied layout (`OBL-LOCALITY-TRANSPORT`,
`spec/OPERATIONAL_SEMANTICS.md` §4.21), and the connectivity of the combined
Tanner graph (`OBL-TANNER-CONNECTIVITY-TRANSPORT`, §4.22). This module defines
them over `CodeState` and proves their carry rows across the kernel
transitions from the definitions of the state updates. It mechanizes the hand
derivations of §4.21 and §4.22; it moves no claim status by itself.

## Shape

* `dispMax f s`, the maximum of `f` over the supports of the displayed rows
  (`0` for an empty display). Both `w` and `r` are instances: `maxWeight` with
  `f` the support length, `radius δ` with `f` the diameter in `δ`. The kernel
  rows are proved once for `dispMax` and specialised:
  - `C-SKIP`: `dispMax_skip`, the value is unchanged.
  - `C-DELETE-CHECK`: `dispMax_delete`, the exact value is the recomputation
    over the surviving rows, and it is at most the parent's.
  - `C-ADD-CHECK`: `dispMax_add`, `max` of the parent's value and the new row's.
  - `C-DIRECT-SUM`: `dispMax_directSum`, `max` of the two factors' values.
  - `C-SEQUENCE`: `dispMax_kernel`, for every command built from the four
    kernel commands above by sequencing, the child's value is at most the
    `max` of the parent's and of the values of the supports the command adds.
* **Layout.** The layout is ledger data held beside the state, not a state
  field (`spec/STATE_MODEL.md` §3): every radius statement takes it as a
  parameter `δ : Nat → Nat → Nat`, the distance the layout puts between two
  qubits. The child's layout is the parent's read at the child's qubits, so
  `λ' = λ|Q'` is the same `δ`. `δ` is abstract: it need not be symmetric, and
  only the `E-GRAFT` bound reads a property of it (a relaxed triangle
  inequality `RelaxedTriangle δ c`). With `δ` a metric (`c = 1`) the bound is
  §4.21's `r' ≤ 2r` (`radius_graft_le_two_mul`). With `δ` the squared Euclidean
  distance of integer coordinates, which satisfies the relaxed inequality with
  `c = 2` (`relaxedTriangle_sqDist`), it reads `r'² ≤ 4r²`, that is `r' ≤ 2r`
  for the Euclidean radius.
* **Honesty** (`Honest`) is a property of the layout and the namespace alone.
  `honest_sublist`: it passes to every sub-namespace, hence to the child of
  `E-GRAFT` (`honest_graft`) and trivially to the transitions that keep `Q`.
  The direct-sum cell's honest merged layout is a hypothesis of that cell, not
  a consequence, and is not stated here.
* **Tanner connectivity.** `Conn s a b`: the nodes `a` and `b` of the combined
  X+Z Tanner graph of the displayed rows (a node per qubit and per displayed
  row identifier, an edge per incidence) are joined by a path. The rows here
  are stated on the relation, which is what the hand derivations argue; the
  component count `κ` and its rows are in `CodeCalculus/Tanner.lean`:
  - `C-ADD-CHECK` keeps every connection (`conn_add`) and joins the new check
    to its support (`conn_add_new`), so `κ' ≤ κ`;
  - `C-DELETE-CHECK` creates no connection (`conn_of_delete`), so it can only
    split components;
  - `C-DIRECT-SUM` joins no node of one factor to a node of the other
    (`directSum_not_conn`), so `κ' ≥ 2` when both factors have a node.

The global `E-LOCAL-HADAMARD` keeps every support, so `w`, `r` and the
connection relation are unchanged (`dispMax_hadamard`, `conn_hadamard_iff`);
`P-RELABEL` keeps every support's length, so `w' = w` (`maxWeight_relabel`).

**Sentences.** `Field.w`, `Field.r` and `Field.kappa` (`Soundness.lean`) put
`w`, `r` and `κ` in the sentence language. The kernel rows of `Derives` and
`ExtDerives` for them are discharged by the theorems here and in
`Tanner.lean`; `r` is read through the supplied measure, and
`judgment_soundness_withLayout` is soundness with `r` read in a layout `δ`.
The `E-GRAFT` factor-of-two bound and the direct-sum and Gate 6 cells are
theorems about `Eval`, not rows of `Derives`.

No `sorry`; the module depends only on `propext` and `Quot.sound`.
-/

namespace CodeCalculus.Locality

open CodeCalculus

/-! ## Maxima over lists -/

/-- The maximum of `f` over a list, `0` for the empty list. -/
def maxOf {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => max (f x) (maxOf f xs)

theorem maxOf_le_iff {α : Type} (f : α → Nat) (l : List α) (b : Nat) :
    maxOf f l ≤ b ↔ ∀ x ∈ l, f x ≤ b := by
  induction l with
  | nil => exact ⟨fun _ x hx => absurd hx (List.not_mem_nil), fun _ => Nat.zero_le _⟩
  | cons y ys ih =>
    simp only [maxOf, Nat.max_le, ih, List.mem_cons]
    constructor
    · rintro ⟨hy, hys⟩ x (rfl | hx)
      · exact hy
      · exact hys x hx
    · intro h
      exact ⟨h y (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

theorem le_maxOf {α : Type} (f : α → Nat) {l : List α} {x : α} (hx : x ∈ l) :
    f x ≤ maxOf f l :=
  (maxOf_le_iff f l _).mp (Nat.le_refl _) x hx

theorem maxOf_append {α : Type} (f : α → Nat) (l₁ l₂ : List α) :
    maxOf f (l₁ ++ l₂) = max (maxOf f l₁) (maxOf f l₂) := by
  induction l₁ with
  | nil => exact (Nat.zero_max _).symm
  | cons y ys ih => simp only [List.cons_append, maxOf, ih, Nat.max_assoc]

/-- A list each of whose values is bounded by a value of another list has the
    smaller maximum. -/
theorem maxOf_le_of_dominated {α β : Type} {f : α → Nat} {g : β → Nat}
    {l' : List α} {l : List β} (h : ∀ x ∈ l', ∃ y ∈ l, f x ≤ g y) :
    maxOf f l' ≤ maxOf g l :=
  (maxOf_le_iff f l' _).mpr fun x hx =>
    let ⟨_, hy, hxy⟩ := h x hx
    Nat.le_trans hxy (le_maxOf g hy)

theorem maxOf_le_of_subset {α : Type} (f : α → Nat) {l' l : List α}
    (h : ∀ x ∈ l', x ∈ l) : maxOf f l' ≤ maxOf f l :=
  maxOf_le_of_dominated fun x hx => ⟨x, h x hx, Nat.le_refl _⟩

theorem maxOf_map {α β : Type} (f : β → Nat) (g : α → β) (l : List α) :
    maxOf f (l.map g) = maxOf (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, maxOf, ih]

theorem maxOf_congr {α : Type} {f g : α → Nat} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    maxOf f l = maxOf g l :=
  Nat.le_antisymm
    (maxOf_le_of_dominated fun x hx => ⟨x, hx, Nat.le_of_eq (h x hx)⟩)
    (maxOf_le_of_dominated fun x hx => ⟨x, hx, Nat.le_of_eq (h x hx).symm⟩)

/-! ## A property read off the display -/

/-- The maximum of `f` over the supports of the displayed rows. -/
def dispMax (f : List Nat → Nat) (s : CodeState) : Nat :=
  maxOf (fun r => f r.support) s.rows

/-- `C-SKIP`: the value is unchanged. -/
theorem dispMax_skip (f : List Nat → Nat) {s t : CodeState} (h : Eval Command.skip s t) :
    dispMax f t = dispMax f s := by
  cases h; rfl

theorem dispMax_deleteState (f : List Nat → Nat) (s : CodeState) (r : Nat) :
    dispMax f (deleteState s r) = maxOf (fun row => f row.support)
      (s.rows.filter (fun row => row.id ≠ r)) := rfl

/-- `C-DELETE-CHECK`: the exact value is the recomputation over the surviving
    rows, and a deletion cannot raise it. No hypothesis. -/
theorem dispMax_delete (f : List Nat → Nat) {s t : CodeState} {r : Nat}
    (h : Eval (Command.delete r) s t) :
    dispMax f t = maxOf (fun row => f row.support) (s.rows.filter (fun row => row.id ≠ r)) ∧
      dispMax f t ≤ dispMax f s := by
  cases h with
  | delete _ _ ht =>
    subst ht
    exact ⟨rfl, maxOf_le_of_subset _ fun _ hx => (List.mem_filter.mp hx).1⟩

theorem dispMax_addState (f : List Nat → Nat) (s : CodeState) (σ : Sector) (S : List Nat) :
    dispMax f (addState s σ S) = max (dispMax f s) (f S) := by
  simp only [dispMax, addState, maxOf_append, maxOf, Nat.max_zero]

/-- `C-ADD-CHECK`: the `max` of the parent's value and the new row's. -/
theorem dispMax_add (f : List Nat → Nat) {s t : CodeState} {σ : Sector} {S : List Nat}
    (h : Eval (Command.addStab σ S) s t) :
    dispMax f t = max (dispMax f s) (f S) := by
  cases h with
  | add _ _ _ _ _ ht _ => subst ht; exact dispMax_addState f s σ S

/-- `C-DIRECT-SUM`: the `max` of the two factors' values. -/
theorem dispMax_directSum (f : List Nat → Nat) (a b : CodeState) :
    dispMax f (directSumState a b) = max (dispMax f a) (dispMax f b) :=
  maxOf_append _ a.rows b.rows

theorem dispMax_evalExpr_directSum (f : List Nat → Nat) {e1 e2 : StateExpr} {s : CodeState}
    (h : EvalExpr (StateExpr.directSum e1 e2) s) :
    ∃ a b, EvalExpr e1 a ∧ EvalExpr e2 b ∧ dispMax f s = max (dispMax f a) (dispMax f b) := by
  cases h with
  | directSum _ _ h1 h2 => exact ⟨_, _, h1, h2, dispMax_directSum f _ _⟩

/-- The commands built from `C-SKIP`, `C-DELETE-CHECK` and `C-ADD-CHECK` by
    `C-SEQUENCE`. -/
inductive Kernel : Command → Prop where
  | skip : Kernel Command.skip
  | delete (r : Nat) : Kernel (Command.delete r)
  | add (σ : Sector) (S : List Nat) : Kernel (Command.addStab σ S)
  | seq {m₁ m₂ : Command} : Kernel m₁ → Kernel m₂ → Kernel (Command.seq m₁ m₂)

/-- The largest value of `f` over the supports a command adds; `0` when it
    adds none. -/
def addedMax (f : List Nat → Nat) : Command → Nat
  | Command.addStab _ S => f S
  | Command.seq m₁ m₂ => max (addedMax f m₁) (addedMax f m₂)
  | _ => 0

/-- `C-SEQUENCE`: the rows compose. Across a kernel command the child's value
    is at most the `max` of the parent's and of the added supports' values. -/
theorem dispMax_kernel (f : List Nat → Nat) {m : Command} (hk : Kernel m) :
    ∀ {s t : CodeState}, Eval m s t → dispMax f t ≤ max (dispMax f s) (addedMax f m) := by
  induction hk with
  | skip =>
    intro s t h
    rw [dispMax_skip f h]; exact Nat.le_max_left _ _
  | delete r =>
    intro s t h
    exact Nat.le_trans (dispMax_delete f h).2 (Nat.le_max_left _ _)
  | add σ S =>
    intro s t h
    rw [dispMax_add f h]; exact Nat.le_refl _
  | seq _ _ ih₁ ih₂ =>
    intro s t h
    cases h with
    | seq h₁ h₂ =>
      have e₁ := ih₁ h₁
      have e₂ := ih₂ h₂
      simp only [addedMax]
      refine Nat.le_trans e₂ (Nat.max_le.mpr ⟨Nat.le_trans e₁ ?_, ?_⟩)
      · exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
          Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩
      · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

/-- The global `E-LOCAL-HADAMARD` update (`T = Q` or `T = []`, rule
    `Eval.hadamard`) keeps every support, so the value is unchanged. -/
theorem dispMax_hadamard (f : List Nat → Nat) (s : CodeState) (T : List Nat) :
    dispMax f (hadamardState s T) = dispMax f s := by
  unfold hadamardState
  split
  · rfl
  · simp only [dispMax, swapState, maxOf_map]
    exact maxOf_congr fun r _ => by cases r; rfl

/-! ## `w`: the maximum stabilizer weight -/

/-- `w`: the largest support size of a displayed row; `0` for an empty
    display. -/
def maxWeight (s : CodeState) : Nat := dispMax List.length s

theorem maxWeight_skip {s t : CodeState} (h : Eval Command.skip s t) :
    maxWeight t = maxWeight s := dispMax_skip _ h

theorem maxWeight_delete {s t : CodeState} {r : Nat} (h : Eval (Command.delete r) s t) :
    maxWeight t = maxOf (fun row => row.support.length)
        (s.rows.filter (fun row => row.id ≠ r)) ∧
      maxWeight t ≤ maxWeight s := dispMax_delete _ h

theorem maxWeight_add {s t : CodeState} {σ : Sector} {S : List Nat}
    (h : Eval (Command.addStab σ S) s t) :
    maxWeight t = max (maxWeight s) S.length := dispMax_add _ h

theorem maxWeight_directSum (a b : CodeState) :
    maxWeight (directSumState a b) = max (maxWeight a) (maxWeight b) :=
  dispMax_directSum _ a b

theorem maxWeight_kernel {m : Command} (hk : Kernel m) {s t : CodeState} (h : Eval m s t) :
    maxWeight t ≤ max (maxWeight s) (addedMax List.length m) :=
  dispMax_kernel _ hk h

theorem maxWeight_hadamard (s : CodeState) (T : List Nat) :
    maxWeight (hadamardState s T) = maxWeight s :=
  dispMax_hadamard _ s T

/-- `P-RELABEL` keeps every support's length (§4.56), so `w' = w`. -/
theorem maxWeight_relabel {s t : CodeState} {σ : List (Nat × Nat)}
    (h : Eval (Command.relabel σ) s t) : maxWeight t = maxWeight s := by
  cases h with
  | relabel _ ht =>
    subst ht
    simp only [maxWeight, dispMax, relabelState, maxOf_map]
    exact maxOf_congr fun r _ => by
      simp only [relabelRow]
      rw [(sortNat_perm _).length_eq, List.length_map]

/-! ## `r`: the interaction radius relative to a layout -/

/-- The diameter of a support in the layout distance `δ`: the largest `δ`
    between two of its qubits, `0` for the empty support. -/
def diam (δ : Nat → Nat → Nat) (S : List Nat) : Nat :=
  maxOf (fun a => maxOf (δ a) S) S

theorem diam_le_iff (δ : Nat → Nat → Nat) (S : List Nat) (b : Nat) :
    diam δ S ≤ b ↔ ∀ u ∈ S, ∀ v ∈ S, δ u v ≤ b := by
  unfold diam
  rw [maxOf_le_iff]
  exact ⟨fun h u hu => (maxOf_le_iff _ _ _).mp (h u hu),
    fun h u hu => (maxOf_le_iff _ _ _).mpr (h u hu)⟩

theorem le_diam (δ : Nat → Nat → Nat) {S : List Nat} {u v : Nat} (hu : u ∈ S) (hv : v ∈ S) :
    δ u v ≤ diam δ S :=
  (diam_le_iff δ S _).mp (Nat.le_refl _) u hu v hv

/-- Removing points from a support cannot increase its diameter. -/
theorem diam_mono (δ : Nat → Nat → Nat) {S' S : List Nat} (h : ∀ x ∈ S', x ∈ S) :
    diam δ S' ≤ diam δ S :=
  (diam_le_iff δ S' _).mpr fun _ hu _ hv => le_diam δ (h _ hu) (h _ hv)

/-- `r`: the interaction radius of the display in the layout distance `δ`. -/
def radius (δ : Nat → Nat → Nat) (s : CodeState) : Nat := dispMax (diam δ) s

theorem radius_skip (δ : Nat → Nat → Nat) {s t : CodeState} (h : Eval Command.skip s t) :
    radius δ t = radius δ s := dispMax_skip _ h

theorem radius_delete (δ : Nat → Nat → Nat) {s t : CodeState} {r : Nat}
    (h : Eval (Command.delete r) s t) :
    radius δ t = maxOf (fun row => diam δ row.support)
        (s.rows.filter (fun row => row.id ≠ r)) ∧
      radius δ t ≤ radius δ s := dispMax_delete _ h

theorem radius_add (δ : Nat → Nat → Nat) {s t : CodeState} {σ : Sector} {S : List Nat}
    (h : Eval (Command.addStab σ S) s t) :
    radius δ t = max (radius δ s) (diam δ S) := dispMax_add _ h

/-- The radius law of `C-DIRECT-SUM`, with no hypothesis. The honesty of the
    merged layout is a separate premise of the cell. -/
theorem radius_directSum (δ : Nat → Nat → Nat) (a b : CodeState) :
    radius δ (directSumState a b) = max (radius δ a) (radius δ b) :=
  dispMax_directSum _ a b

theorem radius_kernel (δ : Nat → Nat → Nat) {m : Command} (hk : Kernel m) {s t : CodeState}
    (h : Eval m s t) : radius δ t ≤ max (radius δ s) (addedMax (diam δ) m) :=
  dispMax_kernel _ hk h

theorem radius_hadamard (δ : Nat → Nat → Nat) (s : CodeState) (T : List Nat) :
    radius δ (hadamardState s T) = radius δ s :=
  dispMax_hadamard _ s T

/-! ### The `E-GRAFT` bound -/

/-- A relaxed triangle inequality with constant `c`. A metric satisfies it
    with `c = 1`; the squared Euclidean distance with `c = 2`. -/
def RelaxedTriangle (δ : Nat → Nat → Nat) (c : Nat) : Prop :=
  ∀ u q v, δ u v ≤ c * (δ u q + δ q v)

/-- A chain row of a graft is a displayed row that contains the grafted
    qubit. -/
theorem graftChain_touches {s : CodeState} {q : Nat} {σ : Sector} {ids : List Nat}
    (hids : (s.rows.map Row.id).Nodup)
    (hin : ∀ id ∈ ids, id ∈ (touchingRows s σ q).map Row.id)
    {L : Row} (hL : L ∈ graftChain s ids) : L ∈ s.rows ∧ q ∈ L.support := by
  obtain ⟨hmem, hid⟩ := mem_graftChain hL
  refine ⟨hmem, ?_⟩
  obtain ⟨T, hT, hTid⟩ := List.mem_map.mp (hin _ hid)
  have hTrows := (List.mem_filter.mp hT).1
  have hTq : T.support.contains q = true := by
    have h2 := (List.mem_filter.mp hT).2
    simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h2
    exact h2.2
  have hLT : L = T := by
    have e1 := rowById_of_mem s hids L hmem
    have e2 := rowById_of_mem s hids T hTrows
    rw [hTid] at e2
    exact Option.some.inj (e1.symm.trans e2)
  rw [hLT]
  exact List.contains_iff_mem.mp hTq

/-- A qubit of a minted support lies in one of the two chain rows it sums,
    and is not the grafted qubit. -/
theorem mem_graftMintedRow_support {s : CodeState} {q : Nat} {σ : Sector}
    {x : (Row × Row) × Nat} {u : Nat} (hu : u ∈ (graftMintedRow s q σ x).support) :
    u ≠ q ∧ (u ∈ x.1.1.support ∨ u ∈ x.1.2.support) := by
  simp only [graftMintedRow] at hu
  have h := (sortNat_perm _).mem_iff.mp hu
  have h1 := List.mem_filter.mp h
  have h0 := List.mem_filter.mp h1.1
  refine ⟨by simpa using h0.2, ?_⟩
  have hne := h1.2
  cases hl : x.1.1.support.contains u
  · cases hr : x.1.2.support.contains u
    · rw [hl, hr] at hne; simp at hne
    · exact Or.inr (List.contains_iff_mem.mp hr)
  · exact Or.inl (List.contains_iff_mem.mp hl)

/-- `E-GRAFT` (§4.21, *Claim*): every child row has diameter at most
    `max r (2 c r)` in the restricted layout, under a relaxed triangle
    inequality with constant `c`. A shortened or untouched row is a subset of
    a parent row; a minted row's two points either lie in one chain row or
    straddle the grafted qubit, which both chain rows contain. -/
theorem radius_graft_le (δ : Nat → Nat → Nat) {c : Nat} (hδ : RelaxedTriangle δ c)
    {s t : CodeState} {q : Nat} {σ : Sector} {ids : List Nat}
    (hids : (s.rows.map Row.id).Nodup) (h : Eval (Command.graft q σ ids) s t) :
    radius δ t ≤ max (radius δ s) (2 * c * radius δ s) := by
  cases h with
  | graft _ _ _ _ _ hin _ _ ht =>
    subst ht
    let R := radius δ s
    have hrow : ∀ row ∈ s.rows, diam δ row.support ≤ R := fun row hrow =>
      le_maxOf (fun r => diam δ r.support) hrow
    apply (maxOf_le_iff _ _ _).mpr
    intro u hu
    rcases mem_graftState_rows hu with ⟨r, hr, rfl⟩ | hu
    · -- a surviving row: its support is a subset of its parent's
      have hrs := (mem_graftNonChain hr).1
      refine Nat.le_trans ?_ (Nat.le_max_left _ _)
      refine Nat.le_trans (diam_mono δ ?_) (hrow r hrs)
      intro x hx
      rcases graftShorten_support_cases q σ r with he | he
      · rw [he] at hx; exact (List.mem_filter.mp hx).1
      · rw [he] at hx; exact hx
    · obtain ⟨L, Rr, id, hL, hR, _, rfl⟩ := mem_graftMintedRows hu
      obtain ⟨hLs, hLq⟩ := graftChain_touches hids hin hL
      obtain ⟨hRs, hRq⟩ := graftChain_touches hids hin hR
      have hLd := hrow L hLs
      have hRd := hrow Rr hRs
      apply (diam_le_iff δ _ _).mpr
      intro a ha b hb
      have ha' := (mem_graftMintedRow_support ha).2
      have hb' := (mem_graftMintedRow_support hb).2
      -- the straddling bound
      have hcross : ∀ {A B : Row}, A ∈ s.rows → B ∈ s.rows → q ∈ A.support →
          q ∈ B.support → a ∈ A.support → b ∈ B.support → δ a b ≤ 2 * c * R := by
        intro A B hA hB hAq hBq haA hbB
        have e1 := Nat.le_trans (le_diam δ haA hAq) (hrow A hA)
        have e2 := Nat.le_trans (le_diam δ hBq hbB) (hrow B hB)
        refine Nat.le_trans (hδ a q b) ?_
        have e3 : δ a q + δ q b ≤ 2 * R := by omega
        rw [Nat.mul_assoc, Nat.mul_left_comm]
        exact Nat.mul_le_mul_left c e3
      have hsame : ∀ {A : Row}, A ∈ s.rows → a ∈ A.support → b ∈ A.support →
          δ a b ≤ max R (2 * c * R) := fun hA haA hbA =>
        Nat.le_trans (Nat.le_trans (le_diam δ haA hbA) (hrow _ hA)) (Nat.le_max_left _ _)
      rcases ha' with haL | haR <;> rcases hb' with hbL | hbR
      · exact hsame hLs haL hbL
      · exact Nat.le_trans (hcross hLs hRs hLq hRq haL hbR) (Nat.le_max_right _ _)
      · exact Nat.le_trans (hcross hRs hLs hRq hLq haR hbL) (Nat.le_max_right _ _)
      · exact hsame hRs haR hbR

/-- `E-GRAFT` in a metric layout: `r' ≤ 2r` (§4.21). -/
theorem radius_graft_le_two_mul (δ : Nat → Nat → Nat) (hδ : RelaxedTriangle δ 1)
    {s t : CodeState} {q : Nat} {σ : Sector} {ids : List Nat}
    (hids : (s.rows.map Row.id).Nodup) (h : Eval (Command.graft q σ ids) s t) :
    radius δ t ≤ 2 * radius δ s := by
  have e := radius_graft_le δ hδ hids h
  rw [Nat.mul_one] at e
  exact Nat.le_trans e (Nat.max_le.mpr ⟨Nat.le_mul_of_pos_left _ (by decide), Nat.le_refl _⟩)

/-! ### The Euclidean instance -/

/-- Squared Euclidean distance between two integer coordinate vectors. -/
def sqDistInt : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => (x - y) * (x - y) + sqDistInt xs ys

theorem mul_self_nonneg' (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · rw [← Int.neg_mul_neg]
    have h' : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    exact Int.mul_nonneg h' h'

theorem sqDistInt_nonneg : ∀ (x y : List Int), 0 ≤ sqDistInt x y
  | [], _ => Int.le_refl 0
  | _ :: _, [] => Int.le_refl 0
  | _ :: _, _ :: _ => Int.add_nonneg (mul_self_nonneg' _) (sqDistInt_nonneg _ _)

/-- `(a - b)² ≤ 2 (a - c)² + 2 (c - b)²`, since the difference is
    `((a - c) - (c - b))²`. -/
theorem sq_relaxed (a b c : Int) :
    (a - b) * (a - b) ≤ 2 * ((a - c) * (a - c)) + 2 * ((c - b) * (c - b)) := by
  have h := mul_self_nonneg' ((a - c) - (c - b))
  have e : 2 * ((a - c) * (a - c)) + 2 * ((c - b) * (c - b)) - (a - b) * (a - b) =
      ((a - c) - (c - b)) * ((a - c) - (c - b)) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.two_mul]
    rw [Int.mul_comm c a, Int.mul_comm b a, Int.mul_comm b c]
    omega
  omega

theorem sqDistInt_relaxed : ∀ (x y z : List Int), x.length = z.length → z.length = y.length →
    sqDistInt x y ≤ 2 * sqDistInt x z + 2 * sqDistInt z y
  | a :: xs, b :: ys, c :: zs, h1, h2 => by
    simp only [sqDistInt]
    have e := sq_relaxed a b c
    have ih := sqDistInt_relaxed xs ys zs (Nat.succ.inj h1) (Nat.succ.inj h2)
    omega
  | [], y, z, _, _ => by
    have n1 := sqDistInt_nonneg [] z
    have n2 := sqDistInt_nonneg z y
    simp only [sqDistInt] at n1 ⊢
    omega
  | x :: xs, [], z, _, _ => by
    have n1 := sqDistInt_nonneg (x :: xs) z
    have n2 := sqDistInt_nonneg z []
    simp only [sqDistInt] at n2 ⊢
    omega
  | _ :: _, _ :: _, [], h1, _ => by simp at h1

/-- The squared Euclidean distance a layout of integer coordinates of
    dimension `D` puts between two qubits. -/
def sqDist (coord : Nat → List Int) (u v : Nat) : Nat := (sqDistInt (coord u) (coord v)).toNat

/-- The squared Euclidean distance satisfies the relaxed triangle inequality
    with `c = 2`, so `radius_graft_le` gives `r'² ≤ 4 r²` for it. -/
theorem relaxedTriangle_sqDist (coord : Nat → List Int) (D : Nat)
    (hD : ∀ q, (coord q).length = D) : RelaxedTriangle (sqDist coord) 2 := by
  intro u q v
  have h := sqDistInt_relaxed (coord u) (coord v) (coord q) (by rw [hD, hD]) (by rw [hD, hD])
  have n1 := sqDistInt_nonneg (coord u) (coord v)
  have n2 := sqDistInt_nonneg (coord u) (coord q)
  have n3 := sqDistInt_nonneg (coord q) (coord v)
  simp only [sqDist]
  omega

/-! ### Honesty -/

/-- A layout is honest on a namespace `Q`: at most `ρ` qubits of `Q` share a
    site, and distinct sites are at least `1` apart in `dist`. -/
def Honest {α : Type} [DecidableEq α] (site : Nat → α) (dist : α → α → Nat) (ρ : Nat)
    (Q : List Nat) : Prop :=
  (∀ q ∈ Q, (Q.filter (fun q' => site q' = site q)).length ≤ ρ) ∧
    (∀ q ∈ Q, ∀ q' ∈ Q, site q ≠ site q' → 1 ≤ dist (site q) (site q'))

/-- Honesty passes to every sub-namespace: removing qubits can only lower a
    site's occupancy and only remove pairs of distinct sites. -/
theorem honest_sublist {α : Type} [DecidableEq α] {site : Nat → α} {dist : α → α → Nat}
    {ρ : Nat} {Q' Q : List Nat} (hsub : Q'.Sublist Q) (h : Honest site dist ρ Q) :
    Honest site dist ρ Q' :=
  ⟨fun q hq => Nat.le_trans (hsub.filter _).length_le (h.1 q (hsub.subset hq)),
    fun q hq q' hq' hne => h.2 q (hsub.subset hq) q' (hsub.subset hq') hne⟩

/-- The honesty cell of `E-GRAFT`: the child's namespace is a sub-namespace. -/
theorem honest_graft {α : Type} [DecidableEq α] {site : Nat → α} {dist : α → α → Nat}
    {ρ : Nat} {s t : CodeState} {q : Nat} {σ : Sector} {ids : List Nat}
    (h : Eval (Command.graft q σ ids) s t) (hon : Honest site dist ρ s.Q) :
    Honest site dist ρ t.Q := by
  cases h with
  | graft _ _ _ _ _ _ _ _ ht =>
    subst ht
    exact honest_sublist List.filter_sublist hon

/-- The honesty cell of the kernel commands: they keep `Q`. -/
theorem kernel_Q {m : Command} (hk : Kernel m) : ∀ {s t : CodeState}, Eval m s t → t.Q = s.Q := by
  induction hk with
  | skip => intro s t h; cases h; rfl
  | delete r => intro s t h; cases h with | delete _ _ ht => subst ht; rfl
  | add σ S => intro s t h; cases h with | add _ _ _ _ _ ht _ => subst ht; rfl
  | seq _ _ ih₁ ih₂ =>
    intro s t h
    cases h with | seq h₁ h₂ => rw [ih₂ h₂, ih₁ h₁]

/-! ## Tanner connectivity -/

/-- A node of the combined X+Z Tanner graph: a qubit, or a displayed check
    named by its identifier. -/
inductive TNode where
  | qubit (q : Nat)
  | check (id : Nat)
  deriving DecidableEq

/-- An edge of the Tanner graph of a list of rows: a row's check node and a
    qubit of its support. -/
def Incident (rows : List Row) : TNode → TNode → Prop
  | TNode.qubit q, TNode.check i => ∃ r ∈ rows, r.id = i ∧ q ∈ r.support
  | TNode.check i, TNode.qubit q => ∃ r ∈ rows, r.id = i ∧ q ∈ r.support
  | _, _ => False

/-- `Conn s a b`: a path joins `a` to `b` in the Tanner graph of the display
    of `s`. -/
inductive Conn (s : CodeState) : TNode → TNode → Prop where
  | refl (a : TNode) : Conn s a a
  | step {a b c : TNode} : Conn s a b → Incident s.rows b c → Conn s a c

theorem incident_mono {rows rows' : List Row} (h : ∀ r ∈ rows, r ∈ rows') :
    ∀ {a b : TNode}, Incident rows a b → Incident rows' a b
  | TNode.qubit _, TNode.check _, ⟨r, hr, e⟩ => ⟨r, h r hr, e⟩
  | TNode.check _, TNode.qubit _, ⟨r, hr, e⟩ => ⟨r, h r hr, e⟩
  | TNode.qubit _, TNode.qubit _, e => e.elim
  | TNode.check _, TNode.check _, e => e.elim

/-- More displayed rows keep every connection. -/
theorem conn_mono {s t : CodeState} (h : ∀ r ∈ s.rows, r ∈ t.rows) {a b : TNode}
    (hc : Conn s a b) : Conn t a b := by
  induction hc with
  | refl => exact Conn.refl _
  | step _ he ih => exact Conn.step ih (incident_mono h he)

theorem conn_skip {s t : CodeState} (h : Eval Command.skip s t) {a b : TNode} :
    Conn t a b ↔ Conn s a b := by
  cases h; exact Iff.rfl

/-- `C-ADD-CHECK` keeps every connection of the parent. -/
theorem conn_add {s t : CodeState} {σ : Sector} {S : List Nat}
    (h : Eval (Command.addStab σ S) s t) {a b : TNode} (hc : Conn s a b) : Conn t a b := by
  cases h with
  | add _ _ _ _ _ ht _ =>
    subst ht
    exact conn_mono (fun r hr => List.mem_append_left _ hr) hc

/-- `C-ADD-CHECK` joins the new check to every qubit of its support. With
    `conn_add`, any two nodes connected before are connected after, so
    `κ' ≤ κ` (§4.22). -/
theorem conn_add_new {s t : CodeState} {σ : Sector} {S : List Nat}
    (h : Eval (Command.addStab σ S) s t) {q : Nat} (hq : q ∈ S) :
    Conn t (TNode.check (canonicalMint s.used)) (TNode.qubit q) := by
  cases h with
  | add _ _ _ _ _ ht _ =>
    subst ht
    exact Conn.step (Conn.refl _)
      ⟨⟨canonicalMint s.used, σ, S⟩, List.mem_append_right _ (List.mem_singleton_self _), rfl, hq⟩

/-- `C-DELETE-CHECK` creates no connection: every path of the child is a path
    of the parent, so a deletion can only split components (§4.22). -/
theorem conn_of_delete {s t : CodeState} {r : Nat} (h : Eval (Command.delete r) s t)
    {a b : TNode} (hc : Conn t a b) : Conn s a b := by
  cases h with
  | delete _ _ ht =>
    subst ht
    exact conn_mono (fun x hx => (List.mem_filter.mp hx).1) hc

/-- The global `E-LOCAL-HADAMARD` keeps every row's identifier and support,
    so the Tanner graph and its connections are unchanged. -/
theorem conn_hadamard_iff (s : CodeState) (T : List Nat) {a b : TNode} :
    Conn (hadamardState s T) a b ↔ Conn s a b := by
    unfold hadamardState
    split
    · exact Iff.rfl
    · have fwd : ∀ r ∈ (swapState s).rows, ∃ r' ∈ s.rows, r'.id = r.id ∧ r'.support = r.support :=
        fun r hr => by
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
          exact ⟨r', hr', by cases r'; rfl, by cases r'; rfl⟩
      have bwd : ∀ r ∈ s.rows, ∃ r' ∈ (swapState s).rows, r'.id = r.id ∧ r'.support = r.support :=
        fun r hr => ⟨swapRow r, List.mem_map.mpr ⟨r, hr, rfl⟩, by cases r; rfl, by cases r; rfl⟩
      have transfer : ∀ {u v : CodeState},
          (∀ r ∈ u.rows, ∃ r' ∈ v.rows, r'.id = r.id ∧ r'.support = r.support) →
          ∀ {a b : TNode}, Conn u a b → Conn v a b := by
        intro u v hm a b hc
        induction hc with
        | refl => exact Conn.refl _
        | @step b c _ he ih =>
          refine Conn.step ih ?_
          match b, c, he with
          | TNode.qubit _, TNode.check _, ⟨r, hr, hi, hs⟩ =>
            obtain ⟨r', hr', e1, e2⟩ := hm r hr
            exact ⟨r', hr', e1.trans hi, e2 ▸ hs⟩
          | TNode.check _, TNode.qubit _, ⟨r, hr, hi, hs⟩ =>
            obtain ⟨r', hr', e1, e2⟩ := hm r hr
            exact ⟨r', hr', e1.trans hi, e2 ▸ hs⟩
      exact ⟨transfer fwd, transfer bwd⟩

/-! ### `C-DIRECT-SUM` separates its factors -/

/-- A node of the Tanner graph of `s`: a qubit of `Q`, or the identifier of a
    displayed row. -/
def NodeOf (s : CodeState) : TNode → Prop
  | TNode.qubit q => q ∈ s.Q
  | TNode.check i => ∃ r ∈ s.rows, r.id = i

/-- The two clauses of well-formedness the separation reads: supports lie in
    the namespace, and displayed identifiers are used. -/
def Placed (s : CodeState) : Prop :=
  (∀ r ∈ s.rows, ∀ q ∈ r.support, q ∈ s.Q) ∧ (∀ r ∈ s.rows, r.id ∈ s.used)

theorem placed_of_wf {s : CodeState} (h : EncodingWellFormed s) : Placed s := by
  obtain ⟨_, _, hU, hS, _⟩ := h
  refine ⟨fun r hr q hq => ?_, fun r hr => ?_⟩
  · have h1 := (List.all_eq_true.mp hS) r hr
    exact List.contains_iff_mem.mp ((List.all_eq_true.mp h1) q hq)
  · have h1 := (List.all_eq_true.mp hU) r.id (List.mem_map.mpr ⟨r, hr, rfl⟩)
    exact List.contains_iff_mem.mp h1

/-- In a direct sum of placed factors with disjoint namespaces and disjoint
    `used` sets, a path from a node of the first factor stays in the first
    factor. -/
theorem directSum_conn_left {a b : CodeState} (ha : Placed a) (hb : Placed b)
    (hQ : DisjointList a.Q b.Q) (hU : DisjointList a.used b.used) {x y : TNode}
    (hc : Conn (directSumState a b) x y) (hx : NodeOf a x) : NodeOf a y := by
  induction hc with
  | refl => exact hx
  | @step v w _ he ih =>
    have hv := ih
    match v, w, he, hv with
    | TNode.qubit q, TNode.check i, ⟨r, hr, hi, hq⟩, hv =>
      rcases List.mem_append.mp hr with hr | hr
      · exact ⟨r, hr, hi⟩
      · exact absurd (hb.1 r hr q hq) (hQ q hv)
    | TNode.check i, TNode.qubit q, ⟨r, hr, hi, hq⟩, ⟨r₀, hr₀, hi₀⟩ =>
      rcases List.mem_append.mp hr with hr | hr
      · exact ha.1 r hr q hq
      · have h1 := ha.2 r₀ hr₀
        have h2 := hb.2 r hr
        rw [hi₀, ← hi] at h1
        exact absurd h2 (hU _ h1)

/-- `C-DIRECT-SUM` (§4.22): no path joins a node of the first factor to a node
    of the second, so the child's Tanner graph is disconnected whenever both
    factors have a node (`κ' ≥ 2`). -/
theorem directSum_not_conn {a b : CodeState} (ha : EncodingWellFormed a)
    (hb : EncodingWellFormed b) (hQ : DisjointList a.Q b.Q) (hU : DisjointList a.used b.used)
    {x y : TNode} (hx : NodeOf a x) (hy : NodeOf b y) : ¬ Conn (directSumState a b) x y := by
  intro hc
  have pa := placed_of_wf ha
  have pb := placed_of_wf hb
  have hya := directSum_conn_left pa pb hQ hU hc hx
  match y, hya, hy with
  | TNode.qubit q, h1, h2 => exact hQ q h1 h2
  | TNode.check _, ⟨r, hr, hi⟩, ⟨r', hr', hi'⟩ =>
    have h1 := pa.2 r hr
    have h2 := pb.2 r' hr'
    rw [hi, ← hi'] at h1
    exact hU _ h1 h2

theorem evalExpr_directSum_not_conn {e1 e2 : StateExpr} {s : CodeState}
    (h : EvalExpr (StateExpr.directSum e1 e2) s) :
    ∃ a b, EvalExpr e1 a ∧ EvalExpr e2 b ∧ s = directSumState a b ∧
      (EncodingWellFormed a → EncodingWellFormed b →
        ∀ {x y : TNode}, NodeOf a x → NodeOf b y → ¬ Conn s x y) := by
  cases h with
  | directSum hQ hU h1 h2 =>
    exact ⟨_, _, h1, h2, rfl, fun ha hb _ _ hx hy => directSum_not_conn ha hb hQ hU hx hy⟩

end CodeCalculus.Locality
