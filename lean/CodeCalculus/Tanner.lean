import CodeCalculus.Locality

/-!
# The Tanner component count `κ`

`spec/JUDGMENT_LAYER.md` §7.4 states the Tanner-connectivity rows on `κ(C)`,
the number of connected components of the combined X+Z Tanner graph `Γ(C)` of
the displayed rows (`OBL-TANNER-CONNECTIVITY-TRANSPORT`,
`spec/OPERATIONAL_SEMANTICS.md` §4.22). `CodeCalculus/Locality.lean` states
those rows on the path relation `Conn`. This module defines the count itself,
without `Classical.choice`, and proves its rows.

## Shape

* `tannerNodes s`: the node list, one qubit node per entry of `Q` and one
  check node per displayed row, in display order.
* `reachB rows k a b`: bounded reachability, `true` when a path of at most `k`
  edges joins `a` to `b`. It is a `Bool` computed by recursion on `k`, so it is
  decidable with no choice. `reachB_sound`: it implies `Conn`.
  `reachB_full_iff`: for a placed state (supports inside `Q`) and a node `a`,
  at fuel `(tannerNodes s).length` it is *equivalent* to `Conn s a b`. The proof
  is a stabilisation argument: the reachable sets grow until they stop, and
  they can grow at most `|nodes|` times.
* `leaders R pre l`: the number of entries of `l` with no earlier entry (of
  `pre` or of `l`) related to it by `R`. For an equivalence relation this is
  the number of classes met by `l`.
* `components s = leaders (reachB s.rows N) [] (tannerNodes s)` with
  `N = (tannerNodes s).length`. `components_eq_conn` restates it through any
  relation that agrees with `Conn` on the nodes, so `κ` is the number of
  connected components of the Tanner graph.

## Rows (§4.22, §7.4)

* `C-SKIP`: `components_skip`, unchanged.
* `C-ADD-CHECK`: `components_add_le`, `κ' ≤ κ`. The new check is joined to a
  qubit of its support, which is non-empty because the added vector is
  outside the span (`addStab_support_ne_nil`).
* `C-DELETE-CHECK`: `components_delete_ge`, `κ ≤ κ'` on a well-formed parent.
  The deleted check has a non-empty support inside `Q`, because a displayed
  generator with an empty support would be the zero vector and so not
  independent (`delete_support_ne_nil`).
* `C-DIRECT-SUM`: `components_directSum`, the exact count `κ = κ_A + κ_B` on
  well-formed factors with disjoint namespaces and disjoint `used` sets
  (`leaders_split` splits the leaders along the factor, and
  `directSum_conn_left_iff`/`directSum_conn_right_iff` restrict the sum's
  connections to each factor); `components_directSum_ge_two`, `2 ≤ κ` when
  each factor also has a node.
* global `E-LOCAL-HADAMARD`: `components_hadamard`, unchanged (the sector swap
  keeps identifiers and supports).

The `P-RELABEL` cell `κ' = κ` of `spec/JUDGMENT_LAYER.md` §2n and the
`E-SPLIT` cell `κ' ≥ 2` are in `TannerMoves.lean`.

No `sorry`; the module depends only on `propext` and `Quot.sound`.
-/

namespace CodeCalculus.Locality

open CodeCalculus

/-! ## Nodes and bounded reachability -/

/-- The nodes of the Tanner graph of `s`: a qubit node per entry of `Q`, then
    a check node per displayed row. -/
def tannerNodes (s : CodeState) : List TNode :=
  s.Q.map TNode.qubit ++ s.rows.map (fun r => TNode.check r.id)

/-- One edge step: `b` has a neighbour at which `f` holds. -/
def stepB (rows : List Row) (f : TNode → Bool) : TNode → Bool
  | TNode.qubit q => rows.any (fun r => r.support.contains q && f (TNode.check r.id))
  | TNode.check i => rows.any (fun r => decide (r.id = i) && r.support.any (fun q => f (TNode.qubit q)))

/-- Bounded reachability: a path of at most `k` edges joins `a` to `b`. -/
def reachB (rows : List Row) : Nat → TNode → TNode → Bool
  | 0, a, b => decide (a = b)
  | k + 1, a, b => reachB rows k a b || stepB rows (reachB rows k a) b

theorem stepB_sound {rows : List Row} {f : TNode → Bool} {b : TNode}
    (h : stepB rows f b = true) : ∃ c, f c = true ∧ Incident rows c b := by
  match b, h with
  | TNode.qubit q, h =>
    obtain ⟨r, hr, h2⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at h2
    exact ⟨TNode.check r.id, h2.2, r, hr, rfl, List.contains_iff_mem.mp h2.1⟩
  | TNode.check i, h =>
    obtain ⟨r, hr, h2⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨q, hq, hf⟩ := List.any_eq_true.mp h2.2
    exact ⟨TNode.qubit q, hf, r, hr, h2.1, hq⟩

theorem stepB_complete {rows : List Row} {f : TNode → Bool} {b c : TNode}
    (hf : f c = true) (he : Incident rows c b) : stepB rows f b = true := by
  match c, b, he with
  | TNode.check _, TNode.qubit q, ⟨r, hr, hi, hq⟩ =>
    subst hi
    exact List.any_eq_true.mpr ⟨r, hr, by
      simp only [Bool.and_eq_true]; exact ⟨List.contains_iff_mem.mpr hq, hf⟩⟩
  | TNode.qubit q, TNode.check i, ⟨r, hr, hi, hq⟩ =>
    exact List.any_eq_true.mpr ⟨r, hr, by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hi, List.any_eq_true.mpr ⟨q, hq, hf⟩⟩⟩

theorem stepB_mono {rows rows' : List Row} {f g : TNode → Bool}
    (hr : ∀ r ∈ rows, r ∈ rows') (hfg : ∀ x, f x = true → g x = true) {b : TNode}
    (h : stepB rows f b = true) : stepB rows' g b = true := by
  obtain ⟨c, hc, he⟩ := stepB_sound h
  exact stepB_complete (hfg c hc) (incident_mono hr he)

theorem reachB_refl (rows : List Row) : ∀ (k : Nat) (a : TNode), reachB rows k a a = true
  | 0, _ => by simp [reachB]
  | k + 1, a => by simp only [reachB, reachB_refl rows k a, Bool.true_or]

theorem reachB_succ {rows : List Row} {k : Nat} {a b : TNode}
    (h : reachB rows k a b = true) : reachB rows (k + 1) a b = true := by
  simp only [reachB, h, Bool.true_or]

theorem reachB_mono_fuel {rows : List Row} {k k' : Nat} (hk : k ≤ k') {a b : TNode}
    (h : reachB rows k a b = true) : reachB rows k' a b = true := by
  induction hk with
  | refl => exact h
  | step _ ih => exact reachB_succ ih

/-- More rows and more fuel keep every bounded connection. -/
theorem reachB_mono {rows rows' : List Row} (hr : ∀ r ∈ rows, r ∈ rows') :
    ∀ {k k' : Nat}, k ≤ k' → ∀ {a b : TNode}, reachB rows k a b = true →
      reachB rows' k' a b = true := by
  intro k
  induction k with
  | zero =>
    intro k' _ a b h
    have e : a = b := by simpa [reachB] using h
    subst e; exact reachB_refl _ _ _
  | succ k ih =>
    intro k' hk a b h
    obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    simp only [reachB, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl (ih (by omega) h)
    · exact Or.inr (stepB_mono hr (fun x hx => ih (by omega) hx) h)

/-- Bounded reachability is a connection. -/
theorem reachB_sound {s : CodeState} : ∀ {k : Nat} {a b : TNode},
    reachB s.rows k a b = true → Conn s a b := by
  intro k
  induction k with
  | zero =>
    intro a b h
    have e : a = b := by simpa [reachB] using h
    subst e; exact Conn.refl _
  | succ k ih =>
    intro a b h
    simp only [reachB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · obtain ⟨c, hc, he⟩ := stepB_sound h
      exact Conn.step (ih hc) he

/-- Every connection is a bounded connection for some fuel. -/
theorem reachB_of_conn {s : CodeState} {a b : TNode} (h : Conn s a b) :
    ∃ k, reachB s.rows k a b = true := by
  induction h with
  | refl => exact ⟨0, reachB_refl _ _ _⟩
  | step _ he ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    simp only [reachB, Bool.or_eq_true]
    exact Or.inr (stepB_complete hk he)

/-! ### Symmetry and transitivity of `Conn` -/

theorem incident_symm {rows : List Row} : ∀ {a b : TNode}, Incident rows a b → Incident rows b a
  | TNode.qubit _, TNode.check _, h => h
  | TNode.check _, TNode.qubit _, h => h
  | TNode.qubit _, TNode.qubit _, h => h.elim
  | TNode.check _, TNode.check _, h => h.elim

theorem conn_trans {s : CodeState} {a b c : TNode} (h1 : Conn s a b) (h2 : Conn s b c) :
    Conn s a c := by
  induction h2 with
  | refl => exact h1
  | step _ he ih => exact Conn.step ih he

theorem conn_symm {s : CodeState} {a b : TNode} (h : Conn s a b) : Conn s b a := by
  induction h with
  | refl => exact Conn.refl _
  | step _ he ih => exact conn_trans (Conn.step (Conn.refl _) (incident_symm he)) ih

/-! ### Stabilisation: full fuel is full connectivity -/

theorem length_filter_mono {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl _
  | x :: xs => by
    have ih := length_filter_mono h xs
    cases hp : p x <;> cases hq : q x <;> simp [List.filter_cons, hp, hq] <;> try omega
    exact absurd (h x hp) (by simp [hq])

/-- Equal filter lengths under a pointwise implication make the two filters
    agree on the list. -/
theorem filter_eq_of_length {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).length = (l.filter q).length →
      ∀ x ∈ l, q x = true → p x = true
  | [], _, x, hx, _ => absurd hx List.not_mem_nil
  | y :: ys, hlen, x, hx, hqx => by
    have hm := length_filter_mono h ys
    cases hp : p y <;> cases hq : q y
    · simp [List.filter_cons, hp, hq] at hlen
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hq] at hqx; exact absurd hqx (by simp)
      · exact filter_eq_of_length h ys hlen x hx hqx
    · simp [List.filter_cons, hp, hq] at hlen; omega
    · exact absurd (h y hp) (by simp [hq])
    · simp [List.filter_cons, hp, hq] at hlen
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · exact filter_eq_of_length h ys hlen x hx hqx

theorem any_congr' {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.any p = l.any q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.any_cons, h x (List.mem_cons_self ..),
      any_congr' (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- A step from a placed state reads its argument only at nodes. -/
theorem stepB_congr {s : CodeState} (hp : Placed s) {f g : TNode → Bool}
    (hfg : ∀ x ∈ tannerNodes s, f x = g x) (b : TNode) :
    stepB s.rows f b = stepB s.rows g b := by
  have hc : ∀ r ∈ s.rows, TNode.check r.id ∈ tannerNodes s := fun r hr =>
    List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have hq : ∀ r ∈ s.rows, ∀ q ∈ r.support, TNode.qubit q ∈ tannerNodes s := fun r hr q hq =>
    List.mem_append_left _ (List.mem_map.mpr ⟨q, hp.1 r hr q hq, rfl⟩)
  match b with
  | TNode.qubit q =>
    simp only [stepB]
    exact any_congr' fun r hr => by rw [hfg _ (hc r hr)]
  | TNode.check i =>
    simp only [stepB]
    exact any_congr' fun r hr => by
      rw [any_congr' (fun q hq' => hfg _ (hq r hr q hq'))]

/-- Once a reachable set stops growing at the nodes, it never grows again. -/
theorem reachB_stable {s : CodeState} (hp : Placed s) {a : TNode} {k : Nat}
    (hst : ∀ x ∈ tannerNodes s, reachB s.rows (k + 1) a x = true → reachB s.rows k a x = true) :
    ∀ m, ∀ b, reachB s.rows (k + 1 + m) a b = reachB s.rows (k + 1) a b := by
  have hagree : ∀ x ∈ tannerNodes s, reachB s.rows (k + 1) a x = reachB s.rows k a x :=
    fun x hx => by
      cases h : reachB s.rows k a x
      · cases h' : reachB s.rows (k + 1) a x
        · rfl
        · rw [hst x hx h'] at h; exact absurd h (by simp)
      · exact reachB_succ h
  intro m
  induction m with
  | zero => intro b; rfl
  | succ m ih =>
    intro b
    have e1 : reachB s.rows (k + 1 + (m + 1)) a b =
        (reachB s.rows (k + 1 + m) a b || stepB s.rows (reachB s.rows (k + 1 + m) a) b) := rfl
    rw [e1, ih b]
    have e2 : stepB s.rows (reachB s.rows (k + 1 + m) a) b = stepB s.rows (reachB s.rows k a) b := by
      rw [stepB_congr hp (fun x hx => by rw [ih x, hagree x hx]) b]
    rw [e2]
    cases h : stepB s.rows (reachB s.rows k a) b
    · simp
    · have : reachB s.rows (k + 1) a b = true := by simp only [reachB, h, Bool.or_true]
      rw [this]; rfl

/-- The count of nodes reached at fuel `k`. -/
def reachCount (s : CodeState) (a : TNode) (k : Nat) : Nat :=
  ((tannerNodes s).filter (reachB s.rows k a)).length

/-- Without stabilisation the count grows by one per step. -/
theorem reachCount_grows {s : CodeState} {a : TNode} (ha : a ∈ tannerNodes s) :
    ∀ k, (∀ j < k, reachCount s a j ≠ reachCount s a (j + 1)) → k + 1 ≤ reachCount s a k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [reachCount]
    have : a ∈ (tannerNodes s).filter (reachB s.rows 0 a) :=
      List.mem_filter.mpr ⟨ha, reachB_refl _ _ _⟩
    exact List.length_pos_of_mem this
  | succ k ih =>
    intro h
    have e1 := ih (fun j hj => h j (by omega))
    have e2 : reachCount s a k ≤ reachCount s a (k + 1) :=
      length_filter_mono (fun _ hx => reachB_succ hx) _
    have e3 := h k (by omega)
    omega

/-- **Full fuel is full connectivity.** For a placed state and a node `a`, a
    connection from `a` is reached within `|nodes|` steps. -/
theorem reachB_full_of_conn {s : CodeState} (hp : Placed s) {a b : TNode}
    (ha : a ∈ tannerNodes s) (h : Conn s a b) :
    reachB s.rows (tannerNodes s).length a b = true := by
  let N := (tannerNodes s).length
  obtain ⟨m, hm⟩ := reachB_of_conn h
  -- some step below `N` does not grow
  have hex : ∃ j < N, reachCount s a j = reachCount s a (j + 1) := by
    -- constructive search over `j < N`
    have hdec : ∀ n, (∃ j < n, reachCount s a j = reachCount s a (j + 1)) ∨
        (∀ j < n, reachCount s a j ≠ reachCount s a (j + 1)) := by
      intro n
      induction n with
      | zero => exact Or.inr (fun j hj => absurd hj (Nat.not_lt_zero _))
      | succ n ih =>
        rcases ih with ⟨j, hj, e⟩ | hall
        · exact Or.inl ⟨j, by omega, e⟩
        · cases Nat.decEq (reachCount s a n) (reachCount s a (n + 1)) with
          | isTrue e => exact Or.inl ⟨n, by omega, e⟩
          | isFalse e =>
            exact Or.inr fun j hj => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
              · exact hall j hj
              · exact e
    rcases hdec N with hex | hall
    · exact hex
    · have e1 := reachCount_grows ha N hall
      have e2 : reachCount s a N ≤ N := List.length_filter_le _ _
      omega
  obtain ⟨j, hj, he⟩ := hex
  have hst : ∀ x ∈ tannerNodes s, reachB s.rows (j + 1) a x = true → reachB s.rows j a x = true :=
    filter_eq_of_length (fun _ hx => reachB_succ hx) _ he
  have hstab := reachB_stable hp hst
  rcases Nat.lt_or_ge N m with hmN | hmN
  · obtain ⟨d, rfl⟩ : ∃ d, m = j + 1 + d := ⟨m - (j + 1), by omega⟩
    rw [hstab] at hm
    exact reachB_mono_fuel (by omega) hm
  · exact reachB_mono_fuel hmN hm

/-- For a placed state, full-fuel reachability from a node is `Conn`. -/
theorem reachB_full_iff {s : CodeState} (hp : Placed s) {a b : TNode}
    (ha : a ∈ tannerNodes s) :
    reachB s.rows (tannerNodes s).length a b = true ↔ Conn s a b :=
  ⟨reachB_sound, reachB_full_of_conn hp ha⟩

/-! ## Leaders and the component count -/

/-- The number of entries of `l` with no earlier entry (of `pre`, or of `l`
    before it) related to it by `R`. -/
def leaders (R : TNode → TNode → Bool) : List TNode → List TNode → Nat
  | _, [] => 0
  | pre, x :: xs => (if pre.any (fun y => R y x) then 0 else 1) + leaders R (x :: pre) xs

/-- `κ`: the number of connected components of the combined X+Z Tanner graph
    of the display. A node counts when no earlier node is connected to it, so
    each component is counted once, at its first node (`components_eq_conn`). -/
def components (s : CodeState) : Nat :=
  leaders (reachB s.rows (tannerNodes s).length) [] (tannerNodes s)

theorem ind_le {A B : Bool} (h : A = true → B = true) :
    (if B then 0 else 1) ≤ (if A then 0 else 1) := by
  cases A <;> cases B <;> simp_all

theorem leaders_append (R : TNode → TNode → Bool) : ∀ (pre l1 l2 : List TNode),
    leaders R pre (l1 ++ l2) = leaders R pre l1 + leaders R (l1.reverse ++ pre) l2
  | pre, [], l2 => by simp [leaders]
  | pre, x :: xs, l2 => by
    have ih := leaders_append R (x :: pre) xs l2
    simp only [List.cons_append, leaders, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.nil_append] at ih ⊢
    omega

/-- `leaders` reads `R` only from earlier nodes to later ones. -/
theorem leaders_congr {R R' : TNode → TNode → Bool} : ∀ {pre l : List TNode},
    (∀ y ∈ pre ++ l, ∀ x ∈ l, R y x = R' y x) → leaders R pre l = leaders R' pre l
  | _, [], _ => rfl
  | pre, x :: xs, h => by
    simp only [leaders]
    have e1 : pre.any (fun y => R y x) = pre.any (fun y => R' y x) :=
      any_congr' fun y hy => h y (List.mem_append_left _ hy) x (List.mem_cons_self ..)
    have e2 := leaders_congr (R := R) (R' := R') (pre := x :: pre) (l := xs) fun y hy z hz => by
      refine h y ?_ z (List.mem_cons_of_mem _ hz)
      rcases List.mem_append.mp hy with hy | hy
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_append_right _ (List.mem_cons_self ..)
        · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
    rw [e1, e2]

/-- A larger relation and a larger prefix give fewer leaders. -/
theorem leaders_anti {R R' : TNode → TNode → Bool} (hR : ∀ a b, R a b = true → R' a b = true) :
    ∀ {pre pre' l : List TNode}, (∀ y ∈ pre, y ∈ pre') → leaders R' pre' l ≤ leaders R pre l
  | _, _, [], _ => Nat.le_refl _
  | pre, pre', x :: xs, hpre => by
    simp only [leaders]
    have e1 : (if pre'.any (fun y => R' y x) then 0 else 1) ≤
        (if pre.any (fun y => R y x) then 0 else 1) := ind_le fun h => by
      obtain ⟨y, hy, hyx⟩ := List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨y, hpre y hy, hR y x hyx⟩
    have e2 := leaders_anti hR (pre := x :: pre) (pre' := x :: pre') (l := xs) fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hpre y hy)
    omega

/-- Removing nodes that already have an earlier connection (to a node of
    `base`), with a smaller relation and prefix, does not lower the count. -/
theorem leaders_filter {R R' : TNode → TNode → Bool} (p : TNode → Bool) (base : List TNode)
    (hR : ∀ a b, R' a b = true → R a b = true) :
    ∀ {pre pre' l : List TNode}, (∀ y ∈ pre', y ∈ pre) → (∀ y ∈ base, y ∈ pre) →
      (∀ x ∈ l, p x = false → ∃ y ∈ base, R y x = true) →
      leaders R pre l ≤ leaders R' pre' (l.filter p)
  | _, _, [], _, _, _ => Nat.le_refl _
  | pre, pre', x :: xs, hpre, hbase, hc => by
    have hc' : ∀ z ∈ xs, p z = false → ∃ y ∈ base, R y z = true :=
      fun z hz => hc z (List.mem_cons_of_mem _ hz)
    cases hp : p x
    · rw [List.filter_cons_of_neg (by simp [hp])]
      simp only [leaders]
      obtain ⟨y, hy, hyx⟩ := hc x (List.mem_cons_self ..) hp
      have hany : pre.any (fun y => R y x) = true := List.any_eq_true.mpr ⟨y, hbase y hy, hyx⟩
      rw [hany]
      have e := leaders_filter p base hR (pre := x :: pre) (pre' := pre') (l := xs)
        (fun y hy => List.mem_cons_of_mem _ (hpre y hy))
        (fun y hy => List.mem_cons_of_mem _ (hbase y hy)) hc'
      simp only [ite_true]
      omega
    · rw [List.filter_cons_of_pos hp]
      simp only [leaders]
      have e1 : (if pre.any (fun y => R y x) then 0 else 1) ≤
          (if pre'.any (fun y => R' y x) then 0 else 1) := ind_le fun h => by
        obtain ⟨y, hy, hyx⟩ := List.any_eq_true.mp h
        exact List.any_eq_true.mpr ⟨y, hpre y hy, hR y x hyx⟩
      have e2 := leaders_filter p base hR (pre := x :: pre) (pre' := x :: pre') (l := xs)
        (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hpre y hy))
        (fun y hy => List.mem_cons_of_mem _ (hbase y hy)) hc'
      omega

/-- A node appended after a node connected to it is not a leader. -/
theorem leaders_snoc_le (R : TNode → TNode → Bool) (pre l : List TNode) (c : TNode)
    (h : ∃ y, (y ∈ pre ∨ y ∈ l) ∧ R y c = true) :
    leaders R pre (l ++ [c]) ≤ leaders R pre l := by
  rw [leaders_append]
  obtain ⟨y, hy, hyc⟩ := h
  have hany : (l.reverse ++ pre).any (fun y => R y c) = true := by
    refine List.any_eq_true.mpr ⟨y, ?_, hyc⟩
    rcases hy with hy | hy
    · exact List.mem_append_right _ hy
    · exact List.mem_append_left _ (List.mem_reverse.mpr hy)
  simp only [leaders, hany, ite_true]
  omega

/-- If every earlier node is an `A`-node and no `A`-node reaches a `B`-node,
    the first `B`-node is a leader. -/
theorem leaders_pos {A B : TNode → Prop} {R : TNode → TNode → Bool}
    (hrefl : ∀ x, R x x = true) (hcross : ∀ u v, A u → B v → R u v = false) :
    ∀ {pre l : List TNode}, (∀ z ∈ pre, A z) → (∀ x ∈ l, A x ∨ B x) → (∃ y ∈ l, B y) →
      1 ≤ leaders R pre l
  | _, [], _, _, ⟨_, hy, _⟩ => absurd hy List.not_mem_nil
  | pre, x :: xs, hpre, hl, ⟨y, hy, hBy⟩ => by
    simp only [leaders]
    rcases hl x (List.mem_cons_self ..) with hA | hB
    · rcases List.mem_cons.mp hy with rfl | hy
      · have := hcross y y hA hBy
        rw [hrefl] at this; exact absurd this (by simp)
      · have e := leaders_pos hrefl hcross (pre := x :: pre) (l := xs)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hA
            · exact hpre z hz)
          (fun z hz => hl z (List.mem_cons_of_mem _ hz)) ⟨y, hy, hBy⟩
        omega
    · have hany : pre.any (fun y => R y x) = false :=
        List.any_eq_false.mpr fun z hz => by rw [hcross z x (hpre z hz) hB]; simp
      simp only [hany, Bool.false_eq_true, ite_false]
      omega

/-- Two classes of nodes that never reach each other give at least two
    leaders. -/
theorem leaders_ge_two {A B : TNode → Prop} {R : TNode → TNode → Bool}
    (hrefl : ∀ x, R x x = true) (hAB : ∀ u v, A u → B v → R u v = false)
    (hBA : ∀ u v, B u → A v → R u v = false) {l : List TNode}
    (hl : ∀ x ∈ l, A x ∨ B x) (hA : ∃ x ∈ l, A x) (hB : ∃ y ∈ l, B y) :
    2 ≤ leaders R [] l := by
  match l, hl, hA, hB with
  | [], _, ⟨_, hx, _⟩, _ => exact absurd hx List.not_mem_nil
  | x :: xs, hl, ⟨a, ha, hAa⟩, ⟨b, hb, hBb⟩ =>
    simp only [leaders, List.any_nil]
    have hl' : ∀ z ∈ xs, A z ∨ B z := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    rcases hl x (List.mem_cons_self ..) with hAx | hBx
    · rcases List.mem_cons.mp hb with rfl | hb
      · have := hAB b b hAx hBb; rw [hrefl] at this; exact absurd this (by simp)
      · have e := leaders_pos hrefl hAB (pre := [x]) (l := xs)
          (fun z hz => by rw [List.mem_singleton.mp hz]; exact hAx) hl' ⟨b, hb, hBb⟩
        simp only [Bool.false_eq_true, ite_false]
        omega
    · rcases List.mem_cons.mp ha with rfl | ha
      · have := hAB a a hAa hBx; rw [hrefl] at this; exact absurd this (by simp)
      · have e := leaders_pos (A := B) (B := A) hrefl hBA (pre := [x]) (l := xs)
          (fun z hz => by rw [List.mem_singleton.mp hz]; exact hBx)
          (fun z hz => (hl' z hz).symm) ⟨a, ha, hAa⟩
        simp only [Bool.false_eq_true, ite_false]
        omega

/-- **`κ` counts components.** For a placed state, `components` is the leader
    count of any relation that agrees with `Conn` from the nodes, so a node
    counts exactly when it is the first node of its connected component. -/
theorem components_eq_conn {s : CodeState} (hp : Placed s) (R : TNode → TNode → Bool)
    (hR : ∀ a ∈ tannerNodes s, ∀ b, R a b = true ↔ Conn s a b) :
    components s = leaders R [] (tannerNodes s) := by
  unfold components
  refine leaders_congr fun y hy x _ => ?_
  have hy' : y ∈ tannerNodes s := by simpa using hy
  have e1 := reachB_full_iff hp hy' (b := x)
  have e2 := hR y hy' x
  cases h1 : reachB s.rows (tannerNodes s).length y x <;> cases h2 : R y x <;> simp_all

/-! ## The rows of §4.22 -/

/-- `C-SKIP`: `κ' = κ`. -/
theorem components_skip {s t : CodeState} (h : Eval Command.skip s t) :
    components t = components s := by
  cases h; rfl

theorem inSpanRows_replicate_false (Q : List Nat) (rows : List Row) :
    inSpanRows Q rows (List.replicate Q.length false) :=
  ⟨List.replicate rows.length false, List.length_replicate ..,
    by
      have h := combineRows_zero_coeffs Q.length (rows.map (rowVector Q))
      rw [List.length_map] at h
      exact h⟩

theorem rowVector_nil (Q : List Nat) (id : Nat) (σ : Sector) :
    rowVector Q ⟨id, σ, []⟩ = List.replicate Q.length false := by
  unfold rowVector
  induction Q with
  | nil => rfl
  | cons q qs ih => simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]; rfl

/-- An added row has a non-empty support: the zero vector is in every span. -/
theorem addStab_support_ne_nil {s t : CodeState} {σ : Sector} {S : List Nat}
    (h : Eval (Command.addStab σ S) s t) : S ≠ [] := by
  cases h with
  | add _ _ _ _ hspan _ _ =>
    intro hS
    subst hS
    rw [rowVector_nil] at hspan
    exact hspan (inSpanRows_replicate_false _ _)

/-- A deleted generator is a displayed row with a non-empty support: a row
    with an empty support is the zero vector and is not independent. -/
theorem delete_row_nonempty {s t : CodeState} {r : Nat} (h : Eval (Command.delete r) s t) :
    ∃ row ∈ s.rows, row.id = r ∧ row.support ≠ [] := by
  cases h with
  | delete _ hind _ =>
    unfold IndependentGenerator at hind
    cases hf : rowById s r with
    | none => rw [hf] at hind; exact hind.elim
    | some row =>
      rw [hf] at hind
      have hmem : row ∈ s.rows := List.mem_of_find?_eq_some hf
      have hid : row.id = r := by
        have := List.find?_some hf
        simpa using this
      refine ⟨row, hmem, hid, fun hS => ?_⟩
      apply hind
      have e : row = ⟨row.id, row.sector, []⟩ := by cases row; simp_all
      rw [e, rowVector_nil]
      exact inSpanRows_replicate_false _ _

/-- `C-ADD-CHECK` (§4.22): `κ' ≤ κ`. The new check joins a qubit of its
    support, and every old connection survives. -/
theorem components_add_le {s t : CodeState} {σ : Sector} {S : List Nat}
    (h : Eval (Command.addStab σ S) s t) : components t ≤ components s := by
  have hne := addStab_support_ne_nil h
  cases h with
  | add hsub _ _ _ _ ht _ =>
    subst ht
    let c := TNode.check (canonicalMint s.used)
    have hnodes : tannerNodes (addState s σ S) = tannerNodes s ++ [c] := by
      simp only [tannerNodes, addState, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc]
      rfl
    have hlen : (tannerNodes (addState s σ S)).length = (tannerNodes s).length + 1 := by
      rw [hnodes, List.length_append]; rfl
    obtain ⟨q, hq⟩ : ∃ q, q ∈ S := by
      cases S with
      | nil => exact absurd rfl hne
      | cons q _ => exact ⟨q, List.mem_cons_self ..⟩
    have hrows : ∀ r ∈ s.rows, r ∈ (addState s σ S).rows := fun r hr => List.mem_append_left _ hr
    have hreach : reachB (addState s σ S).rows (tannerNodes (addState s σ S)).length
        (TNode.qubit q) c = true := by
      rw [hlen]
      simp only [reachB, Bool.or_eq_true]
      refine Or.inr (stepB_complete (reachB_refl _ _ _) ?_)
      exact ⟨⟨canonicalMint s.used, σ, S⟩, List.mem_append_right _ (List.mem_singleton_self _),
        rfl, hq⟩
    have hmono : ∀ a b, reachB s.rows (tannerNodes s).length a b = true →
        reachB (addState s σ S).rows (tannerNodes (addState s σ S)).length a b = true :=
      fun a b hab => reachB_mono hrows (by rw [hlen]; exact Nat.le_succ _) hab
    have hqn : TNode.qubit q ∈ tannerNodes s :=
      List.mem_append_left _ (List.mem_map.mpr ⟨q, hsub q hq, rfl⟩)
    unfold components
    generalize reachB (addState s σ S).rows (tannerNodes (addState s σ S)).length = Rt
      at hreach hmono ⊢
    generalize reachB s.rows (tannerNodes s).length = Rs at hmono ⊢
    rw [hnodes]
    exact Nat.le_trans (leaders_snoc_le Rt [] _ c ⟨_, Or.inr hqn, hreach⟩)
      (leaders_anti hmono (fun y hy => hy))

/-- `C-DELETE-CHECK` (§4.22): `κ ≤ κ'` on a well-formed parent. Every path of
    the child is a path of the parent, and the deleted check is joined to a
    qubit of its non-empty support, so it was never the first node of its
    component. -/
theorem components_delete_ge {s t : CodeState} {r : Nat} (hwf : EncodingWellFormed s)
    (h : Eval (Command.delete r) s t) : components s ≤ components t := by
  obtain ⟨row, hrow, hid, hne⟩ := delete_row_nonempty h
  have hpl := placed_of_wf hwf
  cases h with
  | delete _ _ ht =>
    subst ht
    let p : TNode → Bool := fun n => match n with
      | TNode.qubit _ => true
      | TNode.check i => decide (i ≠ r)
    let Qn := s.Q.map TNode.qubit
    let Cn := s.rows.map (fun r => TNode.check r.id)
    have hQn : Qn.filter p = Qn := by
      simp only [Qn]
      induction s.Q with
      | nil => rfl
      | cons q qs ih => simp only [List.map_cons, List.filter_cons, p, ite_true, ih]
    have hCn : (deleteState s r).rows.map (fun r => TNode.check r.id) = Cn.filter p := by
      simp only [Cn, deleteState, List.filter_map]
      rfl
    have hnodes_t : tannerNodes (deleteState s r) = Qn ++ Cn.filter p := by
      simp only [tannerNodes, hCn]; rfl
    have hnodes_s : tannerNodes s = Qn ++ Cn := rfl
    have hlen : (tannerNodes (deleteState s r)).length ≤ (tannerNodes s).length := by
      rw [hnodes_t, hnodes_s, List.length_append, List.length_append]
      exact Nat.add_le_add_left (List.length_filter_le _ _) _
    have hrows : ∀ x ∈ (deleteState s r).rows, x ∈ s.rows := fun x hx => (List.mem_filter.mp hx).1
    have hR : ∀ a b, reachB (deleteState s r).rows (tannerNodes (deleteState s r)).length a b = true →
        reachB s.rows (tannerNodes s).length a b = true :=
      fun a b hab => reachB_mono hrows hlen hab
    obtain ⟨q, hq⟩ : ∃ q, q ∈ row.support := by
      cases hs : row.support with
      | nil => exact absurd hs hne
      | cons q _ => exact ⟨q, List.mem_cons_self ..⟩
    have hqQ : q ∈ s.Q := hpl.1 row hrow q hq
    have hreach : reachB s.rows (tannerNodes s).length (TNode.qubit q) (TNode.check r) = true := by
      have hpos : 0 < (tannerNodes s).length :=
        List.length_pos_of_mem (List.mem_append_left _ (List.mem_map.mpr ⟨q, hqQ, rfl⟩))
      obtain ⟨k, hk⟩ : ∃ k, (tannerNodes s).length = k + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hk]
      simp only [reachB, Bool.or_eq_true]
      refine Or.inr (stepB_complete (reachB_refl _ _ _) ?_)
      exact ⟨row, hrow, hid, hq⟩
    unfold components
    generalize reachB (deleteState s r).rows (tannerNodes (deleteState s r)).length = Rt at hR ⊢
    generalize reachB s.rows (tannerNodes s).length = Rs at hR hreach ⊢
    rw [hnodes_t, hnodes_s, leaders_append, leaders_append]
    refine Nat.add_le_add (leaders_anti hR (fun y hy => hy)) ?_
    refine leaders_filter p Qn.reverse hR (fun y hy => hy) (fun y hy => by simpa using hy) ?_
    intro x hx hpx
    obtain ⟨r', _, rfl⟩ := List.mem_map.mp hx
    have hr' : r'.id = r := by simpa [p] using hpx
    refine ⟨TNode.qubit q, List.mem_reverse.mpr (List.mem_map.mpr ⟨q, hqQ, rfl⟩), ?_⟩
    rw [hr']
    exact hreach

theorem nodeOf_of_mem_directSum {a b : CodeState} {x : TNode}
    (hx : x ∈ tannerNodes (directSumState a b)) : NodeOf a x ∨ NodeOf b x := by
  simp only [tannerNodes, directSumState, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨q, hq, rfl⟩ | ⟨r, hr, rfl⟩
  · rcases hq with hq | hq
    · exact Or.inl hq
    · exact Or.inr hq
  · rcases hr with hr | hr
    · exact Or.inl ⟨r, hr, rfl⟩
    · exact Or.inr ⟨r, hr, rfl⟩

theorem mem_directSum_of_nodeOf_left {a b : CodeState} {x : TNode} (hx : NodeOf a x) :
    x ∈ tannerNodes (directSumState a b) := by
  match x, hx with
  | TNode.qubit q, hq =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨q, List.mem_append_left _ hq, rfl⟩)
  | TNode.check _, ⟨r, hr, rfl⟩ =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨r, List.mem_append_left _ hr, rfl⟩)

theorem mem_directSum_of_nodeOf_right {a b : CodeState} {x : TNode} (hx : NodeOf b x) :
    x ∈ tannerNodes (directSumState a b) := by
  match x, hx with
  | TNode.qubit q, hq =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨q, List.mem_append_right _ hq, rfl⟩)
  | TNode.check _, ⟨r, hr, rfl⟩ =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨r, List.mem_append_right _ hr, rfl⟩)

/-- `C-DIRECT-SUM` (§4.22): `κ ≥ 2` when both well-formed factors have a node.
    No path joins the factors, so the first node of each factor is the first
    node of its component. -/
theorem components_directSum_ge_two {a b : CodeState} (ha : EncodingWellFormed a)
    (hb : EncodingWellFormed b) (hQ : DisjointList a.Q b.Q) (hU : DisjointList a.used b.used)
    (hna : ∃ x, NodeOf a x) (hnb : ∃ y, NodeOf b y) :
    2 ≤ components (directSumState a b) := by
  unfold components
  have hcross : ∀ u v, NodeOf a u → NodeOf b v →
      reachB (directSumState a b).rows (tannerNodes (directSumState a b)).length u v = false :=
    fun u v hu hv => by
      cases h : reachB (directSumState a b).rows (tannerNodes (directSumState a b)).length u v
      · rfl
      · exact absurd (reachB_sound h) (directSum_not_conn ha hb hQ hU hu hv)
  obtain ⟨x, hx⟩ := hna
  obtain ⟨y, hy⟩ := hnb
  exact leaders_ge_two (A := NodeOf a) (B := NodeOf b) (reachB_refl _ _) hcross
    (fun u v hu hv => by
      cases h : reachB (directSumState a b).rows (tannerNodes (directSumState a b)).length u v
      · rfl
      · exact absurd (conn_symm (reachB_sound h)) (directSum_not_conn ha hb hQ hU hv hu))
    (fun _ hz => nodeOf_of_mem_directSum hz)
    ⟨x, mem_directSum_of_nodeOf_left hx, hx⟩ ⟨y, mem_directSum_of_nodeOf_right hy, hy⟩

/-! ### The exact direct-sum count -/

/-- An `any` over a list equals the `any` over the entries kept by `p`, when
    every dropped entry fails `f`. -/
theorem any_eq_any_filter {α : Type} (p f : α → Bool) :
    ∀ {l : List α}, (∀ y ∈ l, p y = false → f y = false) → l.any f = (l.filter p).any f
  | [], _ => rfl
  | y :: ys, h => by
    have ih := any_eq_any_filter p f (l := ys) (fun z hz => h z (List.mem_cons_of_mem _ hz))
    cases hp : p y
    · rw [List.filter_cons_of_neg (by simp [hp]), List.any_cons, h y (List.mem_cons_self ..) hp,
        Bool.false_or, ih]
    · rw [List.filter_cons_of_pos hp, List.any_cons, List.any_cons, ih]

/-- A filter that rejects every entry is empty (stated here without the core
    lemma, which depends on `Classical.choice`). -/
theorem filter_eq_nil_of {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, ¬ p x = true) → l.filter p = []
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.filter_cons_of_neg (h x (List.mem_cons_self ..))]
    exact filter_eq_nil_of fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- **Leaders split along a separating predicate.** If `R` never relates an
    earlier node to a later one on the other side of `p`, the leaders of `l`
    are the leaders of its `p`-part plus the leaders of the rest. -/
theorem leaders_split (R : TNode → TNode → Bool) (p : TNode → Bool) :
    ∀ {pre l : List TNode}, (∀ y ∈ pre ++ l, ∀ x ∈ l, p y ≠ p x → R y x = false) →
      leaders R pre l =
        leaders R (pre.filter p) (l.filter p) +
          leaders R (pre.filter (fun n => !p n)) (l.filter (fun n => !p n))
  | _, [], _ => rfl
  | pre, x :: xs, h => by
    have ih := leaders_split R p (pre := x :: pre) (l := xs) fun y hy z hz => by
      refine h y ?_ z (List.mem_cons_of_mem _ hz)
      rcases List.mem_append.mp hy with hy | hy
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_append_right _ (List.mem_cons_self ..)
        · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
    have hx : ∀ y ∈ pre, p y ≠ p x → R y x = false :=
      fun y hy => h y (List.mem_append_left _ hy) x (List.mem_cons_self ..)
    cases hp : p x
    · have hany : pre.any (fun y => R y x) =
          (pre.filter (fun n => !p n)).any (fun y => R y x) :=
        any_eq_any_filter _ _ fun y hy hpy => hx y hy (by simp at hpy; rw [hpy, hp]; simp)
      rw [List.filter_cons_of_neg (by simp [hp]), List.filter_cons_of_pos (by simp [hp])]
      rw [List.filter_cons_of_neg (by simp [hp]), List.filter_cons_of_pos (by simp [hp])] at ih
      simp only [leaders]
      rw [hany, ih]
      omega
    · have hany : pre.any (fun y => R y x) = (pre.filter p).any (fun y => R y x) :=
        any_eq_any_filter _ _ fun y hy hpy => hx y hy (by rw [hpy, hp]; simp)
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hp])]
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hp])] at ih
      simp only [leaders]
      rw [hany, ih]
      omega

/-- A path that starts at a `P`-node and whose every edge from a `P`-node is
    an edge of `t` leading to a `P`-node is a path of `t`. -/
theorem conn_restrict {s t : CodeState} (P : TNode → Prop)
    (hstep : ∀ v w, P v → Incident s.rows v w → P w ∧ Incident t.rows v w) {x y : TNode}
    (hc : Conn s x y) (hx : P x) : Conn t x y ∧ P y := by
  induction hc with
  | refl => exact ⟨Conn.refl _, hx⟩
  | step _ he ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := hstep _ _ h2 he
    exact ⟨Conn.step h1 h4, h3⟩

/-- In a direct sum of placed factors with disjoint namespaces and disjoint
    `used` sets, a connection from a node of the first factor is a connection
    of the first factor. -/
theorem directSum_conn_left_iff {a b : CodeState} (ha : Placed a) (hb : Placed b)
    (hQ : DisjointList a.Q b.Q) (hU : DisjointList a.used b.used) {x y : TNode}
    (hx : NodeOf a x) : Conn (directSumState a b) x y ↔ Conn a x y := by
  refine ⟨fun hc => (conn_restrict (NodeOf a) ?_ hc hx).1,
    conn_mono (fun r hr => List.mem_append_left _ hr)⟩
  intro v w hv he
  match v, w, he, hv with
  | TNode.qubit q, TNode.check i, ⟨r, hr, hi, hq⟩, hv =>
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨⟨r, hr, hi⟩, ⟨r, hr, hi, hq⟩⟩
    · exact absurd (hb.1 r hr q hq) (hQ q hv)
  | TNode.check i, TNode.qubit q, ⟨r, hr, hi, hq⟩, ⟨r₀, hr₀, hi₀⟩ =>
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨ha.1 r hr q hq, ⟨r, hr, hi, hq⟩⟩
    · have h1 := ha.2 r₀ hr₀
      have h2 := hb.2 r hr
      rw [hi₀, ← hi] at h1
      exact absurd h2 (hU _ h1)

/-- The same for the second factor. -/
theorem directSum_conn_right_iff {a b : CodeState} (ha : Placed a) (hb : Placed b)
    (hQ : DisjointList a.Q b.Q) (hU : DisjointList a.used b.used) {x y : TNode}
    (hx : NodeOf b x) : Conn (directSumState a b) x y ↔ Conn b x y := by
  refine ⟨fun hc => (conn_restrict (NodeOf b) ?_ hc hx).1,
    conn_mono (fun r hr => List.mem_append_right _ hr)⟩
  intro v w hv he
  match v, w, he, hv with
  | TNode.qubit q, TNode.check i, ⟨r, hr, hi, hq⟩, hv =>
    rcases List.mem_append.mp hr with hr | hr
    · exact absurd hv (hQ q (ha.1 r hr q hq))
    · exact ⟨⟨r, hr, hi⟩, ⟨r, hr, hi, hq⟩⟩
  | TNode.check i, TNode.qubit q, ⟨r, hr, hi, hq⟩, ⟨r₀, hr₀, hi₀⟩ =>
    rcases List.mem_append.mp hr with hr | hr
    · have h1 := ha.2 r hr
      have h2 := hb.2 r₀ hr₀
      rw [hi₀, ← hi] at h2
      exact absurd h2 (hU _ h1)
    · exact ⟨hb.1 r hr q hq, ⟨r, hr, hi, hq⟩⟩

theorem placed_directSum {a b : CodeState} (ha : Placed a) (hb : Placed b) :
    Placed (directSumState a b) := by
  refine ⟨fun r hr q hq => ?_, fun r hr => ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (ha.1 r hr q hq)
    · exact List.mem_append_right _ (hb.1 r hr q hq)
  · rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (ha.2 r hr)
    · exact List.mem_append_right _ (hb.2 r hr)

theorem nodeOf_of_mem_tannerNodes {s : CodeState} {x : TNode} (hx : x ∈ tannerNodes s) :
    NodeOf s x := by
  simp only [tannerNodes, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨q, hq, rfl⟩ | ⟨r, hr, rfl⟩
  · exact hq
  · exact ⟨r, hr, rfl⟩

/-- Membership in the first factor, as a `Bool`. -/
def inLeft (a : CodeState) : TNode → Bool
  | TNode.qubit q => a.Q.contains q
  | TNode.check i => a.rows.any (fun r => decide (r.id = i))

theorem inLeft_iff (a : CodeState) : ∀ x, inLeft a x = true ↔ NodeOf a x
  | TNode.qubit q => by simp only [inLeft, NodeOf, List.contains_iff_mem]
  | TNode.check i => by
    simp only [inLeft, NodeOf, List.any_eq_true, decide_eq_true_eq]

/-- **`C-DIRECT-SUM` (§4.22): `κ = κ_A + κ_B`.** On well-formed factors with
    disjoint namespaces and disjoint `used` sets, the component count of the
    direct sum is the sum of the factors' counts. The Tanner nodes of the sum
    split into those of `a` and those of `b` (`inLeft`), no path crosses the
    split (`directSum_not_conn`), so the leaders split (`leaders_split`); on
    each side the connections of the sum are those of the factor
    (`directSum_conn_left_iff`, `directSum_conn_right_iff`). -/
theorem components_directSum {a b : CodeState} (ha : EncodingWellFormed a)
    (hb : EncodingWellFormed b) (hQ : DisjointList a.Q b.Q) (hU : DisjointList a.used b.used) :
    components (directSumState a b) = components a + components b := by
  have pa := placed_of_wf ha
  have pb := placed_of_wf hb
  have pab := placed_directSum pa pb
  let s := directSumState a b
  let R := reachB s.rows (tannerNodes s).length
  have hRs : ∀ y ∈ tannerNodes s, ∀ x, R y x = true ↔ Conn s y x :=
    fun y hy x => reachB_full_iff pab hy
  -- the node list of the sum splits into the two factors' node lists
  have hnotA_b : ∀ x, NodeOf b x → inLeft a x = false := fun x hx => by
    cases h : inLeft a x
    · rfl
    · have hxa := (inLeft_iff a x).mp h
      match x, hxa, hx with
      | TNode.qubit q, h1, h2 => exact absurd h2 (hQ q h1)
      | TNode.check _, ⟨r, hr, hi⟩, ⟨r', hr', hi'⟩ =>
        have h1 := pa.2 r hr
        have h2 := pb.2 r' hr'
        rw [hi, ← hi'] at h1
        exact absurd h2 (hU _ h1)
  have hfa : (tannerNodes s).filter (inLeft a) = tannerNodes a := by
    simp only [s, tannerNodes, directSumState, List.map_append, List.filter_append]
    rw [List.filter_eq_self.mpr (fun x hx => (inLeft_iff a x).mpr
          (nodeOf_of_mem_tannerNodes (List.mem_append_left _ hx))),
      filter_eq_nil_of (fun x hx => by
          rw [hnotA_b x (nodeOf_of_mem_tannerNodes (List.mem_append_left _ hx))]; simp),
      List.filter_eq_self.mpr (fun x hx => (inLeft_iff a x).mpr
          (nodeOf_of_mem_tannerNodes (s := a) (List.mem_append_right _ hx))),
      filter_eq_nil_of (fun x hx => by
          rw [hnotA_b x (nodeOf_of_mem_tannerNodes (s := b) (List.mem_append_right _ hx))]; simp)]
    simp
  have hfb : (tannerNodes s).filter (fun n => !inLeft a n) = tannerNodes b := by
    simp only [s, tannerNodes, directSumState, List.map_append, List.filter_append]
    rw [filter_eq_nil_of (fun x hx => by
          rw [(inLeft_iff a x).mpr (nodeOf_of_mem_tannerNodes (List.mem_append_left _ hx))]; simp),
      List.filter_eq_self.mpr (fun x hx => by
          rw [hnotA_b x (nodeOf_of_mem_tannerNodes (List.mem_append_left _ hx))]; rfl),
      filter_eq_nil_of (fun x hx => by
          rw [(inLeft_iff a x).mpr
            (nodeOf_of_mem_tannerNodes (s := a) (List.mem_append_right _ hx))]; simp),
      List.filter_eq_self.mpr (fun x hx => by
          rw [hnotA_b x (nodeOf_of_mem_tannerNodes (s := b) (List.mem_append_right _ hx))]; rfl)]
    simp
  have hsplit := leaders_split R (inLeft a) (pre := []) (l := tannerNodes s)
    (fun y hy x hx hne => by
      have hy' : y ∈ tannerNodes s := by simpa using hy
      cases h : R y x
      · rfl
      · have hc := (hRs y hy' x).mp h
        rcases nodeOf_of_mem_directSum hy' with hya | hyb
        · rcases nodeOf_of_mem_directSum hx with hxa | hxb
          · exact absurd (((inLeft_iff a y).mpr hya).trans ((inLeft_iff a x).mpr hxa).symm) hne
          · exact absurd hc (directSum_not_conn ha hb hQ hU hya hxb)
        · rcases nodeOf_of_mem_directSum hx with hxa | hxb
          · exact absurd (conn_symm hc) (directSum_not_conn ha hb hQ hU hxa hyb)
          · exact absurd ((hnotA_b y hyb).trans (hnotA_b x hxb).symm) hne)
  have ea : components a = leaders R [] (tannerNodes a) :=
    components_eq_conn pa R fun y hy x => by
      have hy' := nodeOf_of_mem_tannerNodes hy
      exact (hRs y (mem_directSum_of_nodeOf_left hy') x).trans
        (directSum_conn_left_iff pa pb hQ hU hy')
  have eb : components b = leaders R [] (tannerNodes b) :=
    components_eq_conn pb R fun y hy x => by
      have hy' := nodeOf_of_mem_tannerNodes hy
      exact (hRs y (mem_directSum_of_nodeOf_right hy') x).trans
        (directSum_conn_right_iff pa pb hQ hU hy')
  show leaders R [] (tannerNodes s) = _
  rw [hsplit, ea, eb, hfa, hfb]
  rfl

/-- Bounded reachability reads only identifiers and supports, which the sector
    swap keeps. -/
theorem reachB_swap (rows : List Row) :
    ∀ (k : Nat) (a b : TNode), reachB (rows.map swapRow) k a b = reachB rows k a b
  | 0, _, _ => rfl
  | k + 1, a, b => by
    have ih := reachB_swap rows k a
    have hf : reachB (rows.map swapRow) k a = reachB rows k a := funext ih
    simp only [reachB, hf, ih b]
    congr 1
    match b with
    | TNode.qubit q => simp only [stepB, List.any_map]; rfl
    | TNode.check i => simp only [stepB, List.any_map]; rfl

/-- The global `E-LOCAL-HADAMARD` (`T = Q` or `T = []`) keeps `κ`. -/
theorem components_hadamard (s : CodeState) (T : List Nat) :
    components (hadamardState s T) = components s := by
  unfold hadamardState
  split
  · rfl
  · have hn : tannerNodes (swapState s) = tannerNodes s := by
      simp only [tannerNodes, swapState, List.map_map]; rfl
    unfold components
    rw [hn]
    show leaders (reachB (s.rows.map swapRow) _) _ _ = _
    rw [show reachB (s.rows.map swapRow) (tannerNodes s).length = reachB s.rows (tannerNodes s).length from
      funext fun a => funext fun b => reachB_swap s.rows _ a b]

end CodeCalculus.Locality
