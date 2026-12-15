import CodeCalculus.KernelEquivMerge

namespace CodeCalculus

/-!
# Theorem 8, Reduction 2: a bounded namespace

`spec/OPERATIONAL_SEMANTICS.md` §4.73 (Theorem 8) and §4.78.

Let every addition of both atom lists touch only qubits below `QA`. The
qubits of the input at or above `QA` are read by no support premise and by no
commutation premise; they matter only through the span premise and the
invariants I1 and I2. A combination of rows is checked qubit by qubit, and at
a qubit `q ≥ QA` it reads only the *pattern* of `q`: the identifiers of the
input rows whose support contains `q` (`pat`). Minted rows never touch such a
qubit.

* **Layout.** The patterns of the high qubits are folded into a layout
  (`layOf`): each nonempty pattern is kept once if it occurs an odd number of
  times and twice if it occurs an even number of times. The layout has the
  same nonempty patterns as the input (`mem_expand_layOf`), the same parity
  of every pattern-predicate that vanishes on the empty pattern
  (`xorl_expand_layOf`), and at most `2 · 2ⁿ` entries for `n` input rows
  (`length_compE_le`).
* **Compression** (`compState`). The high qubits are replaced by the qubits
  `QA, QA + 1, …`, one per layout entry, and each input row is rewritten so
  that it contains `QA + k` exactly when its identifier is in the `k`-th
  layout entry.
* **Reduction 2** (`reduction2`). The compressed state is well-formed, its
  namespace lies in `[0, QA + 2 · 2ⁿ)`, and the two runs on it pass exactly
  the premises they pass on the input, with results related row by row, so a
  disagreement survives.
-/

/-! ## Generic list facts -/

theorem length_le_of_nodup_subset' {α : Type} [DecidableEq α] {L l : List α}
    (hL : L.Nodup) (hl : l.Nodup) (hsub : ∀ v ∈ l, v ∈ L) : l.length ≤ L.length := by
  induction l generalizing L with
  | nil => exact Nat.zero_le _
  | cons a l' ih =>
      rcases List.nodup_cons.mp hl with ⟨ha, hl'⟩
      have haL : a ∈ L := hsub a List.mem_cons_self
      have hsub' : ∀ v ∈ l', v ∈ L.filter (fun x => x ≠ a) := by
        intro v hv
        rw [List.mem_filter]
        refine ⟨hsub v (List.mem_cons_of_mem _ hv), ?_⟩
        exact decide_eq_true (fun hva => ha (hva ▸ hv))
      have hih := ih (L := L.filter (fun x => x ≠ a)) (hL.sublist List.filter_sublist) hl' hsub'
      rw [length_filter_ne_of_nodup_mem hL haL] at hih
      rw [List.length_cons]
      have hLpos : 0 < L.length := List.length_pos_of_mem haL
      omega

theorem nodup_append_gen {α : Type} {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hd : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons a l ih =>
    have h1' := List.nodup_cons.mp h1
    refine List.nodup_cons.mpr ⟨fun ha => ?_, ih h1'.2 (fun x hx => hd x (List.mem_cons_of_mem _ hx))⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact h1'.1 ha
    · exact hd a List.mem_cons_self ha

theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
      have h' := List.nodup_cons.mp h
      refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_inj hf h'.2⟩
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      exact h'.1 (hf b a he ▸ hb)

/-- All sublists obtained by keeping or dropping each element. -/
def subl {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => (subl l).flatMap (fun f => [f, a :: f])

theorem length_subl {α : Type} : ∀ l : List α, (subl l).length = 2 ^ l.length
  | [] => rfl
  | a :: l => by
      show ((subl l).flatMap (fun f => [f, a :: f])).length = 2 ^ (l.length + 1)
      have h : ∀ L : List (List α), (L.flatMap (fun f => [f, a :: f])).length = 2 * L.length := by
        intro L
        induction L with
        | nil => rfl
        | cons x xs ih =>
          rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
          show 2 + 2 * xs.length = 2 * (xs.length + 1)
          omega
      rw [h, length_subl l, Nat.pow_succ, Nat.mul_comm]

theorem filter_map_mem_subl {α : Type} (g : Row → α) (p : Row → Bool) :
    ∀ R : List Row, (R.filter p).map g ∈ subl (R.map g)
  | [] => List.mem_singleton_self _
  | ρ :: R => by
      refine List.mem_flatMap.mpr ⟨(R.filter p).map g, filter_map_mem_subl g p R, ?_⟩
      cases hp : p ρ with
      | true =>
        rw [List.filter_cons_of_pos hp, List.map_cons]
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
      | false =>
        rw [List.filter_cons_of_neg (by rw [hp]; exact Bool.false_ne_true)]
        exact List.mem_cons_self

/-- `[0, n)` built from the front. -/
def rng : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: (rng n).map (· + 1)

theorem mem_rng : ∀ {n k : Nat}, k ∈ rng n ↔ k < n
  | 0, k => ⟨(fun h => nomatch h), (fun h => absurd h (Nat.not_lt_zero k))⟩
  | n + 1, k => by
      show k ∈ 0 :: (rng n).map (· + 1) ↔ k < n + 1
      rw [List.mem_cons, List.mem_map]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact Nat.succ_pos n
        · exact Nat.succ_lt_succ (mem_rng.mp hj)
      · intro hk
        cases k with
        | zero => exact Or.inl rfl
        | succ j => exact Or.inr ⟨j, mem_rng.mpr (Nat.lt_of_succ_lt_succ hk), rfl⟩

theorem nodup_rng : ∀ n : Nat, (rng n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
      refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_map_inj (fun a b h => Nat.succ.inj h) (nodup_rng n)⟩
      obtain ⟨j, _, hj⟩ := List.mem_map.mp h
      exact Nat.succ_ne_zero j hj

/-! ## Parity of a list of Booleans -/

/-- The parity of a list of Booleans. -/
def xorl : List Bool → Bool
  | [] => false
  | b :: l => b != xorl l

theorem xorl_append : ∀ (a b : List Bool), xorl (a ++ b) = (xorl a != xorl b)
  | [], b => by show xorl b = (false != xorl b); cases xorl b <;> rfl
  | x :: a, b => by
      show (x != xorl (a ++ b)) = ((x != xorl a) != xorl b)
      rw [xorl_append a b]
      cases x <;> cases xorl a <;> cases xorl b <;> rfl

theorem cnt_mod_two_xorl {α : Type} (f : α → Bool) : ∀ l : List α,
    (l.filter f).length % 2 = (xorl (l.map f)).toNat
  | [] => rfl
  | a :: l => by
      have ih := cnt_mod_two_xorl f l
      show _ = (f a != xorl (l.map f)).toNat
      cases h : f a with
      | true =>
        rw [List.filter_cons_of_pos h, List.length_cons]
        cases hx : xorl (l.map f) with
        | false =>
          rw [hx] at ih
          change (List.filter f l).length % 2 = 0 at ih
          change ((List.filter f l).length + 1) % 2 = 1
          omega
        | true =>
          rw [hx] at ih
          change (List.filter f l).length % 2 = 1 at ih
          change ((List.filter f l).length + 1) % 2 = 0
          omega
      | false =>
        rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true)]
        rw [ih]
        cases xorl (l.map f) <;> rfl

/-! ## The layout of patterns -/

abbrev Pat := List Nat

/-- Flip the multiplicity bit of the first entry with key `P`. -/
def toggleKey (P : Pat) : List (Pat × Bool) → List (Pat × Bool)
  | [] => []
  | e :: T => if e.1 = P then (e.1, !e.2) :: T else e :: toggleKey P T

/-- Add one occurrence of a pattern to the layout. -/
def layStep (T : List (Pat × Bool)) (P : Pat) : List (Pat × Bool) :=
  if P = [] then T else if P ∈ T.map Prod.fst then toggleKey P T else T ++ [(P, false)]

def layOf (ps : List Pat) : List (Pat × Bool) := ps.foldl layStep []

/-- The layout written out: a key with bit `false` once, with bit `true` twice. -/
def expand (T : List (Pat × Bool)) : List Pat :=
  T.flatMap (fun e => if e.2 then [e.1, e.1] else [e.1])

theorem expand_cons (e : Pat × Bool) (T : List (Pat × Bool)) :
    expand (e :: T) = (if e.2 then [e.1, e.1] else [e.1]) ++ expand T := rfl

theorem expand_append (T T' : List (Pat × Bool)) : expand (T ++ T') = expand T ++ expand T' := by
  unfold expand
  rw [List.flatMap_append]

theorem mem_expand {T : List (Pat × Bool)} {P : Pat} : P ∈ expand T ↔ P ∈ T.map Prod.fst := by
  induction T with
  | nil => exact Iff.rfl
  | cons e T ih =>
    rw [expand_cons, List.mem_append, ih, List.map_cons, List.mem_cons]
    cases e.2 with
    | true =>
      show P ∈ [e.1, e.1] ∨ _ ↔ _
      rw [List.mem_cons, List.mem_singleton]
      exact ⟨(fun h => h.elim (fun h => Or.inl (h.elim id id)) Or.inr),
        (fun h => h.elim (fun h => Or.inl (Or.inl h)) Or.inr)⟩
    | false =>
      show P ∈ [e.1] ∨ _ ↔ _
      rw [List.mem_singleton]

theorem length_expand_le : ∀ T : List (Pat × Bool), (expand T).length ≤ 2 * T.length
  | [] => Nat.le_refl _
  | e :: T => by
      rw [expand_cons, List.length_append, List.length_cons]
      have := length_expand_le T
      cases e.2
      · show 1 + _ ≤ _; omega
      · show 2 + _ ≤ _; omega

theorem keys_toggleKey (P : Pat) : ∀ T : List (Pat × Bool),
    (toggleKey P T).map Prod.fst = T.map Prod.fst
  | [] => rfl
  | e :: T => by
      unfold toggleKey
      by_cases h : e.1 = P
      · rw [if_pos h]; rfl
      · rw [if_neg h, List.map_cons, List.map_cons, keys_toggleKey P T]

theorem xorl_expand_toggle (f : Pat → Bool) (P : Pat) : ∀ T : List (Pat × Bool),
    P ∈ T.map Prod.fst →
      xorl ((expand (toggleKey P T)).map f) = (xorl ((expand T).map f) != f P)
  | [], h => nomatch h
  | e :: T, h => by
      unfold toggleKey
      by_cases he : e.1 = P
      · rw [if_pos he, expand_cons, expand_cons, List.map_append, List.map_append,
          xorl_append, xorl_append]
        rw [← he]
        cases e.2
        · show ((f e.1 != (f e.1 != false)) != xorl ((expand T).map f)) =
            ((((f e.1 != false)) != xorl ((expand T).map f)) != f e.1)
          cases f e.1 <;> cases xorl ((expand T).map f) <;> rfl
        · show ((f e.1 != false) != xorl ((expand T).map f)) =
            ((((f e.1 != (f e.1 != false))) != xorl ((expand T).map f)) != f e.1)
          cases f e.1 <;> cases xorl ((expand T).map f) <;> rfl
      · rw [if_neg he, expand_cons, expand_cons, List.map_append, List.map_append,
          xorl_append, xorl_append,
          xorl_expand_toggle f P T (by
            rcases List.mem_cons.mp (show P ∈ e.1 :: T.map Prod.fst from h) with h' | h'
            · exact absurd h'.symm he
            · exact h')]
        cases xorl ((if e.2 then [e.1, e.1] else [e.1]).map f) <;>
          cases xorl ((expand T).map f) <;> cases f P <;> rfl

theorem layStep_keys (T : List (Pat × Bool)) (P P' : Pat) :
    P' ∈ (layStep T P).map Prod.fst ↔ P' ∈ T.map Prod.fst ∨ (P' = P ∧ P ≠ []) := by
  unfold layStep
  by_cases h0 : P = []
  · rw [if_pos h0]
    exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h0 h'.2)⟩
  · rw [if_neg h0]
    by_cases hm : P ∈ T.map Prod.fst
    · rw [if_pos hm, keys_toggleKey]
      exact ⟨Or.inl, fun h => h.elim id (fun h' => h'.1 ▸ hm)⟩
    · rw [if_neg hm, List.map_append, List.mem_append]
      show P' ∈ T.map Prod.fst ∨ P' ∈ [P] ↔ _
      rw [List.mem_singleton]
      exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr ⟨h', h0⟩),
        fun h => h.elim Or.inl (fun h' => Or.inr h'.1)⟩

theorem layStep_nodup (T : List (Pat × Bool)) (P : Pat) (h : (T.map Prod.fst).Nodup) :
    ((layStep T P).map Prod.fst).Nodup := by
  unfold layStep
  by_cases h0 : P = []
  · rw [if_pos h0]; exact h
  · rw [if_neg h0]
    by_cases hm : P ∈ T.map Prod.fst
    · rw [if_pos hm, keys_toggleKey]; exact h
    · rw [if_neg hm, List.map_append]
      refine nodup_append_gen h (List.nodup_cons.mpr ⟨(fun h => nomatch h), List.nodup_nil⟩)
        (fun x hx hx' => hm ?_)
      have : x = P := List.mem_singleton.mp hx'
      rw [← this]; exact hx

theorem layStep_xorl (f : Pat → Bool) (hf : f [] = false) (T : List (Pat × Bool)) (P : Pat) :
    xorl ((expand (layStep T P)).map f) = (xorl ((expand T).map f) != f P) := by
  unfold layStep
  by_cases h0 : P = []
  · rw [if_pos h0, h0, hf]
    cases xorl ((expand T).map f) <;> rfl
  · rw [if_neg h0]
    by_cases hm : P ∈ T.map Prod.fst
    · rw [if_pos hm, xorl_expand_toggle f P T hm]
    · rw [if_neg hm, expand_append, List.map_append, xorl_append]
      show (_ != (f P != false)) = _
      cases f P <;> rfl

theorem layFold_props (f : Pat → Bool) (hf : f [] = false) : ∀ (ps : List Pat)
    (T : List (Pat × Bool)), (T.map Prod.fst).Nodup →
    ((ps.foldl layStep T).map Prod.fst).Nodup ∧
    (∀ P', P' ∈ (ps.foldl layStep T).map Prod.fst ↔
      P' ∈ T.map Prod.fst ∨ (P' ∈ ps ∧ P' ≠ [])) ∧
    xorl ((expand (ps.foldl layStep T)).map f) = (xorl ((expand T).map f) != xorl (ps.map f))
  | [], T, h => ⟨h, fun P' => ⟨Or.inl, fun h' => h'.elim id (fun h'' => nomatch h''.1)⟩,
      by
        show xorl ((expand T).map f) = (xorl ((expand T).map f) != false)
        cases xorl ((expand T).map f) <;> rfl⟩
  | P :: ps, T, h => by
      obtain ⟨h1, h2, h3⟩ := layFold_props f hf ps (layStep T P) (layStep_nodup T P h)
      refine ⟨h1, fun P' => ?_, ?_⟩
      · show P' ∈ (ps.foldl layStep (layStep T P)).map Prod.fst ↔ _
        rw [h2, layStep_keys, List.mem_cons]
        constructor
        · rintro ((h' | ⟨rfl, hne⟩) | ⟨h', hne⟩)
          · exact Or.inl h'
          · exact Or.inr ⟨Or.inl rfl, hne⟩
          · exact Or.inr ⟨Or.inr h', hne⟩
        · rintro (h' | ⟨h' | h', hne⟩)
          · exact Or.inl (Or.inl h')
          · exact Or.inl (Or.inr ⟨h', h' ▸ hne⟩)
          · exact Or.inr ⟨h', hne⟩
      · show xorl ((expand (ps.foldl layStep (layStep T P))).map f) = _
        rw [h3, layStep_xorl f hf, List.map_cons]
        show _ = (_ != (f P != xorl (ps.map f)))
        cases xorl ((expand T).map f) <;> cases f P <;> cases xorl (ps.map f) <;> rfl

theorem mem_expand_layOf (ps : List Pat) (P : Pat) :
    P ∈ expand (layOf ps) ↔ P ∈ ps ∧ P ≠ [] := by
  rw [mem_expand]
  have := (layFold_props (fun _ => false) rfl ps [] List.nodup_nil).2.1 P
  unfold layOf
  rw [this]
  exact ⟨fun h => h.elim (fun h' => nomatch h') id, Or.inr⟩

theorem xorl_expand_layOf (f : Pat → Bool) (hf : f [] = false) (ps : List Pat) :
    xorl ((expand (layOf ps)).map f) = xorl (ps.map f) := by
  have := (layFold_props f hf ps [] List.nodup_nil).2.2
  unfold layOf
  rw [this]
  show (false != _) = _
  cases xorl (ps.map f) <;> rfl

theorem layOf_keys_nodup (ps : List Pat) : ((layOf ps).map Prod.fst).Nodup :=
  (layFold_props (fun _ => false) rfl ps [] List.nodup_nil).1

/-! ## Patterns and the compressed state -/

section Compress

variable (QA : Nat)

/-- The identifiers of the rows of `R0` whose support contains `q`. -/
def pat (R0 : List Row) (q : Nat) : Pat := (R0.filter (fun ρ => ρ.support.contains q)).map Row.id

/-- The high qubits of a namespace. -/
def highQ (Q : List Nat) : List Nat := Q.filter (fun q => QA ≤ q)

/-- The layout of the high qubits of `Q` with respect to the rows `R0`. -/
def compE (R0 : List Row) (Q : List Nat) : List Pat :=
  expand (layOf ((highQ QA Q).map (pat R0)))

/-- The compressed support of a row. -/
def newSupp (E : List Pat) (ρ : Row) : List Nat :=
  (List.range (QA + E.length)).filter (fun q =>
    if q < QA then ρ.support.contains q else (E.getD (q - QA) []).contains ρ.id)

/-- The compressed form of a row of the input; other rows are unchanged. -/
def tau (E : List Pat) (ids : List Nat) (ρ : Row) : Row :=
  if ids.contains ρ.id then ⟨ρ.id, ρ.sector, newSupp QA E ρ⟩ else ρ

/-- The compressed namespace. -/
def newQ (E : List Pat) (Q : List Nat) : List Nat :=
  Q.filter (fun q => q < QA) ++ (rng E.length).map (QA + ·)

/-- The compressed state. -/
def compState (v : CodeState) : CodeState :=
  let E := compE QA v.rows v.Q
  { Q := newQ QA E v.Q, rows := v.rows.map (tau QA E (v.rows.map Row.id)), used := v.used }

end Compress

/-! ### Membership facts -/

theorem mem_newSupp {QA : Nat} {E : List Pat} {ρ : Row} {q : Nat} :
    q ∈ newSupp QA E ρ ↔ q < QA + E.length ∧
      (if q < QA then ρ.support.contains q else (E.getD (q - QA) []).contains ρ.id) = true := by
  unfold newSupp
  rw [List.mem_filter, List.mem_range]

theorem mem_newQ {QA : Nat} {E : List Pat} {Q : List Nat} {q : Nat} :
    q ∈ newQ QA E Q ↔ (q < QA ∧ q ∈ Q) ∨ (QA ≤ q ∧ q < QA + E.length) := by
  unfold newQ
  rw [List.mem_append, List.mem_filter, List.mem_map]
  constructor
  · rintro (⟨h, hq⟩ | ⟨k, hk, rfl⟩)
    · exact Or.inl ⟨of_decide_eq_true hq, h⟩
    · exact Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (mem_rng.mp hk) _⟩
  · rintro (⟨h, hq⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨hq, decide_eq_true h⟩
    · refine Or.inr ⟨q - QA, mem_rng.mpr (by omega), by omega⟩

theorem nodup_newQ (QA : Nat) (E : List Pat) {Q : List Nat} (hQ : Q.Nodup) :
    (newQ QA E Q).Nodup := by
  unfold newQ
  refine nodup_append_gen (hQ.sublist List.filter_sublist)
    (nodup_map_inj (fun a b h => Nat.add_left_cancel h) (nodup_rng _)) (fun a ha hb => ?_)
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
  have := of_decide_eq_true (List.mem_filter.mp ha).2
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this)

theorem getD_mem_of_lt' {α : Type} {d : α} : ∀ {E : List α} {k : Nat}, k < E.length →
    E.getD k d ∈ E
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: E, k + 1, h => List.mem_cons_of_mem _ (getD_mem_of_lt' (E := E) (Nat.lt_of_succ_lt_succ h))

theorem exists_getD_of_mem {α : Type} {d P : α} : ∀ {E : List α}, P ∈ E →
    ∃ k, k < E.length ∧ E.getD k d = P
  | [], h => nomatch h
  | e :: E, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨0, Nat.succ_pos _, rfl⟩
      · obtain ⟨k, hk, he⟩ := exists_getD_of_mem (d := d) h
        exact ⟨k + 1, Nat.succ_lt_succ hk, he⟩

/-! ### Combinations read through a row predicate -/

/-- The combination of `rows` with coefficients `c`, reading each row through
    `m`. -/
def comboAtM : List Row → List Bool → (Row → Bool) → Bool
  | [], _, _ => false
  | r :: rs, true :: cs, m => (m r != comboAtM rs cs m)
  | _ :: rs, false :: cs, m => comboAtM rs cs m
  | _ :: _, [], _ => false

theorem comboAt_eq_M {q : Nat} {m : Row → Bool} : ∀ (Rs : List Row) (c : List Bool),
    (∀ ρ ∈ Rs, rowF ρ q = m ρ) → comboAt Rs c q = comboAtM Rs c m
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | ρ :: Rs, true :: cs, h => by
      show (ρ.support.contains q != comboAt Rs cs q) = (m ρ != comboAtM Rs cs m)
      rw [← h ρ List.mem_cons_self, comboAt_eq_M Rs cs (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      rfl
  | _ :: Rs, false :: cs, h => comboAt_eq_M Rs cs (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem comboAtM_congr {m m' : Row → Bool} : ∀ (Rs : List Row) (c : List Bool),
    (∀ ρ ∈ Rs, m ρ = m' ρ) → comboAtM Rs c m = comboAtM Rs c m'
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | ρ :: Rs, true :: cs, h => by
      show (m ρ != comboAtM Rs cs m) = (m' ρ != comboAtM Rs cs m')
      rw [h ρ List.mem_cons_self, comboAtM_congr Rs cs (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  | _ :: Rs, false :: cs, h => comboAtM_congr Rs cs (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem comboAtM_map (g : Row → Row) (m : Row → Bool) : ∀ (Rs : List Row) (c : List Bool),
    comboAtM (Rs.map g) c m = comboAtM Rs c (fun ρ => m (g ρ))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | ρ :: Rs, true :: cs => by
      show (m (g ρ) != comboAtM (Rs.map g) cs m) = _
      rw [comboAtM_map g m Rs cs]
      rfl
  | _ :: Rs, false :: cs => comboAtM_map g m Rs cs

theorem comboAtM_false : ∀ (Rs : List Row) (c : List Bool), comboAtM Rs c (fun _ => false) = false
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: Rs, true :: cs => by
      show (false != comboAtM Rs cs (fun _ => false)) = false
      rw [comboAtM_false Rs cs]; rfl
  | _ :: Rs, false :: cs => comboAtM_false Rs cs

theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (h.mpr rfl) Bool.noConfusion
  · exact absurd (h.mp rfl) Bool.noConfusion
  · rfl

theorem inSpanF_iff_zero {Q : List Nat} {Rs : List Row} {t : Row} :
    InSpanF Q Rs (rowF t) ↔ ∃ c, ∀ q ∈ Q, comboAt (t :: Rs) (true :: c) q = false := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun q hq => ?_⟩
    show (rowF t q != comboAt Rs c q) = false
    rw [hc q hq]
    cases rowF t q <;> rfl
  · rintro ⟨c, hc⟩
    refine ⟨c, fun q hq => ?_⟩
    have h : (rowF t q != comboAt Rs c q) = false := hc q hq
    cases h1 : rowF t q <;> cases h2 : comboAt Rs c q <;> rw [h1, h2] at h <;>
      first | rfl | exact absurd h Bool.noConfusion

/-! ### The compression, for a fixed well-formed input -/

section Sim

variable {QA : Nat} {v : CodeState}

/-- A row of a run state: a row of the input, or a minted row on low qubits
    whose identifier is not an input identifier. -/
def ValidRow (QA : Nat) (v : CodeState) (ρ : Row) : Prop :=
  ρ ∈ v.rows ∨ ((∀ q ∈ ρ.support, q < QA) ∧ ρ.id ∉ v.rows.map Row.id)

local notation "EE" => compE QA v.rows v.Q
local notation "TT" => tau QA (compE QA v.rows v.Q) (v.rows.map Row.id)

theorem tau_id (ρ : Row) : (TT ρ).id = ρ.id := by
  unfold tau
  by_cases h : (v.rows.map Row.id).contains ρ.id = true
  · rw [if_pos h]
  · rw [if_neg h]

theorem tau_sector (ρ : Row) : (TT ρ).sector = ρ.sector := by
  unfold tau
  by_cases h : (v.rows.map Row.id).contains ρ.id = true
  · rw [if_pos h]
  · rw [if_neg h]

theorem tau_of_not {ρ : Row} (h : ρ.id ∉ v.rows.map Row.id) : TT ρ = ρ := by
  unfold tau
  rw [if_neg (fun hc => h (List.contains_iff_mem.mp hc))]

theorem tau_of_mem {ρ : Row} (h : ρ ∈ v.rows) : TT ρ = ⟨ρ.id, ρ.sector, newSupp QA EE ρ⟩ := by
  unfold tau
  rw [if_pos (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨ρ, h, rfl⟩))]

theorem mem_pat {R0 : List Row} {q i : Nat} : i ∈ pat R0 q ↔ ∃ ρ ∈ R0, q ∈ ρ.support ∧ ρ.id = i := by
  unfold pat
  rw [List.mem_map]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hρ, hq⟩ := List.mem_filter.mp hρ
    exact ⟨ρ, hρ, List.contains_iff_mem.mp hq, rfl⟩
  · rintro ⟨ρ, hρ, hq, rfl⟩
    exact ⟨ρ, List.mem_filter.mpr ⟨hρ, List.contains_iff_mem.mpr hq⟩, rfl⟩

theorem mem_compE {P : Pat} : P ∈ EE ↔ (∃ q ∈ v.Q, QA ≤ q ∧ pat v.rows q = P) ∧ P ≠ [] := by
  unfold compE
  rw [mem_expand_layOf, List.mem_map]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hne⟩
    obtain ⟨hqQ, hqa⟩ := List.mem_filter.mp hq
    exact ⟨⟨q, hqQ, of_decide_eq_true hqa, rfl⟩, hne⟩
  · rintro ⟨⟨q, hqQ, hqa, rfl⟩, hne⟩
    exact ⟨⟨q, List.mem_filter.mpr ⟨hqQ, decide_eq_true hqa⟩, rfl⟩, hne⟩

theorem compE_ids {P : Pat} (hP : P ∈ EE) {i : Nat} (hi : i ∈ P) : i ∈ v.rows.map Row.id := by
  obtain ⟨⟨q, _, _, rfl⟩, _⟩ := mem_compE.mp hP
  obtain ⟨ρ, hρ, _, rfl⟩ := mem_pat.mp hi
  exact List.mem_map.mpr ⟨ρ, hρ, rfl⟩

theorem getD_nil_of_le {α : Type} {d : α} : ∀ {E : List α} {k : Nat}, E.length ≤ k → E.getD k d = d
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: E, k + 1, h => getD_nil_of_le (E := E) (Nat.le_of_succ_le_succ h)

theorem getD_compE_ids {k : Nat} {i : Nat} (hi : i ∈ (EE).getD k []) : i ∈ v.rows.map Row.id := by
  by_cases hk : k < (EE).length
  · exact compE_ids (getD_mem_of_lt' hk) hi
  · rw [getD_nil_of_le (Nat.le_of_not_lt hk)] at hi
    exact nomatch hi

theorem rowF_tau_low {ρ : Row} (hρ : ValidRow QA v ρ) {q : Nat} (hq : q < QA) :
    rowF (TT ρ) q = rowF ρ q := by
  rcases hρ with hρ | ⟨_, hid⟩
  · rw [tau_of_mem hρ]
    refine bool_eq_of_iff ?_
    show (newSupp QA EE ρ).contains q = true ↔ _
    rw [List.contains_iff_mem, mem_newSupp, if_pos hq]
    exact ⟨fun h => h.2, fun h => ⟨Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _), h⟩⟩
  · rw [tau_of_not hid]

theorem rowF_tau_high {ρ : Row} (hρ : ValidRow QA v ρ) {k : Nat} (hk : k < (EE).length) :
    rowF (TT ρ) (QA + k) = ((EE).getD k []).contains ρ.id := by
  rcases hρ with hρ | ⟨hlow, hid⟩
  · rw [tau_of_mem hρ]
    refine bool_eq_of_iff ?_
    show (newSupp QA EE ρ).contains (QA + k) = true ↔ _
    rw [List.contains_iff_mem, mem_newSupp, if_neg (Nat.not_lt_of_le (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left]
    exact ⟨fun h => h.2, fun h => ⟨Nat.add_lt_add_left hk _, h⟩⟩
  · rw [tau_of_not hid]
    refine bool_eq_of_iff ⟨fun h => ?_, fun h => ?_⟩
    · exact absurd (hlow _ (List.contains_iff_mem.mp h))
        (Nat.not_lt_of_le (Nat.le_add_right _ _))
    · exact absurd (getD_compE_ids (List.contains_iff_mem.mp h)) hid

theorem rowF_old_high (hnd : (v.rows.map Row.id).Nodup) {ρ : Row} (hρ : ValidRow QA v ρ)
    {q : Nat} (hq : QA ≤ q) : rowF ρ q = (pat v.rows q).contains ρ.id := by
  refine bool_eq_of_iff ⟨fun h => ?_, fun h => ?_⟩
  · rcases hρ with hρ | ⟨hlow, _⟩
    · exact List.contains_iff_mem.mpr (mem_pat.mpr ⟨ρ, hρ, List.contains_iff_mem.mp h, rfl⟩)
    · exact absurd (hlow q (List.contains_iff_mem.mp h)) (Nat.not_lt_of_le hq)
  · obtain ⟨ρ', hρ', hq', he⟩ := mem_pat.mp (List.contains_iff_mem.mp h)
    rcases hρ with hρ | ⟨_, hid⟩
    · rw [← eq_of_mem_of_id_eq hnd hρ' hρ he]
      exact List.contains_iff_mem.mpr hq'
    · exact absurd (he ▸ List.mem_map.mpr ⟨ρ', hρ', rfl⟩) hid

/-- The key equivalence: a combination of valid rows vanishes on the input
    namespace exactly when the same combination of their compressed forms
    vanishes on the compressed namespace. -/
theorem zero_iff_tau (hnd : (v.rows.map Row.id).Nodup) (T : List Row)
    (hT : ∀ ρ ∈ T, ValidRow QA v ρ) (c : List Bool) :
    (∀ q ∈ v.Q, comboAt T c q = false) ↔
      (∀ q ∈ newQ QA EE v.Q, comboAt (T.map TT) c q = false) := by
  let H : Pat → Bool := fun P => comboAtM T c (fun ρ => P.contains ρ.id)
  have hOld : ∀ q, QA ≤ q → comboAt T c q = H (pat v.rows q) := fun q hq =>
    comboAt_eq_M T c (fun ρ hρ => rowF_old_high hnd (hT ρ hρ) hq)
  have hNew : ∀ k, k < (EE).length → comboAt (T.map TT) c (QA + k) = H ((EE).getD k []) := by
    intro k hk
    rw [comboAt_eq_M (m := fun ρ => ((EE).getD k []).contains ρ.id) (T.map TT) c (fun x hx => by
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
      rw [rowF_tau_high (hT ρ hρ) hk, tau_id]), comboAtM_map]
    exact comboAtM_congr T c (fun ρ _ => by rw [tau_id])
  have hLow : ∀ q, q < QA → comboAt (T.map TT) c q = comboAt T c q := by
    intro q hq
    rw [comboAt_eq_M (m := fun ρ => rowF ρ q) (T.map TT) c (fun _ _ => rfl), comboAtM_map,
      comboAt_eq_M (m := fun ρ => rowF ρ q) T c (fun _ _ => rfl)]
    exact comboAtM_congr T c (fun ρ hρ => rowF_tau_low (hT ρ hρ) hq)
  constructor
  · intro h q hq
    rcases mem_newQ.mp hq with ⟨hlt, hqv⟩ | ⟨hge, hlt⟩
    · rw [hLow q hlt]; exact h q hqv
    · have hk : q - QA < (EE).length := by omega
      have hq' : q = QA + (q - QA) := by omega
      rw [hq', hNew _ hk]
      obtain ⟨⟨q0, hq0, hqa0, he⟩, _⟩ := mem_compE.mp (getD_mem_of_lt' (d := []) hk)
      rw [← he, ← hOld q0 hqa0]
      exact h q0 hq0
  · intro h q hq
    by_cases hlt : q < QA
    · rw [← hLow q hlt]
      exact h q (mem_newQ.mpr (Or.inl ⟨hlt, hq⟩))
    · have hge : QA ≤ q := Nat.le_of_not_lt hlt
      rw [hOld q hge]
      by_cases hP : pat v.rows q = []
      · show comboAtM T c (fun ρ => (pat v.rows q).contains ρ.id) = false
        rw [hP]
        exact comboAtM_false T c
      · obtain ⟨k, hk, he⟩ := exists_getD_of_mem (d := []) (mem_compE.mpr ⟨⟨q, hq, hge, rfl⟩, hP⟩)
        rw [← he, ← hNew k hk]
        exact h _ (mem_newQ.mpr (Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩))

theorem span_iff_tau (hnd : (v.rows.map Row.id).Nodup) {Rs : List Row}
    (hRs : ∀ ρ ∈ Rs, ValidRow QA v ρ) {t : Row} (ht : ValidRow QA v t) :
    InSpanF v.Q Rs (rowF t) ↔ InSpanF (newQ QA EE v.Q) (Rs.map TT) (rowF (TT t)) := by
  rw [inSpanF_iff_zero, inSpanF_iff_zero]
  have hT : ∀ ρ ∈ t :: Rs, ValidRow QA v ρ := fun ρ hρ => by
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact ht
    · exact hRs ρ hρ
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, (zero_iff_tau hnd (t :: Rs) hT (true :: c)).mp hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, (zero_iff_tau hnd (t :: Rs) hT (true :: c)).mpr hc⟩

end Sim

/-! ### Counting facts -/

theorem cnt_append (a b : List Nat) (f : Nat → Bool) : cnt (a ++ b) f = cnt a f + cnt b f := by
  unfold cnt
  rw [List.filter_append, List.length_append]

theorem cnt_split_lt (QA : Nat) (f : Nat → Bool) : ∀ l : List Nat,
    cnt l f = cnt (l.filter (fun q => q < QA)) f + cnt (highQ QA l) f
  | [] => rfl
  | q :: l => by
      have ih := cnt_split_lt QA f l
      unfold highQ at ih ⊢
      by_cases hq : q < QA
      · rw [List.filter_cons_of_pos (p := fun q => decide (q < QA)) (decide_eq_true hq),
          List.filter_cons_of_neg (p := fun q => decide (QA ≤ q))
            (fun h => Nat.not_le_of_lt hq (of_decide_eq_true h)),
          cnt_cons, cnt_cons, ih]
        omega
      · rw [List.filter_cons_of_neg (p := fun q => decide (q < QA)) (fun h => hq (of_decide_eq_true h)),
          List.filter_cons_of_pos (p := fun q => decide (QA ≤ q)) (decide_eq_true (Nat.le_of_not_lt hq)),
          cnt_cons, cnt_cons, ih]
        omega

theorem length_filter_map {α β : Type} (g : α → β) (f : β → Bool) : ∀ l : List α,
    ((l.map g).filter f).length = (l.filter (fun x => f (g x))).length
  | [] => rfl
  | a :: l => by
      rw [List.map_cons]
      cases h : f (g a) with
      | true =>
        rw [List.filter_cons_of_pos h, List.filter_cons_of_pos (p := fun x => f (g x)) h,
          List.length_cons, List.length_cons, length_filter_map g f l]
      | false =>
        rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true),
          List.filter_cons_of_neg (p := fun x => f (g x)) (by rw [h]; exact Bool.false_ne_true),
          length_filter_map g f l]

theorem cnt_rng_getD {α : Type} (d : α) (f : α → Bool) : ∀ E : List α,
    cnt (rng E.length) (fun k => f (E.getD k d)) = (E.filter f).length
  | [] => rfl
  | e :: E => by
      show cnt (0 :: (rng E.length).map (· + 1)) (fun k => f ((e :: E).getD k d)) = _
      rw [cnt_cons]
      unfold cnt
      rw [length_filter_map]
      have ih := cnt_rng_getD d f E
      unfold cnt at ih
      show (List.filter (fun x => f (E.getD x d)) (rng E.length)).length + (f e).toNat = _
      rw [ih]
      cases h : f e with
      | true => rw [List.filter_cons_of_pos h, List.length_cons]; rfl
      | false => rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true)]; rfl

theorem cnt_eq_cnt_Q {a Q : List Nat} (ha : a.Nodup) (hQ : Q.Nodup) (hsub : ∀ q ∈ a, q ∈ Q)
    (g : Nat → Bool) : cnt a g = cnt Q (fun q => a.contains q && g q) := by
  unfold cnt
  have hmem : ∀ x, x ∈ a.filter g ↔ x ∈ Q.filter (fun q => a.contains q && g q) := by
    intro x
    rw [List.mem_filter, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨fun h => ⟨hsub x h.1, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
  exact Nat.le_antisymm
    (length_le_of_nodup_subset' (hQ.sublist List.filter_sublist) (ha.sublist List.filter_sublist)
      (fun x hx => (hmem x).mp hx))
    (length_le_of_nodup_subset' (ha.sublist List.filter_sublist) (hQ.sublist List.filter_sublist)
      (fun x hx => (hmem x).mpr hx))

theorem length_filter_ne_lt' {α : Type} [DecidableEq α] {a : α} :
    ∀ {L : List α}, a ∈ L → (L.filter (fun x => x ≠ a)).length < L.length
  | [], h => nomatch h
  | b :: L, h => by
      by_cases hb : b = a
      · rw [List.filter_cons_of_neg (p := fun x => decide (x ≠ a)) (fun h' => of_decide_eq_true h' hb),
          List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · rw [List.filter_cons_of_pos (p := fun x => decide (x ≠ a)) (decide_eq_true hb),
          List.length_cons, List.length_cons]
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm hb
        · exact Nat.succ_lt_succ (length_filter_ne_lt' h')

theorem length_le_of_nodup_sub {α : Type} [DecidableEq α] {L l : List α}
    (hl : l.Nodup) (hsub : ∀ x ∈ l, x ∈ L) : l.length ≤ L.length := by
  induction l generalizing L with
  | nil => exact Nat.zero_le _
  | cons a l' ih =>
      rcases List.nodup_cons.mp hl with ⟨ha, hl'⟩
      have haL : a ∈ L := hsub a List.mem_cons_self
      have hsub' : ∀ x ∈ l', x ∈ L.filter (fun y => y ≠ a) := fun x hx =>
        List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem _ hx),
          decide_eq_true (fun hxa => ha (hxa ▸ hx))⟩
      have := ih hl' hsub'
      have := length_filter_ne_lt' haL
      rw [List.length_cons]
      omega

/-! ### The simulation -/

section Sim2

variable {QA : Nat} {v : CodeState}

local notation "EE" => compE QA v.rows v.Q
local notation "TT" => tau QA (compE QA v.rows v.Q) (v.rows.map Row.id)

/-- The run state `y` on the compressed input simulates the run state `x` on
    the input. -/
structure Rel2 (QA : Nat) (v x y : CodeState) : Prop where
  hx : x.Q = v.Q
  hy : y.Q = newQ QA (compE QA v.rows v.Q) v.Q
  hu : y.used = x.used
  hr : y.rows = x.rows.map (tau QA (compE QA v.rows v.Q) (v.rows.map Row.id))
  hv : ∀ ρ ∈ x.rows, ValidRow QA v ρ
  hids : ∀ i ∈ v.rows.map Row.id, i ∈ x.used

theorem ids_map_tau : ∀ l : List Row, (l.map TT).map Row.id = l.map Row.id
  | [] => rfl
  | ρ :: l => by
      rw [List.map_cons, List.map_cons, List.map_cons, tau_id, ids_map_tau l]

theorem filter_id_map_tau (r : Nat) : ∀ l : List Row,
    (l.map TT).filter (fun row => row.id ≠ r) = (l.filter (fun row => row.id ≠ r)).map TT
  | [] => rfl
  | ρ :: l => by
      rw [List.map_cons]
      by_cases h : ρ.id = r
      · rw [List.filter_cons_of_neg (p := fun row : Row => decide (row.id ≠ r))
            (fun h' => of_decide_eq_true h' (by rw [tau_id]; exact h)),
          List.filter_cons_of_neg (p := fun row : Row => decide (row.id ≠ r))
            (fun h' => of_decide_eq_true h' h), filter_id_map_tau r l]
      · rw [List.filter_cons_of_pos (p := fun row : Row => decide (row.id ≠ r))
            (decide_eq_true (by rw [tau_id]; exact h)),
          List.filter_cons_of_pos (p := fun row : Row => decide (row.id ≠ r)) (decide_eq_true h),
          List.map_cons, filter_id_map_tau r l]

theorem filter_sector_map_tau (σ : Sector) : ∀ l : List Row,
    (l.map TT).filter (fun row => row.sector = σ) = (l.filter (fun row => row.sector = σ)).map TT
  | [] => rfl
  | ρ :: l => by
      rw [List.map_cons]
      by_cases h : ρ.sector = σ
      · rw [List.filter_cons_of_pos (p := fun row : Row => decide (row.sector = σ))
            (decide_eq_true (by rw [tau_sector]; exact h)),
          List.filter_cons_of_pos (p := fun row : Row => decide (row.sector = σ)) (decide_eq_true h),
          List.map_cons, filter_sector_map_tau σ l]
      · rw [List.filter_cons_of_neg (p := fun row : Row => decide (row.sector = σ))
            (fun h' => h ((tau_sector (QA := QA) (v := v) ρ).symm.trans (of_decide_eq_true h'))),
          List.filter_cons_of_neg (p := fun row : Row => decide (row.sector = σ))
            (fun h' => h (of_decide_eq_true h')), filter_sector_map_tau σ l]

theorem sIS_tau {S : List Nat} (hS : ∀ q ∈ S, q < QA) {ρ : Row} (hρ : ValidRow QA v ρ) :
    supportIntersectionSize S (TT ρ).support = supportIntersectionSize S ρ.support := by
  rw [supportIntersectionSize_eq_cnt, supportIntersectionSize_eq_cnt]
  exact cnt_congr (fun q hq => rowF_tau_low hρ (hS q hq))

theorem rel2_delete {x y : CodeState} (h : Rel2 QA v x y) (r : Nat) :
    (DisplayedGenerator r x ↔ DisplayedGenerator r y) ∧
      Rel2 QA v (deleteState x r) (deleteState y r) := by
  refine ⟨?_, ⟨h.hx, h.hy, h.hu, ?_, fun ρ hρ => h.hv ρ (List.mem_filter.mp hρ).1, h.hids⟩⟩
  · rw [displayed_iff_mem_ids, displayed_iff_mem_ids, h.hr, ids_map_tau]
  · show y.rows.filter _ = (x.rows.filter _).map TT
    rw [h.hr, filter_id_map_tau]

theorem rel2_add (hnd : (v.rows.map Row.id).Nodup) {x y : CodeState} (h : Rel2 QA v x y)
    {σ : Sector} {S : List Nat} (hS : ∀ q ∈ S, q < QA) :
    (AddPremises x σ S ↔ AddPremises y σ S) ∧ Rel2 QA v (addState x σ S) (addState y σ S) := by
  have hm : canonicalMint y.used = canonicalMint x.used := by rw [h.hu]
  let t : Row := ⟨canonicalMint x.used, σ, S⟩
  have hnot : t.id ∉ v.rows.map Row.id := fun hmem =>
    canonicalMint_fresh x.used (List.contains_iff_mem.mpr (h.hids _ hmem))
  have ht : ValidRow QA v t := Or.inr ⟨hS, hnot⟩
  have htt : TT t = t := tau_of_not hnot
  have hsub : ∀ q ∈ S, (q ∈ x.Q ↔ q ∈ y.Q) := fun q hq => by
    rw [h.hx, h.hy, mem_newQ]
    exact ⟨fun h' => Or.inl ⟨hS q hq, h'⟩, fun h' => h'.elim (fun h'' => h''.2)
      (fun h'' => absurd (hS q hq) (Nat.not_lt_of_le h''.1))⟩
  have hsec : sectorRows y σ = (sectorRows x σ).map TT := by
    unfold sectorRows
    rw [h.hr, filter_sector_map_tau]
  have hspan : inSpanRows x.Q (sectorRows x σ) (rowVector x.Q ⟨canonicalMint x.used, σ, S⟩) ↔
      inSpanRows y.Q (sectorRows y σ) (rowVector y.Q ⟨canonicalMint y.used, σ, S⟩) := by
    rw [inSpanRows_iff_inSpanF, inSpanRows_iff_inSpanF, hm, hsec, h.hx, h.hy]
    show InSpanF v.Q _ (rowF t) ↔ InSpanF _ _ (rowF t)
    conv => rhs; rw [← htt]
    exact span_iff_tau hnd (fun ρ hρ => h.hv ρ (List.mem_filter.mp hρ).1) ht
  have hcomm : (∀ row ∈ x.rows, row.sector = oppositeSector σ →
      supportIntersectionSize S row.support % 2 = 0) ↔
      (∀ row ∈ y.rows, row.sector = oppositeSector σ →
      supportIntersectionSize S row.support % 2 = 0) := by
    rw [h.hr]
    constructor
    · intro hc row hrow hs
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hrow
      rw [sIS_tau hS (h.hv ρ hρ)]
      exact hc ρ hρ (by rw [← tau_sector (QA := QA) (v := v) ρ]; exact hs)
    · intro hc ρ hρ hs
      rw [← sIS_tau hS (h.hv ρ hρ)]
      exact hc _ (List.mem_map.mpr ⟨ρ, hρ, rfl⟩) (by rw [tau_sector]; exact hs)
  refine ⟨⟨fun ⟨a, b, c, d, e, f⟩ => ⟨fun q hq => (hsub q hq).mp (a q hq), b, c, hcomm.mp d,
      fun he => e (hspan.mpr he), by rw [hm]; exact f⟩,
    fun ⟨a, b, c, d, e, f⟩ => ⟨fun q hq => (hsub q hq).mpr (a q hq), b, c, hcomm.mpr d,
      fun he => e (hspan.mp he), by rw [← hm]; exact f⟩⟩, ⟨h.hx, h.hy, ?_, ?_, ?_, ?_⟩⟩
  · show y.used ++ [canonicalMint y.used] = x.used ++ [canonicalMint x.used]
    rw [hm, h.hu]
  · show y.rows ++ [⟨canonicalMint y.used, σ, S⟩] = (x.rows ++ [t]).map TT
    rw [List.map_append, List.map_cons, List.map_nil, htt, h.hr, hm]
  · intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact h.hv ρ hρ
    · rw [List.mem_singleton.mp hρ]; exact ht
  · exact fun i hi => List.mem_append_left _ (h.hids i hi)

theorem kRun_rel2 (hnd : (v.rows.map Row.id).Nodup) : ∀ (l : List KAtom) {x y : CodeState},
    Rel2 QA v x y → (∀ q ∈ kQubits l, q < QA) →
      (KRunOK x l ↔ KRunOK y l) ∧ Rel2 QA v (kRes x l) (kRes y l)
  | [], _, _, h, _ => ⟨Iff.rfl, h⟩
  | KAtom.del r :: l, x, y, h, hq => by
      obtain ⟨hd, h'⟩ := rel2_delete h r
      obtain ⟨hl, hres⟩ := kRun_rel2 hnd l h' hq
      exact ⟨⟨fun ⟨a, b⟩ => ⟨hd.mp a, hl.mp b⟩, fun ⟨a, b⟩ => ⟨hd.mpr a, hl.mpr b⟩⟩, hres⟩
  | KAtom.add σ S :: l, x, y, h, hq => by
      obtain ⟨hp, h'⟩ := rel2_add hnd h (fun q hqS => hq q (List.mem_append_left _ hqS))
      obtain ⟨hl, hres⟩ := kRun_rel2 hnd l h' (fun q hql => hq q (List.mem_append_right _ hql))
      exact ⟨⟨fun ⟨a, b⟩ => ⟨hp.mp a, hl.mp b⟩, fun ⟨a, b⟩ => ⟨hp.mpr a, hl.mpr b⟩⟩, hres⟩

theorem tau_inj (hnd : (v.rows.map Row.id).Nodup) {a b : Row} (ha : ValidRow QA v a)
    (hb : ValidRow QA v b) (h : TT a = TT b) : a = b := by
  have hid : a.id = b.id := by rw [← tau_id (QA := QA) (v := v) a, h, tau_id]
  rcases ha with ha | ⟨_, ha⟩ <;> rcases hb with hb | ⟨_, hb⟩
  · exact eq_of_mem_of_id_eq hnd ha hb hid
  · exact absurd (hid ▸ List.mem_map.mpr ⟨a, ha, rfl⟩) hb
  · exact absurd (hid ▸ List.mem_map.mpr ⟨b, hb, rfl⟩ : a.id ∈ _) ha
  · rw [tau_of_not ha, tau_of_not hb] at h
    exact h

theorem equiv_of_rel2 (hnd : (v.rows.map Row.id).Nodup) {x1 y1 x2 y2 : CodeState}
    (h1 : Rel2 QA v x1 y1) (h2 : Rel2 QA v x2 y2) (he : y1 ≡ y2) : x1 ≡ x2 := by
  refine codeStateEquiv_of_mem (fun q => by rw [h1.hx, h2.hx]) (fun ρ => ?_)
    (fun i => by
      have := codeStateEquiv_used_mem he i
      rw [h1.hu, h2.hu] at this
      exact this)
  have hr := codeStateEquiv_rows_mem he
  rw [h1.hr, h2.hr] at hr
  constructor
  · intro hρ
    obtain ⟨ρ', hρ', he'⟩ := List.mem_map.mp ((hr (TT ρ)).mp (List.mem_map.mpr ⟨ρ, hρ, rfl⟩))
    rw [← tau_inj hnd (h2.hv ρ' hρ') (h1.hv ρ hρ) he']
    exact hρ'
  · intro hρ
    obtain ⟨ρ', hρ', he'⟩ := List.mem_map.mp ((hr (TT ρ)).mpr (List.mem_map.mpr ⟨ρ, hρ, rfl⟩))
    rw [← tau_inj hnd (h1.hv ρ' hρ') (h2.hv ρ hρ) he']
    exact hρ'

theorem rel2_init (hwf : EncodingWellFormed v) : Rel2 QA v v (compState QA v) :=
  ⟨rfl, rfl, rfl, rfl, fun ρ hρ => Or.inl hρ,
    fun i hi => by
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hi
      exact ids_subset_used_of_wf hwf ρ hρ⟩

/-- Agreement transfers from the compressed input back to the input. -/
theorem kAgree_of_compState (hwf : EncodingWellFormed v) {l1 l2 : List KAtom}
    (hq : ∀ q ∈ kQubits l1 ++ kQubits l2, q < QA) (h : KAgree l1 l2 (compState QA v)) :
    KAgree l1 l2 v := by
  have r1 := kRun_rel2 hwf.2.1 l1 (rel2_init hwf) (fun q hq' => hq q (List.mem_append_left _ hq'))
  have r2 := kRun_rel2 hwf.2.1 l2 (rel2_init hwf) (fun q hq' => hq q (List.mem_append_right _ hq'))
  exact ⟨r1.1.trans (h.1.trans r2.1.symm), fun a1 a2 =>
    equiv_of_rel2 hwf.2.1 r1.2 r2.2 (h.2 (r1.1.mp a1) (r2.1.mp a2))⟩

/-! ### Well-formedness of the compressed state -/

theorem newSupp_nodup (E : List Pat) (ρ : Row) : (newSupp QA E ρ).Nodup :=
  (nodup_range_cf _).sublist List.filter_sublist

theorem newSupp_sorted (E : List Pat) (ρ : Row) : (newSupp QA E ρ).Pairwise (· ≤ ·) :=
  ((pairwise_lt_range_cf _).sublist List.filter_sublist).imp Nat.le_of_lt

theorem wf_compState (hwf : EncodingWellFormed v) : EncodingWellFormed (compState QA v) := by
  obtain ⟨hQn, hidn, hids, hsupp, hsnd, hsrt, hI1, hI2⟩ := hwf
  have hwf' : EncodingWellFormed v := ⟨hQn, hidn, hids, hsupp, hsnd, hsrt, hI1, hI2⟩
  have hrows : ∀ row ∈ (compState QA v).rows, ∃ ρ ∈ v.rows, row = TT ρ := fun row hrow => by
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hrow
    exact ⟨ρ, hρ, rfl⟩
  have hsupQ : ∀ ρ ∈ v.rows, ∀ q ∈ ρ.support, q ∈ v.Q := fun ρ hρ q hq =>
    List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp hsupp ρ hρ) q hq)
  have hsndv : ∀ ρ ∈ v.rows, ρ.support.Nodup := fun ρ hρ =>
    of_decide_eq_true (List.all_eq_true.mp hsnd ρ hρ)
  have hsuppN : ∀ ρ ∈ v.rows, ∀ q ∈ (TT ρ).support, q ∈ newQ QA EE v.Q := by
    intro ρ hρ q hq
    rw [tau_of_mem hρ] at hq
    obtain ⟨hlt, hif⟩ := mem_newSupp.mp hq
    rw [mem_newQ]
    by_cases h : q < QA
    · rw [if_pos h] at hif
      exact Or.inl ⟨h, hsupQ ρ hρ q (List.contains_iff_mem.mp hif)⟩
    · exact Or.inr ⟨Nat.le_of_not_lt h, hlt⟩
  refine ⟨nodup_newQ QA _ hQn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((v.rows.map TT).map Row.id).Nodup
    rw [ids_map_tau]; exact hidn
  · show ((v.rows.map TT).map Row.id).all (fun id => v.used.contains id)
    rw [ids_map_tau]; exact hids
  · refine List.all_eq_true.mpr (fun row hrow => ?_)
    obtain ⟨ρ, hρ, rfl⟩ := hrows row hrow
    exact List.all_eq_true.mpr (fun q hq => List.contains_iff_mem.mpr (hsuppN ρ hρ q hq))
  · refine List.all_eq_true.mpr (fun row hrow => ?_)
    obtain ⟨ρ, hρ, rfl⟩ := hrows row hrow
    rw [tau_of_mem hρ]
    exact decide_eq_true (newSupp_nodup _ _)
  · refine List.all_eq_true.mpr (fun row hrow => ?_)
    obtain ⟨ρ, hρ, rfl⟩ := hrows row hrow
    rw [tau_of_mem hρ]
    exact decide_eq_true (newSupp_sorted _ _)
  · -- I1: the parity of each overlap is unchanged
    intro rX rZ hX hZ hsX hsZ
    obtain ⟨a, ha, rfl⟩ := hrows rX hX
    obtain ⟨b, hb, rfl⟩ := hrows rZ hZ
    have hold := hI1 a b ha hb (by rw [← tau_sector (QA := QA) (v := v) a]; exact hsX)
      (by rw [← tau_sector (QA := QA) (v := v) b]; exact hsZ)
    have hna : (TT a).support.Nodup := by rw [tau_of_mem ha]; exact newSupp_nodup _ _
    rw [supportIntersectionSize_eq_cnt, cnt_eq_cnt_Q hna (nodup_newQ QA _ hQn) (hsuppN a ha)]
    rw [supportIntersectionSize_eq_cnt, cnt_eq_cnt_Q (hsndv a ha) hQn (hsupQ a ha)] at hold
    let f : Pat → Bool := fun P => P.contains a.id && P.contains b.id
    have hva : ValidRow QA v a := Or.inl ha
    have hvb : ValidRow QA v b := Or.inl hb
    -- the new count, split into low and high qubits
    have hnew : cnt (newQ QA EE v.Q) (fun q => (TT a).support.contains q && (TT b).support.contains q) =
        cnt (v.Q.filter (fun q => q < QA)) (fun q => a.support.contains q && b.support.contains q) +
        ((EE).filter f).length := by
      unfold newQ
      rw [cnt_append]
      congr 1
      · exact cnt_congr (fun q hq => by
          have hlt := of_decide_eq_true (List.mem_filter.mp hq).2
          show (rowF (TT a) q && rowF (TT b) q) = (rowF a q && rowF b q)
          rw [rowF_tau_low hva hlt, rowF_tau_low hvb hlt])
      · unfold cnt
        rw [length_filter_map]
        have := cnt_rng_getD [] f (EE)
        unfold cnt at this
        rw [← this]
        congr 1
        refine List.filter_congr (fun k hk => ?_)
        have hk' := mem_rng.mp hk
        show (rowF (TT a) (QA + k) && rowF (TT b) (QA + k)) = f ((EE).getD k [])
        rw [rowF_tau_high hva hk', rowF_tau_high hvb hk']
    have hold' : cnt v.Q (fun q => a.support.contains q && b.support.contains q) =
        cnt (v.Q.filter (fun q => q < QA)) (fun q => a.support.contains q && b.support.contains q) +
        (((highQ QA v.Q).map (pat v.rows)).filter f).length := by
      rw [cnt_split_lt QA]
      congr 1
      unfold cnt
      rw [length_filter_map]
      congr 1
      refine List.filter_congr (fun q hq => ?_)
      have hge := of_decide_eq_true (List.mem_filter.mp hq).2
      show (rowF a q && rowF b q) = f (pat v.rows q)
      rw [rowF_old_high hidn hva hge, rowF_old_high hidn hvb hge]
    have hpar : ((EE).filter f).length % 2 =
        (((highQ QA v.Q).map (pat v.rows)).filter f).length % 2 := by
      rw [cnt_mod_two_xorl, cnt_mod_two_xorl]
      unfold compE
      rw [xorl_expand_layOf f rfl]
    rw [hnew]
    rw [hold'] at hold
    omega
  · -- I2: a dependency among the compressed rows is one among the input rows
    refine i2_of_inSpanF (by show ((v.rows.map TT).map Row.id).Nodup; rw [ids_map_tau]; exact hidn)
      (fun row hrow R hR hspan => ?_)
    obtain ⟨a, ha, rfl⟩ := hrows row hrow
    let Rs := v.rows.filter (fun x => R.contains (TT x))
    have hRs : ∀ x ∈ R, x ∈ Rs.map TT := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hrows x (hR x hx).1
      exact List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy, (rows_contains_iff _ _).mpr hx⟩, rfl⟩
    have h1 : InSpanF (newQ QA EE v.Q) (Rs.map TT) (rowF (TT a)) := inSpanF_mono hRs hspan
    have h2 := (span_iff_tau hidn (fun x hx => Or.inl (List.mem_filter.mp hx).1) (Or.inl ha)).mpr h1
    refine indepF_of_wf hwf' a.sector a (List.mem_filter.mpr ⟨ha, decide_eq_true rfl⟩) Rs
      (fun x hx => ?_) h2
    obtain ⟨hxv, hxR⟩ := List.mem_filter.mp hx
    obtain ⟨_, hxs, hxid⟩ := hR _ ((rows_contains_iff _ _).mp hxR)
    rw [tau_sector, tau_sector] at hxs
    rw [tau_id, tau_id] at hxid
    exact ⟨List.mem_filter.mpr ⟨hxv, decide_eq_true hxs⟩, hxid⟩

/-! ### The bound on the namespace -/

theorem length_compE_le : (EE).length ≤ 2 * 2 ^ v.rows.length := by
  unfold compE
  refine Nat.le_trans (length_expand_le _) (Nat.mul_le_mul_left 2 ?_)
  rw [← List.length_map (f := Prod.fst)]
  have hs : (subl (v.rows.map Row.id)).length = 2 ^ v.rows.length := by
    rw [length_subl, List.length_map]
  rw [← hs]
  refine length_le_of_nodup_sub (layOf_keys_nodup _) (fun P hP => ?_)
  obtain ⟨hPm, _⟩ := (layFold_props (fun _ => false) rfl _ [] List.nodup_nil).2.1 P |>.mp hP |>.elim
    (fun h => nomatch h) id
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hPm
  exact filter_map_mem_subl Row.id _ v.rows

theorem compState_Q_lt {q : Nat} (hq : q ∈ (compState QA v).Q) :
    q < QA + 2 * 2 ^ v.rows.length := by
  rcases mem_newQ.mp hq with ⟨hlt, _⟩ | ⟨_, hlt⟩
  · exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)
  · exact Nat.lt_of_lt_of_le hlt (Nat.add_le_add_left length_compE_le _)

end Sim2

/-- **Reduction 2.** If every addition touches only qubits below `QA`, a
    disagreement on a well-formed input survives on its compression, a
    well-formed state with the same `used`, the same row identifiers and
    sectors, and a namespace below `QA + 2 · 2ⁿ` for `n` rows. -/
theorem reduction2 {l1 l2 : List KAtom} {v : CodeState} (QA : Nat)
    (hq : ∀ q ∈ kQubits l1 ++ kQubits l2, q < QA) (hwf : EncodingWellFormed v)
    (h : ¬ KAgree l1 l2 v) :
    EncodingWellFormed (compState QA v) ∧ ¬ KAgree l1 l2 (compState QA v) ∧
      (∀ q ∈ (compState QA v).Q, q < QA + 2 * 2 ^ v.rows.length) ∧
      (compState QA v).used = v.used ∧
      (compState QA v).rows.map Row.id = v.rows.map Row.id :=
  ⟨wf_compState hwf, fun ha => h (kAgree_of_compState hwf hq ha), fun _ hq' => compState_Q_lt hq',
    rfl, ids_map_tau v.rows⟩

end CodeCalculus
