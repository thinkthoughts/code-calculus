import CodeCalculus.StabilizerSort
import CodeCalculus.ConstructorAssembly
import CodeCalculus.CayleyTables
import CodeCalculus.Tanner

/-!
# Constructor property rows

Exact property cells that `spec/OPERATIONAL_SEMANTICS.md` and
`spec/JUDGMENT_LAYER.md` state for admitted constructors, with no Lean row
until now.

* `k` by rank bookkeeping over the retained display (§4.34): `PP-SCALE`
  (`evalExpr_ppScale_k`, §4.47), `A-DOUBLE` with an arbitrary wiring
  (`evalExpr_double_k`, §4.35), and the table forms of `L-LIFTED`,
  `L-GROUP-ALGEBRA` and `L-BALANCED` (`evalExpr_liftTable_k`,
  `evalExpr_twoblockTable_k`, `evalExpr_balancedTable_k`, §4.53).
* `w = L` for `PP-SCALE` (`evalExpr_ppScale_w`, §4.47): every natural row has
  exactly one entry in each of the `L` block columns, and the first natural
  row is retained.
* `w`, `κ` and `r` of `L-EMPTY` and `L-FREE` (§4.43): no rows, so `w = r = 0`;
  `κ = 0` for the empty code and `κ = |Q|` for the free code, every qubit
  being its own component.
* `w' ≤ w` for `A-QUOTIENT` (§2g, §4.58): every retained row is a projected
  row, and a projected support is no longer than the parent support it
  comes from (`quotientState_w_le`; the evaluation form is in `ExpandedSoundness.lean`).

No `sorry`; the module adds no dependency on `Classical.choice`.
-/

namespace CodeCalculus

open CodeCalculus.Locality

/-! ## `k` by rank bookkeeping -/

/-- `PP-SCALE`: `k' = L·P - rank H_X' - rank H_Z'` (§4.47), read from the
    natural rows of the scaled blocks. -/
theorem evalExpr_ppScale_k {e0 : StateExpr} {P : Nat} {BX BZ : List (List (Nat × Nat))}
    {s : CodeState} (h : EvalExpr (StateExpr.ppScale e0 P BX BZ) s) :
    stateK s =
      pairPartitionQubits P BX -
        rankBitmasks (naturalMasks (pairPartitionQubits P BX) (pairPartitionVectors P BX BZ) Sector.X) -
        rankBitmasks (naturalMasks (pairPartitionQubits P BX) (pairPartitionVectors P BX BZ) Sector.Z) := by
  cases h with
  | ppScale _ _ _ _ _ =>
    unfold stateK ppScaleState
    rw [sectorRank_constructedStateFrom, sectorRank_constructedStateFrom, constructedStateFrom_Q,
      List.length_range]

/-- `A-DOUBLE` with an arbitrary wiring: `k` is the rank bookkeeping of the
    retained display (§4.35). The empty wiring's closed form `2 k_C` is
    `evalExpr_double_empty_k`. -/
theorem evalExpr_double_k {e : StateExpr} {wiring : List (Nat × List Nat)} {conj : Bool}
    {s : CodeState} (h : EvalExpr (StateExpr.double e wiring conj) s) :
    ∃ sC, EvalExpr e sC ∧ stateK s =
      doubleQubits sC -
        rankBitmasks (naturalMasks (doubleQubits sC) (doubleVectors sC wiring conj) Sector.X) -
        rankBitmasks (naturalMasks (doubleQubits sC) (doubleVectors sC wiring conj) Sector.Z) := by
  cases h with
  | double _ _ _ _ he => exact ⟨_, he, stateK_constructedState _ _⟩

/-- `L-LIFTED` over a group given by its table: `k` by rank bookkeeping. -/
theorem evalExpr_liftTable_k {t : List (List Nat)} {A B : List (List (List Nat))}
    {s : CodeState} (h : EvalExpr (StateExpr.liftTable t A B) s) :
    stateK s =
      cayleyLiftQubits (tableGroup t) A B -
        rankBitmasks (naturalMasks (cayleyLiftQubits (tableGroup t) A B)
          (cayleyLiftVectors (tableGroup t) A B) Sector.X) -
        rankBitmasks (naturalMasks (cayleyLiftQubits (tableGroup t) A B)
          (cayleyLiftVectors (tableGroup t) A B) Sector.Z) := by
  cases h
  exact stateK_constructedState _ _

/-- `L-GROUP-ALGEBRA` over a group given by its table: `k` by rank
    bookkeeping. -/
theorem evalExpr_twoblockTable_k {t : List (List Nat)} {a b : List Nat}
    {s : CodeState} (h : EvalExpr (StateExpr.twoblockTable t a b) s) :
    stateK s =
      2 * (tableGroup t).order -
        rankBitmasks (naturalMasks (2 * (tableGroup t).order)
          (cayleyTwoblockVectors (tableGroup t) a b) Sector.X) -
        rankBitmasks (naturalMasks (2 * (tableGroup t).order)
          (cayleyTwoblockVectors (tableGroup t) a b) Sector.Z) := by
  cases h
  exact stateK_constructedState _ _

/-- `L-BALANCED` over a group given by its table: `k` by rank bookkeeping. -/
theorem evalExpr_balancedTable_k {t : List (List Nat)} {H1 H2 : List (List Bool)}
    {rows1 cols1 rows2 cols2 : List (List Nat)} {s : CodeState}
    (h : EvalExpr (StateExpr.balancedTable t H1 rows1 cols1 H2 rows2 cols2) s) :
    let n := cayleyBalancedQubits (tableGroup t) H1 H2
      (tableRightAction t H1.length rows1) (tableRightAction t (matCols H1) cols1)
      (tableLeftAction t H2.length rows2) (tableLeftAction t (matCols H2) cols2)
    let vs := cayleyBalancedVectors (tableGroup t) H1 H2
      (tableRightAction t H1.length rows1) (tableRightAction t (matCols H1) cols1)
      (tableLeftAction t H2.length rows2) (tableLeftAction t (matCols H2) cols2)
    stateK s = n - rankBitmasks (naturalMasks n vs Sector.X) -
      rankBitmasks (naturalMasks n vs Sector.Z) := by
  cases h
  exact stateK_constructedState _ _

/-! ## `L-EMPTY` and `L-FREE`: `w`, `κ`, `r` (§4.43) -/

theorem evalExpr_empty_w {s : CodeState} (h : EvalExpr StateExpr.empty s) : maxWeight s = 0 := by
  cases h; rfl

theorem evalExpr_empty_r (δ : Nat → Nat → Nat) {s : CodeState} (h : EvalExpr StateExpr.empty s) :
    radius δ s = 0 := by
  cases h; rfl

theorem evalExpr_empty_kappa {s : CodeState} (h : EvalExpr StateExpr.empty s) :
    components s = 0 := by
  cases h; rfl

theorem evalExpr_free_w {qs : List Nat} {s : CodeState} (h : EvalExpr (StateExpr.free qs) s) :
    maxWeight s = 0 := by
  cases h; rfl

theorem evalExpr_free_r (δ : Nat → Nat → Nat) {qs : List Nat} {s : CodeState}
    (h : EvalExpr (StateExpr.free qs) s) : radius δ s = 0 := by
  cases h; rfl

/-- With no rows, bounded reachability is equality. -/
theorem reachB_nil : ∀ (k : Nat) (a b : TNode), reachB [] k a b = decide (a = b)
  | 0, _, _ => rfl
  | k + 1, a, b => by
    simp only [reachB, reachB_nil k a]
    match b with
    | TNode.qubit _ => simp [stepB]
    | TNode.check _ => simp [stepB]

/-- Under equality, every entry of a duplicate-free list avoiding the prefix
    is a leader. -/
theorem leaders_eq_length :
    ∀ {pre l : List TNode}, l.Nodup → (∀ x ∈ l, x ∉ pre) →
      leaders (fun a b => decide (a = b)) pre l = l.length
  | _, [], _, _ => rfl
  | pre, x :: xs, hnd, hout => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    simp only [leaders, List.length_cons]
    have hany : pre.any (fun y => decide (y = x)) = false :=
      List.any_eq_false.mpr fun y hy hyx => hout x (List.mem_cons_self ..)
        (by rw [← of_decide_eq_true hyx]; exact hy)
    rw [hany, leaders_eq_length hxs (fun z hz hzp => by
      rcases List.mem_cons.mp hzp with rfl | hzp
      · exact hx hz
      · exact hout z (List.mem_cons_of_mem _ hz) hzp)]
    simp only [Bool.false_eq_true, ite_false]
    omega

theorem nodup_map_qubit : ∀ {qs : List Nat}, qs.Nodup → (qs.map TNode.qubit).Nodup
  | [], _ => List.nodup_nil
  | q :: qs, hnd => by
    obtain ⟨hq, hqs⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_map_qubit hqs⟩
    obtain ⟨q', hq', he⟩ := List.mem_map.mp h
    exact hq (TNode.qubit.inj he ▸ hq')

/-- `L-FREE`: `κ = |Q|`, every qubit being its own component. -/
theorem evalExpr_free_kappa {qs : List Nat} {s : CodeState}
    (h : EvalExpr (StateExpr.free qs) s) : components s = qs.length := by
  cases h with
  | free hty =>
    have hnd : qs.Nodup := by
      unfold freeTyped at hty
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hty).1
    unfold components
    have hn : tannerNodes (freeState qs) = qs.map TNode.qubit := by
      simp [tannerNodes, freeState]
    rw [hn]
    have hR : reachB (freeState qs).rows (qs.map TNode.qubit).length =
        fun a b => decide (a = b) := funext fun a => funext fun b => reachB_nil _ a b
    rw [hR, leaders_eq_length (nodup_map_qubit hnd)
      (fun _ _ h => absurd h List.not_mem_nil), List.length_map]

/-! ## `A-QUOTIENT`: `w' ≤ w` (§2g, §4.58) -/

/-- A filter along a predicate implied by the union of two others is no
    longer than the two filters together. -/
theorem length_filter_le_add {α : Type} {P P' Q : α → Bool}
    (h : ∀ x, P' x = true → P x = true ∨ Q x = true) :
    ∀ l : List α, (l.filter P').length ≤ (l.filter P).length + (l.filter Q).length
  | [] => Nat.le_refl _
  | x :: xs => by
    have ih := length_filter_le_add h xs
    cases hp' : P' x <;> cases hp : P x <;> cases hq : Q x <;>
      simp only [List.filter_cons, hp', hp, hq, ite_true, ite_false, Bool.false_eq_true,
        List.length_cons] <;> try omega
    rcases h x hp' with h1 | h1
    · rw [hp] at h1; exact absurd h1 (by simp)
    · rw [hq] at h1; exact absurd h1 (by simp)

theorem length_filter_beq_le_one : ∀ {l : List Nat} (j : Nat), l.Nodup →
    (l.filter (fun i => i == j)).length ≤ 1
  | [], _, _ => Nat.zero_le _
  | x :: xs, j, hnd => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    cases hxj : x == j with
    | true =>
      have hxj' : x = j := eq_of_beq hxj
      subst hxj'
      have h0 : xs.filter (fun i => i == x) = [] :=
        filter_eq_nil_of_forall_not (fun y hy hyx => hx (by rw [← eq_of_beq hyx]; exact hy))
      rw [List.filter_cons_of_pos (p := fun i => i == x) hxj, List.length_cons, h0,
        List.length_nil]
      exact Nat.le_refl _
    | false =>
      rw [List.filter_cons_of_neg (p := fun i => i == j) (by rw [hxj]; exact Bool.false_ne_true)]
      exact length_filter_beq_le_one j hxs

/-- The number of classes met an odd number of times is at most the length
    of the list. -/
theorem length_filter_odd_le (f : Nat → Nat) {L : List Nat} (hL : L.Nodup) :
    ∀ x : List Nat,
      (L.filter (fun i => (x.filter (fun q => f q == i)).length % 2 == 1)).length ≤ x.length
  | [] => by
    have : L.filter (fun i => (([] : List Nat).filter (fun q => f q == i)).length % 2 == 1) = [] :=
      filter_eq_nil_of_forall_not (fun _ _ h => Bool.noConfusion h)
    rw [this]; exact Nat.zero_le _
  | q :: xs => by
    have ih := length_filter_odd_le f hL xs
    have hstep := length_filter_le_add
      (P := fun i => (xs.filter (fun q => f q == i)).length % 2 == 1)
      (P' := fun i => ((q :: xs).filter (fun q => f q == i)).length % 2 == 1)
      (Q := fun i => i == f q) (fun i hi => by
        cases hfi : f q == i with
        | true =>
          right
          show (i == f q) = true
          rw [eq_of_beq hfi]
          exact Nat.beq_refl _
        | false =>
          left
          have : (q :: xs).filter (fun q => f q == i) = xs.filter (fun q => f q == i) :=
            List.filter_cons_of_neg (p := fun q => f q == i) (by rw [hfi]; exact Bool.false_ne_true)
          rw [this] at hi
          exact hi) L
    have h1 := length_filter_beq_le_one (f q) hL
    rw [List.length_cons]
    exact Nat.le_trans hstep (Nat.add_le_add ih h1)

/-- A projected support is no longer than the parent support. -/
theorem length_supportOfVector_projected (m : Nat) (idx : Nat → Nat) (x : List Nat) :
    (supportOfVector m ((List.range m).map
      (fun i => (x.filter (fun q => idx q == i)).length % 2 == 1))).length ≤ x.length := by
  unfold supportOfVector
  have he : (List.range m).filter (fun i => ((List.range m).map
        (fun i => (x.filter (fun q => idx q == i)).length % 2 == 1)).getD i false) =
      (List.range m).filter (fun i => (x.filter (fun q => idx q == i)).length % 2 == 1) := by
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi']
    rfl
  rw [he]
  exact length_filter_odd_le idx (nodup_range_cf _) x

/-- `A-QUOTIENT` state update: `w' ≤ w`. Every retained row is the projection of a
    parent row, and a projection is no heavier than its source. -/
theorem quotientState_w_le {s0 : CodeState} {perms : List (List (Nat × Nat))}
    (hcomm : naturalCommuteBool (naturalRows (quotientClasses s0 perms).length
      (quotientVectors s0 perms)) = true) :
    maxWeight (quotientState s0 perms) ≤ maxWeight s0 := by
  have horth := naturalOrthogonal_of_commuteBool hcomm
  unfold maxWeight dispMax
  apply maxOf_le_of_dominated
  intro r hr
  have hnat := constructedStateFrom_rows_natural [] _ _ horth r hr
  unfold naturalRows at hnat
  obtain ⟨y, hy, hyr⟩ := List.mem_map.mp hnat
  unfold quotientVectors at hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  refine ⟨x, hx, ?_⟩
  have hsup : r.support = supportOfVector (quotientClasses s0 perms).length
      ((List.range (quotientClasses s0 perms).length).map (fun i =>
        (x.support.filter (fun q => quotientIndex s0 perms q == i)).length % 2 == 1)) :=
    (congrArg Prod.snd hyr).symm
  show r.support.length ≤ x.support.length
  rw [hsup]
  exact length_supportOfVector_projected _ _ _

/-! ## `PP-SCALE`: `w = L` (§4.47) -/

/-- The support of a vector of length `n` has as many entries as the vector
    has `true` entries. -/
theorem length_supportOfVector : ∀ v : List Bool,
    (supportOfVector v.length v).length = v.count true
  | [] => rfl
  | b :: v => by
    unfold supportOfVector
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
      List.count_cons]
    have ih := length_supportOfVector v
    unfold supportOfVector at ih
    have hf : (List.range v.length).filter ((fun q => (b :: v).getD q false) ∘ Nat.succ) =
        (List.range v.length).filter (fun q => v.getD q false) := rfl
    rw [hf]
    cases b
    · simp only [List.getD_cons_zero, Bool.false_eq_true, ite_false, List.length_map, ih]
      rfl
    · simp only [List.getD_cons_zero, ite_true, List.length_cons, List.length_map, ih]
      rfl

theorem count_true_map_decide_eq : ∀ {L : List Nat} (c : Nat), L.Nodup → c ∈ L →
    (L.map (fun v => decide (v = c))).count true = 1
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: xs, c, hnd, hc => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.count_cons]
    by_cases hxc : x = c
    · subst hxc
      have h0 : (xs.map (fun v => decide (v = x))).count true = 0 := by
        rw [List.count_eq_zero]
        intro hm
        obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
        exact hx (of_decide_eq_true hyx ▸ hy)
      rw [h0]
      simp
    · rcases List.mem_cons.mp hc with h | h
      · exact absurd h.symm hxc
      · rw [count_true_map_decide_eq c hxs h]
        simp [hxc]

theorem length_affineBlockRow (p : Nat) (u : Nat) :
    ∀ row : List (Nat × Nat), (affineBlockRow p row u).length = row.length * p
  | [] => by simp [affineBlockRow]
  | ab :: rest => by
    have ih := length_affineBlockRow p u rest
    unfold affineBlockRow at *
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      ih, List.length_cons, Nat.succ_mul]
    omega

theorem count_affineBlockRow {p : Nat} (hp : 1 ≤ p) (u : Nat) :
    ∀ row : List (Nat × Nat), (affineBlockRow p row u).count true = row.length
  | [] => rfl
  | ab :: rest => by
    have ih := count_affineBlockRow hp u rest
    unfold affineBlockRow at *
    rw [List.flatMap_cons, List.count_append, ih,
      count_true_map_decide_eq _ (nodup_range_cf _) (List.mem_range.mpr (Nat.mod_lt _ (by omega))),
      List.length_cons]
    omega

/-- Every row of a typed affine block matrix has `matCols` entries. -/
theorem length_of_affineMatrixTyped {p : Nat} :
    ∀ {B : List (List (Nat × Nat))}, affineMatrixTyped p B = true →
      ∀ row ∈ B, row.length = matCols B
  | [], h, _, _ => by simp [affineMatrixTyped] at h
  | r :: rs, h, row, hrow => by
    unfold affineMatrixTyped at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨_, _⟩, hall⟩, _⟩ := h
    rcases List.mem_cons.mp hrow with rfl | hrow
    · rfl
    · exact eq_of_beq ((List.all_eq_true.mp hall) row hrow)

/-- Every natural row of a typed pair partition at size `P ≥ 1` has exactly
    `L` qubits, one per block column. -/
theorem natural_weight_pairPartition {P : Nat} {BX BZ : List (List (Nat × Nat))}
    (hP : 1 ≤ P) (hty : pairPartitionTyped P BX BZ = true) :
    ∀ x ∈ naturalRows (pairPartitionQubits P BX) (pairPartitionVectors P BX BZ),
      x.2.length = matCols BX := by
  unfold pairPartitionTyped at hty
  simp only [Bool.and_eq_true] at hty
  obtain ⟨⟨⟨⟨_, hX⟩, hZ⟩, hcols⟩, _⟩ := hty
  have hcols' : matCols BX = matCols BZ := eq_of_beq hcols
  have key : ∀ row u, row.length = matCols BX →
      (supportOfVector (pairPartitionQubits P BX) (affineBlockRow P row u)).length =
        matCols BX := by
    intro row u hrow
    have hlen : (affineBlockRow P row u).length = pairPartitionQubits P BX := by
      rw [length_affineBlockRow, hrow]; rfl
    rw [← hlen, length_supportOfVector, count_affineBlockRow hP, hrow]
  intro x hx
  unfold naturalRows at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  unfold pairPartitionVectors at hy
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨row, hrow, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
    exact key row u (length_of_affineMatrixTyped hX row hrow)
  · obtain ⟨row, hrow, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
    exact key row u (by rw [length_of_affineMatrixTyped hZ row hrow, hcols'])

/-- `retainStep` keeps every displayed row. -/
theorem rows_foldl_retainStep_mono :
    ∀ (l : List (Sector × List Nat)) (st : CodeState) (r : Row), r ∈ st.rows →
      r ∈ (l.foldl retainStep st).rows
  | [], _, _, h => h
  | x :: xs, st, r, h => by
    rw [List.foldl_cons]
    apply rows_foldl_retainStep_mono xs
    unfold retainStep
    split
    · exact h
    · exact List.mem_append_left _ h

/-- The first natural row is retained when its support is nonempty and lies
    in the namespace. -/
theorem retainStep_empty_keeps (n : Nat) (used0 : List Nat) (σ : Sector) (sup : List Nat)
    {q : Nat} (hq : q ∈ sup) (hqn : q < n) :
    ∃ r ∈ (retainStep (emptyStateWithUsed n used0) (σ, sup)).rows, r.support = sup := by
  unfold retainStep
  have hspan : inSpanRowsBool (emptyStateWithUsed n used0).Q
      ((emptyStateWithUsed n used0).rows.filter (fun r => r.sector = σ))
      ((emptyStateWithUsed n used0).Q.map (fun q => sup.contains q)) = false := by
    show (allBoolLists 0).any (fun coeffs =>
      combineRows (List.range n).length ([].map (rowVector (List.range n))) coeffs ==
        (List.range n).map (fun q => sup.contains q)) = false
    show (combineRows (List.range n).length [] [] ==
        (List.range n).map (fun q => sup.contains q) || false) = false
    rw [Bool.or_false]
    apply beq_false_of_ne
    intro he
    have hmem : true ∈ (List.range n).map (fun q => sup.contains q) :=
      List.mem_map.mpr ⟨q, List.mem_range.mpr hqn, List.contains_iff_mem.mpr hq⟩
    rw [← he] at hmem
    unfold combineRows at hmem
    exact absurd (List.eq_of_mem_replicate hmem) (by simp)
  rw [hspan]
  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩

/-- **`PP-SCALE`: `w = L`** (§4.47). Each natural row has one qubit in each
    of the `L` block columns, so every retained row has weight `L`, and the
    first natural row is retained. -/
theorem evalExpr_ppScale_w {e0 : StateExpr} {P : Nat} {BX BZ : List (List (Nat × Nat))}
    {s : CodeState} (h : EvalExpr (StateExpr.ppScale e0 P BX BZ) s) :
    maxWeight s = matCols BX := by
  cases h with
  | @ppScale _ s0 _ _ _ _ hty hcomm _ _ =>
    unfold ppScaleTyped at hty
    simp only [Bool.and_eq_true] at hty
    obtain ⟨⟨hP2, hpp⟩, _⟩ := hty
    have hP : 1 ≤ P := Nat.le_trans (by decide : 1 ≤ 2) (of_decide_eq_true hP2)
    have horth := naturalOrthogonal_of_commuteBool hcomm
    have hw := natural_weight_pairPartition hP hpp
    apply Nat.le_antisymm
    · unfold maxWeight dispMax
      apply (maxOf_le_iff _ _ _).mpr
      intro r hr
      have hnat := constructedStateFrom_rows_natural _ _ _ horth r hr
      exact Nat.le_of_eq (hw _ hnat)
    · -- the first natural row
      have hBX : ∃ row0 rest, BX = row0 :: rest := by
        unfold pairPartitionTyped affineMatrixTyped at hpp
        cases BX with
        | nil => simp at hpp
        | cons row0 rest => exact ⟨row0, rest, rfl⟩
      obtain ⟨row0, rest, hBXe⟩ := hBX
      obtain ⟨P', hP'⟩ : ∃ P', P = P' + 1 := ⟨P - 1, (Nat.succ_pred_eq_of_pos hP).symm⟩
      have hfirst : naturalRows (pairPartitionQubits P BX) (pairPartitionVectors P BX BZ) =
          (Sector.X, supportOfVector (pairPartitionQubits P BX) (affineBlockRow P row0 0)) ::
            naturalRows (pairPartitionQubits P BX)
              ((pairPartitionVectors P BX BZ).tail) := by
        unfold naturalRows pairPartitionVectors
        rw [hBXe, List.flatMap_cons, hP', List.range_succ_eq_map]
        rfl
      have hx0 := hw (Sector.X, supportOfVector (pairPartitionQubits P BX) (affineBlockRow P row0 0))
        (by rw [hfirst]; exact List.mem_cons_self ..)
      simp only at hx0
      -- the support is nonempty: it has `L ≥ 2` entries
      have hL : 2 ≤ matCols BX := by
        unfold pairPartitionTyped at hpp
        simp only [Bool.and_eq_true] at hpp
        have hX := hpp.1.1.1.2
        rw [hBXe] at hX ⊢
        unfold affineMatrixTyped at hX
        simp only [Bool.and_eq_true] at hX
        exact of_decide_eq_true hX.1.1.1
      obtain ⟨q, hq⟩ : ∃ q, q ∈ supportOfVector (pairPartitionQubits P BX)
          (affineBlockRow P row0 0) := by
        cases hs : supportOfVector (pairPartitionQubits P BX) (affineBlockRow P row0 0) with
        | nil =>
          rw [hs, List.length_nil] at hx0
          rw [← hx0] at hL
          exact absurd hL (by decide)
        | cons q _ => exact ⟨q, List.mem_cons_self ..⟩
      have hqn : q < pairPartitionQubits P BX := by
        unfold supportOfVector at hq
        exact List.mem_range.mp (List.mem_filter.mp hq).1
      obtain ⟨r, hr, hrs⟩ := retainStep_empty_keeps (pairPartitionQubits P BX) s0.used
        Sector.X _ hq hqn
      have hrs' : r ∈ (ppScaleState s0 P BX BZ).rows := by
        unfold ppScaleState constructedStateFrom
        rw [hfirst, List.foldl_cons]
        exact rows_foldl_retainStep_mono _ _ r hr
      have := le_maxOf (fun r : Row => r.support.length) hrs'
      unfold maxWeight dispMax
      rw [hrs, hx0] at this
      exact this

end CodeCalculus
