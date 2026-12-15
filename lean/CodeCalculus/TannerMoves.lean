import CodeCalculus.Tanner

/-!
# Tanner components under `P-RELABEL` and `E-SPLIT`

Two Tanner-connectivity rows that `Tanner.lean` leaves open
(`spec/OPERATIONAL_SEMANTICS.md` §4.56 and §4.48).

* `components_relabel`: `P-RELABEL` keeps `κ`. The relabeling transports
  qubit nodes along `σ`, which is injective on the namespace, and keeps check
  identifiers. Bounded reachability is transported node by node
  (`reachB_relabel`), and the leader count is transported with it
  (`leaders_map`).
* `components_split_ge_two`: after `E-SPLIT` with both parts of the namespace
  nonempty, `κ' ≥ 2`. No surviving row crosses the cut, so no path joins a
  qubit of `Q_A` to a qubit outside it (`split_conn_inside`), and two
  unconnected nodes give two leaders (`two_le_components_of_not_conn`).

No `sorry`; the module adds no dependency on `Classical.choice`.
-/

namespace CodeCalculus.Locality

open CodeCalculus

/-! ## Two unconnected nodes give two components -/

/-- A placed state with two nodes that no path joins has at least two
    components. -/
theorem two_le_components_of_not_conn {s : CodeState} (hp : Placed s) {a b : TNode}
    (ha : a ∈ tannerNodes s) (hb : b ∈ tannerNodes s) (hab : ¬ Conn s a b) :
    2 ≤ components s := by
  unfold components
  let R := reachB s.rows (tannerNodes s).length
  have hR : ∀ y ∈ tannerNodes s, ∀ x, R y x = true ↔ Conn s y x :=
    fun y hy x => reachB_full_iff hp hy
  refine leaders_ge_two (A := fun x => R a x = true) (B := fun x => R a x = false)
    (reachB_refl _ _) ?_ ?_ ?_ ⟨a, ha, reachB_refl _ _ _⟩ ⟨b, hb, ?_⟩
  · intro u v hu hv
    cases h : R u v
    · exact h
    · have hc : Conn s a v := conn_trans ((hR a ha u).mp hu) (reachB_sound h)
      rw [(hR a ha v).mpr hc] at hv
      exact absurd hv (by simp)
  · intro u v hu hv
    cases h : R u v
    · exact h
    · have hc : Conn s a u :=
        conn_trans ((hR a ha v).mp hv) (conn_symm (reachB_sound h))
      rw [(hR a ha u).mpr hc] at hu
      exact absurd hu (by simp)
  · intro x _
    cases R a x
    · exact Or.inr rfl
    · exact Or.inl rfl
  · cases h : R a b
    · rfl
    · exact absurd ((hR a ha b).mp h) hab

/-! ## `P-RELABEL` -/

/-- The node map of a relabeling: qubits move along `σ`, checks stay. -/
def relabelNode (σ : List (Nat × Nat)) : TNode → TNode
  | TNode.qubit q => TNode.qubit (relabelLabel σ q)
  | TNode.check i => TNode.check i

/-- A node whose qubit, if any, lies in the namespace. -/
def GoodNode (s : CodeState) : TNode → Prop
  | TNode.qubit q => q ∈ s.Q
  | TNode.check _ => True

theorem goodNode_of_mem {s : CodeState} {x : TNode} (hx : x ∈ tannerNodes s) :
    GoodNode s x := by
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact hq
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    trivial

theorem tannerNodes_relabel (s : CodeState) (σ : List (Nat × Nat)) :
    tannerNodes (relabelState s σ) = (tannerNodes s).map (relabelNode σ) := by
  simp only [tannerNodes, relabelState, List.map_append, List.map_map]
  rfl

theorem relabelNode_inj {s : CodeState} {σ : List (Nat × Nat)} (hok : relabel_ok s σ) :
    ∀ {a b : TNode}, GoodNode s a → GoodNode s b →
      relabelNode σ a = relabelNode σ b → a = b
  | TNode.qubit p, TNode.qubit q, ha, hb, h => by
    simp only [relabelNode, TNode.qubit.injEq] at h
    rw [relabelLabel_inj hok ha hb h]
  | TNode.check i, TNode.check j, _, _, h => by
    simp only [relabelNode, TNode.check.injEq] at h
    rw [h]
  | TNode.qubit _, TNode.check _, _, _, h => by simp [relabelNode] at h
  | TNode.check _, TNode.qubit _, _, _, h => by simp [relabelNode] at h

theorem any_sortNat (l : List Nat) (f : Nat → Bool) : (sortNat l).any f = l.any f := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, (sortNat_perm l).mem_iff.mp hx, h⟩,
    fun ⟨x, hx, h⟩ => ⟨x, (sortNat_perm l).mem_iff.mpr hx, h⟩⟩

/-- Bounded reachability is transported by the relabeling, between nodes
    whose qubits lie in the namespace. -/
theorem reachB_relabel {s : CodeState} {σ : List (Nat × Nat)} (hp : Placed s)
    (hok : relabel_ok s σ) {a : TNode} (ha : GoodNode s a) :
    ∀ (k : Nat) (b : TNode), GoodNode s b →
      reachB (relabelState s σ).rows k (relabelNode σ a) (relabelNode σ b) =
        reachB s.rows k a b := by
  intro k
  induction k with
  | zero =>
    intro b hb
    simp only [reachB]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨relabelNode_inj hok ha hb, fun h => by rw [h]⟩
  | succ k ih =>
    intro b hb
    simp only [reachB]
    rw [ih b hb]
    congr 1
    match b, hb with
    | TNode.qubit q, hq =>
      show stepB ((s.rows).map (relabelRow σ))
          (reachB (relabelState s σ).rows k (relabelNode σ a))
          (TNode.qubit (relabelLabel σ q)) = stepB s.rows (reachB s.rows k a) (TNode.qubit q)
      simp only [stepB, List.any_map]
      exact any_congr' fun r hr => by
        have hc := relabel_contains hok (hp.1 r hr) (q := q) hq
        have e := ih (TNode.check r.id) trivial
        show ((relabelRow σ r).support.contains (relabelLabel σ q) &&
            reachB (relabelState s σ).rows k (relabelNode σ a) (TNode.check r.id)) = _
        simp only [relabelRow]
        rw [hc]
        exact congrArg (r.support.contains q && ·) e
    | TNode.check i, _ =>
      show stepB ((s.rows).map (relabelRow σ))
          (reachB (relabelState s σ).rows k (relabelNode σ a))
          (TNode.check i) = stepB s.rows (reachB s.rows k a) (TNode.check i)
      simp only [stepB, List.any_map]
      exact any_congr' fun r hr => by
        show (decide (r.id = i) && (sortNat (r.support.map (relabelLabel σ))).any
            (fun q => reachB (relabelState s σ).rows k (relabelNode σ a) (TNode.qubit q))) = _
        rw [any_sortNat, List.any_map]
        congr 1
        exact any_congr' fun q hq => ih (TNode.qubit q) (hp.1 r hr q hq)

/-- The leader count is transported by a node map that transports the
    relation between the listed nodes. -/
theorem leaders_map {R R' : TNode → TNode → Bool} (f : TNode → TNode) :
    ∀ {pre l : List TNode}, (∀ y ∈ pre ++ l, ∀ x ∈ l, R' (f y) (f x) = R y x) →
      leaders R' (pre.map f) (l.map f) = leaders R pre l
  | _, [], _ => rfl
  | pre, x :: xs, h => by
    simp only [List.map_cons, leaders]
    have e1 : (pre.map f).any (fun y => R' y (f x)) = pre.any (fun y => R y x) := by
      rw [List.any_map]
      exact any_congr' fun y hy => h y (List.mem_append_left _ hy) x (List.mem_cons_self ..)
    have e2 := leaders_map (R := R) (R' := R') f (pre := x :: pre) (l := xs) fun y hy z hz => by
      refine h y ?_ z (List.mem_cons_of_mem _ hz)
      rcases List.mem_append.mp hy with hy | hy
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_append_right _ (List.mem_cons_self ..)
        · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
    rw [List.map_cons] at e2
    rw [e1, e2]

/-- **`P-RELABEL` keeps `κ`** (§4.56, `JUDGMENT_LAYER.md` §2n). -/
theorem components_relabel {s t : CodeState} {σ : List (Nat × Nat)}
    (hwf : EncodingWellFormed s) (h : Eval (Command.relabel σ) s t) :
    components t = components s := by
  cases h with
  | relabel hok ht =>
    subst ht
    have hp := placed_of_wf hwf
    unfold components
    rw [tannerNodes_relabel, List.length_map]
    have e := leaders_map (R := reachB s.rows (tannerNodes s).length)
      (R' := reachB (relabelState s σ).rows (tannerNodes s).length) (relabelNode σ)
      (pre := []) (l := tannerNodes s) fun y hy x hx =>
        reachB_relabel hp hok (goodNode_of_mem (by simpa using hy)) _ x (goodNode_of_mem hx)
    exact e

/-! ## `E-SPLIT` -/

theorem row_eq_of_id_eq : ∀ {rows : List Row}, (rows.map Row.id).Nodup →
    ∀ {a b : Row}, a ∈ rows → b ∈ rows → a.id = b.id → a = b
  | [], _, _, _, ha, _, _ => absurd ha (by simp)
  | x :: rest, hnd, a, b, ha, hb, h => by
      rw [List.map_cons] at hnd
      obtain ⟨hx, hrest⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact absurd (by rw [h]; exact List.mem_map_of_mem hb') hx
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd (by rw [← h]; exact List.mem_map_of_mem ha') hx
        · exact row_eq_of_id_eq hrest ha' hb' h

/-- After a split, a path from a qubit of `Q_A` stays inside `Q_A`: its qubit
    nodes are in `Q_A`, and its check nodes name rows supported in `Q_A`. -/
def InsideA (t : CodeState) (QA : List Nat) : TNode → Prop
  | TNode.qubit q => q ∈ QA
  | TNode.check i => ∀ r ∈ t.rows, r.id = i → ∀ q ∈ r.support, q ∈ QA

theorem split_conn_inside {t : CodeState} {QA : List Nat}
    (hnd : (t.rows.map Row.id).Nodup)
    (hcut : ∀ row ∈ t.rows, (∀ q ∈ row.support, q ∈ QA) ∨ (∀ q ∈ row.support, q ∉ QA))
    {a b : TNode} (hc : Conn t a b) (ha : InsideA t QA a) : InsideA t QA b := by
  induction hc with
  | refl => exact ha
  | @step y z _ hinc ih =>
    have hy := ih
    match y, z, hinc, hy with
    | TNode.qubit q, TNode.check i, ⟨r, hr, hri, hq⟩, hy =>
      intro r' hr' hr'i
      have hrr' : r' = r := by
        rw [← hri] at hr'i
        exact row_eq_of_id_eq hnd hr' hr hr'i
      subst hrr'
      rcases hcut r' hr' with hin | hout
      · exact hin
      · exact absurd hy (hout q hq)
    | TNode.check i, TNode.qubit q, ⟨r, hr, hri, hq⟩, hy =>
      exact hy r hr hri q hq
    | TNode.qubit _, TNode.qubit _, hinc, _ => exact absurd hinc (by simp [Incident])
    | TNode.check _, TNode.check _, hinc, _ => exact absurd hinc (by simp [Incident])

/-- **`E-SPLIT` separates** (§4.48): when both parts of the namespace are
    nonempty, the child has at least two Tanner components. -/
theorem components_split_ge_two {s t : CodeState} {QA R : List Nat}
    (hwf : EncodingWellFormed s) (h : Eval (Command.split QA R) s t)
    (hA : ∃ a ∈ QA, a ∈ s.Q) (hB : ∃ b ∈ s.Q, b ∉ QA) :
    2 ≤ components t := by
  cases h with
  | split _ _ _ _ hcov ht =>
    subst ht
    have hwft := wf_deleteAll R s hwf
    have hp := placed_of_wf hwft
    obtain ⟨a, haA, haQ⟩ := hA
    obtain ⟨b, hbQ, hbA⟩ := hB
    have hQ := deleteAll_Q R s
    have hcut : ∀ row ∈ (deleteAll s R).rows,
        (∀ q ∈ row.support, q ∈ QA) ∨ (∀ q ∈ row.support, q ∉ QA) := by
      intro row hrow
      obtain ⟨hrow', hid⟩ := (mem_deleteAll_rows R s row).mp hrow
      rcases hcov row hrow' with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd h3 hid
    refine two_le_components_of_not_conn hp (a := TNode.qubit a) (b := TNode.qubit b)
      (List.mem_append_left _ (List.mem_map.mpr ⟨a, by rw [hQ]; exact haQ, rfl⟩))
      (List.mem_append_left _ (List.mem_map.mpr ⟨b, by rw [hQ]; exact hbQ, rfl⟩)) ?_
    intro hc
    exact hbA (split_conn_inside hwft.2.1 hcut hc haA)

end CodeCalculus.Locality
