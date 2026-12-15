import CodeCalculus.ConstructorOverlap
import CodeCalculus.CosetGroups

/-!
# The coset lift: orthogonality and well-formedness (§4.49)

The Lean counterpart of `spec/OPERATIONAL_SEMANTICS.md` §4.49
(`OBL-COSET-LIFT-INPUTS`) for the production `StateExpr.liftCoset`, whose
definitions are in `CosetGroups.lean`.

* `SubgroupPred` and `NormalizesPred` are the two premises of §4.49 over a
  finite group: `H` is a subgroup and a term `n` of `B` lies in `N_G(H)`.
  `subgroupPred_of_typed` and `normalizesPred_of_typed` derive them from the
  Boolean typing checks `tableSubgroupTyped` and `tableNormalizerTyped`.
* `cosetRep_eq_iff`: two elements have one representative exactly when they
  lie in one left coset. This is what makes the enumeration of `G/H` by least
  member a function of the coset.
* `coset_pair_iff`: for `n ∈ N_G(H)`, `η n⁻¹ H = g⁻¹ κ H` exactly when
  `κ n H = g η H` (with `η = r'H`, `κ = rH`). This is the commutation
  `L_H(x) R_H(y) = R_H(y) L_H(x)` of §4.49 read on one entry, and it is where
  the normalizer premise is used: for a term outside `N_G(H)` it fails.
* `dotPar_parity_count`: the overlap of two rows whose entries are parities of
  counts has the parity of the number of matching pairs of terms. The two
  blocks an `X`-row and a `Z`-row share therefore count the same pairs
  (`dotPar_coset_inv_inv`), so their overlap is even.
* The matrix identities of §4.49, entrywise over the representatives:
  `cosetLeft_transpose` (`L_H(x)ᵀ = L_H(x*)`, every subgroup),
  `cosetRight_transpose` (`R_H(y)ᵀ = R_H(y*)`, `y` over `N_G(H)`) and
  `cosetLeftRight_commute` (`L_H(x) R_H(y) = R_H(y) L_H(x)` over `F₂`, `y` over
  `N_G(H)`), on the entries `cosetLeftEntry`, `cosetRightEntry` and the
  product `cosetMatMul`.
* `cosetLift_naturalOrthogonal` and `wf_cosetLiftState`: pairwise even
  cross-sector overlap of the natural rows and well-formedness of the
  constructed state, for every subgroup and every pair of matrices whose second
  factor lies over the normalizer.
* `evalExpr_liftCoset_wf` and `evalExpr_liftCoset_n`: every evaluation of
  `lift_{G;H}(A, B)` is well-formed with `n = [G:H] (n_A n_B + m_A m_B)`,
  `[G:H]` being the number of left cosets.

* `cosetLiftState_trivial` and `tableCosetLiftState_nil`: the row-for-row
  conservativity of §4.49 for `H = {e}`. With no generators the coset lift is
  the regular lift `tableLiftState`, for every typed table.

The `H = G` half of §4.49 *Conservativity* (`hgp` of the parity-reduced
matrices) has no theorem here. The agreement of the typing checks with the
consumer's generator-only normalizer check is not mechanized; it is tested in
`machine/test_constructors.py`.
-/

namespace CodeCalculus

/-! ## The premises over a finite group -/

/-- `inH` is the membership test of a subgroup of `G`. -/
structure SubgroupPred (G : FiniteGroup) (inH : Nat → Bool) : Prop where
  e_mem : inH G.e = true
  mul_mem : ∀ a b, a < G.order → b < G.order → inH a = true → inH b = true →
    inH (G.mul a b) = true
  inv_mem : ∀ a, a < G.order → inH a = true → inH (G.inv a) = true

/-- `n ∈ N_G(H)`: conjugation by `n` and by `n⁻¹` keeps `H` inside `H`. -/
def NormalizesPred (G : FiniteGroup) (inH : Nat → Bool) (n : Nat) : Prop :=
  ∀ h, h < G.order → inH h = true →
    inH (G.mul (G.mul (G.inv n) h) n) = true ∧ inH (G.mul (G.mul n h) (G.inv n)) = true

/-! ## Left cosets -/

section Cosets

variable {G : FiniteGroup} {inH : Nat → Bool}

theorem cosetRel_refl (hH : SubgroupPred G inH) {u : Nat} (hu : u < G.order) :
    cosetRel G inH u u = true := by
  unfold cosetRel
  rw [G.h_inv_mul u hu]
  exact hH.e_mem

theorem cosetRel_symm (hH : SubgroupPred G inH) {u v : Nat}
    (hu : u < G.order) (hv : v < G.order) (h : cosetRel G inH u v = true) :
    cosetRel G inH v u = true := by
  unfold cosetRel at h ⊢
  have hiu : G.inv u < G.order := G.h_inv_lt u hu
  have hi := hH.inv_mem _ (G.h_mul_lt _ _ hiu hv) h
  rw [G.inv_mul hiu hv, G.inv_inv hu] at hi
  exact hi

theorem cosetRel_trans (hH : SubgroupPred G inH) {u v w : Nat}
    (hu : u < G.order) (hv : v < G.order) (hw : w < G.order)
    (h1 : cosetRel G inH u v = true) (h2 : cosetRel G inH v w = true) :
    cosetRel G inH u w = true := by
  unfold cosetRel at h1 h2 ⊢
  have hiu : G.inv u < G.order := G.h_inv_lt u hu
  have hiv : G.inv v < G.order := G.h_inv_lt v hv
  have hm := hH.mul_mem _ _ (G.h_mul_lt _ _ hiu hv) (G.h_mul_lt _ _ hiv hw) h1 h2
  have heq : G.mul (G.mul (G.inv u) v) (G.mul (G.inv v) w) = G.mul (G.inv u) w := by
    calc
      G.mul (G.mul (G.inv u) v) (G.mul (G.inv v) w)
          = G.mul (G.inv u) (G.mul v (G.mul (G.inv v) w)) :=
            G.h_assoc _ _ _ hiu hv (G.h_mul_lt _ _ hiv hw)
      _ = G.mul (G.inv u) (G.mul (G.mul v (G.inv v)) w) := by
            rw [G.h_assoc _ _ _ hv hiv hw]
      _ = G.mul (G.inv u) (G.mul G.e w) := by rw [G.h_mul_inv v hv]
      _ = G.mul (G.inv u) w := by rw [G.h_e_mul w hw]
  rw [heq] at hm
  exact hm

/-- The first element satisfying `p` depends on `p` only through its values
    on the list. -/
theorem firstWhere_congr (p q : Nat → Bool) :
    ∀ l : List Nat, (∀ x ∈ l, p x = q x) → firstWhere p l = firstWhere q l
  | [], _ => rfl
  | x :: xs, h => by
      have hx := h x List.mem_cons_self
      show (if p x = true then x else firstWhere p xs) =
        (if q x = true then x else firstWhere q xs)
      rw [hx, firstWhere_congr p q xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem cosetRep_spec (hH : SubgroupPred G inH) {u : Nat} (hu : u < G.order) :
    cosetRep G inH u < G.order ∧ cosetRel G inH (cosetRep G inH u) u = true :=
  firstWhere_range (List.any_eq_true.mpr ⟨u, List.mem_range.mpr hu, cosetRel_refl hH hu⟩)

theorem cosetRep_eq_of_rel (hH : SubgroupPred G inH) {u v : Nat}
    (hu : u < G.order) (hv : v < G.order) (h : cosetRel G inH u v = true) :
    cosetRep G inH u = cosetRep G inH v := by
  unfold cosetRep
  apply firstWhere_congr
  intro c hc
  have hc' : c < G.order := List.mem_range.mp hc
  cases hcu : cosetRel G inH c u with
  | true =>
      exact (cosetRel_trans hH hc' hu hv hcu h).symm
  | false =>
      cases hcv : cosetRel G inH c v with
      | true =>
          have := cosetRel_trans hH hc' hv hu hcv (cosetRel_symm hH hu hv h)
          rw [hcu] at this
          exact absurd this Bool.false_ne_true
      | false => rfl

theorem cosetRel_of_rep_eq (hH : SubgroupPred G inH) {u v : Nat}
    (hu : u < G.order) (hv : v < G.order) (h : cosetRep G inH u = cosetRep G inH v) :
    cosetRel G inH u v = true := by
  have h1 := cosetRep_spec hH hu
  have h2 := cosetRep_spec hH hv
  rw [h] at h1
  exact cosetRel_trans hH hu h2.1 hv (cosetRel_symm hH h2.1 hu h1.2) h2.2

/-- Two elements have one representative exactly when they lie in one left
    coset. -/
theorem cosetRep_eq_iff (hH : SubgroupPred G inH) {u v : Nat}
    (hu : u < G.order) (hv : v < G.order) :
    cosetRep G inH u = cosetRep G inH v ↔ cosetRel G inH u v = true :=
  ⟨cosetRel_of_rep_eq hH hu hv, cosetRep_eq_of_rel hH hu hv⟩

theorem cosetRep_mem_reps (hH : SubgroupPred G inH) {u : Nat} (hu : u < G.order) :
    cosetRep G inH u ∈ cosetReps G inH := by
  have hs := cosetRep_spec hH hu
  unfold cosetReps
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hs.1, ?_⟩
  exact beq_iff_eq.mpr (cosetRep_eq_of_rel hH hs.1 hu hs.2)

theorem nodup_cosetReps (G : FiniteGroup) (inH : Nat → Bool) : (cosetReps G inH).Nodup :=
  nodup_filter_cf _ _ (nodup_range_cf G.order)

theorem lt_of_mem_cosetReps {c : Nat} (hc : c ∈ cosetReps G inH) : c < G.order :=
  List.mem_range.mp (List.mem_filter.mp hc).1

/-! ## The normalizer premise on one entry -/

/-- For `n ∈ N_G(H)`: `n w⁻¹ ∈ H` exactly when `n⁻¹ w ∈ H`. -/
theorem normalizes_swap (hH : SubgroupPred G inH) {n w : Nat}
    (hn : n < G.order) (hw : w < G.order) (hN : NormalizesPred G inH n) :
    inH (G.mul n (G.inv w)) = true ↔ inH (G.mul (G.inv n) w) = true := by
  have hin : G.inv n < G.order := G.h_inv_lt n hn
  have hiw : G.inv w < G.order := G.h_inv_lt w hw
  constructor
  · intro h
    -- `(n w⁻¹)⁻¹ = w n⁻¹`, then `n⁻¹ (w n⁻¹) n = n⁻¹ w`.
    have h1 := hH.inv_mem _ (G.h_mul_lt _ _ hn hiw) h
    rw [G.inv_mul hn hiw, G.inv_inv hw] at h1
    have h2 := (hN _ (G.h_mul_lt _ _ hw hin) h1).1
    have heq : G.mul (G.mul (G.inv n) (G.mul w (G.inv n))) n = G.mul (G.inv n) w := by
      calc
        G.mul (G.mul (G.inv n) (G.mul w (G.inv n))) n
            = G.mul (G.inv n) (G.mul (G.mul w (G.inv n)) n) :=
              G.h_assoc _ _ _ hin (G.h_mul_lt _ _ hw hin) hn
        _ = G.mul (G.inv n) (G.mul w (G.mul (G.inv n) n)) := by
              rw [G.h_assoc _ _ _ hw hin hn]
        _ = G.mul (G.inv n) (G.mul w G.e) := by rw [G.h_inv_mul n hn]
        _ = G.mul (G.inv n) w := by rw [G.h_mul_e w hw]
    rw [heq] at h2
    exact h2
  · intro h
    -- `n (n⁻¹ w) n⁻¹ = w n⁻¹`, then `(w n⁻¹)⁻¹ = n w⁻¹`.
    have h1 := (hN _ (G.h_mul_lt _ _ hin hw) h).2
    have heq : G.mul (G.mul n (G.mul (G.inv n) w)) (G.inv n) = G.mul w (G.inv n) := by
      calc
        G.mul (G.mul n (G.mul (G.inv n) w)) (G.inv n)
            = G.mul (G.mul (G.mul n (G.inv n)) w) (G.inv n) := by
              rw [G.h_assoc _ _ _ hn hin hw]
        _ = G.mul (G.mul G.e w) (G.inv n) := by rw [G.h_mul_inv n hn]
        _ = G.mul w (G.inv n) := by rw [G.h_e_mul w hw]
    rw [heq] at h1
    have h2 := hH.inv_mem _ (G.h_mul_lt _ _ hw hin) h1
    rw [G.inv_mul hw hin, G.inv_inv hn] at h2
    exact h2

/-- One entry of `L_H(x) R_H(y) = R_H(y) L_H(x)` (§4.49): for `n ∈ N_G(H)`,
    `r' n⁻¹ H = g⁻¹ r H` exactly when `r n H = g r' H`. -/
theorem coset_pair_iff (hH : SubgroupPred G inH) {g n r r' : Nat}
    (hg : g < G.order) (hn : n < G.order) (hr : r < G.order) (hr' : r' < G.order)
    (hN : NormalizesPred G inH n) :
    cosetRep G inH (G.mul r' (G.inv n)) = cosetRep G inH (G.mul (G.inv g) r) ↔
      cosetRep G inH (G.mul r n) = cosetRep G inH (G.mul g r') := by
  have hin : G.inv n < G.order := G.h_inv_lt n hn
  have hig : G.inv g < G.order := G.h_inv_lt g hg
  have hir : G.inv r < G.order := G.h_inv_lt r hr
  have hir' : G.inv r' < G.order := G.h_inv_lt r' hr'
  have hgr' : G.mul g r' < G.order := G.h_mul_lt _ _ hg hr'
  -- `w = r⁻¹ g r'`.
  have hw : G.mul (G.inv r) (G.mul g r') < G.order := G.h_mul_lt _ _ hir hgr'
  rw [cosetRep_eq_iff hH (G.h_mul_lt _ _ hr' hin) (G.h_mul_lt _ _ hig hr),
    cosetRep_eq_iff hH (G.h_mul_lt _ _ hr hn) hgr']
  unfold cosetRel
  -- `(r' n⁻¹)⁻¹ (g⁻¹ r) = n w⁻¹`.
  have hl : G.mul (G.inv (G.mul r' (G.inv n))) (G.mul (G.inv g) r) =
      G.mul n (G.inv (G.mul (G.inv r) (G.mul g r'))) := by
    rw [G.inv_mul hr' hin, G.inv_inv hn, G.inv_mul hir hgr', G.inv_inv hr,
      G.inv_mul hg hr']
    calc
      G.mul (G.mul n (G.inv r')) (G.mul (G.inv g) r)
          = G.mul n (G.mul (G.inv r') (G.mul (G.inv g) r)) :=
            G.h_assoc _ _ _ hn hir' (G.h_mul_lt _ _ hig hr)
      _ = G.mul n (G.mul (G.mul (G.inv r') (G.inv g)) r) := by
            rw [G.h_assoc _ _ _ hir' hig hr]
  -- `(r n)⁻¹ (g r') = n⁻¹ w`.
  have hr2 : G.mul (G.inv (G.mul r n)) (G.mul g r') =
      G.mul (G.inv n) (G.mul (G.inv r) (G.mul g r')) := by
    rw [G.inv_mul hr hn]
    exact G.h_assoc _ _ _ hin hir hgr'
  rw [hl, hr2]
  exact normalizes_swap hH hn hw hN

end Cosets

/-! ## Overlaps of rows of parities -/

theorem parity_and_eq (a b : Nat) :
    (if (a % 2 == 1 && b % 2 == 1) = true then 1 else 0) = a * b % 2 := by
  rw [Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rw [ha, hb] <;> rfl

theorem parity_filter_length {α : Type} (P Q : α → Nat) : ∀ L : List α,
    (L.filter (fun c => P c % 2 == 1 && Q c % 2 == 1)).length % 2 =
      (L.map (fun c => P c * Q c)).sum % 2
  | [] => rfl
  | c :: L => by
      have ih := parity_filter_length P Q L
      have hc := parity_and_eq (P c) (Q c)
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      split
      · rename_i h
        rw [if_pos h] at hc
        rw [List.length_cons]
        have := Nat.mod_lt (P c * Q c) (by decide : 0 < 2)
        omega
      · rename_i h
        rw [if_neg h] at hc
        omega

theorem sum_map_add_gen {α : Type} (a b : α → Nat) : ∀ L : List α,
    (L.map (fun c => a c + b c)).sum = (L.map a).sum + (L.map b).sum
  | [] => rfl
  | c :: L => by
      rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        List.sum_cons, sum_map_add_gen a b L]
      omega

/-- `∑_{c ∈ L} |{g ∈ xs : f g = c}| · Q c = ∑_{g ∈ xs} Q (f g)` when `L` is
    repeat-free and holds every value of `f` on `xs`. -/
theorem sum_count_mul (L : List Nat) (hL : L.Nodup) (f : Nat → Nat) (Q : Nat → Nat) :
    ∀ xs : List Nat, (∀ g ∈ xs, f g ∈ L) →
      (L.map (fun c => (xs.filter (fun g => f g == c)).length * Q c)).sum =
        (xs.map (fun g => Q (f g))).sum
  | [], _ => sum_map_zero _ L (fun c _ => by rw [List.filter_nil, List.length_nil, Nat.zero_mul])
  | g :: xs, hf => by
      have ih := sum_count_mul L hL f Q xs (fun g' hg' => hf g' (List.mem_cons_of_mem g hg'))
      have hsplit : (L.map (fun c => ((g :: xs).filter (fun g => f g == c)).length * Q c)) =
          L.map (fun c => (if c = f g then Q (f g) else 0) +
            (xs.filter (fun g => f g == c)).length * Q c) := by
        apply List.map_congr_left
        intro c _
        rw [List.filter_cons]
        rcases Decidable.em (c = f g) with hcg | hcg
        · rw [if_pos (beq_iff_eq.mpr hcg.symm), if_pos hcg, List.length_cons, Nat.succ_mul,
            hcg]
          omega
        · rw [if_neg (fun h => hcg (beq_iff_eq.mp h).symm), if_neg hcg, Nat.zero_add]
      rw [hsplit, sum_map_add_gen, ih, List.map_cons, List.sum_cons,
        sum_map_point (f g) (Q (f g)) _ L hL (hf g List.mem_cons_self) (fun _ _ => rfl)]

/-- The overlap of two rows whose entries are the parities of counts has the
    parity of the number of matching pairs. -/
theorem dotPar_parity_count (L : List Nat) (hL : L.Nodup) (xs ys : List Nat)
    (f f' : Nat → Nat) (hf : ∀ g ∈ xs, f g ∈ L) :
    dotPar (L.map (fun c => (xs.filter (fun g => f g == c)).length % 2 == 1))
        (L.map (fun c => (ys.filter (fun n => f' n == c)).length % 2 == 1)) % 2 =
      (xs.map (fun g => (ys.filter (fun n => f' n == f g)).length)).sum % 2 := by
  rw [dotPar_map_map_gen, parity_filter_length, sum_count_mul L hL f _ xs hf]

theorem sum_map_congr_gen {α : Type} (F F' : α → Nat) (L : List α)
    (h : ∀ p ∈ L, F p = F' p) : (L.map F).sum = (L.map F').sum := by
  rw [List.map_congr_left h]

/-! ## The two shared blocks -/

section Blocks

variable {G : FiniteGroup} {inH : Nat → Bool}

theorem length_cosetLeftRow (G : FiniteGroup) (inH : Nat → Bool) (x : List Nat) (r : Nat) :
    (cosetLeftRow G inH x r).length = (cosetReps G inH).length := by
  unfold cosetLeftRow
  rw [List.length_map]

theorem length_cosetRightRow (G : FiniteGroup) (inH : Nat → Bool) (y : List Nat) (r : Nat) :
    (cosetRightRow G inH y r).length = (cosetReps G inH).length := by
  unfold cosetRightRow
  rw [List.length_map]

theorem mod_order_lt (G : FiniteGroup) (t : Nat) : t % G.order < G.order :=
  Nat.mod_lt t (Nat.lt_of_le_of_lt (Nat.zero_le _) G.h_e)

/-- `⟨R_H(y*)_r, L_H(x*)_{r'}⟩ ≡ ⟨L_H(x)_r, R_H(y)_{r'}⟩ (mod 2)` for `y`
    supported on `N_G(H)` (§4.49, *Pairwise even overlap*). -/
theorem dotPar_coset_inv_inv (hH : SubgroupPred G inH) (x y : List Nat)
    (hy : ∀ n ∈ y, NormalizesPred G inH (n % G.order)) {r r' : Nat}
    (hr : r < G.order) (hr' : r' < G.order) :
    dotPar (cosetRightRow G inH (cayleyInv G y) r) (cosetLeftRow G inH (cayleyInv G x) r') % 2 =
      dotPar (cosetLeftRow G inH x r) (cosetRightRow G inH y r') % 2 := by
  rw [dotPar_comm]
  unfold cosetLeftRow cosetRightRow
  rw [dotPar_parity_count _ (nodup_cosetReps G inH) _ _ _ _ (fun m _ =>
      cosetRep_mem_reps hH (G.h_mul_lt _ _ (G.h_inv_lt _ (mod_order_lt G m)) hr')),
    dotPar_parity_count _ (nodup_cosetReps G inH) _ _ _ _ (fun g _ =>
      cosetRep_mem_reps hH (G.h_mul_lt _ _ (G.h_inv_lt _ (mod_order_lt G g)) hr))]
  unfold cayleyInv
  rw [List.map_map]
  congr 1
  apply sum_map_congr_gen
  intro g _
  have hg : g % G.order < G.order := mod_order_lt G g
  have hig : G.inv (g % G.order) < G.order := G.h_inv_lt _ hg
  show (List.filter _ (List.map _ y)).length = _
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro n hn
  have hn' : n % G.order < G.order := mod_order_lt G n
  have hin : G.inv (n % G.order) < G.order := G.h_inv_lt _ hn'
  show (cosetRep G inH (G.mul r (G.inv (G.inv (n % G.order) % G.order))) ==
      cosetRep G inH (G.mul (G.inv (G.inv (g % G.order) % G.order)) r')) =
    (cosetRep G inH (G.mul r' (G.inv (n % G.order))) ==
      cosetRep G inH (G.mul (G.inv (g % G.order)) r))
  rw [Nat.mod_eq_of_lt hin, Nat.mod_eq_of_lt hig, G.inv_inv hn', G.inv_inv hg]
  exact beq_congr_of_iff (coset_pair_iff hH hg hn' hr hr' (hy n hn)).symm

end Blocks

/-! ## The matrix identities of §4.49

`L_H(x)` and `R_H(y)` are `Ω × Ω` matrices over `F₂`, rows and columns
indexed by the coset representatives `cosetReps`. `cosetLeftEntry G inH x r c`
is the entry in row `r`, column `c`, so `cosetLeftRow G inH x r` is row `r`
(`cosetLeftRow_eq`); the same for `R_H(y)`. The product of two such matrices
is read entrywise (`cosetMatMul`). The identities are stated for
representatives `r, c`, which index the rows and columns. -/

section MatrixIdentities

variable {G : FiniteGroup} {inH : Nat → Bool}

/-- Entry `(r, c)` of `L_H(x)`: the parity of the number of terms `g` of `x`
    with `g⁻¹ r ∈ c H`, that is `g c H = r H`. -/
def cosetLeftEntry (G : FiniteGroup) (inH : Nat → Bool) (x : List Nat) (r c : Nat) : Bool :=
  (x.filter (fun g => cosetRep G inH (G.mul (G.inv (g % G.order)) r) == c)).length % 2 == 1

/-- Entry `(r, c)` of `R_H(y)`: the parity of the number of terms `n` of `y`
    with `r n⁻¹ ∈ c H`, that is `c n H = r H`. -/
def cosetRightEntry (G : FiniteGroup) (inH : Nat → Bool) (y : List Nat) (r c : Nat) : Bool :=
  (y.filter (fun n => cosetRep G inH (G.mul r (G.inv (n % G.order))) == c)).length % 2 == 1

theorem cosetLeftRow_eq (G : FiniteGroup) (inH : Nat → Bool) (x : List Nat) (r : Nat) :
    cosetLeftRow G inH x r = (cosetReps G inH).map (cosetLeftEntry G inH x r) := rfl

theorem cosetRightRow_eq (G : FiniteGroup) (inH : Nat → Bool) (y : List Nat) (r : Nat) :
    cosetRightRow G inH y r = (cosetReps G inH).map (cosetRightEntry G inH y r) := rfl

/-- Entry `(r, c)` of the product `M N` of two `Ω × Ω` matrices over `F₂`. -/
def cosetMatMul (G : FiniteGroup) (inH : Nat → Bool) (M N : Nat → Nat → Bool) (r c : Nat) :
    Nat :=
  dotPar ((cosetReps G inH).map (M r)) ((cosetReps G inH).map (fun m => N m c)) % 2

theorem cosetRep_of_mem_reps {c : Nat} (hc : c ∈ cosetReps G inH) : cosetRep G inH c = c :=
  beq_iff_eq.mp (List.mem_filter.mp hc).2

/-- `inH w ↔ inH w⁻¹` in a subgroup. -/
theorem inH_inv_iff (hH : SubgroupPred G inH) {w : Nat} (hw : w < G.order) :
    inH (G.inv w) = true ↔ inH w = true := by
  constructor
  · intro h
    have := hH.inv_mem _ (G.h_inv_lt w hw) h
    rwa [G.inv_inv hw] at this
  · exact hH.inv_mem w hw

/-- **`L_H(x)ᵀ = L_H(x*)`** (§4.49): entry `(r, c)` of `L_H(x*)` is entry
    `(c, r)` of `L_H(x)`, for every subgroup `H`. -/
theorem cosetLeft_transpose (hH : SubgroupPred G inH) (x : List Nat) {r c : Nat}
    (hr : r ∈ cosetReps G inH) (hc : c ∈ cosetReps G inH) :
    cosetLeftEntry G inH (cayleyInv G x) r c = cosetLeftEntry G inH x c r := by
  have hr' := lt_of_mem_cosetReps hr
  have hc' := lt_of_mem_cosetReps hc
  unfold cosetLeftEntry cayleyInv
  rw [List.filter_map, List.length_map]
  congr 3
  apply List.filter_congr
  intro g _
  have hu : g % G.order < G.order := mod_order_lt G g
  have hiu : G.inv (g % G.order) < G.order := G.h_inv_lt _ hu
  show (cosetRep G inH (G.mul (G.inv (G.inv (g % G.order) % G.order)) r) == c) =
    (cosetRep G inH (G.mul (G.inv (g % G.order)) c) == r)
  rw [Nat.mod_eq_of_lt hiu, G.inv_inv hu]
  apply beq_congr_of_iff
  have hur : G.mul (g % G.order) r < G.order := G.h_mul_lt _ _ hu hr'
  have huc : G.mul (G.inv (g % G.order)) c < G.order := G.h_mul_lt _ _ hiu hc'
  conv => lhs; rhs; rw [← cosetRep_of_mem_reps hc]
  conv => rhs; rhs; rw [← cosetRep_of_mem_reps hr]
  rw [cosetRep_eq_iff hH hur hc', cosetRep_eq_iff hH huc hr']
  unfold cosetRel
  -- `(u r)⁻¹ c` and `(u⁻¹ c)⁻¹ r` are inverse to each other.
  have hw : G.mul (G.inv (G.mul (g % G.order) r)) c < G.order :=
    G.h_mul_lt _ _ (G.h_inv_lt _ hur) hc'
  have heq : G.inv (G.mul (G.inv (G.mul (g % G.order) r)) c) =
      G.mul (G.inv (G.mul (G.inv (g % G.order)) c)) r := by
    rw [G.inv_mul (G.h_inv_lt _ hur) hc', G.inv_inv hur, G.inv_mul hiu hc', G.inv_inv hu,
      G.h_assoc _ _ _ (G.h_inv_lt _ hc') hu hr']
  rw [← heq]
  exact (inH_inv_iff hH hw).symm

/-- **`R_H(y)ᵀ = R_H(y*)`** (§4.49): entry `(r, c)` of `R_H(y*)` is entry
    `(c, r)` of `R_H(y)`, for `y` supported on `N_G(H)`. -/
theorem cosetRight_transpose (hH : SubgroupPred G inH) (y : List Nat)
    (hy : ∀ n ∈ y, NormalizesPred G inH (n % G.order)) {r c : Nat}
    (hr : r ∈ cosetReps G inH) (hc : c ∈ cosetReps G inH) :
    cosetRightEntry G inH (cayleyInv G y) r c = cosetRightEntry G inH y c r := by
  have hr' := lt_of_mem_cosetReps hr
  have hc' := lt_of_mem_cosetReps hc
  have hir : G.inv r < G.order := G.h_inv_lt r hr'
  have hic : G.inv c < G.order := G.h_inv_lt c hc'
  unfold cosetRightEntry cayleyInv
  rw [List.filter_map, List.length_map]
  congr 3
  apply List.filter_congr
  intro n hn
  have hm : n % G.order < G.order := mod_order_lt G n
  have him : G.inv (n % G.order) < G.order := G.h_inv_lt _ hm
  show (cosetRep G inH (G.mul r (G.inv (G.inv (n % G.order) % G.order))) == c) =
    (cosetRep G inH (G.mul c (G.inv (n % G.order))) == r)
  rw [Nat.mod_eq_of_lt him, G.inv_inv hm]
  apply beq_congr_of_iff
  have hrm : G.mul r (n % G.order) < G.order := G.h_mul_lt _ _ hr' hm
  have hcm : G.mul c (G.inv (n % G.order)) < G.order := G.h_mul_lt _ _ hc' him
  conv => lhs; rhs; rw [← cosetRep_of_mem_reps hc]
  conv => rhs; rhs; rw [← cosetRep_of_mem_reps hr]
  rw [cosetRep_eq_iff hH hrm hc', cosetRep_eq_iff hH hcm hr']
  unfold cosetRel
  -- `(r m)⁻¹ c = m⁻¹ (r⁻¹ c)` and `(c m⁻¹)⁻¹ r = m (r⁻¹ c)⁻¹`.
  have hw : G.mul (G.inv r) c < G.order := G.h_mul_lt _ _ hir hc'
  have e1 : G.mul (G.inv (G.mul r (n % G.order))) c =
      G.mul (G.inv (n % G.order)) (G.mul (G.inv r) c) := by
    rw [G.inv_mul hr' hm, G.h_assoc _ _ _ him hir hc']
  have e2 : G.mul (G.inv (G.mul c (G.inv (n % G.order)))) r =
      G.mul (n % G.order) (G.inv (G.mul (G.inv r) c)) := by
    rw [G.inv_mul hc' him, G.inv_inv hm, G.inv_mul hir hc', G.inv_inv hr',
      G.h_assoc _ _ _ hm hic hr']
  rw [e1, e2]
  exact (normalizes_swap hH hm hw (hy n hn)).symm

/-- The normalizer is closed under inverses. -/
theorem normalizesPred_inv {n : Nat} (hn : n < G.order) (hN : NormalizesPred G inH n) :
    NormalizesPred G inH (G.inv n) := by
  intro h hh hin
  rw [G.inv_inv hn]
  exact ⟨(hN h hh hin).2, (hN h hh hin).1⟩

theorem cosetRightRow_inv_inv (y : List Nat) (r : Nat) :
    cosetRightRow G inH (cayleyInv G (cayleyInv G y)) r = cosetRightRow G inH y r := by
  unfold cosetRightRow cayleyInv
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  rw [List.filter_map, List.length_map]
  congr 3
  apply List.filter_congr
  intro n _
  have hm : n % G.order < G.order := mod_order_lt G n
  have him : G.inv (n % G.order) < G.order := G.h_inv_lt _ hm
  show (cosetRep G inH (G.mul r (G.inv (G.inv (G.inv (n % G.order) % G.order) % G.order))) ==
      c) = _
  rw [Nat.mod_eq_of_lt him, G.inv_inv hm, Nat.mod_eq_of_lt hm]

/-- **`L_H(x) R_H(y) = R_H(y) L_H(x)`** (§4.49), entrywise over `F₂`, for `y`
    supported on `N_G(H)`. Column `c` of `R_H(y)` is row `c` of `R_H(y*)` and
    column `c` of `L_H(x)` is row `c` of `L_H(x*)` (the two transposes); the
    two products then agree by `dotPar_coset_inv_inv`, which is where the
    normalizer premise is used. -/
theorem cosetLeftRight_commute (hH : SubgroupPred G inH) (x y : List Nat)
    (hy : ∀ n ∈ y, NormalizesPred G inH (n % G.order)) {r c : Nat}
    (hr : r ∈ cosetReps G inH) (hc : c ∈ cosetReps G inH) :
    cosetMatMul G inH (cosetLeftEntry G inH x) (cosetRightEntry G inH y) r c =
      cosetMatMul G inH (cosetRightEntry G inH y) (cosetLeftEntry G inH x) r c := by
  unfold cosetMatMul
  have hcolR : (cosetReps G inH).map (fun m => cosetRightEntry G inH y m c) =
      cosetRightRow G inH (cayleyInv G y) c :=
    List.map_congr_left fun m hm => (cosetRight_transpose hH y hy hc hm).symm
  have hcolL : (cosetReps G inH).map (fun m => cosetLeftEntry G inH x m c) =
      cosetLeftRow G inH (cayleyInv G x) c :=
    List.map_congr_left fun m hm => (cosetLeft_transpose hH x hc hm).symm
  rw [hcolR, hcolL, ← cosetLeftRow_eq, ← cosetRightRow_eq]
  have hy' : ∀ n ∈ cayleyInv G y, NormalizesPred G inH (n % G.order) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    have hm' : m % G.order < G.order := mod_order_lt G m
    rw [Nat.mod_eq_of_lt (G.h_inv_lt _ hm')]
    exact normalizesPred_inv hm' (hy m hm)
  have h := dotPar_coset_inv_inv hH x (cayleyInv G y) hy'
    (lt_of_mem_cosetReps hr) (lt_of_mem_cosetReps hc)
  rw [cosetRightRow_inv_inv] at h
  exact h.symm

end MatrixIdentities

/-! ## The natural rows -/

theorem length_cosetLiftBlock (G : FiniteGroup) (inH : Nat → Bool) (m n : Nat)
    (f : Nat × Nat → List Bool) (hf : ∀ p, (f p).length = (cosetReps G inH).length) :
    ((indexPairs m n).flatMap f).length = m * n * (cosetReps G inH).length := by
  rw [length_flatMap_const f _ _ (fun p _ => hf p), length_indexPairs]

theorem length_cosetLiftXVector (G : FiniteGroup) (inH : Nat → Bool)
    (A B : List (List (List Nat))) (aj : Nat × Nat) (r : Nat) :
    (cosetLiftXVector G inH A B aj r).length = cosetLiftQubits G inH A B := by
  unfold cosetLiftXVector cosetLiftQubits
  rw [List.length_append,
    length_cosetLiftBlock G inH _ _ _ (fun _ => by
      split; exact length_cosetLeftRow ..; exact List.length_replicate),
    length_cosetLiftBlock G inH _ _ _ (fun _ => by
      split; exact length_cosetRightRow ..; exact List.length_replicate),
    ← Nat.add_mul, Nat.mul_comm]

theorem length_cosetLiftZVector (G : FiniteGroup) (inH : Nat → Bool)
    (A B : List (List (List Nat))) (ib : Nat × Nat) (r : Nat) :
    (cosetLiftZVector G inH A B ib r).length = cosetLiftQubits G inH A B := by
  unfold cosetLiftZVector cosetLiftQubits
  rw [List.length_append,
    length_cosetLiftBlock G inH _ _ _ (fun _ => by
      split; exact length_cosetRightRow ..; exact List.length_replicate),
    length_cosetLiftBlock G inH _ _ _ (fun _ => by
      split; exact length_cosetLeftRow ..; exact List.length_replicate),
    ← Nat.add_mul, Nat.mul_comm]

/-- §4.49: the natural `X`- and `Z`-rows of the coset lift have pairwise even
    overlap, for every subgroup `H ≤ G` and every pair of matrices whose second
    factor has its terms in `N_G(H)`. -/
theorem cosetLift_naturalOrthogonal (G : FiniteGroup) (inH : Nat → Bool)
    (hH : SubgroupPred G inH) (A B : List (List (List Nat)))
    (hB : ∀ b j, ∀ n ∈ cayleyEntry B b j, NormalizesPred G inH (n % G.order)) :
    NaturalOrthogonal (naturalRows (cosetLiftQubits G inH A B)
      (cosetLiftVectors G inH A B)) := by
  unfold cosetLiftVectors
  apply naturalOrthogonal_of_cross
  · intro v hv
    obtain ⟨aj, _, hm⟩ := List.mem_flatMap.mp hv
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm
    exact length_cosetLiftXVector G inH A B aj r
  · intro v hv
    obtain ⟨ib, _, hm⟩ := List.mem_flatMap.mp hv
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm
    exact length_cosetLiftZVector G inH A B ib r
  · intro vx hvx vz hvz
    obtain ⟨aj, haj, hmx⟩ := List.mem_flatMap.mp hvx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmx
    obtain ⟨ib, hib, hmz⟩ := List.mem_flatMap.mp hvz
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hmz
    obtain ⟨a, j⟩ := aj
    obtain ⟨i, b⟩ := ib
    have haj' := mem_indexPairs.mp haj
    have hib' := mem_indexPairs.mp hib
    unfold cosetLiftXVector cosetLiftZVector
    rw [dotPar_append _ _ _ _ (by
      rw [length_cosetLiftBlock G inH _ _ _ (fun _ => by
          split; exact length_cosetLeftRow ..; exact List.length_replicate),
        length_cosetLiftBlock G inH _ _ _ (fun _ => by
          split; exact length_cosetRightRow ..; exact List.length_replicate)])]
    rw [dotPar_point_blocks (cosetReps G inH).length _ _ (i, j)
        (mem_indexPairs.mpr ⟨hib'.1, haj'.2⟩) (fun ij => ij.2 = j) (fun ij => ij.1 = i)
        (fun ij => cosetLeftRow G inH (cayleyEntry A a ij.1) r)
        (fun ij => cosetRightRow G inH (cayleyEntry B b ij.2) r')
        (fun _ => length_cosetLeftRow ..) (fun _ => length_cosetRightRow ..)
        (fun p => ⟨fun hp => Prod.ext hp.2 hp.1, fun hp => by rw [hp]; exact ⟨rfl, rfl⟩⟩),
      dotPar_point_blocks (cosetReps G inH).length _ _ (a, b)
        (mem_indexPairs.mpr ⟨haj'.1, hib'.2⟩) (fun ab => ab.1 = a) (fun ab => ab.2 = b)
        (fun ab => cosetRightRow G inH (cayleyInv G (cayleyEntry B ab.2 j)) r)
        (fun ab => cosetLeftRow G inH (cayleyInv G (cayleyEntry A ab.1 i)) r')
        (fun _ => length_cosetRightRow ..) (fun _ => length_cosetLeftRow ..)
        (fun p => ⟨fun hp => Prod.ext hp.1 hp.2, fun hp => by rw [hp]; exact ⟨rfl, rfl⟩⟩)]
    have hswap := dotPar_coset_inv_inv hH (cayleyEntry A a i) (cayleyEntry B b j)
      (hB b j) (lt_of_mem_cosetReps hr) (lt_of_mem_cosetReps hr')
    show (dotPar (cosetLeftRow G inH (cayleyEntry A a i) r)
        (cosetRightRow G inH (cayleyEntry B b j) r') +
      dotPar (cosetRightRow G inH (cayleyInv G (cayleyEntry B b j)) r)
        (cosetLeftRow G inH (cayleyInv G (cayleyEntry A a i)) r')) % 2 = 0
    omega

/-- Well-formedness of the coset lift over a finite group (§4.49,
    `OBL-WELL-FORMEDNESS-PRESERVATION` for this input class). -/
theorem wf_cosetLiftState (G : FiniteGroup) (inH : Nat → Bool) (hH : SubgroupPred G inH)
    (A B : List (List (List Nat)))
    (hB : ∀ b j, ∀ n ∈ cayleyEntry B b j, NormalizesPred G inH (n % G.order)) :
    EncodingWellFormed (cosetLiftState G inH A B) :=
  wf_constructedState _ _ (cosetLift_naturalOrthogonal G inH hH A B hB)

/-! ## The typing checks over a table -/

theorem subgroupTest_of_mem {t : List (List Nat)} {gens : List Nat} {a : Nat}
    (h : subgroupTest t gens a = true) : a ∈ subgroupMembers t gens :=
  List.contains_iff_mem.mp h

/-- The subgroup typing check gives a subgroup of the group of the table. -/
theorem subgroupPred_of_typed {t : List (List Nat)} {gens : List Nat}
    (hG : tableGroupTyped t = true) (hH : tableSubgroupTyped t gens = true) :
    SubgroupPred (tableGroup t) (subgroupTest t gens) := by
  unfold tableSubgroupTyped at hH
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hH
  obtain ⟨⟨⟨_, he⟩, hmul⟩, hinv⟩ := hH
  refine ⟨?_, ?_, ?_⟩
  · rw [tableGroup_e hG]
    exact he
  · intro a b _ _ ha hb
    rw [tableGroup_mul hG]
    exact List.all_eq_true.mp (List.all_eq_true.mp hmul a (subgroupTest_of_mem ha)) b
      (subgroupTest_of_mem hb)
  · intro a _ ha
    rw [tableGroup_inv hG]
    exact List.all_eq_true.mp hinv a (subgroupTest_of_mem ha)

/-- A term that passes `tableNormalizes` lies in the normalizer. -/
theorem normalizesPred_of_typed {t : List (List Nat)} {gens : List Nat} {n : Nat}
    (hG : tableGroupTyped t = true) (hN : tableNormalizes t gens n = true) :
    NormalizesPred (tableGroup t) (subgroupTest t gens) n := by
  intro h _ hh
  have hc := List.all_eq_true.mp hN h (subgroupTest_of_mem hh)
  rw [Bool.and_eq_true] at hc
  rw [tableGroup_mul hG, tableGroup_inv hG]
  exact hc

/-- A term of an entry of a matrix lies in some entry of some row. -/
theorem mem_cayleyEntry {B : List (List (List Nat))} {b j n : Nat}
    (hn : n ∈ cayleyEntry B b j) : ∃ row ∈ B, ∃ y ∈ row, n ∈ y := by
  unfold cayleyEntry at hn
  have hb : b < B.length := by
    rcases Nat.lt_or_ge b B.length with hb | hb
    · exact hb
    · rw [List.getD_eq_getElem?_getD (l := B), List.getElem?_eq_none hb,
        Option.getD_none, List.getD_nil] at hn
      exact absurd hn List.not_mem_nil
  have hrow := getD_mem [] B b hb
  have hj : j < (B.getD b []).length := by
    rcases Nat.lt_or_ge j (B.getD b []).length with hj | hj
    · exact hj
    · rw [List.getD_eq_getElem?_getD (l := B.getD b []),
        List.getElem?_eq_none hj, Option.getD_none] at hn
      exact absurd hn List.not_mem_nil
  exact ⟨_, hrow, _, getD_mem [] _ j hj, hn⟩

theorem lt_of_mem_tableMatrix {t : List (List Nat)} {B : List (List (List Nat))}
    (hB : tableMatrixTyped t B = true) {row : List (List Nat)} (hrow : row ∈ B)
    {y : List Nat} (hy : y ∈ row) {n : Nat} (hn : n ∈ y) : n < t.length := by
  cases B with
  | nil => exact absurd hB Bool.false_ne_true
  | cons r rs =>
      unfold tableMatrixTyped at hB
      rw [Bool.and_eq_true] at hB
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hB.2 row hrow) y hy
      exact of_decide_eq_true (List.all_eq_true.mp h1 n hn)

/-- Under the typing checks, every term of `B` is in `N_G(H)`. -/
theorem normalizes_of_tableTyped {t : List (List Nat)} {gens : List Nat}
    {B : List (List (List Nat))} (hG : tableGroupTyped t = true)
    (hB : tableMatrixTyped t B = true) (hN : tableNormalizerTyped t gens B = true) :
    ∀ b j, ∀ n ∈ cayleyEntry B b j,
      NormalizesPred (tableGroup t) (subgroupTest t gens) (n % (tableGroup t).order) := by
  intro b j n hn
  obtain ⟨row, hrow, y, hy, hny⟩ := mem_cayleyEntry hn
  have hlt := lt_of_mem_tableMatrix hB hrow hy hny
  rw [tableGroup_order hG, Nat.mod_eq_of_lt hlt]
  unfold tableNormalizerTyped at hN
  exact normalizesPred_of_typed hG
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hN row hrow) y hy) n hny)

/-! ## Evaluations -/

/-- Every evaluation of `lift_{G;H}(A, B)` yields a well-formed state
    (§4.49, `OBL-COSET-LIFT-INPUTS` item 2). -/
theorem evalExpr_liftCoset_wf {t : List (List Nat)} {gens : List Nat}
    {A B : List (List (List Nat))} {s : CodeState}
    (h : EvalExpr (StateExpr.liftCoset t gens A B) s) : EncodingWellFormed s := by
  cases h with
  | liftCoset hG _ hB hH hN _ =>
      exact wf_cosetLiftState _ _ (subgroupPred_of_typed hG hH) A B
        (normalizes_of_tableTyped hG hB hN)

/-- The number of left cosets `[G:H]` of the subgroup of a table. -/
def tableCosetCount (t : List (List Nat)) (gens : List Nat) : Nat :=
  (cosetReps (tableGroup t) (subgroupTest t gens)).length

/-- The `n` of an evaluation of `lift_{G;H}(A, B)`:
    `[G:H] (n_A n_B + m_A m_B)`, exactly (§4.49, *Parameters*). -/
theorem evalExpr_liftCoset_n {t : List (List Nat)} {gens : List Nat}
    {A B : List (List (List Nat))} {s : CodeState}
    (h : EvalExpr (StateExpr.liftCoset t gens A B) s) :
    s.Q.length = tableCosetCount t gens *
      (cayleyMatCols A * cayleyMatCols B + A.length * B.length) := by
  cases h with
  | liftCoset _ _ _ _ _ _ =>
      show (constructedState _ _).Q.length = _
      rw [constructedState_n]
      rfl

/-- The `k` of an evaluation of `lift_{G;H}(A, B)`: the rank bookkeeping of
    the display, `n` minus the ranks of the natural `X`- and `Z`-rows
    (§4.49, *Parameters*). No closed form is claimed. -/
theorem evalExpr_liftCoset_k {t : List (List Nat)} {gens : List Nat}
    {A B : List (List (List Nat))} {s : CodeState}
    (h : EvalExpr (StateExpr.liftCoset t gens A B) s) :
    stateK s = cosetLiftQubits (tableGroup t) (subgroupTest t gens) A B -
      rankBitmasks (naturalMasks (cosetLiftQubits (tableGroup t) (subgroupTest t gens) A B)
        (cosetLiftVectors (tableGroup t) (subgroupTest t gens) A B) Sector.X) -
      rankBitmasks (naturalMasks (cosetLiftQubits (tableGroup t) (subgroupTest t gens) A B)
        (cosetLiftVectors (tableGroup t) (subgroupTest t gens) A B) Sector.Z) := by
  cases h
  exact stateK_constructedState _ _


/-! ## Conservativity: the trivial subgroup (§4.49, *Conservativity*) -/

section Trivial

variable {G : FiniteGroup} {inH : Nat → Bool}

theorem firstWhere_beq_self : ∀ (l : List Nat) {u : Nat}, u ∈ l →
    firstWhere (fun c => c == u) l = u
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, u, h => by
      show (if (x == u) = true then x else firstWhere (fun c => c == u) xs) = u
      rcases Decidable.em (x = u) with hx | hx
      · rw [if_pos (beq_iff_eq.mpr hx), hx]
      · rw [if_neg (fun h' => hx (beq_iff_eq.mp h'))]
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm hx
        · exact firstWhere_beq_self xs h'

theorem inv_mul_eq_e_iff (G : FiniteGroup) {c u : Nat} (hc : c < G.order) (hu : u < G.order) :
    G.mul (G.inv c) u = G.e ↔ c = u := by
  have hic : G.inv c < G.order := G.h_inv_lt c hc
  constructor
  · intro h
    calc
      c = G.mul c G.e := (G.h_mul_e c hc).symm
      _ = G.mul c (G.mul (G.inv c) u) := by rw [h]
      _ = G.mul (G.mul c (G.inv c)) u := (G.h_assoc _ _ _ hc hic hu).symm
      _ = G.mul G.e u := by rw [G.h_mul_inv c hc]
      _ = u := G.h_e_mul u hu
  · intro h
    rw [h]
    exact G.h_inv_mul u hu

/-- With `H = {e}` every coset is a singleton: `cosetRep u = u`. -/
theorem cosetRep_trivial (hT : ∀ g, g < G.order → (inH g = true ↔ g = G.e))
    {u : Nat} (hu : u < G.order) : cosetRep G inH u = u := by
  unfold cosetRep
  rw [firstWhere_congr _ (fun c => c == u) _ (fun c hc => by
    have hc' : c < G.order := List.mem_range.mp hc
    unfold cosetRel
    apply Bool.eq_iff_iff.mpr
    rw [hT _ (G.h_mul_lt _ _ (G.h_inv_lt c hc') hu), inv_mul_eq_e_iff G hc' hu, beq_iff_eq])]
  exact firstWhere_beq_self _ (List.mem_range.mpr hu)

theorem cosetReps_trivial (hT : ∀ g, g < G.order → (inH g = true ↔ g = G.e)) :
    cosetReps G inH = List.range G.order := by
  unfold cosetReps
  apply List.filter_eq_self.mpr
  intro c hc
  exact beq_iff_eq.mpr (cosetRep_trivial hT (List.mem_range.mp hc))

theorem cosetLeftRow_trivial (hT : ∀ g, g < G.order → (inH g = true ↔ g = G.e))
    (x : List Nat) {r : Nat} (hr : r < G.order) :
    cosetLeftRow G inH x r = cayleyLeftRow G x r := by
  unfold cosetLeftRow cayleyLeftRow cayleyCoeff
  rw [cosetReps_trivial hT]
  apply List.map_congr_left
  intro c hc
  have hc' : c < G.order := List.mem_range.mp hc
  congr 3
  apply List.filter_congr
  intro g _
  have hg : g % G.order < G.order := mod_order_lt G g
  have hig : G.inv (g % G.order) < G.order := G.h_inv_lt _ hg
  have hgr : G.mul (G.inv (g % G.order)) r < G.order := G.h_mul_lt _ _ hig hr
  rw [cosetRep_trivial hT hgr]
  apply beq_congr_of_iff
  -- `g⁻¹ r = c ↔ g = r c⁻¹`.
  have hic : G.inv c < G.order := G.h_inv_lt c hc'
  constructor
  · intro h
    rw [← h, G.inv_mul hig hr, G.inv_inv hg, ← G.h_assoc _ _ _ hr (G.h_inv_lt r hr) hg,
      G.h_mul_inv r hr, G.h_e_mul _ hg]
  · intro h
    rw [h, G.inv_mul hr hic, G.inv_inv hc', G.h_assoc _ _ _ hc' (G.h_inv_lt r hr) hr,
      G.h_inv_mul r hr, G.h_mul_e c hc']

theorem cosetRightRow_trivial (hT : ∀ g, g < G.order → (inH g = true ↔ g = G.e))
    (y : List Nat) {r : Nat} (hr : r < G.order) :
    cosetRightRow G inH y r = cayleyRightRow G y r := by
  unfold cosetRightRow cayleyRightRow cayleyCoeff
  rw [cosetReps_trivial hT]
  apply List.map_congr_left
  intro c hc
  have hc' : c < G.order := List.mem_range.mp hc
  congr 3
  apply List.filter_congr
  intro n _
  have hn : n % G.order < G.order := mod_order_lt G n
  have hin : G.inv (n % G.order) < G.order := G.h_inv_lt _ hn
  have hir : G.inv r < G.order := G.h_inv_lt r hr
  have hic : G.inv c < G.order := G.h_inv_lt c hc'
  rw [cosetRep_trivial hT (G.h_mul_lt _ _ hr hin)]
  apply beq_congr_of_iff
  -- `r n⁻¹ = c ↔ n = c⁻¹ r`.
  constructor
  · intro h
    rw [← h, G.inv_mul hr hin, G.inv_inv hn, G.h_assoc _ _ _ hn hir hr, G.h_inv_mul r hr,
      G.h_mul_e _ hn]
  · intro h
    rw [h, G.inv_mul hic hr, G.inv_inv hc', ← G.h_assoc _ _ _ hr hir hc', G.h_mul_inv r hr,
      G.h_e_mul c hc']

theorem cosetLiftXVector_trivial (hT : ∀ g, g < G.order → (inH g = true ↔ g = G.e))
    (A B : List (List (List Nat))) (aj : Nat × Nat) {r : Nat} (hr : r < G.order) :
    cosetLiftXVector G inH A B aj r = cayleyLiftXVector G A B aj r := by
  unfold cosetLiftXVector cayleyLiftXVector
  rw [cosetReps_trivial hT, List.length_range]
  simp only [cosetLeftRow_trivial hT _ hr, cosetRightRow_trivial hT _ hr]

theorem cosetLiftZVector_trivial (hT : ∀ g, g < G.order → (inH g = true ↔ g = G.e))
    (A B : List (List (List Nat))) (ib : Nat × Nat) {r : Nat} (hr : r < G.order) :
    cosetLiftZVector G inH A B ib r = cayleyLiftZVector G A B ib r := by
  unfold cosetLiftZVector cayleyLiftZVector
  rw [cosetReps_trivial hT, List.length_range]
  simp only [cosetLeftRow_trivial hT _ hr, cosetRightRow_trivial hT _ hr]

/-- §4.49, *Conservativity*: with `H = {e}` the coset lift is the regular lift
    over `G`, row for row. -/
theorem cosetLiftState_trivial (hT : ∀ g, g < G.order → (inH g = true ↔ g = G.e))
    (A B : List (List (List Nat))) :
    cosetLiftState G inH A B = cayleyLiftState G A B := by
  have hX : ∀ aj, (List.range G.order).map (cosetLiftXVector G inH A B aj) =
      (List.range G.order).map (cayleyLiftXVector G A B aj) := fun aj =>
    List.map_congr_left (fun r hr =>
      cosetLiftXVector_trivial hT A B aj (List.mem_range.mp hr))
  have hZ : ∀ ib, (List.range G.order).map (cosetLiftZVector G inH A B ib) =
      (List.range G.order).map (cayleyLiftZVector G A B ib) := fun ib =>
    List.map_congr_left (fun r hr =>
      cosetLiftZVector_trivial hT A B ib (List.mem_range.mp hr))
  unfold cosetLiftState cayleyLiftState cosetLiftQubits cayleyLiftQubits cosetLiftVectors
    cayleyLiftVectors
  rw [cosetReps_trivial hT, List.length_range]
  simp only [hX, hZ]

end Trivial

/-! ### The trivial subgroup over a table -/

theorem mem_subgroupStep_nil {t : List (List Nat)} {mem : List Nat}
    (hmem : ∀ x ∈ mem, x < t.length) {g : Nat} :
    g ∈ subgroupStep t [] mem ↔ g ∈ mem := by
  unfold subgroupStep
  rw [List.mem_filter, List.mem_range]
  constructor
  · intro h
    have h2 := h.2
    rw [Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · exact List.contains_iff_mem.mp h2
    · obtain ⟨_, _, h3⟩ := List.any_eq_true.mp h2
      exact absurd h3 (by rw [List.any_nil]; exact Bool.false_ne_true)
  · intro h
    exact ⟨hmem g h, by rw [Bool.or_eq_true]; exact Or.inl (List.contains_iff_mem.mpr h)⟩

theorem mem_subgroupClosure_nil {t : List (List Nat)} {g : Nat} :
    ∀ (fuel : Nat) (mem : List Nat), (∀ x ∈ mem, x < t.length) →
      (g ∈ subgroupClosure t [] fuel mem ↔ g ∈ mem)
  | 0, _, _ => Iff.rfl
  | fuel + 1, mem, hmem => by
      show g ∈ subgroupClosure t [] fuel (subgroupStep t [] mem) ↔ g ∈ mem
      have hstep : ∀ x ∈ subgroupStep t [] mem, x < t.length := fun x hx =>
        List.mem_range.mp (List.mem_filter.mp hx).1
      rw [mem_subgroupClosure_nil fuel _ hstep, mem_subgroupStep_nil hmem]

/-- With no generators, `H = {e}`. -/
theorem subgroupTest_nil {t : List (List Nat)} (hG : tableGroupTyped t = true) (g : Nat) :
    subgroupTest t [] g = true ↔ g = (tableGroup t).e := by
  unfold subgroupTest subgroupMembers
  rw [List.contains_iff_mem, mem_subgroupClosure_nil _ _ (fun x hx => by
    rw [List.mem_singleton.mp hx]; exact tableE_lt hG), List.mem_singleton, tableGroup_e hG]

/-- §4.49, *Conservativity*, for the production: with no generators the coset
    lift is the regular lift `liftTable`, for every typed table and every pair
    of matrices (`OBL-COSET-LIFT-INPUTS` item 3). -/
theorem tableCosetLiftState_nil {t : List (List Nat)} (hG : tableGroupTyped t = true)
    (A B : List (List (List Nat))) :
    tableCosetLiftState t [] A B = tableLiftState t A B :=
  cosetLiftState_trivial (fun g _ => subgroupTest_nil hG g) A B

end CodeCalculus
