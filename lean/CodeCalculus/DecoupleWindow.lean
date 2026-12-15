import CodeCalculus.ColumnCnot
import CodeCalculus.ExactPermute
import CodeCalculus.EvalWellFormedness

/-!
# The `C-COLUMN-CNOT` and `E-DECOUPLE` distance windows

`spec/OPERATIONAL_SEMANTICS.md` §4.42 (*Distance*), §4.57 (*Distances*) and
§4.72; `spec/JUDGMENT_LAYER.md` §2k and §2m.

For an invertible `U`, `cnotSwap_U` maps the `X`-rows by `U⁻¹` and the
`Z`-rows by `Uᵀ` (row vectors times matrices). The σ-logicals move by the
same matrix as the σ-rows, `M_σ`, and back by its inverse `M_σ⁻¹`, and a
vector times a matrix has weight at most the largest row weight of the
matrix times the weight of the vector. So with

* `ρ_σ = colNorm U n σ`, the largest row weight of `M_σ`, and
* `ρ⁻_σ = colNormInv U n σ`, the largest row weight of `M_σ⁻¹`,

the exact sector distance moves inside the window
`⌈d_σ / ρ⁻_σ⌉ ≤ d'_σ ≤ ρ_σ d_σ` (`exactDistance?_cnotSwap_window`), with `+∞`
mapped to `+∞` in both directions. The four norms are those of §2k:
`M_X = U⁻¹` and `M_X⁻¹ = U`, so `ρ_X` is the largest row weight of `U⁻¹` and
`ρ⁻_X` that of `U`; `M_Z = Uᵀ` and `M_Z⁻¹ = U⁻ᵀ`, so `ρ_Z` is the largest
column weight of `U` and `ρ⁻_Z` that of `U⁻¹`. They are computed from the
command's argument, never supplied.

`E-DECOUPLE` is the ancilla extension followed by `cnotSwap_{U_γ}`. Each
ancilla row is the single-qubit row of a fresh qubit, so the extended state
is a permuted direct sum of the parent with a state with no logical, and the
sector distances do not change (`exactDistance?_extendState_units`,
`eval_decouple_extend_distance`). Composing gives the `E-DECOUPLE` window
(`exactDistance?_decouple_window`).

The interval transformers are the consumer's (`machine/intervals.py`):
`columnWindowLedger` for `C-COLUMN-CNOT`, whose full interval is the
minimum of the two sector windows, and `decoupleColumnLedger` for
`E-DECOUPLE`, which also intersects the full interval with the parent's full
interval moved by the window with the larger norms (`WindowRel.min`). They
are proved sound in the shape of `gate6_interval_soundness`, for an
uninterpreted distance reading under the window law
(`cnotSwap_window_interval_soundness`, `decouple_window_interval_soundness`)
and for the exact distance with no hypothesis left (the `_exact`
corollaries). No equality of distances is claimed.

At `n = 0` every norm here is `0`, where the consumer's `C-COLUMN-CNOT`
uses `1`. Both are sound there, since a state on no qubits has no logical
and both distances are `+∞`.
-/

namespace CodeCalculus

open ColumnMap

namespace ColumnWindow

/-! ## Weights of functions on `{0, …, n-1}` -/

/-- The number of `i < n` with `f i`. -/
def wtF (n : Nat) (f : Nat → Bool) : Nat := ((List.range n).filter f).length

theorem wtF_zero (f : Nat → Bool) : wtF 0 f = 0 := rfl

theorem wtF_succ (n : Nat) (f : Nat → Bool) :
    wtF (n + 1) f = wtF n f + (if f n then 1 else 0) := by
  unfold wtF
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : f n
  · rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true)]
    rfl
  · rw [List.filter_cons_of_pos h]
    rfl

theorem wtF_congr : ∀ (n : Nat) {f g : Nat → Bool}, (∀ i, i < n → f i = g i) →
    wtF n f = wtF n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      rw [wtF_succ, wtF_succ, wtF_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h n (Nat.lt_succ_self n)]

theorem wtF_false : ∀ n : Nat, wtF n (fun _ => false) = 0
  | 0 => rfl
  | n + 1 => by
      rw [wtF_succ, wtF_false n]
      rfl

theorem wtF_succ_true (f : Nat → Bool) (n : Nat) (h : f n = true) :
    wtF (n + 1) f = wtF n f + 1 := by
  rw [wtF_succ, h]
  rfl

theorem wtF_succ_false (f : Nat → Bool) (n : Nat) (h : f n = false) :
    wtF (n + 1) f = wtF n f := by
  rw [wtF_succ, h]
  rfl

theorem wtF_xor_le : ∀ (n : Nat) (f g : Nat → Bool),
    wtF n (fun i => Bool.xor (f i) (g i)) ≤ wtF n f + wtF n g
  | 0, _, _ => Nat.le_refl 0
  | n + 1, f, g => by
      have ih := wtF_xor_le n f g
      cases hf : f n <;> cases hg : g n
      · rw [wtF_succ_false f n hf, wtF_succ_false g n hg,
          wtF_succ_false (fun i => Bool.xor (f i) (g i)) n (by show Bool.xor (f n) (g n) = false; rw [hf, hg]; rfl)]
        exact ih
      · rw [wtF_succ_false f n hf, wtF_succ_true g n hg,
          wtF_succ_true (fun i => Bool.xor (f i) (g i)) n (by show Bool.xor (f n) (g n) = true; rw [hf, hg]; rfl)]
        omega
      · rw [wtF_succ_true f n hf, wtF_succ_false g n hg,
          wtF_succ_true (fun i => Bool.xor (f i) (g i)) n (by show Bool.xor (f n) (g n) = true; rw [hf, hg]; rfl)]
        omega
      · rw [wtF_succ_true f n hf, wtF_succ_true g n hg,
          wtF_succ_false (fun i => Bool.xor (f i) (g i)) n (by show Bool.xor (f n) (g n) = false; rw [hf, hg]; rfl)]
        omega

theorem count_true_map_range : ∀ (n : Nat) (g : Nat → Bool),
    ((List.range n).map g).count true = wtF n g
  | 0, _ => rfl
  | n + 1, g => by
      rw [List.range_succ, List.map_append, List.count_append, count_true_map_range n g]
      simp only [List.map_cons, List.map_nil]
      cases h : g n
      · rw [wtF_succ_false g n h]
        rfl
      · rw [wtF_succ_true g n h]
        rfl

/-- The weight of a vector of length `n` counts its `true` entries. -/
theorem weight_eq_wtF (v : List Bool) (n : Nat) (h : v.length = n) :
    weight v = wtF n (fun i => v.getD i false) := by
  calc weight v = weight ((List.range n).map (fun i => v.getD i false)) := by
        rw [ColumnMap.map_range_getD v n h]
    _ = wtF n (fun i => v.getD i false) := count_true_map_range n _

/-! ## The row-weight norm of a matrix -/

/-- The weight of row `i` of `M`, over the first `n` columns. -/
def rowWt (n : Nat) (M : List (List Bool)) (i : Nat) : Nat := wtF n (fun j => ent M i j)

/-- The largest of `f 0, …, f (m-1)`, and `0` for `m = 0`. -/
def maxUpTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => max (maxUpTo m f) (f m)

theorem le_maxUpTo : ∀ (m : Nat) (f : Nat → Nat) (i : Nat), i < m → f i ≤ maxUpTo m f
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, f, i, h => by
      show f i ≤ max (maxUpTo m f) (f m)
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
      · exact Nat.le_trans (le_maxUpTo m f i hlt) (Nat.le_max_left _ _)
      · rw [heq]
        exact Nat.le_max_right _ _

/-- The largest row weight of an `n × n` matrix. -/
def maxRowWt (n : Nat) (M : List (List Bool)) : Nat := maxUpTo n (rowWt n M)

/-- The weight of a sum of selected rows is at most `ρ` times the number of
    rows selected, when every selected row has weight at most `ρ`. -/
theorem wtF_xsum_le (n ρ : Nat) (v : Nat → Bool) (M : Nat → Nat → Bool) :
    ∀ m : Nat, (∀ i, i < m → wtF n (M i) ≤ ρ) →
      wtF n (fun j => xsum m (fun i => v i && M i j)) ≤ ρ * wtF m v
  | 0, _ => by
      rw [wtF_congr n (g := fun _ => false) (fun j _ => xsum_zero _), wtF_false]
      exact Nat.zero_le _
  | m + 1, hρ => by
      have ih := wtF_xsum_le n ρ v M m (fun i hi => hρ i (Nat.lt_succ_of_lt hi))
      have hc : wtF n (fun j => xsum (m + 1) (fun i => v i && M i j)) =
          wtF n (fun j => Bool.xor (xsum m (fun i => v i && M i j)) (v m && M m j)) :=
        wtF_congr n (fun j _ => xsum_succ _ _)
      have hx := wtF_xor_le n (fun j => xsum m (fun i => v i && M i j)) (fun j => v m && M m j)
      rw [hc]
      rcases Bool.eq_false_or_eq_true (v m) with hv | hv
      · have h1 : wtF n (fun j => v m && M m j) = wtF n (M m) :=
          wtF_congr n (g := M m) (fun j _ => by rw [hv, Bool.true_and])
        have hb := hρ m (Nat.lt_succ_self m)
        rw [wtF_succ_true v m hv, Nat.mul_add, Nat.mul_one]
        omega
      · have h0 : wtF n (fun j => v m && M m j) = 0 := by
          rw [wtF_congr n (g := fun _ => false) (fun j _ => by rw [hv, Bool.false_and]),
            wtF_false]
        rw [wtF_succ_false v m hv]
        omega

/-- A vector times a matrix has weight at most the matrix's largest row
    weight times the vector's weight. -/
theorem weight_vecMulMat_le (n : Nat) (v : List Bool) (M : List (List Bool))
    (hv : v.length = n) : weight (vecMulMat n v M) ≤ maxRowWt n M * weight v := by
  rw [weight_eq_wtF _ n (vecMulMat_length n v M), weight_eq_wtF v n hv,
    wtF_congr n (fun j hj => vecMulMat_getD n v M j hj)]
  exact wtF_xsum_le n (maxRowWt n M) (fun i => v.getD i false) (fun i j => ent M i j) n
    (fun i hi => le_maxUpTo n (rowWt n M) i hi)

end ColumnWindow

open ColumnWindow

/-! ## The sector maps of `C-COLUMN-CNOT` and their norms -/

/-- The inverse of the sector map `cnotMat n U σ`: `U` for the `X` sector
    (whose map is `U⁻¹`) and `U⁻ᵀ` for the `Z` sector (whose map is `Uᵀ`). -/
def cnotInvMat (n : Nat) (U : List (List Bool)) : Sector → List (List Bool)
  | Sector.X => U
  | Sector.Z => boolMatTranspose n ((gf2InvBool U).getD (boolMatId n))

/-- `ρ_σ` of §2k and §4.42: the largest row weight of the sector map. For
    `X` it is the largest row weight of `U⁻¹`; for `Z`, the largest column
    weight of `U`. -/
def colNorm (U : List (List Bool)) (n : Nat) (σ : Sector) : Nat :=
  maxRowWt n (cnotMat n U σ)

/-- `ρ⁻_σ` of §2k and §4.42: the largest row weight of the inverse sector
    map. For `X` it is the largest row weight of `U`; for `Z`, the largest
    column weight of `U⁻¹`. -/
def colNormInv (U : List (List Bool)) (n : Nat) (σ : Sector) : Nat :=
  maxRowWt n (cnotInvMat n U σ)

theorem cnotMat_X_eq {U V : List (List Bool)} (n : Nat) (hV : gf2InvBool U = some V) :
    cnotMat n U Sector.X = V := by
  show (gf2InvBool U).getD (boolMatId n) = V
  rw [hV]
  rfl

theorem cnotInvMat_Z_eq {U V : List (List Bool)} (n : Nat) (hV : gf2InvBool U = some V) :
    cnotInvMat n U Sector.Z = boolMatTranspose n V := by
  show boolMatTranspose n ((gf2InvBool U).getD (boolMatId n)) = boolMatTranspose n V
  rw [hV]
  rfl

/-- `M_σ M_σ⁻¹ = 1`. -/
theorem cnotMat_mul_inv {U : List (List Bool)} {n : Nat} (h : cnotMatrix_ok U n) (σ : Sector) :
    ∀ i j, i < n → j < n →
      xsum n (fun k => ent (cnotMat n U σ) i k && ent (cnotInvMat n U σ) k j) = (i == j) := by
  obtain ⟨V, hV, hUV, hVU⟩ := cnot_ok_inverse h
  intro i j hi hj
  cases σ with
  | X =>
      rw [cnotMat_X_eq n hV]
      exact hVU i j hi hj
  | Z =>
      rw [cnotInvMat_Z_eq n hV, nat_beq_comm i j, ← hVU j i hj hi]
      show xsum n (fun k => ent (boolMatTranspose n U) i k && ent (boolMatTranspose n V) k j) = _
      apply xsum_congr
      intro k hk
      rw [ent_boolMatTranspose n U i k hi hk, ent_boolMatTranspose n V k j hk hj, Bool.and_comm]

/-- `M_σ⁻¹ M_σ = 1`. -/
theorem cnotInvMat_mul {U : List (List Bool)} {n : Nat} (h : cnotMatrix_ok U n) (σ : Sector) :
    ∀ i j, i < n → j < n →
      xsum n (fun k => ent (cnotInvMat n U σ) i k && ent (cnotMat n U σ) k j) = (i == j) := by
  obtain ⟨V, hV, hUV, hVU⟩ := cnot_ok_inverse h
  intro i j hi hj
  cases σ with
  | X =>
      rw [cnotMat_X_eq n hV]
      exact hUV i j hi hj
  | Z =>
      rw [cnotInvMat_Z_eq n hV, nat_beq_comm i j, ← hUV j i hj hi]
      show xsum n (fun k => ent (boolMatTranspose n V) i k && ent (boolMatTranspose n U) k j) = _
      apply xsum_congr
      intro k hk
      rw [ent_boolMatTranspose n V i k hi hk, ent_boolMatTranspose n U k j hk hj, Bool.and_comm]

/-- The two sector maps preserve the overlap parity: `(a M_σ) · (b M_σ̄) = a · b`. -/
theorem dotPar_cnotMat {U : List (List Bool)} {n : Nat} (h : cnotMatrix_ok U n) (σ : Sector)
    (a b : List Bool) (ha : a.length = n) (hb : b.length = n) :
    dotPar (vecMulMat n a (cnotMat n U σ)) (vecMulMat n b (cnotMat n U (oppositeSector σ))) % 2 =
      dotPar a b % 2 := by
  obtain ⟨V, hV, _, hVU⟩ := cnot_ok_inverse h
  have hXZ : ∀ a b : List Bool, a.length = n → b.length = n →
      dotPar (vecMulMat n a (cnotMat n U Sector.X)) (vecMulMat n b (boolMatTranspose n U)) % 2 =
        dotPar a b % 2 := by
    intro a b ha hb
    rw [cnotMat_X_eq n hV, dotPar_parity n _ _ (vecMulMat_length n a V)
      (vecMulMat_length n b _), dotPar_parity n a b ha hb, xdot_cnot n a b U V hVU]
  cases σ with
  | X => exact hXZ a b ha hb
  | Z =>
      show dotPar (vecMulMat n a (boolMatTranspose n U))
        (vecMulMat n b (cnotMat n U Sector.X)) % 2 = _
      rw [dotPar_comm, hXZ b a hb ha, dotPar_comm]

/-! ## Logicals under the column map -/

theorem sectorRows_cnotSwapState (s : CodeState) (U : List (List Bool)) (τ : Sector) :
    sectorRows (cnotSwapState s U) τ = (sectorRows s τ).map (cnotSwapRow s.Q U) := by
  show (s.rows.map (cnotSwapRow s.Q U)).filter _ = (s.rows.filter _).map _
  rw [List.filter_map]
  rfl

theorem sector_of_mem_sectorRows {s : CodeState} {τ : Sector} {r : Row}
    (h : r ∈ sectorRows s τ) : r.sector = τ :=
  of_decide_eq_true (List.mem_filter.mp h).2

/-- The row vectors of transformed σ-rows are the parent row vectors times `M_σ`. -/
theorem map_rowVector_cnotSwapRow (Q : List Nat) (hQ : Q.Nodup) (U : List (List Bool))
    (σ : Sector) (R : List Row) (hR : ∀ r ∈ R, r.sector = σ) :
    (R.map (cnotSwapRow Q U)).map (rowVector Q) =
      (R.map (rowVector Q)).map (fun v => vecMulMat Q.length v (cnotMat Q.length U σ)) := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro r hr
  show rowVector Q (cnotSwapRow Q U r) = vecMulMat Q.length (rowVector Q r) _
  rw [rowVector_cnotSwapRow Q U r hQ, hR r hr]

/-- Span membership moves forward along `M_σ`. -/
theorem inSpanRows_cnot_fwd (Q : List Nat) (hQ : Q.Nodup) (U : List (List Bool)) (σ : Sector)
    (R : List Row) (hR : ∀ r ∈ R, r.sector = σ) (w : List Bool) (h : inSpanRows Q R w) :
    inSpanRows Q (R.map (cnotSwapRow Q U)) (vecMulMat Q.length w (cnotMat Q.length U σ)) := by
  obtain ⟨cs, hl, hc⟩ := h
  refine ⟨cs, by rw [List.length_map]; exact hl, ?_⟩
  rw [map_rowVector_cnotSwapRow Q hQ U σ R hR,
    combineRows_map_vecMulMat Q.length _ _ cs (rowVector_length_map Q), hc]

/-- Span membership moves back along `M_σ⁻¹`. -/
theorem inSpanRows_cnot_bwd (Q : List Nat) (hQ : Q.Nodup) {U : List (List Bool)}
    (hok : cnotMatrix_ok U Q.length) (σ : Sector)
    (R : List Row) (hR : ∀ r ∈ R, r.sector = σ) (w : List Bool)
    (h : inSpanRows Q (R.map (cnotSwapRow Q U)) w) :
    inSpanRows Q R (vecMulMat Q.length w (cnotInvMat Q.length U σ)) := by
  obtain ⟨cs, hl, hc⟩ := h
  refine ⟨cs, by rw [List.length_map] at hl; exact hl, ?_⟩
  rw [map_rowVector_cnotSwapRow Q hQ U σ R hR,
    combineRows_map_vecMulMat Q.length _ _ cs (rowVector_length_map Q)] at hc
  rw [← hc, vecMulMat_inv Q.length _ _ _
    (combineRows_length _ _ cs (rowVector_length_map Q)) (cnotMat_mul_inv hok σ)]

/-- A σ-logical of the parent, times `M_σ`, is a σ-logical of the child. -/
theorem logical_cnot_fwd {s : CodeState} (hwf : EncodingWellFormed s) {U : List (List Bool)}
    (hok : cnotMatrix_ok U s.Q.length) (σ : Sector) {v : List Bool}
    (hv : v ∈ logicalVectors s σ) :
    vecMulMat s.Q.length v (cnotMat s.Q.length U σ) ∈ logicalVectors (cnotSwapState s U) σ := by
  have hQ : s.Q.Nodup := hwf.1
  obtain ⟨hlen, hlog⟩ := (mem_logicalVectors_iff _ _ _).mp hv
  obtain ⟨horth, hspan⟩ := (isLogicalBool_iff_prop _ _ _).mp hlog
  rw [mem_logicalVectors_iff]
  refine ⟨vecMulMat_length _ _ _, ?_⟩
  rw [isLogicalBool_iff_prop, sectorRows_cnotSwapState, sectorRows_cnotSwapState]
  refine ⟨?_, ?_⟩
  · intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    show dotPar _ (rowVector s.Q (cnotSwapRow s.Q U r)) % 2 = 0
    rw [rowVector_cnotSwapRow s.Q U r hQ, sector_of_mem_sectorRows hr,
      dotPar_cnotMat hok σ v _ hlen (rowVector_length _ _)]
    exact horth r hr
  · intro hin
    apply hspan
    have hb := inSpanRows_cnot_bwd s.Q hQ hok σ _ (fun r hr => sector_of_mem_sectorRows hr) _ hin
    rwa [vecMulMat_inv s.Q.length v _ _ hlen (cnotMat_mul_inv hok σ)] at hb

/-- A σ-logical of the child, times `M_σ⁻¹`, is a σ-logical of the parent. -/
theorem logical_cnot_bwd {s : CodeState} (hwf : EncodingWellFormed s) {U : List (List Bool)}
    (hok : cnotMatrix_ok U s.Q.length) (σ : Sector) {w : List Bool}
    (hw : w ∈ logicalVectors (cnotSwapState s U) σ) :
    vecMulMat s.Q.length w (cnotInvMat s.Q.length U σ) ∈ logicalVectors s σ := by
  have hQ : s.Q.Nodup := hwf.1
  obtain ⟨hlen, hlog⟩ := (mem_logicalVectors_iff _ _ _).mp hw
  have hlen' : w.length = s.Q.length := hlen
  obtain ⟨horth, hspan⟩ := (isLogicalBool_iff_prop _ _ _).mp hlog
  rw [sectorRows_cnotSwapState] at horth hspan
  have hback : vecMulMat s.Q.length (vecMulMat s.Q.length w (cnotInvMat s.Q.length U σ))
      (cnotMat s.Q.length U σ) = w :=
    vecMulMat_inv s.Q.length w _ _ hlen' (cnotInvMat_mul hok σ)
  rw [mem_logicalVectors_iff]
  refine ⟨vecMulMat_length _ _ _, ?_⟩
  rw [isLogicalBool_iff_prop]
  refine ⟨?_, ?_⟩
  · intro r hr
    have h := horth (cnotSwapRow s.Q U r) (List.mem_map_of_mem hr)
    have h' : dotPar w (rowVector s.Q (cnotSwapRow s.Q U r)) % 2 = 0 := h
    rw [rowVector_cnotSwapRow s.Q U r hQ, sector_of_mem_sectorRows hr, ← hback,
      dotPar_cnotMat hok σ _ _ (vecMulMat_length _ _ _) (rowVector_length _ _)] at h'
    exact h'
  · intro hin
    apply hspan
    have hf := inSpanRows_cnot_fwd s.Q hQ U σ _ (fun r hr => sector_of_mem_sectorRows hr) _ hin
    rw [hback] at hf
    exact hf

/-! ## The `C-COLUMN-CNOT` window over `exactDistance?` -/

/-- `ρ d` on `Option Nat`, with `none` (`+∞`) fixed. -/
def scaleOpt (ρ : Nat) : Option Nat → Option Nat
  | none => none
  | some d => some (ρ * d)

/-- `⌈d / ρ⌉` in `Nat` (`0` when `ρ = 0`). -/
def ceilDiv (d ρ : Nat) : Nat := (d + ρ - 1) / ρ

/-- `⌈d / ρ⌉` on `Option Nat`, with `none` (`+∞`) fixed. -/
def ceilDivOpt (ρ : Nat) : Option Nat → Option Nat
  | none => none
  | some d => some (ceilDiv d ρ)

/-- The window of §2k between a parent distance `d` and a child distance `d'`
    in `ℕ ∪ {+∞}`, in multiplicative form: `d ≤ ρ⁻ d'` and `d' ≤ ρ d`. The
    first makes a finite `d'` force a finite `d`, the second a finite `d` a
    finite `d'`. The first gives `⌈d / ρ⁻⌉ ≤ d'` (`WindowRel.ceil`), and is
    the stronger form when `ρ⁻ = 0`. -/
def WindowRel (ρ ρinv : Nat) (d d' : Option Nat) : Prop :=
  leOpt d (scaleOpt ρinv d') ∧ leOpt d' (scaleOpt ρ d)

theorem ceilDiv_le_of_le_mul {d ρ m : Nat} (h : d ≤ ρ * m) : ceilDiv d ρ ≤ m := by
  unfold ceilDiv
  cases ρ with
  | zero => rw [Nat.div_zero]; exact Nat.zero_le _
  | succ r =>
      have hpos : 0 < r + 1 := Nat.succ_pos r
      have hlt : d + (r + 1) - 1 < (m + 1) * (r + 1) := by
        rw [Nat.succ_mul, Nat.mul_comm m (r + 1)]
        omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr hlt)

theorem ceilDiv_mono {d e : Nat} (ρ : Nat) (h : d ≤ e) : ceilDiv d ρ ≤ ceilDiv e ρ := by
  unfold ceilDiv
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

theorem ceilDivOpt_monotone (ρ : Nat) {a b : Option Nat} (h : leOpt a b) :
    leOpt (ceilDivOpt ρ a) (ceilDivOpt ρ b) := by
  cases a with
  | none => cases b with
    | none => trivial
    | some _ => exact absurd h id
  | some x => cases b with
    | none => trivial
    | some y => exact ceilDiv_mono ρ (show x ≤ y from h)

theorem scaleOpt_monotone (ρ : Nat) {a b : Option Nat} (h : leOpt a b) :
    leOpt (scaleOpt ρ a) (scaleOpt ρ b) := by
  cases a with
  | none => cases b with
    | none => trivial
    | some _ => exact absurd h id
  | some x => cases b with
    | none => trivial
    | some y => exact Nat.mul_le_mul_left ρ (show x ≤ y from h)

/-- The lower half of the window from its multiplicative form `d ≤ ρ⁻ d'`. -/
theorem leOpt_ceilDivOpt_of_le_scaleOpt {ρ : Nat} {d d' : Option Nat}
    (h : leOpt d (scaleOpt ρ d')) : leOpt (ceilDivOpt ρ d) d' := by
  cases d' with
  | none => exact leOpt_none _
  | some m =>
      cases d with
      | none => exact absurd h id
      | some x => exact ceilDiv_le_of_le_mul (show x ≤ ρ * m from h)

/-- The lower half of the window in its ceiling form, `⌈d / ρ⁻⌉ ≤ d'`. -/
theorem WindowRel.ceil {ρ ρinv : Nat} {d d' : Option Nat} (h : WindowRel ρ ρinv d d') :
    leOpt (ceilDivOpt ρinv d) d' :=
  leOpt_ceilDivOpt_of_le_scaleOpt h.1

theorem scaleOpt_le_of_le (a : Option Nat) {ρ ρ' : Nat} (h : ρ ≤ ρ') :
    leOpt (scaleOpt ρ a) (scaleOpt ρ' a) := by
  cases a with
  | none => trivial
  | some x => exact Nat.mul_le_mul_right x h

theorem scaleOpt_minOpt (ρ : Nat) (a b : Option Nat) :
    scaleOpt ρ (minOpt a b) = minOpt (scaleOpt ρ a) (scaleOpt ρ b) := by
  cases a with
  | none => cases b <;> rfl
  | some x =>
      cases b with
      | none => rfl
      | some y =>
          show some (ρ * min x y) = some (min (ρ * x) (ρ * y))
          rcases Nat.le_total x y with h | h
          · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.mul_le_mul_left ρ h)]
          · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.mul_le_mul_left ρ h)]

/-- One half of the window for a minimum: if `a ≤ ρ_1 a'` and `b ≤ ρ_2 b'`,
    then `min(a, b) ≤ max(ρ_1, ρ_2) min(a', b')`. -/
theorem leOpt_minOpt_scaleOpt {a b a' b' : Option Nat} {ρ1 ρ2 : Nat}
    (ha : leOpt a (scaleOpt ρ1 a')) (hb : leOpt b (scaleOpt ρ2 b')) :
    leOpt (minOpt a b) (scaleOpt (max ρ1 ρ2) (minOpt a' b')) := by
  rw [scaleOpt_minOpt]
  apply leOpt_min
  · exact leOpt_trans (minOpt_le_left a b)
      (leOpt_trans ha (scaleOpt_le_of_le a' (Nat.le_max_left ρ1 ρ2)))
  · exact leOpt_trans (minOpt_le_right a b)
      (leOpt_trans hb (scaleOpt_le_of_le b' (Nat.le_max_right ρ1 ρ2)))

/-- The window for the full distance, the minimum of the sector distances,
    with the larger of each pair of norms. -/
theorem WindowRel.min {ρx ρxi ρz ρzi : Nat} {dx dz dx' dz' : Option Nat}
    (hx : WindowRel ρx ρxi dx dx') (hz : WindowRel ρz ρzi dz dz') :
    WindowRel (max ρx ρz) (max ρxi ρzi) (minOpt dx dz) (minOpt dx' dz') :=
  ⟨leOpt_minOpt_scaleOpt hx.1 hz.1, leOpt_minOpt_scaleOpt hx.2 hz.2⟩

/-- Upper half of the window: `d'_σ ≤ ρ_σ d_σ`. -/
theorem exactDistance?_cnotSwap_upper {s : CodeState} (hwf : EncodingWellFormed s)
    {U : List (List Bool)} (hok : cnotMatrix_ok U s.Q.length) (σ : Sector) :
    leOpt (exactDistance? σ (cnotSwapState s U))
      (scaleOpt (colNorm U s.Q.length σ) (exactDistance? σ s)) := by
  cases hs : exactDistance? σ s with
  | none => exact leOpt_none _
  | some d =>
      obtain ⟨v, hv, hw⟩ := minWeight?_attained _ d hs
      have hlen := ((mem_logicalVectors_iff _ _ _).mp hv).1
      obtain ⟨m, hm, hle⟩ := exactDistance?_le_of_mem (logical_cnot_fwd hwf hok σ hv)
      rw [hm]
      show m ≤ colNorm U s.Q.length σ * d
      have hb := weight_vecMulMat_le s.Q.length v (cnotMat s.Q.length U σ) hlen
      rw [hw] at hb
      exact Nat.le_trans hle hb

/-- Lower half of the window, multiplicative form: `d_σ ≤ ρ⁻_σ d'_σ`. -/
theorem exactDistance?_cnotSwap_lower_mul {s : CodeState} (hwf : EncodingWellFormed s)
    {U : List (List Bool)} (hok : cnotMatrix_ok U s.Q.length) (σ : Sector) :
    leOpt (exactDistance? σ s)
      (scaleOpt (colNormInv U s.Q.length σ) (exactDistance? σ (cnotSwapState s U))) := by
  cases hs : exactDistance? σ (cnotSwapState s U) with
  | none => exact leOpt_none _
  | some d =>
      obtain ⟨w, hw, hwt⟩ := minWeight?_attained _ d hs
      have hlen : w.length = s.Q.length := ((mem_logicalVectors_iff _ _ _).mp hw).1
      obtain ⟨m, hm, hle⟩ := exactDistance?_le_of_mem (logical_cnot_bwd hwf hok σ hw)
      rw [hm]
      show m ≤ colNormInv U s.Q.length σ * d
      have hb := weight_vecMulMat_le s.Q.length w (cnotInvMat s.Q.length U σ) hlen
      rw [hwt] at hb
      exact Nat.le_trans hle hb

/-- The `C-COLUMN-CNOT` window of §4.42 for the exact sector distance:
    `⌈d_σ / ρ⁻_σ⌉ ≤ d'_σ ≤ ρ_σ d_σ`, with `+∞` on one side exactly when on
    the other. -/
theorem exactDistance?_cnotSwap_window {s : CodeState} (hwf : EncodingWellFormed s)
    {U : List (List Bool)} (hok : cnotMatrix_ok U s.Q.length) (σ : Sector) :
    WindowRel (colNorm U s.Q.length σ) (colNormInv U s.Q.length σ)
      (exactDistance? σ s) (exactDistance? σ (cnotSwapState s U)) :=
  ⟨exactDistance?_cnotSwap_lower_mul hwf hok σ, exactDistance?_cnotSwap_upper hwf hok σ⟩

/-- The window across an evaluation of `cnotSwap_U`. -/
theorem eval_cnotSwap_window {U : List (List Bool)} {s t : CodeState}
    (h : Eval (Command.cnotSwap U) s t) (hwf : EncodingWellFormed s) (σ : Sector) :
    WindowRel (colNorm U s.Q.length σ) (colNormInv U s.Q.length σ)
      (exactDistance? σ s) (exactDistance? σ t) := by
  cases h with
  | cnotSwap hok hs' =>
      subst hs'
      exact exactDistance?_cnotSwap_window hwf hok σ

/-! ## The column-window interval transformer -/

/-- One sector of the window transformer: `[⌈L / ρ⁻⌉, ρ U]`. -/
def windowInterval (I : Interval) (ρ ρinv : Nat) : Interval :=
  Interval.mk (ceilDivOpt ρinv I.lower) (scaleOpt ρ I.upper)

theorem windowInterval_sound {I : Interval} {ρ ρinv : Nat} {d d' : Option Nat}
    (hI : I.contains d) (hw : WindowRel ρ ρinv d d') : (windowInterval I ρ ρinv).contains d' :=
  ⟨leOpt_trans (ceilDivOpt_monotone ρinv hI.1) hw.ceil,
    leOpt_trans hw.2 (scaleOpt_monotone ρ hI.2)⟩

/-- The §2k consumer rule: each sector by `windowInterval` with the norms
    of `U` over `n` qubits, and the full distance as the minimum of the two
    sector intervals. -/
def columnWindowLedger (U : List (List Bool)) (n : Nat) (L : DistanceLedger) : DistanceLedger :=
  { full := minInterval (windowInterval L.x (colNorm U n Sector.X) (colNormInv U n Sector.X))
      (windowInterval L.z (colNorm U n Sector.Z) (colNormInv U n Sector.Z))
  , x := windowInterval L.x (colNorm U n Sector.X) (colNormInv U n Sector.X)
  , z := windowInterval L.z (colNorm U n Sector.Z) (colNormInv U n Sector.Z) }

/-- The window law of one column map, for a distance reading `δ`. -/
def ColumnWindowLaw (δ : CodeState → ExactDist) (U : List (List Bool)) (n : Nat)
    (s s' : CodeState) : Prop :=
  WindowRel (colNorm U n Sector.X) (colNormInv U n Sector.X) (δ s).x (δ s').x ∧
    WindowRel (colNorm U n Sector.Z) (colNormInv U n Sector.Z) (δ s).z (δ s').z

/-- The window transformer is sound under the window law. -/
theorem column_window_sound (δ : CodeState → ExactDist)
    (hmin : ∀ s, (δ s).full = minOpt (δ s).x (δ s).z)
    {U : List (List Bool)} {n : Nat} {s s' : CodeState}
    (hlaw : ColumnWindowLaw δ U n s s') (L : DistanceLedger) (hL : LedgerSound (δ s) L) :
    LedgerSound (δ s') (columnWindowLedger U n L) := by
  have hx := windowInterval_sound hL.2.1 hlaw.1
  have hz := windowInterval_sound hL.2.2 hlaw.2
  refine ⟨?_, hx, hz⟩
  rw [hmin s']
  exact minInterval_contains hx hz

/-- The window transformer with the `k = 0` collapse of `propagateGate6K`. -/
def columnWindowLedgerK (s' : CodeState) (U : List (List Bool)) (n : Nat) (L : DistanceLedger) :
    DistanceLedger :=
  if stateK s' = 0 then infinityLedger else columnWindowLedger U n L

theorem infinityLedger_sound (δ : CodeState → ExactDist) {s' : CodeState}
    (h : (δ s').full = none ∧ (δ s').x = none ∧ (δ s').z = none) :
    LedgerSound (δ s') infinityLedger := by
  obtain ⟨hf, hx, hz⟩ := h
  unfold LedgerSound Interval.contains infinityLedger
  rw [hf, hx, hz]
  exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

/-- `C-COLUMN-CNOT` as a step transformer, in the shape of
    `gate6_interval_soundness`: the full-distance identity, the `k = 0`
    reading and the window law are laws about `δ`. -/
theorem cnotSwap_window_interval_soundness (δ : CodeState → ExactDist)
    (hmin : ∀ s, (δ s).full = minOpt (δ s).x (δ s).z)
    (hk0 : ∀ s, EncodingWellFormed s → stateK s = 0 →
      (δ s).full = none ∧ (δ s).x = none ∧ (δ s).z = none)
    (hcnot : ∀ U s s', EncodingWellFormed s → Eval (Command.cnotSwap U) s s' →
      ColumnWindowLaw δ U s.Q.length s s') :
    ∀ (L : DistanceLedger) (U : List (List Bool)) (s s' : CodeState),
      EncodingWellFormed s →
      Eval (Command.cnotSwap U) s s' →
      LedgerSound (δ s) L →
      LedgerSound (δ s') (columnWindowLedgerK s' U s.Q.length L) := by
  intro L U s s' hwf hEval hL
  unfold columnWindowLedgerK
  split
  · rename_i hk
    exact infinityLedger_sound δ (hk0 s' (wf_of_eval_all hEval hwf) hk)
  · -- `stateK s' ≠ 0`
    exact column_window_sound δ hmin (hcnot U s s' hwf hEval) L hL

/-- The window law for the exact distance across `cnotSwap_U`. -/
theorem columnWindowLaw_exact {U : List (List Bool)} {s s' : CodeState}
    (hwf : EncodingWellFormed s) (h : Eval (Command.cnotSwap U) s s') :
    ColumnWindowLaw exactDist U s.Q.length s s' := by
  show WindowRel _ _ (exactDistOpt Sector.X s) (exactDistOpt Sector.X s') ∧
    WindowRel _ _ (exactDistOpt Sector.Z s) (exactDistOpt Sector.Z s')
  rw [exactDistOpt_eq_exactDistance?, exactDistOpt_eq_exactDistance?,
    exactDistOpt_eq_exactDistance?, exactDistOpt_eq_exactDistance?]
  exact ⟨eval_cnotSwap_window h hwf Sector.X, eval_cnotSwap_window h hwf Sector.Z⟩

/-- `cnotSwap_window_interval_soundness` for the exact distance: no
    hypothesis is left. -/
theorem cnotSwap_window_interval_soundness_exact :
    ∀ (L : DistanceLedger) (U : List (List Bool)) (s s' : CodeState),
      EncodingWellFormed s →
      Eval (Command.cnotSwap U) s s' →
      LedgerSound (exactDist s) L →
      LedgerSound (exactDist s') (columnWindowLedgerK s' U s.Q.length L) :=
  cnotSwap_window_interval_soundness exactDist exactDist_full exactDist_k0
    (fun _ _ _ hwf h => columnWindowLaw_exact hwf h)

/-! ## The ancilla extension keeps both sector distances

A state whose rows are, in order, the single-qubit rows of its namespace
has no logical: a vector orthogonal to the opposite-sector rows vanishes on
their qubits, so it is the sum of the σ-rows on its support. The ancilla
extension of `E-DECOUPLE` is, up to the order of the namespace, the direct
sum of the parent with such a state, so by the direct-sum law
(`exactDistance?_directSum`) its sector distances are the parent's. -/

/-- Prefixing every vector with a `false` entry prefixes the combination. -/
theorem combineRows_map_cons_false (n : Nat) : ∀ (us : List (List Bool)) (cs : List Bool),
    combineRows (n + 1) (us.map (false :: ·)) cs = false :: combineRows n us cs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | u :: us, true :: cs => by
      show xorVec (false :: u) (combineRows (n + 1) (us.map (false :: ·)) cs) =
        false :: xorVec u (combineRows n us cs)
      rw [combineRows_map_cons_false n us cs]
      rfl
  | _ :: us, false :: cs => combineRows_map_cons_false n us cs

/-- If the rows are, in order, the single-qubit rows of the namespace `Q`,
    every vector orthogonal to the rows of the opposite sector lies in the
    span of the σ-rows. -/
theorem inSpanRows_of_unitRows (σ : Sector) : ∀ (Q : List Nat) (rows : List Row), Q.Nodup →
    rows.map Row.support = Q.map (fun q => [q]) → ∀ v : List Bool, v.length = Q.length →
    (∀ r ∈ rows, r.sector = oppositeSector σ → dotPar v (rowVector Q r) % 2 = 0) →
    inSpanRows Q (rows.filter (fun r => r.sector = σ)) v
  | [], rows, _, hmap, v, hv, _ => by
      have hr : rows = [] := List.map_eq_nil_iff.mp hmap
      subst hr
      have h0 : v = [] := List.eq_nil_of_length_eq_zero hv
      subst h0
      exact ⟨[], rfl, rfl⟩
  | _ :: _, [], _, hmap, _, _, _ => by cases hmap
  | q :: Q', r :: rows', hnd, hmap, v, hv, horth => by
      have hnd' := List.nodup_cons.mp hnd
      rw [List.map_cons, List.map_cons] at hmap
      obtain ⟨hr, hrest⟩ := List.cons.inj hmap
      have hrq : rowVector (q :: Q') r = true :: List.replicate Q'.length false := by
        show r.support.contains q :: rowVector Q' r = _
        rw [rowVector_eq_replicate_of_disjoint Q' r (fun x hx hxr => by
          rw [hr] at hxr
          rw [List.mem_singleton.mp hxr] at hx
          exact hnd'.1 hx), hr]
        rw [List.contains_iff_mem.mpr (List.mem_singleton_self q)]
      have hrow' : ∀ r' ∈ rows', rowVector (q :: Q') r' = false :: rowVector Q' r' := by
        intro r' hr'
        show r'.support.contains q :: rowVector Q' r' = _
        have hm : r'.support ∈ Q'.map (fun q => [q]) := hrest ▸ List.mem_map_of_mem hr'
        obtain ⟨q', hq', he⟩ := List.mem_map.mp hm
        cases hc : r'.support.contains q with
        | false => rfl
        | true =>
            exfalso
            have hmem := List.contains_iff_mem.mp hc
            rw [← he] at hmem
            rw [List.mem_singleton.mp hmem] at hnd'
            exact hnd'.1 hq'
      have hF : ∀ F : List Row, (∀ x ∈ F, x ∈ rows') →
          F.map (rowVector (q :: Q')) = (F.map (rowVector Q')).map (false :: ·) := by
        intro F hFm
        rw [List.map_map]
        apply List.map_congr_left
        intro x hx
        exact hrow' x (hFm x hx)
      have hsub : ∀ x ∈ rows'.filter (fun r => r.sector = σ), x ∈ rows' :=
        fun x hx => (List.mem_filter.mp hx).1
      cases v with
      | nil => cases hv
      | cons b v' =>
          have hv' : v'.length = Q'.length := Nat.succ.inj hv
          have horth' : ∀ r' ∈ rows', r'.sector = oppositeSector σ →
              dotPar v' (rowVector Q' r') % 2 = 0 := by
            intro r' hr' hs'
            have h := horth r' (List.mem_cons_of_mem r hr') hs'
            rw [hrow' r' hr', dotPar_cons, Bool.and_false] at h
            rw [← Nat.zero_add (dotPar v' (rowVector Q' r'))]
            exact h
          obtain ⟨cs, hcl, hcomb⟩ :=
            inSpanRows_of_unitRows σ Q' rows' hnd'.2 hrest v' hv' horth'
          rcases sector_eq_or_opp r.sector σ with hs | hs
          · rw [List.filter_cons_of_pos (p := fun r : Row => decide (r.sector = σ)) (decide_eq_true hs)]
            refine ⟨b :: cs, by rw [List.length_cons, List.length_cons, hcl], ?_⟩
            show combineRows (Q'.length + 1)
              (rowVector (q :: Q') r :: (rows'.filter (fun r => r.sector = σ)).map
                (rowVector (q :: Q'))) (b :: cs) = b :: v'
            rw [hrq, hF _ hsub]
            cases b with
            | true =>
                show xorVec (true :: List.replicate Q'.length false)
                  (combineRows (Q'.length + 1)
                    (((rows'.filter (fun r => r.sector = σ)).map (rowVector Q')).map
                      (false :: ·)) cs) = true :: v'
                rw [combineRows_map_cons_false, hcomb, xorVec_cons,
                  xorVec_replicate_false_left _ v' hv']
                rfl
            | false =>
                show combineRows (Q'.length + 1)
                  (((rows'.filter (fun r => r.sector = σ)).map (rowVector Q')).map
                    (false :: ·)) cs = false :: v'
                rw [combineRows_map_cons_false, hcomb]
          · have hb : b = false := by
              have h := horth r List.mem_cons_self hs
              rw [hrq, dotPar_cons, dotPar_replicate_false] at h
              cases b with
              | false => rfl
              | true => exact absurd h (by decide)
            subst hb
            rw [List.filter_cons_of_neg (p := fun r : Row => decide (r.sector = σ)) (fun h => oppositeSector_ne σ (hs ▸ of_decide_eq_true h))]
            refine ⟨cs, hcl, ?_⟩
            show combineRows (Q'.length + 1)
              ((rows'.filter (fun r => r.sector = σ)).map (rowVector (q :: Q'))) cs = false :: v'
            rw [hF _ hsub, combineRows_map_cons_false, hcomb]

/-- A state whose rows are, in order, the single-qubit rows of its
    namespace has no logical. -/
theorem logicalVectors_unitRows_nil (B : CodeState) (hnd : B.Q.Nodup)
    (hmap : B.rows.map Row.support = B.Q.map (fun q => [q])) (σ : Sector) :
    logicalVectors B σ = [] := by
  cases h : logicalVectors B σ with
  | nil => rfl
  | cons v vs =>
      exfalso
      have hv : v ∈ logicalVectors B σ := by
        rw [h]
        exact List.mem_cons_self
      obtain ⟨hlen, hlog⟩ := (mem_logicalVectors_iff _ _ _).mp hv
      obtain ⟨horth, hspan⟩ := (isLogicalBool_iff_prop _ _ _).mp hlog
      exact hspan (inSpanRows_of_unitRows σ B.Q B.rows hnd hmap v hlen
        (fun r hr hs => horth r (List.mem_filter.mpr ⟨hr, decide_eq_true hs⟩)))

/-- The supports of the rows `E-EXTEND` mints are the sorted additions. -/
theorem extendMintedRows_supports (s : CodeState) (adds : List (Sector × List Nat)) :
    (extendMintedRows s adds).map Row.support = adds.map (fun a => sortNat a.2) := by
  unfold extendMintedRows
  have hlen : adds.length ≤ (mintFresh s.used adds.length).length := by
    rw [mintFresh_length]
    exact Nat.le_refl _
  rw [List.map_map]
  have e : (Row.support ∘ fun rec_id : (Sector × List Nat) × Nat =>
        (⟨rec_id.2, rec_id.1.1, sortNat rec_id.1.2⟩ : Row)) =
      (fun a : Sector × List Nat => sortNat a.2) ∘ Prod.fst := by
    funext x
    rfl
  rw [e, ← List.map_map, List.map_fst_zip hlen]

/-- The added qubits and their rows, as a state of their own. -/
def ancillaState (delta : List Nat) (rows : List Row) : CodeState :=
  { Q := delta, rows := rows, used := [] }

/-- `E-EXTEND` keeps both sector distances when its additions are, in
    order, the single-qubit rows of the fresh qubits `Δ`. -/
theorem exactDistance?_extendState_units (s : CodeState) (hwf : EncodingWellFormed s)
    (delta : List Nat) (adds : List (Sector × List Nat))
    (hfresh : ∀ q, q ∈ delta → ¬ s.Q.contains q) (hnd : delta.Nodup)
    (hunit : adds.map Prod.snd = delta.map (fun q => [q])) (σ : Sector) :
    exactDistance? σ (extendState s delta adds) = exactDistance? σ s := by
  have hndApp : (s.Q ++ delta).Nodup := by
    rw [List.nodup_append]
    refine ⟨hwf.1, hnd, fun x hx y hy hxy => ?_⟩
    subst hxy
    exact hfresh x hy (List.contains_iff_mem.mpr hx)
  have hBmap : (ancillaState delta (extendMintedRows s adds)).rows.map Row.support =
      (ancillaState delta (extendMintedRows s adds)).Q.map (fun q => [q]) := by
    show (extendMintedRows s adds).map Row.support = delta.map (fun q => [q])
    rw [extendMintedRows_supports,
      show adds.map (fun a => sortNat a.2) = (adds.map Prod.snd).map sortNat from
        (List.map_map ..).symm, hunit, List.map_map]
    rfl
  have hC : DirectSumCtx s (ancillaState delta (extendMintedRows s adds)) := by
    refine ⟨fun x hx hxd => hfresh x hxd (List.contains_iff_mem.mpr hx), ?_, ?_⟩
    · intro row hrow q hq
      have h := List.all_eq_true.mp (List.all_eq_true.mp hwf.2.2.2.1 row hrow) q hq
      exact List.contains_iff_mem.mp h
    · intro row hrow q hq
      have hm : row.support ∈ (ancillaState delta (extendMintedRows s adds)).rows.map
          Row.support := List.mem_map_of_mem hrow
      rw [hBmap] at hm
      obtain ⟨q', hq', he⟩ := List.mem_map.mp hm
      rw [← he] at hq
      rw [List.mem_singleton.mp hq]
      exact hq'
  have hperm : (extendState s delta adds).Q.Perm
      (directSumState s (ancillaState delta (extendMintedRows s adds))).Q := by
    show (sortNat ((s.Q ++ delta).eraseDups)).Perm (s.Q ++ delta)
    rw [eraseDups_of_nodup _ hndApp]
    exact sortNat_perm _
  have hB : exactDistance? σ (ancillaState delta (extendMintedRows s adds)) = none :=
    (exactDistance?_eq_none_iff σ _).mpr (logicalVectors_unitRows_nil _ hnd hBmap σ)
  rw [exactDistance?_perm (t := extendState s delta adds) (s := directSumState s (ancillaState delta (extendMintedRows s adds)))
    rfl hperm hndApp σ, exactDistance?_directSum hC σ, hB]
  cases exactDistance? σ s <;> rfl

/-- The same across an evaluation of `extend`. -/
theorem eval_extend_units_distance {delta : List Nat} {adds : List (Sector × List Nat)}
    {s t : CodeState} (h : Eval (Command.extend delta adds) s t) (hwf : EncodingWellFormed s)
    (hunit : adds.map Prod.snd = delta.map (fun q => [q])) (σ : Sector) :
    exactDistance? σ t = exactDistance? σ s := by
  cases h with
  | extend hok hs' _ =>
      subst hs'
      exact exactDistance?_extendState_units s hwf delta adds hok.1 hok.2.1 hunit σ

theorem flatMap_range_units (a b : Nat) : ∀ c : Nat,
    (List.range c).flatMap (fun ci => (List.range a).map (fun j => [b + ci * a + j])) =
      ((List.range (c * a)).map (fun i => b + i)).map (fun q => [q])
  | 0 => by rw [Nat.zero_mul]; rfl
  | c + 1 => by
      rw [List.range_succ, List.flatMap_append, flatMap_range_units a b c, Nat.succ_mul,
        List.range_add, List.map_append, List.map_append, List.flatMap_singleton,
        List.map_map, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      show [b + c * a + j] = [b + (c * a + j)]
      rw [Nat.add_assoc]

/-- The ancilla rows of `E-DECOUPLE` are, in order, the single-qubit rows of
    the ancilla qubits. -/
theorem decoupleAdds_units (s : CodeState) (L : List Nat) (A : List Sector) :
    (decoupleAdds s L A).map Prod.snd = (decoupleDelta s L A).map (fun q => [q]) := by
  unfold decoupleAdds decoupleDelta
  rw [List.map_flatMap]
  refine Eq.trans ?_ (flatMap_range_units A.length (decoupleBase s) (torusCells L).length)
  apply congrArg (fun f => List.flatMap f (List.range (torusCells L).length))
  funext ci
  rw [List.map_map]
  rfl

/-- The `E-EXTEND` step inside `E-DECOUPLE` keeps both sector distances
    (§4.57, step 1), under the extension's applicability premise. -/
theorem decouple_extend_distance (s : CodeState) (hwf : EncodingWellFormed s)
    (L : List Nat) (A : List Sector)
    (hok : extend_ok s (decoupleDelta s L A) (decoupleAdds s L A)) (σ : Sector) :
    exactDistance? σ (extendState s (decoupleDelta s L A) (decoupleAdds s L A)) =
      exactDistance? σ s :=
  exactDistance?_extendState_units s hwf _ _ hok.1 hok.2.1 (decoupleAdds_units s L A) σ

/-! ## The `E-DECOUPLE` window -/

/-- The `E-DECOUPLE` window of §2m and §4.57 for the exact sector distance:
    `⌈d_σ / ρ⁻_σ⌉ ≤ d'_σ ≤ ρ_σ d_σ`, with the norms of `U_γ` over the extended
    namespace `Q ∪ Δ`. -/
theorem eval_decouple_window {L : List Nat} {q : Nat} {A : List Sector}
    {gates : List TorusGate} {TX TZ : List (List (List (List Nat)))} {s t : CodeState}
    (h : Eval (Command.decouple L q A gates TX TZ) s t) (hwf : EncodingWellFormed s)
    (σ : Sector) :
    WindowRel (colNorm (decoupleU s L q A gates) (decoupleQ s L A).length σ)
      (colNormInv (decoupleU s L q A gates) (decoupleQ s L A).length σ)
      (exactDistance? σ s) (exactDistance? σ t) := by
  cases h with
  | decouple _ _ hin _ _ =>
      cases hin with
      | seq h1 h2 =>
          cases h1 with
          | extend hok hs' _ =>
              subst hs'
              have hwfm := wf_extendState _ _ _ hwf hok
              have hw := eval_cnotSwap_window h2 hwfm σ
              rw [decouple_extend_distance s hwf L A hok σ] at hw
              exact hw

/-- The window law of an `E-DECOUPLE` step, for a distance reading `δ`. -/
def DecoupleWindowLaw (δ : CodeState → ExactDist) (L : List Nat) (q : Nat) (A : List Sector)
    (gates : List TorusGate) (s s' : CodeState) : Prop :=
  ColumnWindowLaw δ (decoupleU s L q A gates) (decoupleQ s L A).length s s'

/-- The lower endpoint of an intersection: the larger of two lower endpoints,
    `+∞` when either is. -/
def lowerMaxOpt : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | _, _ => none

/-- The intersection of two intervals. -/
def meetInterval (I J : Interval) : Interval :=
  Interval.mk (lowerMaxOpt I.lower J.lower) (minOpt I.upper J.upper)

theorem meetInterval_contains {I J : Interval} {d : Option Nat}
    (hI : I.contains d) (hJ : J.contains d) : (meetInterval I J).contains d := by
  refine ⟨?_, leOpt_min _ _ _ hI.2 hJ.2⟩
  have h1 := hI.1
  have h2 := hJ.1
  show leOpt (lowerMaxOpt I.lower J.lower) d
  cases ha : I.lower with
  | none => rw [ha] at h1; cases d with
    | none => cases J.lower <;> trivial
    | some _ => exact absurd h1 id
  | some a =>
      cases hb : J.lower with
      | none => rw [hb] at h2; cases d with
        | none => trivial
        | some _ => exact absurd h2 id
      | some b =>
          rw [ha] at h1
          rw [hb] at h2
          cases d with
          | none => trivial
          | some e =>
              have h1' : a ≤ e := h1
              have h2' : b ≤ e := h2
              exact Nat.max_le.mpr ⟨h1', h2'⟩

/-- The §2m consumer rule (`machine/intervals.py`, `E-DECOUPLE`): each sector
    by `windowInterval` with the norms of `U` over `n` qubits; the full
    distance by the minimum of the two sector intervals, intersected with the
    parent's full interval moved by the window with the larger norms
    `[⌈L / max(ρ⁻_X, ρ⁻_Z)⌉, max(ρ_X, ρ_Z) U]`. -/
def decoupleColumnLedger (U : List (List Bool)) (n : Nat) (L : DistanceLedger) :
    DistanceLedger :=
  { full := meetInterval (columnWindowLedger U n L).full
      (windowInterval L.full (max (colNorm U n Sector.X) (colNorm U n Sector.Z))
        (max (colNormInv U n Sector.X) (colNormInv U n Sector.Z)))
  , x := (columnWindowLedger U n L).x
  , z := (columnWindowLedger U n L).z }

/-- `decoupleColumnLedger` is sound under the window law. -/
theorem decouple_column_sound (δ : CodeState → ExactDist)
    (hmin : ∀ s, (δ s).full = minOpt (δ s).x (δ s).z)
    {U : List (List Bool)} {n : Nat} {s s' : CodeState}
    (hlaw : ColumnWindowLaw δ U n s s') (L : DistanceLedger) (hL : LedgerSound (δ s) L) :
    LedgerSound (δ s') (decoupleColumnLedger U n L) := by
  obtain ⟨hf, hx, hz⟩ := column_window_sound δ hmin hlaw L hL
  refine ⟨meetInterval_contains hf ?_, hx, hz⟩
  have hw := WindowRel.min hlaw.1 hlaw.2
  rw [← hmin s, ← hmin s'] at hw
  exact windowInterval_sound hL.1 hw

/-- The §2m consumer rule for an `E-DECOUPLE` step, with the `k = 0`
    collapse of `propagateGate6K`. -/
def decoupleWindowLedgerK (s s' : CodeState) (L : List Nat) (q : Nat) (A : List Sector)
    (gates : List TorusGate) (Ld : DistanceLedger) : DistanceLedger :=
  if stateK s' = 0 then infinityLedger
  else decoupleColumnLedger (decoupleU s L q A gates) (decoupleQ s L A).length Ld

/-- `E-DECOUPLE` as a step transformer, in the shape of
    `gate6_interval_soundness`: the full-distance identity, the `k = 0`
    reading and the window law are laws about `δ`. -/
theorem decouple_window_interval_soundness (δ : CodeState → ExactDist)
    (hmin : ∀ s, (δ s).full = minOpt (δ s).x (δ s).z)
    (hk0 : ∀ s, EncodingWellFormed s → stateK s = 0 →
      (δ s).full = none ∧ (δ s).x = none ∧ (δ s).z = none)
    (hdec : ∀ L q A gates TX TZ s s', EncodingWellFormed s →
      Eval (Command.decouple L q A gates TX TZ) s s' → DecoupleWindowLaw δ L q A gates s s') :
    ∀ (Ld : DistanceLedger) (L : List Nat) (q : Nat) (A : List Sector) (gates : List TorusGate)
      (TX TZ : List (List (List (List Nat)))) (s s' : CodeState),
      EncodingWellFormed s →
      Eval (Command.decouple L q A gates TX TZ) s s' →
      LedgerSound (δ s) Ld →
      LedgerSound (δ s') (decoupleWindowLedgerK s s' L q A gates Ld) := by
  intro Ld L q A gates TX TZ s s' hwf hEval hL
  unfold decoupleWindowLedgerK
  split
  · rename_i hk
    exact infinityLedger_sound δ (hk0 s' (wf_of_eval_all hEval hwf) hk)
  · -- `stateK s' ≠ 0`
    exact decouple_column_sound δ hmin (hdec L q A gates TX TZ s s' hwf hEval) Ld hL

/-- The window law for the exact distance across `E-DECOUPLE`. -/
theorem decoupleWindowLaw_exact {L : List Nat} {q : Nat} {A : List Sector}
    {gates : List TorusGate} {TX TZ : List (List (List (List Nat)))} {s s' : CodeState}
    (hwf : EncodingWellFormed s) (h : Eval (Command.decouple L q A gates TX TZ) s s') :
    DecoupleWindowLaw exactDist L q A gates s s' := by
  show WindowRel _ _ (exactDistOpt Sector.X s) (exactDistOpt Sector.X s') ∧
    WindowRel _ _ (exactDistOpt Sector.Z s) (exactDistOpt Sector.Z s')
  rw [exactDistOpt_eq_exactDistance?, exactDistOpt_eq_exactDistance?,
    exactDistOpt_eq_exactDistance?, exactDistOpt_eq_exactDistance?]
  exact ⟨eval_decouple_window h hwf Sector.X, eval_decouple_window h hwf Sector.Z⟩

/-- `decouple_window_interval_soundness` for the exact distance: no
    hypothesis is left. -/
theorem decouple_window_interval_soundness_exact :
    ∀ (Ld : DistanceLedger) (L : List Nat) (q : Nat) (A : List Sector) (gates : List TorusGate)
      (TX TZ : List (List (List (List Nat)))) (s s' : CodeState),
      EncodingWellFormed s →
      Eval (Command.decouple L q A gates TX TZ) s s' →
      LedgerSound (exactDist s) Ld →
      LedgerSound (exactDist s') (decoupleWindowLedgerK s s' L q A gates Ld) :=
  decouple_window_interval_soundness exactDist exactDist_full exactDist_k0
    (fun _ _ _ _ _ _ _ _ hwf h => decoupleWindowLaw_exact hwf h)

/-! ## Sanity check: the four norms of a CNOT

For `cnotMat2 = [[1, 1], [0, 1]]` (`ColumnCnot.lean`), `U⁻¹ = U`, and the
largest row and column weights of both are `2`, so all four norms are `2`.
This checks that the definitions are the intended ones, by kernel `decide`;
it confirms nothing about the calculus. -/

theorem colNorms_cnotMat2 :
    colNorm cnotMat2 2 Sector.X = 2 ∧ colNormInv cnotMat2 2 Sector.X = 2 ∧
      colNorm cnotMat2 2 Sector.Z = 2 ∧ colNormInv cnotMat2 2 Sector.Z = 2 := by
  decide

end CodeCalculus
