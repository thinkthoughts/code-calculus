import CodeCalculus.StabilizerKernel
import CodeCalculus.Locality
import CodeCalculus.ExactPeel

/-!
# Interval soundness and weight cells of the two cross-sort commands

`spec/JUDGMENT_LAYER.md` §2o states the interval rules of line `stdStab-1`:

* `sdouble` writes `[L, 2U]` to each of the child's three intervals from the
  parent's Pauli-distance interval `[L, U]` (`2 · ∞ = ∞`);
* `shalve(π)` meets the parent's three intervals,
  `[max (L, L_X, L_Z), min (U, U_X, U_Z)]`, and writes `[⌈L*/2⌉, U*]` from the
  met interval `[L*, U*]`.

This module mechanizes their soundness by the argument of
`spec/OPERATIONAL_SEMANTICS.md` §4.13 from the distance cells
(`symplecticDouble_distance`, `halveBy_distance`), including the `+∞` cases
(§4.92 (8)):

* `doubleT_sound`, `doubleT_monotone`: the doubling transformer is `Sound`
  and `Monotone` in the S2 schema of `Interval.lean`, for the step relation
  `DoubleStep` (`d ≤ d' ≤ 2 d`, `+∞` iff `+∞`); `sdouble_step` shows every
  applicable `sdouble` transition is such a step, for each sector and the
  full distance of the child; `sdouble_interval_sound` is the state-level
  statement.
* `shalve_interval_sound`: for every applicable `shalve(π)` transition, a
  parent whose full, `X` and `Z` distances lie in their intervals has a child
  whose Pauli distance lies in `[⌈L*/2⌉, U*]`. It uses `d_X = d_Z` on a
  halving parent in `ExtNat` (`halveBy_ext_X_eq_Z`, which adds the `+∞` case
  to `halveBy_exactDistance_X_eq_Z`).

The weight cells (§4.92 (9)): `symplecticDouble_maxWeight_le`, `w' ≤ 2 w`
under doubling, and `halveBy_maxWeight_le`, `w' ≤ w_X` under halving. The
lower doubling bound `w ≤ w'` is not mechanized here (it needs the retained
display to keep every natural row of a J2 parent).

No `sorry`, no axiom.
-/

namespace CodeCalculus

open Symplectic StabilizerKernel Locality

namespace SymplecticIntervals

/-! ## `ExtNat` helpers -/

/-- `2 · e`, with `2 · ∞ = ∞`. -/
def dbl : ExtNat → ExtNat
  | ExtNat.finite a => ExtNat.finite (2 * a)
  | ExtNat.inf => ExtNat.inf

/-- `⌈e / 2⌉`, with `⌈∞ / 2⌉ = ∞`. -/
def halfCeil : ExtNat → ExtNat
  | ExtNat.finite a => ExtNat.finite ((a + 1) / 2)
  | ExtNat.inf => ExtNat.inf

/-- The maximum of two extended naturals. -/
def emax : ExtNat → ExtNat → ExtNat
  | ExtNat.finite a, ExtNat.finite b => ExtNat.finite (Nat.max a b)
  | _, _ => ExtNat.inf

theorem le_trans' {a b c : ExtNat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;>
    first
    | trivial
    | exact Nat.le_trans h1 h2
    | exact absurd h1 id
    | exact absurd h2 id

theorem le_inf' (a : ExtNat) : a ≤ ExtNat.inf := by cases a <;> trivial

theorem eq_inf_of_inf_le {a : ExtNat} (h : ExtNat.inf ≤ a) : a = ExtNat.inf := by
  cases a
  · exact absurd h id
  · rfl

theorem dbl_mono {a b : ExtNat} (h : a ≤ b) : dbl a ≤ dbl b := by
  cases a <;> cases b
  · rename_i a b
    have h' : a ≤ b := h
    show 2 * a ≤ 2 * b
    omega
  · trivial
  · exact absurd h id
  · trivial

theorem le_dbl (a : ExtNat) : a ≤ dbl a := by
  cases a
  · show _ ≤ 2 * _
    omega
  · trivial

theorem emax_le {a b c : ExtNat} (ha : a ≤ c) (hb : b ≤ c) : emax a b ≤ c := by
  cases a <;> cases b <;> cases c <;>
    first
    | trivial
    | exact absurd ha id
    | exact absurd hb id
    | (show Nat.max _ _ ≤ _; exact Nat.max_le.mpr ⟨ha, hb⟩)

theorem le_emax_left (a b : ExtNat) : a ≤ emax a b := by
  cases a <;> cases b <;>
    first
    | trivial
    | (show _ ≤ Nat.max _ _; exact Nat.le_max_left _ _)

theorem le_emax_right (a b : ExtNat) : b ≤ emax a b := by
  cases a <;> cases b <;>
    first
    | trivial
    | (show _ ≤ Nat.max _ _; exact Nat.le_max_right _ _)

theorem le_min' {t a b : ExtNat} (h1 : t ≤ a) (h2 : t ≤ b) : t ≤ ExtNat.min a b := by
  cases t <;> cases a <;> cases b <;>
    first
    | trivial
    | exact absurd h1 id
    | exact absurd h2 id
    | exact h1
    | exact h2
    | (show _ ≤ Nat.min _ _; exact Nat.le_min.mpr ⟨h1, h2⟩)

theorem min_self' (a : ExtNat) : ExtNat.min a a = a := by
  cases a
  · exact congrArg ExtNat.finite (Nat.min_self _)
  · rfl

/-! ## Doubling -/

/-- The concrete doubling step: `d ≤ d' ≤ 2 d`, and `+∞` exactly when `+∞`. -/
def DoubleStep (d d' : ExtNat) : Prop :=
  (d = ExtNat.inf ∧ d' = ExtNat.inf) ∨
    (∃ a b, d = ExtNat.finite a ∧ d' = ExtNat.finite b ∧ a ≤ b ∧ b ≤ 2 * a)

/-- The doubling transformer `[L, U] ↦ [L, 2U]`. -/
def doubleT (I : AbsInterval) : AbsInterval where
  L := I.L
  U := dbl I.U
  le := le_trans' I.le (le_dbl I.U)

theorem doubleStep_bounds {d d' : ExtNat} (h : DoubleStep d d') : d ≤ d' ∧ d' ≤ dbl d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, h1, h2⟩
  · exact ⟨trivial, trivial⟩
  · exact ⟨h1, h2⟩

/-- **Soundness of the doubling rule** in the S2 schema. -/
theorem doubleT_sound : Sound DoubleStep doubleT := by
  intro I d d' ⟨hL, hU⟩ hs
  obtain ⟨h1, h2⟩ := doubleStep_bounds hs
  exact ⟨le_trans' hL h1, le_trans' h2 (dbl_mono hU)⟩

theorem doubleT_monotone : Monotone doubleT := by
  intro a b ⟨hL, hU⟩
  exact ⟨hL, dbl_mono hU⟩

theorem exactDistance?_ne_none_of_logical {s : CodeState} {σ : Sector} {v : List Bool}
    (hv : CssLogical s.Q.length (sectorVecs s σ) (sectorVecs s (oppositeSector σ)) v) :
    exactDistance? σ s ≠ none :=
  fun h => (exactDistance?_eq_none_iff_noLogical s σ).mp h v hv

/-- Every applicable `sdouble` transition is a doubling step on each sector
    distance of the child. -/
theorem sdouble_step {t : StabState} {s' : CodeState}
    (h : XEval XCommand.sdouble (SortedState.stab t) (SortedState.css s'))
    {e : ExtNat} (he : PauliDistExt t e) (σ : Sector) :
    DoubleStep e (ExtNat.ofOption (exactDistance? σ s')) := by
  cases h with
  | sdouble hwf _ =>
      have hJ1 := hwf.2.1
      rcases he with ⟨rfl, hno⟩ | ⟨d, rfl, hd⟩
      · left
        refine ⟨rfl, ?_⟩
        rw [(symplecticDouble_distance_none t hJ1 σ).mpr hno]
        rfl
      · right
        cases hx : exactDistance? σ (symplecticDoubleState t) with
        | none =>
            obtain ⟨⟨v, hv, _⟩, _⟩ := hd
            exact absurd hv ((symplecticDouble_distance_none t hJ1 σ).mp hx v)
        | some d' =>
            obtain ⟨h1, h2⟩ := symplecticDouble_distance t hJ1 hd σ hx
            exact ⟨d, d', rfl, rfl, h1, h2⟩

/-- **Interval soundness of `sdouble`** (`JUDGMENT_LAYER.md` §2o): if the
    parent's Pauli distance lies in `[L, U]`, each sector distance of the
    child and its full distance `min (d_X', d_Z')` lie in `[L, 2U]`. -/
theorem sdouble_interval_sound {t : StabState} {s' : CodeState}
    (h : XEval XCommand.sdouble (SortedState.stab t) (SortedState.css s'))
    {e L U : ExtNat} (he : PauliDistExt t e) (hL : L ≤ e) (hU : e ≤ U) :
    (∀ σ, L ≤ ExtNat.ofOption (exactDistance? σ s') ∧
      ExtNat.ofOption (exactDistance? σ s') ≤ dbl U) ∧
    L ≤ ExtNat.min (ExtNat.ofOption (exactDistance? Sector.X s'))
        (ExtNat.ofOption (exactDistance? Sector.Z s')) ∧
      ExtNat.min (ExtNat.ofOption (exactDistance? Sector.X s'))
        (ExtNat.ofOption (exactDistance? Sector.Z s')) ≤ dbl U := by
  have hs : ∀ σ, L ≤ ExtNat.ofOption (exactDistance? σ s') ∧
      ExtNat.ofOption (exactDistance? σ s') ≤ dbl U := by
    intro σ
    obtain ⟨h1, h2⟩ := doubleStep_bounds (sdouble_step h he σ)
    exact ⟨le_trans' hL h1, le_trans' h2 (dbl_mono hU)⟩
  refine ⟨hs, le_min' (hs Sector.X).1 (hs Sector.Z).1,
    le_trans' (ExtNat.min_le_left _ _) (hs Sector.X).2⟩

/-! ## Halving -/

open SymplecticHalving in
/-- A halving parent has no `σ`-logical exactly when the child has no Pauli
    logical. -/
theorem halveBy_none_iff {π : List (Nat × Nat)} {s : CodeState} (h : EncodingWellFormed s)
    (hperm : (pairedQ π).Perm s.Q)
    (hprem : HalvePremise π.length (sectorVecs (pairedState π s) Sector.X)
      (sectorVecs (pairedState π s) Sector.Z)) (σ : Sector) :
    exactDistance? σ s = none ↔
      ∀ v, ¬ PauliLogical (halveBy π s).Q.length (halveBy π s).vecs v := by
  have hn : (pairedState π s).Q.length = 2 * π.length := pairedQ_length π
  rw [← exactDistance?_pairedState hperm h.1 σ, exactDistance?_eq_none_iff_noLogical, hn]
  unfold halveBy
  rw [halveState_n, halveState_vecs _ _ hn]
  cases σ
  · exact forall_congr' (fun v => not_congr (halve_xLogical_iff hprem v))
  · constructor
    · intro hno v hv
      apply hno (swapHalves π.length v)
      show CssLogical (2 * π.length) (sectorVecs (pairedState π s) Sector.Z)
        (sectorVecs (pairedState π s) Sector.X) (swapHalves π.length v)
      rw [halve_zLogical_iff hprem, swapHalves_swapHalves _ _ hv.1]
      exact hv
    · intro hno v hv
      exact hno _ ((halve_zLogical_iff hprem v).mp hv)

open SymplecticHalving in
/-- `d_X = d_Z` on a halving parent, read in `ExtNat` (both `+∞` or both
    equal). -/
theorem halveBy_ext_X_eq_Z {π : List (Nat × Nat)} {s : CodeState} (h : EncodingWellFormed s)
    (hperm : (pairedQ π).Perm s.Q)
    (hprem : HalvePremise π.length (sectorVecs (pairedState π s) Sector.X)
      (sectorVecs (pairedState π s) Sector.Z)) :
    ExtNat.ofOption (exactDistance? Sector.X s) = ExtNat.ofOption (exactDistance? Sector.Z s) := by
  cases hX : exactDistance? Sector.X s <;> cases hZ : exactDistance? Sector.Z s
  · rfl
  · rw [(halveBy_none_iff h hperm hprem Sector.Z).mpr
      ((halveBy_none_iff h hperm hprem Sector.X).mp hX)] at hZ
    exact nomatch hZ
  · rw [(halveBy_none_iff h hperm hprem Sector.X).mpr
      ((halveBy_none_iff h hperm hprem Sector.Z).mp hZ)] at hX
    exact nomatch hX
  · rw [halveBy_exactDistance_X_eq_Z h hperm hprem hX hZ]

open SymplecticHalving in
/-- **Interval soundness of `shalve(π)`** (`JUDGMENT_LAYER.md` §2o): if the
    parent's full distance `min (d_X, d_Z)` lies in `[L, U]`, `d_X` in
    `[L_X, U_X]` and `d_Z` in `[L_Z, U_Z]`, the child's Pauli distance lies in
    `[⌈L*/2⌉, U*]` for the met interval
    `[L*, U*] = [max (L, L_X, L_Z), min (U, U_X, U_Z)]`. -/
theorem shalve_interval_sound {π : List (Nat × Nat)} {s : CodeState} {t' : StabState}
    (h : XEval (XCommand.shalve π) (SortedState.css s) (SortedState.stab t'))
    {L U LX UX LZ UZ : ExtNat}
    (hF : L ≤ ExtNat.min (ExtNat.ofOption (exactDistance? Sector.X s))
        (ExtNat.ofOption (exactDistance? Sector.Z s)) ∧
      ExtNat.min (ExtNat.ofOption (exactDistance? Sector.X s))
        (ExtNat.ofOption (exactDistance? Sector.Z s)) ≤ U)
    (hX : LX ≤ ExtNat.ofOption (exactDistance? Sector.X s) ∧
      ExtNat.ofOption (exactDistance? Sector.X s) ≤ UX)
    (hZ : LZ ≤ ExtNat.ofOption (exactDistance? Sector.Z s) ∧
      ExtNat.ofOption (exactDistance? Sector.Z s) ≤ UZ)
    {e' : ExtNat} (he' : PauliDistExt t' e') :
    halfCeil (emax L (emax LX LZ)) ≤ e' ∧
      e' ≤ ExtNat.min U (ExtNat.min UX UZ) := by
  cases h with
  | shalve hwf hperm hprem _ =>
      have hxz := halveBy_ext_X_eq_Z hwf hperm hprem
      generalize hd : ExtNat.ofOption (exactDistance? Sector.X s) = d at hxz hF hX
      rw [← hxz] at hF hZ
      rw [min_self'] at hF
      -- the met interval contains `d`
      have hlo : emax L (emax LX LZ) ≤ d := emax_le hF.1 (emax_le hX.1 hZ.1)
      have hhi : d ≤ ExtNat.min U (ExtNat.min UX UZ) := le_min' hF.2 (le_min' hX.2 hZ.2)
      rcases he' with ⟨rfl, hno⟩ | ⟨d', rfl, hd'⟩
      · have hnone := (halveBy_none_iff hwf hperm hprem Sector.X).mpr hno
        rw [hnone] at hd
        subst hd
        exact ⟨le_inf' _, hhi⟩
      · cases hx : exactDistance? Sector.X s with
        | none =>
            obtain ⟨⟨v, hv, _⟩, _⟩ := hd'
            exact absurd hv ((halveBy_none_iff hwf hperm hprem Sector.X).mp hx v)
        | some dd =>
            rw [hx] at hd
            subst hd
            obtain ⟨h1, h2⟩ := halveBy_distance hwf hperm hprem hd' Sector.X hx
            refine ⟨?_, le_trans' (show ExtNat.finite d' ≤ ExtNat.finite dd from h1) hhi⟩
            revert hlo
            cases emax L (emax LX LZ) with
            | inf => intro hlo; exact absurd hlo id
            | finite m =>
                intro hlo
                have hm : m ≤ dd := hlo
                show (m + 1) / 2 ≤ d'
                omega

/-! ## Weight cells -/

/-- `w` of a stabilizer-sort state: the largest Pauli weight of a row. -/
def stabMaxWeight (t : StabState) : Nat :=
  maxOf (fun r => pauliWeight t.Q.length (symVec t.Q r)) t.rows

/-- `w_σ` of a CSS state: the largest support size of a `σ` row. -/
def sectorMaxWeight (s : CodeState) (σ : Sector) : Nat :=
  maxOf (fun r => r.support.length) (sectorRows s σ)

theorem weight_map_contains (S : List Nat) : ∀ Q : List Nat,
    weight (Q.map (fun q => S.contains q)) = (Q.filter (fun q => S.contains q)).length
  | [] => rfl
  | q :: Q => by
      rw [List.map_cons, weight_cons, weight_map_contains S Q]
      cases h : S.contains q
      · rw [List.filter_cons_of_neg (by rw [h]; decide)]
        rfl
      · rw [List.filter_cons_of_pos h, List.length_cons]
        rfl

/-- The weight of a row vector is the support size, on a repeat-free
    namespace containing a repeat-free support. -/
theorem weight_rowVector (Q : List Nat) (r : Row) (hQ : Q.Nodup) (hS : r.support.Nodup)
    (hsub : ∀ q ∈ r.support, q ∈ Q) : weight (rowVector Q r) = r.support.length := by
  unfold rowVector
  rw [weight_map_contains]
  have hf : (Q.filter (fun q => r.support.contains q)).Nodup := hQ.sublist List.filter_sublist
  apply Nat.le_antisymm
  · apply length_le_of_nodup_subset hS hf
    intro v hv
    exact List.contains_iff_mem.mp (List.mem_filter.mp hv).2
  · apply length_le_of_nodup_subset hf hS
    intro v hv
    exact List.mem_filter.mpr ⟨hsub v hv, List.contains_iff_mem.mpr hv⟩

open SymplecticHalving in
/-- **Halving weight cell** `w' ≤ w_X`: every halved row has Pauli weight at
    most the support size of the parent `X` row it comes from. -/
theorem halveBy_maxWeight_le {π : List (Nat × Nat)} {s : CodeState} (h : EncodingWellFormed s)
    (hperm : (pairedQ π).Perm s.Q) :
    stabMaxWeight (halveBy π s) ≤ sectorMaxWeight s Sector.X := by
  unfold stabMaxWeight halveBy
  rw [maxOf_le_iff]
  intro row hrow
  rw [halveState_rows_eq] at hrow
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hrow
  have hp1 : p.1 ∈ sectorRows (pairedState π s) Sector.X := (List.of_mem_zip hp).1
  have hmem : p.1 ∈ s.rows := (List.mem_filter.mp hp1).1
  have hwf' := wf_pairedState hperm h
  have hlen : (rowVector (pairedState π s).Q p.1).length = 2 * π.length := by
    rw [rowVector_length, pairedState_Q, pairedQ_length]
  rw [halveState_n, show (halveState π.length (pairedState π s)).Q = List.range π.length from rfl,
    symVec_halveRow _ _ hlen]
  refine Nat.le_trans (pauliWeight_le_weight _ _ hlen).1 ?_
  rw [weight_rowVector _ _ hwf'.1 (by simpa using List.all_eq_true.mp hwf'.2.2.2.2.1 p.1 hmem)
    (supports_subset_of_wf hwf' p.1 hmem)]
  exact le_maxOf (fun r : Row => r.support.length) hp1

/-- **Doubling weight cell** `w' ≤ 2 w`: every row of the doubled state is a
    natural row `g` or `swap g` of a parent row vector `g`, whose CSS weight
    is at most twice its Pauli weight. -/
theorem symplecticDouble_maxWeight_le (t : StabState) (h : t.J1) :
    maxWeight (symplecticDoubleState t) ≤ 2 * stabMaxWeight t := by
  unfold maxWeight dispMax
  rw [maxOf_le_iff]
  intro r hr
  have horth := naturalOrthogonal_double t.Q.length t.vecs t.length_vecs (t.J1_vecs h)
  have hnat := constructedStateFrom_rows_natural t.used (2 * t.Q.length) _ horth r hr
  unfold naturalRows at hnat
  obtain ⟨x, hx, hxr⟩ := List.mem_map.mp hnat
  have hsup : r.support = supportOfVector (2 * t.Q.length) x.2 := (congrArg Prod.snd hxr).symm
  have hxl := length_symplecticDoubleVectors t.length_vecs x hx
  -- the support size is the weight of the natural vector
  have hw : r.support.length = weight x.2 := by
    have e := weight_rowVector (List.range (2 * t.Q.length)) r (nodup_range_cf _)
      (by rw [hsup]; exact supportOfVector_nodup _ _)
      (by rw [hsup]; exact supportOfVector_subset _ _)
    rw [← e]
    unfold rowVector
    rw [hsup, map_contains_supportOfVector _ _ hxl]
  rw [hw]
  have hg : ∀ g ∈ t.vecs, weight g ≤ 2 * stabMaxWeight t := by
    intro g hg
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hg
    refine Nat.le_trans (pauliWeight_le_weight _ _ (length_symVec t.Q row)).2 ?_
    exact Nat.mul_le_mul_left 2
      (le_maxOf (fun r => pauliWeight t.Q.length (symVec t.Q r)) hrow)
  rcases mem_doubleVectors hx with ⟨g, hgm, rfl⟩ | ⟨g, hgm, rfl⟩
  · exact hg g hgm
  · rw [weight_swapHalves]
    exact hg g hgm

end SymplecticIntervals

end CodeCalculus
