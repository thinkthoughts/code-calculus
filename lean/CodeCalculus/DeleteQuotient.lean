import CodeCalculus.KernelPermutation
import CodeCalculus.ExactGluePairs
import CodeCalculus.DualityAdjunction
import CodeCalculus.ExactDirectSum

namespace CodeCalculus

/-!
# `C-DELETE-CHECK`: the logical-sector quotient clause on representatives

`spec/OPERATIONAL_SEMANTICS.md` §4.39, part 2, and Gate 2's clause
*quotient-level logical-sector results*.

No quotient type is built, as in `ExactGluePairs.lean`. A logical class is
carried by a representative vector of length `|Q|`, and the quotient
structure is stated through three predicates on representatives that the
development already uses:

* `InNormalizer s σ v` (`N_σ`, the numerator `Z^⊥` for `σ = X`): even overlap
  with every displayed row of the opposite sector;
* `inSpanRows s.Q (sectorRows s σ) v` (`S_σ`, the denominator `X`);
* two representatives `u`, `v` name the same class of `L_σ = N_σ / S_σ` when
  `xorVec u v` is in the span.

A `σ`-logical is a normalizer element outside the span (`isLogicalBool`,
read through `isLogicalBool_iff_prop`).

Write `s` for a well-formed state, `ρ` for a displayed row of sector `σ`,
`s' = deleteState s ρ.id`, `τ` for the opposite sector, `X = sectorRows s σ`,
`X' = sectorRows s' σ`, and `ρv` for the vector of `ρ`. The results:

**Same sector, `0 → X/X' → L_σ(s') → L_σ(s) → 0`.**
* `deleteQuot_normalizer_same`: the numerator is unchanged, so the
  projection `u + X' ↦ u + X` is defined on every representative and is
  onto.
* `deleteQuot_class_project`: equal classes mod `X'` are equal mod `X` (the
  projection is well defined).
* `deleteQuot_kernel`: a vector is in `X` iff it or its sum with `ρv` is in
  `X'`; so the kernel of the projection is `{0 + X', ρv + X'}` and every
  parent class splits into the two child classes of `u` and `u + ρv`.
* `deleteQuot_kernel_nonzero`: those two child classes are distinct.
* `deleteQuot_promoted`: `ρv` is a `σ`-logical of `s'` and not of `s` (the
  newly admitted, promoted class `ρv + X'`).

**Opposite sector, `0 → L_τ(s) → L_τ(s') → F₂ → 0`.**
* `deleteQuot_stab_other`: the denominator `Z` is unchanged, so the
  inclusion `v + Z ↦ v + Z` is injective on classes.
* `deleteQuot_normalizer_other_mono`: `X^⊥ ⊆ X'^⊥`, so the inclusion is
  defined.
* `deleteQuot_ell_descends`: `v ↦ v · ρv` is constant on classes mod `Z`.
* `deleteQuot_normalizer_other_iff`: on `X'^⊥`, a vector is in `X^⊥` iff
  `v · ρv = 0` (exactness in the middle: the image of the inclusion is the
  kernel of the functional).
* `deleteQuot_exposed_exists`: some `v₀ ∈ X'^⊥` has `v₀ · ρv = 1`
  (surjectivity of the functional). This is the step that needs the
  orthogonality lemma of §4.39, proved here as `inSpanRows_or_dual`.
* `deleteQuot_exposed_logical`: every such `v` is a `τ`-logical of `s'` and
  not of `s` (the newly exposed classes), and `deleteQuot_exposed_coset`
  shows they are exactly `v₀` plus a parent normalizer element.
* `deleteQuot_surviving`: on parent normalizer elements, being a
  `τ`-logical of `s'` and of `s` agree (parent classes embed without
  merging).
* `deleteQuot_conjugate_pair`: `(ρv, v₀)` is a conjugate logical pair of
  `s'`.

**The orthogonality lemma.** `inSpanRows_or_dual`: for a row list `W` and a
vector `t`, either `t` is in the span of `W` or some vector is orthogonal to
every row of `W` and has odd overlap with `t`. `double_dualCode_spanCode`
restates it as `(W^⊥)^⊥ ⊆ W` for the predicates of `DualityAdjunction.lean`,
the converse of `le_double_dualCode`.

**Boundary.** No quotient type, no linear map between quotient types, and no
count of classes: the statements are about representatives and the class
relation. The dimension count `k(s') = k(s) + 1` is `stateK_deleteState`
(`WellFormedness.lean`). Parts 1 and 3 of §4.39 (direct sum and addition)
are not mechanized here.
-/

/-! ## The orthogonality lemma -/

/-- A vector is zero or has odd overlap with some vector of its length. -/
theorem zero_or_dual_odd : ∀ t : List Bool,
    t = List.replicate t.length false ∨
      ∃ v : List Bool, v.length = t.length ∧ dotPar v t % 2 = 1
  | [] => Or.inl rfl
  | true :: t => Or.inr ⟨true :: List.replicate t.length false, by simp, by
      rw [dotPar_cons, dotPar_comm (List.replicate _ _) t, dotPar_replicate_false]
      rfl⟩
  | false :: t =>
      match zero_or_dual_odd t with
      | Or.inl h => Or.inl (by rw [List.length_cons, List.replicate_succ, ← h])
      | Or.inr ⟨v, hv, hodd⟩ => Or.inr ⟨false :: v, by simp [hv], by
          rw [dotPar_cons]
          simpa using hodd⟩

/-- **Orthogonality over `F₂`.** A vector is in the span of a row list, or
    some vector is orthogonal to every row and has odd overlap with it. -/
theorem inSpanRows_or_dual (Q : List Nat) : ∀ (W : List Row) (t : List Bool),
    t.length = Q.length →
    inSpanRows Q W t ∨ ∃ v : List Bool, v.length = Q.length ∧
      (∀ w ∈ W, dotPar v (rowVector Q w) % 2 = 0) ∧ dotPar v t % 2 = 1
  | [], t, ht => by
      rcases zero_or_dual_odd t with h | ⟨v, hv, hodd⟩
      · left
        refine ⟨[], rfl, ?_⟩
        show List.replicate Q.length false = t
        rw [← ht]
        exact h.symm
      · right
        exact ⟨v, hv.trans ht, (fun _ hw => by cases hw), hodd⟩
  | w :: W, t, ht => by
      have hw : (rowVector Q w).length = Q.length := rowVector_length Q w
      rcases inSpanRows_or_dual Q W t ht with h | ⟨a, ha, haW, hat⟩
      · left
        exact inSpanRows_of_sublist Q (List.sublist_cons_self w W) t h
      · rcases Nat.mod_two_eq_zero_or_one (dotPar a (rowVector Q w)) with haw | haw
        · right
          refine ⟨a, ha, fun x hx => ?_, hat⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact haw
          · exact haW x hx
        · have htw : (xorVec t (rowVector Q w)).length = Q.length := by
            rw [xorVec_length _ _ (by rw [ht, hw]), ht]
          rcases inSpanRows_or_dual Q W (xorVec t (rowVector Q w)) htw with
            h | ⟨c, hc, hcW, hct⟩
          · left
            obtain ⟨cs, hlen, heq⟩ := h
            refine ⟨true :: cs, by simp [hlen], ?_⟩
            show xorVec (rowVector Q w) (combineRows Q.length (W.map (rowVector Q)) cs) = t
            rw [heq, xorVec_comm t, xorVec_cancel_left _ _ (by rw [hw, ht])]
          · have hsplit := dotPar_xorVec c t (rowVector Q w) (by rw [ht, hw])
            rcases Nat.mod_two_eq_zero_or_one (dotPar c (rowVector Q w)) with hcw | hcw
            · right
              refine ⟨c, hc, fun x hx => ?_, by omega⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hcw
              · exact hcW x hx
            · right
              have hac : a.length = c.length := by rw [ha, hc]
              refine ⟨xorVec a c, by rw [xorVec_length _ _ hac, ha], fun x hx => ?_, ?_⟩
              · rw [dotPar_xorVec_left a c _ hac]
                rcases List.mem_cons.mp hx with rfl | hx
                · omega
                · have h1 := haW x hx
                  have h2 := hcW x hx
                  omega
              · rw [dotPar_xorVec_left a c _ hac]
                omega

/-- `(W^⊥)^⊥ ⊆ W` for the row space of a row list: with
    `le_double_dualCode`, the double orthogonal complement of a row space is
    the row space (the Lemma of §4.39). -/
theorem double_dualCode_spanCode {Q : List Nat} {rows : List Row} {v : List Bool}
    (h : dualCode Q.length (dualCode Q.length (spanCode Q rows)) v) : spanCode Q rows v := by
  obtain ⟨hv, hperp⟩ := h
  refine ⟨hv, ?_⟩
  rcases inSpanRows_or_dual Q rows v hv with hs | ⟨u, hu, huW, huv⟩
  · exact hs
  · have hdual : dualCode Q.length (spanCode Q rows) u :=
      ⟨hu, fun w _ hw => dotPar_even_of_inSpanRows Q rows u w hw.2 huW⟩
    have h0 := hperp u hu hdual
    rw [dotPar_comm, huv] at h0
    exact absurd h0 (by decide)

/-! ## Span over a permuted row list -/

theorem inSpanRows_perm (Q : List Nat) {l1 l2 : List Row} (p : l1.Perm l2) :
    ∀ t, inSpanRows Q l1 t → inSpanRows Q l2 t := by
  induction p with
  | nil => exact fun _ h => h
  | cons x _ ih =>
      rintro t ⟨cs, hlen, heq⟩
      cases cs with
      | nil => cases hlen
      | cons c cs =>
          obtain ⟨cs', hlen', heq'⟩ := ih _ ⟨cs, Nat.succ.inj hlen, rfl⟩
          refine ⟨c :: cs', by rw [List.length_cons, List.length_cons, hlen'], ?_⟩
          cases c
          · simp only [List.map_cons, combineRows] at heq ⊢
            rw [heq']
            exact heq
          · simp only [List.map_cons, combineRows] at heq ⊢
            rw [heq']
            exact heq
  | swap x y l =>
      rintro t ⟨cs, hlen, heq⟩
      rcases cs with _ | ⟨c1, _ | ⟨c2, cs⟩⟩
      · exact absurd hlen (Nat.ne_of_lt (Nat.zero_lt_succ _))
      · exact absurd hlen (Nat.ne_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ _)))
      · refine ⟨c2 :: c1 :: cs, hlen, ?_⟩
        rw [← heq]
        have hR := combineRows_length Q.length (l.map (rowVector Q)) cs (rowVectors_length Q l)
        cases c1 <;> cases c2 <;> simp only [List.map_cons, combineRows]
        exact xorVec_left_comm _ _ _ (by rw [rowVector_length, rowVector_length])
          (by rw [rowVector_length, hR])
  | trans _ _ ih1 ih2 => exact fun t h => ih2 t (ih1 t h)

/-! ## The deletion setting -/

section Delete

variable {s : CodeState} (hwf : EncodingWellFormed s) {row : Row} (hmem : row ∈ s.rows)

include hwf hmem

/-- The deleted row's sector after deletion is the rest of the sector, up to
    order, with the row appended. -/
theorem sectorRows_perm_deleteState :
    (sectorRows s row.sector).Perm (sectorRows (deleteState s row.id) row.sector ++ [row]) := by
  have h := sectorRows_perm_peers s hwf.2.1 row hmem
  unfold sectorRows
  rw [sectorRows_deleteState s row.id row.sector]
  exact h

/-- The opposite sector is unchanged by the deletion. -/
theorem deleteQuot_stab_other :
    sectorRows (deleteState s row.id) (oppositeSector row.sector) =
      sectorRows s (oppositeSector row.sector) :=
  sectorRows_deleteState_of_other hwf.2.1 hmem (oppositeSector_ne row.sector).symm

/-! ### Same sector -/

/-- The numerator `N_σ` is unchanged: it reads only the opposite sector. -/
theorem deleteQuot_normalizer_same (u : List Bool) :
    InNormalizer (deleteState s row.id) row.sector u ↔ InNormalizer s row.sector u := by
  unfold InNormalizer
  rw [deleteQuot_stab_other hwf hmem]
  exact Iff.rfl

omit hwf hmem in
/-- The projection `L_σ(s') → L_σ(s)` is well defined on classes. -/
theorem deleteQuot_class_project (t : List Bool)
    (h : inSpanRows s.Q (sectorRows (deleteState s row.id) row.sector) t) :
    inSpanRows s.Q (sectorRows s row.sector) t :=
  inSpanRows_of_sublist s.Q (sectorRows_deleteState_sublist s row.id row.sector) t h

/-- The kernel of the projection: a vector lies in `X` iff it or its sum with
    the deleted row lies in `X'`. -/
theorem deleteQuot_kernel (t : List Bool) (ht : t.length = s.Q.length) :
    inSpanRows s.Q (sectorRows s row.sector) t ↔
      inSpanRows s.Q (sectorRows (deleteState s row.id) row.sector) t ∨
        inSpanRows s.Q (sectorRows (deleteState s row.id) row.sector)
          (xorVec t (rowVector s.Q row)) := by
  have hp := sectorRows_perm_deleteState hwf hmem
  rw [← inSpanRows_append_singleton_iff s.Q _ row t ht]
  exact ⟨inSpanRows_perm s.Q hp t, inSpanRows_perm s.Q hp.symm t⟩

/-- The deleted row is not in `X'` (I2), so the kernel `X/X'` has two
    distinct classes, and it is in `X`. -/
theorem deleteQuot_kernel_nonzero :
    ¬ inSpanRows s.Q (sectorRows (deleteState s row.id) row.sector) (rowVector s.Q row) ∧
      inSpanRows s.Q (sectorRows s row.sector) (rowVector s.Q row) := by
  refine ⟨?_, inSpanRows_of_mem s.Q (List.mem_filter.mpr ⟨hmem, by simp⟩)⟩
  have hind := (independentGenerator_iff s hwf.2.1 row hmem).mp (hwf.2.2.2.2.2.2.2 row hmem)
  intro h
  apply hind
  unfold sectorRows at h
  rw [sectorRows_deleteState s row.id row.sector] at h
  exact h

/-- The promoted class: the deleted row is a `σ`-logical of `s'` and not a
    `σ`-logical of `s`. -/
theorem deleteQuot_promoted :
    isLogicalBool (deleteState s row.id) row.sector (rowVector s.Q row) = true ∧
      isLogicalBool s row.sector (rowVector s.Q row) = false := by
  have hk := deleteQuot_kernel_nonzero hwf hmem
  have hN : InNormalizer s row.sector (rowVector s.Q row) :=
    inNormalizer_of_inSpanRows_wf hwf row.sector _ hk.2
  refine ⟨(isLogicalBool_iff_prop _ _ _).mpr
    ⟨(deleteQuot_normalizer_same hwf hmem _).mpr hN, hk.1⟩, ?_⟩
  cases h : isLogicalBool s row.sector (rowVector s.Q row) with
  | false => rfl
  | true => exact absurd hk.2 ((isLogicalBool_iff_prop _ _ _).mp h).2

/-! ### Opposite sector -/

omit hwf hmem in
/-- `X^⊥ ⊆ X'^⊥`: the inclusion `L_τ(s) → L_τ(s')` is defined. -/
theorem deleteQuot_normalizer_other_mono (v : List Bool)
    (h : InNormalizer s (oppositeSector row.sector) v) :
    InNormalizer (deleteState s row.id) (oppositeSector row.sector) v := by
  intro r hr
  rw [oppositeSector_involutive] at hr
  apply h r
  rw [oppositeSector_involutive]
  exact (sectorRows_deleteState_sublist s row.id row.sector).subset hr

/-- On `X'^⊥`, membership in `X^⊥` is the vanishing of `v · ρv`: the image
    of the inclusion is the kernel of the functional. -/
theorem deleteQuot_normalizer_other_iff (v : List Bool)
    (h : InNormalizer (deleteState s row.id) (oppositeSector row.sector) v) :
    InNormalizer s (oppositeSector row.sector) v ↔ dotPar v (rowVector s.Q row) % 2 = 0 := by
  constructor
  · intro hN
    apply hN row
    rw [oppositeSector_involutive]
    exact List.mem_filter.mpr ⟨hmem, by simp⟩
  · intro h0 r hr
    rw [oppositeSector_involutive] at hr
    have hrs := List.mem_filter.mp hr
    by_cases hid : r.id = row.id
    · rw [id_inj_of_nodup hwf.2.1 hrs.1 hmem hid]
      exact h0
    · apply h r
      rw [oppositeSector_involutive]
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hrs.1, decide_eq_true hid⟩, hrs.2⟩

/-- The functional `v ↦ v · ρv` is constant on classes mod `Z`. -/
theorem deleteQuot_ell_descends (v w : List Bool) (hvw : v.length = w.length)
    (h : inSpanRows s.Q (sectorRows s (oppositeSector row.sector)) (xorVec v w)) :
    dotPar v (rowVector s.Q row) % 2 = dotPar w (rowVector s.Q row) % 2 := by
  have hN := inNormalizer_of_inSpanRows_wf hwf _ _ h
  have h0 : dotPar (xorVec v w) (rowVector s.Q row) % 2 = 0 := by
    apply hN row
    rw [oppositeSector_involutive]
    exact List.mem_filter.mpr ⟨hmem, by simp⟩
  rw [dotPar_xorVec_left v w _ hvw] at h0
  omega

/-- The functional is onto: some `v₀ ∈ X'^⊥` has odd overlap with the
    deleted row. -/
theorem deleteQuot_exposed_exists :
    ∃ v0 : List Bool, v0.length = s.Q.length ∧
      InNormalizer (deleteState s row.id) (oppositeSector row.sector) v0 ∧
      dotPar v0 (rowVector s.Q row) % 2 = 1 := by
  rcases inSpanRows_or_dual s.Q (sectorRows (deleteState s row.id) row.sector)
      (rowVector s.Q row) (rowVector_length s.Q row) with h | ⟨v0, hv0, hperp, hodd⟩
  · exact absurd h (deleteQuot_kernel_nonzero hwf hmem).1
  · refine ⟨v0, hv0, fun r hr => ?_, hodd⟩
    rw [oppositeSector_involutive] at hr
    exact hperp r hr

/-- The newly exposed classes: a vector of `X'^⊥` with odd overlap with the
    deleted row is a `τ`-logical of `s'` and not a `τ`-logical of `s`. -/
theorem deleteQuot_exposed_logical (v : List Bool)
    (hN : InNormalizer (deleteState s row.id) (oppositeSector row.sector) v)
    (hodd : dotPar v (rowVector s.Q row) % 2 = 1) :
    isLogicalBool (deleteState s row.id) (oppositeSector row.sector) v = true ∧
      isLogicalBool s (oppositeSector row.sector) v = false := by
  refine ⟨(isLogicalBool_iff_prop _ _ _).mpr ⟨hN, fun hs => ?_⟩, ?_⟩
  · rw [deleteQuot_stab_other hwf hmem] at hs
    have hz := inNormalizer_of_inSpanRows_wf hwf _ _ hs
    have h0 := (deleteQuot_normalizer_other_iff hwf hmem v hN).mp hz
    omega
  · cases h : isLogicalBool s (oppositeSector row.sector) v with
    | false => rfl
    | true =>
        have h0 := (deleteQuot_normalizer_other_iff hwf hmem v hN).mp
          ((isLogicalBool_iff_prop _ _ _).mp h).1
        omega

/-- The exposed classes are one coset: any two vectors of `X'^⊥` with odd
    overlap with the deleted row differ by an element of `X^⊥`. -/
theorem deleteQuot_exposed_coset (v v0 : List Bool) (hvv0 : v.length = v0.length)
    (hN : InNormalizer (deleteState s row.id) (oppositeSector row.sector) v)
    (hN0 : InNormalizer (deleteState s row.id) (oppositeSector row.sector) v0)
    (hodd : dotPar v (rowVector s.Q row) % 2 = 1)
    (hodd0 : dotPar v0 (rowVector s.Q row) % 2 = 1) :
    InNormalizer s (oppositeSector row.sector) (xorVec v v0) := by
  apply (deleteQuot_normalizer_other_iff hwf hmem _ (inNormalizer_xor _ _ v v0 hvv0 hN hN0)).mpr
  rw [dotPar_xorVec_left v v0 _ hvv0]
  omega

/-- Surviving classes: on parent normalizer elements, being a `τ`-logical
    is the same before and after the deletion, so parent classes embed
    without merging. -/
theorem deleteQuot_surviving (v : List Bool)
    (hN : InNormalizer s (oppositeSector row.sector) v) :
    isLogicalBool (deleteState s row.id) (oppositeSector row.sector) v =
      isLogicalBool s (oppositeSector row.sector) v := by
  have hN' := deleteQuot_normalizer_other_mono v hN
  cases h : isLogicalBool s (oppositeSector row.sector) v with
  | true =>
      have hs := ((isLogicalBool_iff_prop _ _ _).mp h).2
      refine (isLogicalBool_iff_prop _ _ _).mpr ⟨hN', ?_⟩
      show ¬ inSpanRows s.Q (sectorRows (deleteState s row.id) (oppositeSector row.sector)) v
      rw [deleteQuot_stab_other hwf hmem]
      exact hs
  | false =>
      cases h' : isLogicalBool (deleteState s row.id) (oppositeSector row.sector) v with
      | false => rfl
      | true =>
          have hs := ((isLogicalBool_iff_prop _ _ _).mp h').2
          have hlog : isLogicalBool s (oppositeSector row.sector) v = true := by
            refine (isLogicalBool_iff_prop _ _ _).mpr ⟨hN, ?_⟩
            have e := deleteQuot_stab_other hwf hmem
            intro hz
            apply hs
            show inSpanRows s.Q (sectorRows (deleteState s row.id) (oppositeSector row.sector)) v
            rw [e]
            exact hz
          rw [h] at hlog
          exact absurd hlog Bool.false_ne_true

/-- The conjugate logical pair of the added logical qubit: the deleted row
    and an exposed vector `v₀` are logicals of `s'` in the two sectors with
    odd overlap. -/
theorem deleteQuot_conjugate_pair :
    ∃ v0 : List Bool, v0.length = s.Q.length ∧
      isLogicalBool (deleteState s row.id) row.sector (rowVector s.Q row) = true ∧
      isLogicalBool (deleteState s row.id) (oppositeSector row.sector) v0 = true ∧
      dotPar (rowVector s.Q row) v0 % 2 = 1 := by
  obtain ⟨v0, hv0, hN, hodd⟩ := deleteQuot_exposed_exists hwf hmem
  refine ⟨v0, hv0, (deleteQuot_promoted hwf hmem).1,
    (deleteQuot_exposed_logical hwf hmem v0 hN hodd).1, ?_⟩
  rw [dotPar_comm]
  exact hodd

end Delete

end CodeCalculus
