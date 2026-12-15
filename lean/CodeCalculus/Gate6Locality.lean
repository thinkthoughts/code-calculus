import CodeCalculus.Locality
import CodeCalculus.SplitHadamard

/-!
# Layout cells of the Gate 6 moves, `E-SPLIT`, `E-GLUE` and `P-RELABEL`

`spec/JUDGMENT_LAYER.md` §2d.5 and §2n state the `w` and `r` cells of the moves
after `E-GRAFT` (`spec/OPERATIONAL_SEMANTICS.md` §4.21, 2026-11-10 addendum;
§4.48; §4.56). This module proves them from the state updates. The layout is
the parameter `δ` of `Locality.radius`, held beside the state.

* **Sub-support moves** (`r' ≤ r`, `w' ≤ w`): every child support is a
  sublist of a parent support (`dispMax_le_of_sublist`).
  - split-subset `E-LOCAL-HADAMARD`: `maxWeight_hadamardSplit_le`,
    `radius_hadamardSplit_le` (each child row is a piece of a parent row);
  - `E-PEEL`: `maxWeight_peel_le`, `radius_peel_le` (shortened or kept rows);
  - `E-PUNCTURE`: `maxWeight_puncture_le`, `radius_puncture_le`;
  - `E-SPLIT`: `maxWeight_split_le`, `radius_split_le`.
* **`P-REBASE`** (recomputed, no direction): `radius_rebase`, the child's
  radius is the maximum over the kept rows of the other sector and the minted
  rows; the kept part is at most `r` (`radius_rebase_kept_le`).
* **`E-EXTEND`** with a supplied layout `δ'` that agrees with `δ` on the
  parent's namespace (`λ'|_Q = λ`): `radius_extend`,
  `r' = max(r, max diam_{λ'}(new rows))`, and `maxWeight_extend`. The honesty
  of the supplied layout is a separate premise of the cell and is not read.
* **`E-GLUE`** with a merged layout that agrees with each factor's layout on
  that factor's namespace: `radius_glue`,
  `r = max(r_A, r_B, max diam(seam rows))`, and `maxWeight_glue`.
* **`P-RELABEL`** under the transported layout `λ ∘ σ⁻¹` (any `δ'` with
  `δ' (σ u) (σ v) = δ u v` on `Q`): `radius_relabel`, `r' = r`.

No `sorry`; the module depends only on `propext` and `Quot.sound`.
-/

namespace CodeCalculus.Locality

open CodeCalculus

/-! ## Generic lemmas -/

/-- If every child support is a sublist of some parent support and `f` is
    monotone under sublists, the child's maximum is at most the parent's. -/
theorem dispMax_le_of_sublist (f : List Nat → Nat)
    (hf : ∀ {S' S : List Nat}, S'.Sublist S → f S' ≤ f S) {s t : CodeState}
    (h : ∀ c ∈ t.rows, ∃ r ∈ s.rows, c.support.Sublist r.support) :
    dispMax f t ≤ dispMax f s :=
  maxOf_le_of_dominated fun c hc =>
    let ⟨r, hr, hsub⟩ := h c hc
    ⟨r, hr, hf hsub⟩

theorem length_mono {S' S : List Nat} (h : S'.Sublist S) : S'.length ≤ S.length :=
  h.length_le

theorem diam_mono_sublist (δ : Nat → Nat → Nat) {S' S : List Nat} (h : S'.Sublist S) :
    diam δ S' ≤ diam δ S :=
  diam_mono δ fun _ hx => h.subset hx

/-- The diameter reads only the members of a support, and `δ` on them. -/
theorem diam_congr {δ δ' : Nat → Nat → Nat} {S S' : List Nat} (hm : ∀ x, x ∈ S ↔ x ∈ S')
    (hδ : ∀ u ∈ S, ∀ v ∈ S, δ u v = δ' u v) : diam δ S = diam δ' S' :=
  Nat.le_antisymm
    ((diam_le_iff δ S _).mpr fun u hu v hv => by
      rw [hδ u hu v hv]; exact le_diam δ' ((hm u).mp hu) ((hm v).mp hv))
    ((diam_le_iff δ' S' _).mpr fun u hu v hv => by
      rw [← hδ u ((hm u).mpr hu) v ((hm v).mpr hv)]
      exact le_diam δ ((hm u).mpr hu) ((hm v).mpr hv))

/-- The radius of a display whose supports lie in `Q` depends on the layout
    only on `Q`. -/
theorem radius_congr {δ δ' : Nat → Nat → Nat} {s : CodeState}
    (hpl : ∀ r ∈ s.rows, ∀ q ∈ r.support, q ∈ s.Q)
    (hδ : ∀ u ∈ s.Q, ∀ v ∈ s.Q, δ u v = δ' u v) : radius δ s = radius δ' s :=
  maxOf_congr fun r hr => diam_congr (fun _ => Iff.rfl)
    fun u hu v hv => hδ u (hpl r hr u hu) v (hpl r hr v hv)

/-! ## Split-subset `E-LOCAL-HADAMARD` -/

theorem splitHadamard_sublist {s : CodeState} {T : List Nat} :
    ∀ c ∈ (splitHadamardState s T).rows, ∃ r ∈ s.rows, c.support.Sublist r.support := by
  intro c hc
  obtain ⟨r, hr, hp⟩ := splitRow_origin s T c hc
  refine ⟨r, hr, ?_⟩
  rcases hp with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> exact List.filter_sublist

/-- Split-subset `E-LOCAL-HADAMARD` (§2d.5): `w' ≤ w`. -/
theorem maxWeight_hadamardSplit_le {s t : CodeState} {T : List Nat}
    (h : Eval (Command.hadamard T) s t) (hsplit : ProperSubset T s.Q) :
    maxWeight t ≤ maxWeight s := by
  rw [eval_hadamardSplit_eq h hsplit]
  exact dispMax_le_of_sublist _ length_mono splitHadamard_sublist

/-- Split-subset `E-LOCAL-HADAMARD` (§2d.5): `r' ≤ r`, in the parent's layout. -/
theorem radius_hadamardSplit_le (δ : Nat → Nat → Nat) {s t : CodeState} {T : List Nat}
    (h : Eval (Command.hadamard T) s t) (hsplit : ProperSubset T s.Q) :
    radius δ t ≤ radius δ s := by
  rw [eval_hadamardSplit_eq h hsplit]
  exact dispMax_le_of_sublist _ (diam_mono_sublist δ) splitHadamard_sublist

/-! ## `E-PEEL` and `E-PUNCTURE` -/

theorem shortenRow_sublist (q : Nat) (r : Row) : (shortenRow q r).support.Sublist r.support := by
  unfold shortenRow
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem peel_sublist (s : CodeState) (q r_id : Nat) :
    ∀ c ∈ (peelState s q r_id).rows, ∃ r ∈ s.rows, c.support.Sublist r.support := by
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
  exact ⟨r, (List.mem_filter.mp hr).1, shortenRow_sublist q r⟩

/-- `E-PEEL` (§2d.5): `w' ≤ w`. -/
theorem maxWeight_peel_le {s t : CodeState} {q : Nat} {τ : Sector} {r_id : Nat}
    (h : Eval (Command.peel q τ r_id) s t) : maxWeight t ≤ maxWeight s := by
  rw [eval_peel_eq h]
  exact dispMax_le_of_sublist _ length_mono (peel_sublist s q r_id)

/-- `E-PEEL` (§2d.5): `r' ≤ r`, the child's layout being the parent's
    restricted to `Q ∖ {q}` (the same `δ`). -/
theorem radius_peel_le (δ : Nat → Nat → Nat) {s t : CodeState} {q : Nat} {τ : Sector}
    {r_id : Nat} (h : Eval (Command.peel q τ r_id) s t) : radius δ t ≤ radius δ s := by
  rw [eval_peel_eq h]
  exact dispMax_le_of_sublist _ (diam_mono_sublist δ) (peel_sublist s q r_id)

theorem puncture_sublist (s : CodeState) (q : Nat) :
    ∀ c ∈ (punctureState s q).rows, ∃ r ∈ s.rows, c.support.Sublist r.support :=
  fun c hc => ⟨c, (List.mem_filter.mp hc).1, List.Sublist.refl _⟩

/-- `E-PUNCTURE` (§2d.5): `w' ≤ w`. -/
theorem maxWeight_puncture_le {s t : CodeState} {q : Nat}
    (h : Eval (Command.puncture q) s t) : maxWeight t ≤ maxWeight s := by
  rw [eval_puncture_eq h]
  exact dispMax_le_of_sublist _ length_mono (puncture_sublist s q)

/-- `E-PUNCTURE` (§2d.5): `r' ≤ r`. -/
theorem radius_puncture_le (δ : Nat → Nat → Nat) {s t : CodeState} {q : Nat}
    (h : Eval (Command.puncture q) s t) : radius δ t ≤ radius δ s := by
  rw [eval_puncture_eq h]
  exact dispMax_le_of_sublist _ (diam_mono_sublist δ) (puncture_sublist s q)

/-! ## `E-SPLIT` -/

theorem split_sublist (s : CodeState) (R : List Nat) :
    ∀ c ∈ (deleteAll s R).rows, ∃ r ∈ s.rows, c.support.Sublist r.support :=
  fun c hc => ⟨c, ((mem_deleteAll_rows R s c).mp hc).1, List.Sublist.refl _⟩

/-- `E-SPLIT` (§2d.5, §4.48): `w' ≤ w`. -/
theorem maxWeight_split_le {s t : CodeState} {QA R : List Nat}
    (h : Eval (Command.split QA R) s t) : maxWeight t ≤ maxWeight s := by
  rw [eval_split_eq h]
  exact dispMax_le_of_sublist _ length_mono (split_sublist s R)

/-- `E-SPLIT` (§2d.5, §4.48): `r' ≤ r`. -/
theorem radius_split_le (δ : Nat → Nat → Nat) {s t : CodeState} {QA R : List Nat}
    (h : Eval (Command.split QA R) s t) : radius δ t ≤ radius δ s := by
  rw [eval_split_eq h]
  exact dispMax_le_of_sublist _ (diam_mono_sublist δ) (split_sublist s R)

/-! ## `P-REBASE` -/

/-- `P-REBASE` (§2d.5): the radius is recomputed over the kept rows of the
    other sector and the minted rows, in the same layout. No direction is
    claimed: both `r' > r` and `r' < r` occur. -/
theorem radius_rebase (δ : Nat → Nat → Nat) {s t : CodeState} {σ : Sector}
    {M : List (List Nat)} (h : Eval (Command.rebase σ M) s t) :
    radius δ t = max (maxOf (fun r => diam δ r.support) (s.rows.filter (fun r => r.sector ≠ σ)))
      (maxOf (fun r => diam δ r.support) (rebaseMintedRows s σ M)) := by
  rw [eval_rebase_eq h]
  exact maxOf_append _ _ _

/-- `P-REBASE`: the kept rows contribute at most the parent's radius. -/
theorem radius_rebase_kept_le (δ : Nat → Nat → Nat) (s : CodeState) (σ : Sector) :
    maxOf (fun r => diam δ r.support) (s.rows.filter (fun r => r.sector ≠ σ)) ≤ radius δ s :=
  maxOf_le_of_subset _ fun _ hx => (List.mem_filter.mp hx).1

/-- `P-REBASE`: `w` recomputed the same way. -/
theorem maxWeight_rebase {s t : CodeState} {σ : Sector} {M : List (List Nat)}
    (h : Eval (Command.rebase σ M) s t) :
    maxWeight t = max (maxOf (fun r => r.support.length) (s.rows.filter (fun r => r.sector ≠ σ)))
      (maxOf (fun r => r.support.length) (rebaseMintedRows s σ M)) := by
  rw [eval_rebase_eq h]
  exact maxOf_append _ _ _

/-! ## `E-EXTEND` with a supplied layout -/

/-- `E-EXTEND` (§2d.5): with a supplied layout `δ'` that agrees with the
    parent's layout `δ` on `Q` (`λ'|_Q = λ`) and a placed parent,
    `r' = max(r, max diam_{λ'}(new rows))`, so `r' ≥ r`. -/
theorem radius_extend (δ δ' : Nat → Nat → Nat) {s t : CodeState} {Δ : List Nat}
    {adds : List (Sector × List Nat)} (h : Eval (Command.extend Δ adds) s t)
    (hpl : Placed s) (hagree : ∀ u ∈ s.Q, ∀ v ∈ s.Q, δ u v = δ' u v) :
    radius δ' t = max (radius δ s) (maxOf (fun r => diam δ' r.support) (extendMintedRows s adds)) := by
  rw [eval_extend_eq h]
  show maxOf _ (s.rows ++ extendMintedRows s adds) = _
  rw [maxOf_append]
  congr 1
  exact (radius_congr hpl.1 hagree).symm

/-- `E-EXTEND`: `w' = max(w, max wt(new rows))`. -/
theorem maxWeight_extend {s t : CodeState} {Δ : List Nat} {adds : List (Sector × List Nat)}
    (h : Eval (Command.extend Δ adds) s t) :
    maxWeight t = max (maxWeight s) (maxOf (fun r => r.support.length) (extendMintedRows s adds)) := by
  rw [eval_extend_eq h]
  exact maxOf_append _ _ _

/-! ## `E-GLUE` with a merged layout -/

/-- The seam rows of a glue. -/
def glueSeamRows (a b : CodeState) (seams : List (Sector × List Nat)) : List Row :=
  (seams.zip (mintFresh (a.used ++ b.used) seams.length)).map (fun (si, id) =>
    ({ id := id, sector := si.1, support := si.2 } : Row))

theorem glueState_rows (a b : CodeState) (seams : List (Sector × List Nat)) :
    (glueState a b seams).rows = a.rows ++ b.rows ++ glueSeamRows a b seams := rfl

/-- `E-GLUE` (§2d.5): with a merged layout `δ` that agrees with each factor's
    layout on that factor's namespace, and placed factors,
    `r = max(r_A, r_B, max diam(seam rows))`. The honesty of the merged layout
    is a separate premise of the cell and is not read. -/
theorem radius_glue (δ δA δB : Nat → Nat → Nat) {a b : CodeState}
    (seams : List (Sector × List Nat)) (ha : Placed a) (hb : Placed b)
    (hA : ∀ u ∈ a.Q, ∀ v ∈ a.Q, δA u v = δ u v) (hB : ∀ u ∈ b.Q, ∀ v ∈ b.Q, δB u v = δ u v) :
    radius δ (glueState a b seams) =
      max (max (radius δA a) (radius δB b))
        (maxOf (fun r => diam δ r.support) (glueSeamRows a b seams)) := by
  show maxOf _ (glueState a b seams).rows = _
  rw [glueState_rows, maxOf_append, maxOf_append, radius_congr ha.1 hA, radius_congr hb.1 hB]
  rfl

/-- `E-GLUE`: `w = max(w_A, w_B, max wt(seam rows))`. -/
theorem maxWeight_glue (a b : CodeState) (seams : List (Sector × List Nat)) :
    maxWeight (glueState a b seams) =
      max (max (maxWeight a) (maxWeight b))
        (maxOf (fun r => r.support.length) (glueSeamRows a b seams)) := by
  show maxOf _ (glueState a b seams).rows = _
  rw [glueState_rows, maxOf_append, maxOf_append]
  rfl

/-! ## `P-RELABEL` under the transported layout -/

/-- The diameter of a support transported along `g`, in a layout `δ'` with
    `δ' (g u) (g v) = δ u v`, is the parent's diameter in `δ`. -/
theorem diam_map {δ δ' : Nat → Nat → Nat} (g : Nat → Nat) (S : List Nat)
    (hδ : ∀ u ∈ S, ∀ v ∈ S, δ' (g u) (g v) = δ u v) : diam δ' (S.map g) = diam δ S :=
  Nat.le_antisymm
    ((diam_le_iff δ' _ _).mpr fun u hu v hv => by
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
      rw [hδ u' hu' v' hv']; exact le_diam δ hu' hv')
    ((diam_le_iff δ _ _).mpr fun u hu v hv => by
      rw [← hδ u hu v hv]
      exact le_diam δ' (List.mem_map_of_mem hu) (List.mem_map_of_mem hv))

/-- `P-RELABEL` (§2n, §4.56): `r' = r` under the transported layout, i.e. any
    `δ'` with `δ' (σ u) (σ v) = δ u v` for `u, v ∈ Q`, for a placed parent. -/
theorem radius_relabel (δ δ' : Nat → Nat → Nat) {s t : CodeState} {σ : List (Nat × Nat)}
    (h : Eval (Command.relabel σ) s t) (hpl : Placed s)
    (hδ : ∀ u ∈ s.Q, ∀ v ∈ s.Q, δ' (relabelLabel σ u) (relabelLabel σ v) = δ u v) :
    radius δ' t = radius δ s := by
  cases h with
  | relabel _ ht =>
    subst ht
    simp only [radius, dispMax, relabelState, maxOf_map]
    refine maxOf_congr fun r hr => ?_
    simp only [relabelRow]
    rw [diam_congr (δ' := δ') (S' := r.support.map (relabelLabel σ))
      (fun x => (sortNat_perm _).mem_iff) (fun _ _ _ _ => rfl)]
    exact diam_map _ _ fun u hu v hv => hδ u (hpl.1 r hr u hu) v (hpl.1 r hr v hv)

end CodeCalculus.Locality
