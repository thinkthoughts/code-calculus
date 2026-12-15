import CodeCalculus.SymplecticHalving
import CodeCalculus.RanksFit
import CodeCalculus.ConstructorRank
import CodeCalculus.Interval

/-!
# The stabilizer-sort kernel of line `stdStab-1`

The four kernel commands on the stabilizer sort, read across sorts as the
taxonomy IDs `C-SKIP`, `C-DELETE-CHECK`, `C-ADD-CHECK` and `C-DIRECT-SUM`
(`spec/OPERATIONAL_SEMANTICS.md` §2, *Stabilizer-sort kernel rules*, hand
derivations §4.92). The state updates and the `XEval` cases of the three
commands are in `StabilizerSort.lean`; the direct sum is a stabilizer-sort
expression constructor, `StabEvalExpr` below. This module proves, mirroring
the CSS kernel (`WellFormedness.lean`):

* **Output well-formedness** (J1–J4, `StabState.WellFormed`):
  `wf_stabDeleteState`, `wf_stabAddState`, `wf_stabDirectSumState`, and at
  the evaluation level `xeval_sdelete_wf`, `xeval_sadd_wf`, `xeval_sskip_iff`,
  `stabEvalExpr_wf`.
* **`n` and `k`**: deletion keeps `n` and raises `k` by one
  (`stabDeleteState_k`); addition keeps `n` and lowers `k` by one
  (`stabAddState_k`); the direct sum adds both (`stabDirectSumState_n`,
  `stabDirectSumState_k`). The dimension bound `dim S ≤ n` that makes the
  truncated subtraction of `StabState.k` exact is derived from J1 through the
  doubling (`StabState.vrank_le`), not assumed.
* **Sequencing across sorts** (`OBL-SEQUENCE-ASSOCIATIVITY` read over terms
  that change sort): `xeval_xseq_assoc`, with the skip laws on the stabilizer
  sort, `xeval_sskip_xseq` and `xeval_xseq_sskip`, and sort typing
  `XTyped` with `xeval_typed` (a typed command maps its source sort to its
  target sort) and `xtyped_xseq_assoc`.
* **Fragment exclusion** (`VERSIONING.md` §4.2 item 6): the two cross-sort
  commands and the stabilizer-sort kernel commands lie outside the CSS
  fragment `CssOnly` on which every `stdCSS-3` metatheorem is stated
  (`not_cssOnly_sdouble`, `not_cssOnly_shalve`, `cssOnly_crossFree`), and no
  command applies to a state of the other sort (`xeval_css_not_stab`,
  `xeval_sdouble_not_css`, `xeval_shalve_not_stab`, `xeval_stabKernel_not_css`).
* `PauliDistExt`, the Pauli distance read in `ExtNat` (`+∞` when there is no
  logical), used by `StabilizerEmbedding.lean` and `SymplecticIntervals.lean`.

No `sorry`, no axiom.
-/

namespace CodeCalculus

open Symplectic

namespace StabilizerKernel

/-! ## Vector facts -/

/-- The symplectic form of a vector with itself vanishes. -/
theorem omega_self (n : Nat) (g : List Bool) (h : g.length = 2 * n) :
    dotPar g (swapHalves n g) % 2 = 0 := by
  have e := List.take_append_drop n g
  have h1 : dotPar (g.take n ++ g.drop n) (g.drop n ++ g.take n) =
      dotPar (g.take n) (g.drop n) + dotPar (g.drop n) (g.take n) :=
    dotPar_append _ _ _ _ (by rw [length_take_half n g h, length_drop_half n g h])
  rw [e] at h1
  unfold swapHalves
  rw [h1, dotPar_comm (g.drop n)]
  omega

/-- The symplectic form is symmetric. -/
theorem omega_symm (n : Nat) (u v : List Bool) (hu : u.length = 2 * n)
    (hv : v.length = 2 * n) :
    dotPar u (swapHalves n v) = dotPar v (swapHalves n u) := by
  rw [← dotPar_swapHalves n u (swapHalves n v) hu (length_swapHalves n v hv),
    swapHalves_swapHalves n v hv, dotPar_comm]

theorem zero_inSpan (N : Nat) (gs : List (List Bool)) :
    InSpan N gs (List.replicate N false) :=
  ⟨List.replicate gs.length false, List.length_replicate,
    combineRows_all_false N gs _ (fun _ hc => (List.eq_of_mem_replicate hc))⟩

/-- A vector in the span of `A ++ [v]` is in the span of `A`, or `v` is in the
    span of `A` and that vector (exchange). -/
theorem inSpan_snoc_cases (N : Nat) (A : List (List Bool)) (v u : List Bool)
    (hA : ∀ a ∈ A, a.length = N) (hv : v.length = N) (hu : u.length = N)
    (h : InSpan N (A ++ [v]) u) : InSpan N A u ∨ InSpan N (A ++ [u]) v := by
  obtain ⟨cs, hlen, hc⟩ := h
  rw [List.length_append, List.length_singleton] at hlen
  obtain ⟨ca, cb, rfl, hca, hcb⟩ := split_coeffs cs A.length (by omega)
  have hv1 : ∀ w ∈ [v], w.length = N := fun w hw => by rw [List.mem_singleton.mp hw]; exact hv
  rw [combineRows_append_left N A [v] ca cb hca hA hv1] at hc
  have hcb1 : cb.length = 1 := by rw [hcb]; omega
  match cb, hcb1 with
  | [false], _ =>
      left
      have e : combineRows N [v] [false] = List.replicate N false := rfl
      rw [e, xorVec_replicate_false_right N _ (combineRows_length N A ca hA)] at hc
      exact ⟨ca, hca, hc⟩
  | [true], _ =>
      right
      have e : combineRows N [v] [true] = v := by
        show xorVec v (combineRows N [] []) = v
        rw [combineRows_nil, xorVec_replicate_false_right N v hv]
      rw [e] at hc
      have hu1 : ∀ w ∈ [u], w.length = N := fun w hw => by
        rw [List.mem_singleton.mp hw]; exact hu
      refine ⟨ca ++ [true], by rw [List.length_append, List.length_append, hca]; rfl, ?_⟩
      rw [combineRows_append_left N A [u] ca [true] hca hA hu1]
      have e2 : combineRows N [u] [true] = u := by
        show xorVec u (combineRows N [] []) = u
        rw [combineRows_nil, xorVec_replicate_false_right N u hu]
      rw [e2, ← hc]
      exact xorVec_cancel_left _ _ (by rw [combineRows_length N A ca hA, hv])

/-- Span membership through an additive map that kills the right block. -/
theorem inSpan_proj_left {N M : Nat} {f : List Bool → List Bool} (hf : AdditiveMap N M f)
    (A B : List (List Bool)) (hA : ∀ v ∈ A, v.length = N) (hB : ∀ v ∈ B, v.length = N)
    (hkill : ∀ v ∈ B, f v = List.replicate M false) {u : List Bool}
    (h : InSpan N (A ++ B) u) : InSpan M (A.map f) (f u) := by
  obtain ⟨cs, hlen, hc⟩ := h
  rw [List.length_append] at hlen
  obtain ⟨ca, cb, rfl, hca, _⟩ := split_coeffs cs A.length (by omega)
  refine ⟨ca, by rw [List.length_map]; exact hca, ?_⟩
  have h1 := congrArg f hc
  rw [combineRows_append_left N A B ca cb hca hA hB,
    hf.add _ _ (combineRows_length N A ca hA) (combineRows_length N B cb hB),
    combineRows_map_additive hf A ca hA, combineRows_map_additive hf B cb hB,
    combineRows_all_zero M _ cb (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact hkill v hv),
    xorVec_replicate_false_right M _ (combineRows_length M _ ca (length_map_additive hf A hA))]
    at h1
  exact h1

/-- Span membership through an additive map that kills the left block. -/
theorem inSpan_proj_right {N M : Nat} {f : List Bool → List Bool} (hf : AdditiveMap N M f)
    (A B : List (List Bool)) (hA : ∀ v ∈ A, v.length = N) (hB : ∀ v ∈ B, v.length = N)
    (hkill : ∀ v ∈ A, f v = List.replicate M false) {u : List Bool}
    (h : InSpan N (A ++ B) u) : InSpan M (B.map f) (f u) := by
  obtain ⟨cs, hlen, hc⟩ := h
  rw [List.length_append] at hlen
  obtain ⟨ca, cb, rfl, hca, hcb⟩ := split_coeffs cs A.length (by omega)
  refine ⟨cb, by rw [List.length_map, hcb]; omega, ?_⟩
  have h1 := congrArg f hc
  rw [combineRows_append_left N A B ca cb hca hA hB,
    hf.add _ _ (combineRows_length N A ca hA) (combineRows_length N B cb hB),
    combineRows_map_additive hf A ca hA, combineRows_map_additive hf B cb hB,
    combineRows_all_zero M _ ca (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact hkill v hv),
    xorVec_replicate_false_left M _ (combineRows_length M _ cb (length_map_additive hf B hB))]
    at h1
  exact h1

theorem length_vecs_of (Q : List Nat) (rows : List PauliRow) :
    ∀ u ∈ rows.map (symVec Q), u.length = 2 * Q.length := by
  intro u hu
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hu
  exact length_symVec Q r

/-! ## Rank of a stabilizer-sort state -/

/-- Under J2 with repeat-free identifiers, `dim S` is the number of rows. -/
theorem _root_.CodeCalculus.StabState.vrank_eq_length (t : StabState) (hids : (t.rows.map PauliRow.id).Nodup)
    (hJ2 : t.J2) : vrank (2 * t.Q.length) t.vecs = t.rows.length := by
  unfold vrank
  rw [rankBitmasks_of_indep (independentMasks_of_vecIndep _ _ t.length_vecs
    (t.vecIndep_of_J2 hids hJ2)), List.length_map]
  exact List.length_map ..

/-- **The dimension bound** `dim S ≤ n`, from J1 alone: the double of an
    isotropic display is a well-formed CSS state, whose two sector ranks are
    both `dim S` and fit in `2 n` (`ranksFit_of_wf`). -/
theorem _root_.CodeCalculus.StabState.vrank_le (t : StabState) (h : t.J1) :
    vrank (2 * t.Q.length) t.vecs ≤ t.Q.length := by
  have hfit := ranksFit_of_wf _ (wf_symplecticDoubleState t h)
  unfold RanksFit symplecticDoubleState at hfit
  rw [sectorRank_constructedStateFrom, sectorRank_constructedStateFrom, constructedStateFrom_Q,
    List.length_range, naturalMasks_double, naturalMasks_double] at hfit
  have hs := vrank_swapHalves t.Q.length t.vecs t.length_vecs
  unfold vrank at hs
  dsimp only at hfit
  unfold vrank
  omega

/-! ## `C-DELETE-CHECK` on the stabilizer sort -/

theorem length_filter_ne_id : ∀ (l : List PauliRow), (l.map PauliRow.id).Nodup →
    ∀ row ∈ l, (l.filter (fun x => x.id ≠ row.id)).length + 1 = l.length
  | [], _, _, h => nomatch h
  | x :: xs, hnd, row, hrow => by
      rw [List.map_cons, List.nodup_cons] at hnd
      by_cases hx : x.id = row.id
      · rw [List.filter_cons_of_neg (by simp [hx])]
        have hall : xs.filter (fun y => y.id ≠ row.id) = xs := by
          apply List.filter_eq_self.mpr
          intro y hy
          apply decide_eq_true
          intro hyr
          apply hnd.1
          rw [hx, ← hyr]
          exact List.mem_map_of_mem hy
        rw [hall, List.length_cons]
      · rw [List.filter_cons_of_pos (by simp [hx]), List.length_cons, List.length_cons]
        rcases List.mem_cons.mp hrow with h | h
        · exact absurd (congrArg PauliRow.id h).symm hx
        · rw [length_filter_ne_id xs hnd.2 row h]

theorem stabDeleteState_Q (t : StabState) (r : Nat) : (stabDeleteState t r).Q = t.Q := rfl
theorem stabDeleteState_used (t : StabState) (r : Nat) :
    (stabDeleteState t r).used = t.used := rfl

/-- Deleting any row preserves well-formedness (§4.92 (2)). -/
theorem wf_stabDeleteState (t : StabState) (r : Nat) (h : t.WellFormed) :
    (stabDeleteState t r).WellFormed := by
  obtain ⟨⟨hQ, hids, hused, hsup, hsrt⟩, hJ1, hJ2⟩ := h
  have hsub : (t.rows.filter (fun row => row.id ≠ r)).Sublist t.rows := List.filter_sublist
  refine ⟨⟨hQ, hids.sublist (hsub.map _), fun x hx => hused x (hsub.subset hx),
    fun x hx => hsup x (hsub.subset hx), fun x hx => hsrt x (hsub.subset hx)⟩, ?_, ?_⟩
  · intro a ha b hb
    exact hJ1 a (hsub.subset ha) b (hsub.subset hb)
  · intro a ha hin
    apply hJ2 a (hsub.subset ha)
    have hsub2 : ((t.rows.filter (fun row => row.id ≠ r)).filter (fun r' => r'.id ≠ a.id)).Sublist
        (t.rows.filter (fun r' => r'.id ≠ a.id)) := hsub.filter _
    exact inSpan_of_sublist _ (hsub2.map (symVec t.Q)) (length_vecs_of t.Q _)
      (length_symVec t.Q a) hin

/-- The `k` cell of deletion on the stabilizer sort: `k' = k + 1`. -/
theorem stabDeleteState_k (t : StabState) (h : t.WellFormed) {r : Nat}
    (hr : ∃ row ∈ t.rows, row.id = r) :
    (stabDeleteState t r).k = t.k + 1 := by
  obtain ⟨row, hrow, rfl⟩ := hr
  have h' := wf_stabDeleteState t row.id h
  have hl := length_filter_ne_id t.rows h.1.2.1 row hrow
  have e1 := t.vrank_eq_length h.1.2.1 h.2.2
  have e2 : vrank (2 * t.Q.length) (stabDeleteState t row.id).vecs =
      (t.rows.filter (fun x => x.id ≠ row.id)).length :=
    (stabDeleteState t row.id).vrank_eq_length h'.1.2.1 h'.2.2
  have hle := t.vrank_le h.2.1
  unfold StabState.k
  show t.Q.length - vrank (2 * t.Q.length) (stabDeleteState t row.id).vecs =
    t.Q.length - vrank (2 * t.Q.length) t.vecs + 1
  rw [e2, e1]
  rw [e1] at hle
  omega

/-! ## `C-ADD-CHECK` on the stabilizer sort -/

/-- The premises of `C-ADD-CHECK` on the stabilizer sort, as in `XEval.sadd`. -/
structure AddPremise (t : StabState) (x z : List Nat) : Prop where
  subX : supportSubset x t.Q
  subZ : supportSubset z t.Q
  ndX : x.Nodup
  ndZ : z.Nodup
  srtX : x.Pairwise (· ≤ ·)
  srtZ : z.Pairwise (· ≤ ·)
  comm : ∀ row ∈ t.rows, dotPar (symVec t.Q (stabAddRow t x z))
    (swapHalves t.Q.length (symVec t.Q row)) % 2 = 0
  span : ¬ InSpan (2 * t.Q.length) t.vecs (symVec t.Q (stabAddRow t x z))

theorem stabAddState_Q (t : StabState) (x z : List Nat) : (stabAddState t x z).Q = t.Q := rfl

/-- Adding a row under the `C-ADD-CHECK` premises preserves well-formedness
    (§4.92 (3)). -/
theorem wf_stabAddState (t : StabState) (x z : List Nat) (h : t.WellFormed)
    (hp : AddPremise t x z) : (stabAddState t x z).WellFormed := by
  obtain ⟨⟨hQ, hids, hused, hsup, hsrt⟩, hJ1, hJ2⟩ := h
  have hfresh : canonicalMint t.used ∉ t.used :=
    fun hm => canonicalMint_fresh t.used (List.contains_iff_mem.mpr hm)
  have hne : ∀ row ∈ t.rows, row.id ≠ canonicalMint t.used := by
    intro row hrow he
    exact hfresh (he ▸ hused row hrow)
  have hn := length_symVec t.Q (stabAddRow t x z)
  refine ⟨⟨hQ, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show ((t.rows ++ [stabAddRow t x z]).map PauliRow.id).Nodup
    rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hids, by simp, ?_⟩
    intro a ha b hb
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp ha
    rw [List.mem_singleton.mp hb]
    exact hne row hrow
  · intro row hrow
    show row.id ∈ t.used ++ [canonicalMint t.used]
    rcases List.mem_append.mp hrow with hrow | hrow
    · exact List.mem_append_left _ (hused row hrow)
    · rw [List.mem_singleton.mp hrow]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · intro row hrow
    rcases List.mem_append.mp hrow with hrow | hrow
    · exact hsup row hrow
    · rw [List.mem_singleton.mp hrow]
      exact ⟨hp.subX, hp.subZ⟩
  · intro row hrow
    rcases List.mem_append.mp hrow with hrow | hrow
    · exact hsrt row hrow
    · rw [List.mem_singleton.mp hrow]
      exact ⟨hp.ndX, hp.ndZ, hp.srtX, hp.srtZ⟩
  · intro a ha b hb
    show dotPar (symVec t.Q a) (swapHalves t.Q.length (symVec t.Q b)) % 2 = 0
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · exact hJ1 a ha b hb
    · rw [List.mem_singleton.mp hb, omega_symm _ _ _ (length_symVec t.Q a) hn]
      exact hp.comm a ha
    · rw [List.mem_singleton.mp ha]
      exact hp.comm b hb
    · rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
      exact omega_self _ _ hn
  · intro a ha
    show ¬ InSpan (2 * t.Q.length)
      (((t.rows ++ [stabAddRow t x z]).filter (fun r' => r'.id ≠ a.id)).map (symVec t.Q))
      (symVec t.Q a)
    rcases List.mem_append.mp ha with ha | ha
    · have hkeep : [stabAddRow t x z].filter (fun r' => r'.id ≠ a.id) = [stabAddRow t x z] := by
        rw [List.filter_cons_of_pos (by simp [stabAddRow, (hne a ha).symm])]
        rfl
      rw [List.filter_append, hkeep, List.map_append, List.map_singleton]
      intro hin
      rcases inSpan_snoc_cases _ _ _ _ (length_vecs_of t.Q _) hn (length_symVec t.Q a) hin with
        h1 | h2
      · exact hJ2 a ha h1
      · apply hp.span
        refine inSpan_trans _ _ _ ?_ t.length_vecs ?_ hn h2
        · intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · exact length_vecs_of t.Q _ u hu
          · rw [List.mem_singleton.mp hu]; exact length_symVec t.Q a
        · intro u hu
          apply inSpan_of_mem _ _ _ t.length_vecs
          rcases List.mem_append.mp hu with hu | hu
          · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hu
            exact List.mem_map_of_mem (List.mem_filter.mp hr').1
          · rw [List.mem_singleton.mp hu]
            exact List.mem_map_of_mem ha
    · rw [List.mem_singleton.mp ha]
      have hall : t.rows.filter (fun r' => r'.id ≠ (stabAddRow t x z).id) = t.rows :=
        List.filter_eq_self.mpr (fun r' hr' => decide_eq_true (hne r' hr'))
      have hdrop : [stabAddRow t x z].filter (fun r' => r'.id ≠ (stabAddRow t x z).id) = [] := by
        simp
      rw [List.filter_append, hall, hdrop, List.append_nil]
      exact hp.span

/-- The `k` cell of addition on the stabilizer sort: `k = k' + 1`. -/
theorem stabAddState_k (t : StabState) (x z : List Nat) (h : t.WellFormed)
    (hp : AddPremise t x z) : t.k = (stabAddState t x z).k + 1 := by
  have h' := wf_stabAddState t x z h hp
  have e1 := t.vrank_eq_length h.1.2.1 h.2.2
  have e2 : vrank (2 * t.Q.length) (stabAddState t x z).vecs = t.rows.length + 1 := by
    have := (stabAddState t x z).vrank_eq_length h'.1.2.1 h'.2.2
    rw [show (stabAddState t x z).rows.length = t.rows.length + 1 by
      show (t.rows ++ [stabAddRow t x z]).length = _
      rw [List.length_append, List.length_singleton]] at this
    exact this
  have hle : vrank (2 * t.Q.length) (stabAddState t x z).vecs ≤ t.Q.length :=
    (stabAddState t x z).vrank_le h'.2.1
  unfold StabState.k
  show t.Q.length - vrank (2 * t.Q.length) t.vecs =
    t.Q.length - vrank (2 * t.Q.length) (stabAddState t x z).vecs + 1
  rw [e2] at hle ⊢
  rw [e1]
  omega

/-! ## `C-DIRECT-SUM` on the stabilizer sort -/

/-- Stabilizer-sort state expressions: a state, or the direct sum of two. -/
inductive StabExpr where
  | base : StabState → StabExpr
  | directSum : StabExpr → StabExpr → StabExpr

/-- Evaluation of stabilizer-sort expressions; the direct sum requires
    disjoint namespaces and disjoint `used` sets, as on the CSS sort. -/
inductive StabEvalExpr : StabExpr → StabState → Prop where
  | base (t : StabState) : StabEvalExpr (StabExpr.base t) t
  | directSum {e1 e2 : StabExpr} {t1 t2 : StabState}
      (hQ : DisjointList t1.Q t2.Q) (hU : DisjointList t1.used t2.used) :
      StabEvalExpr e1 t1 → StabEvalExpr e2 t2 →
      StabEvalExpr (StabExpr.directSum e1 e2) (stabDirectSumState t1 t2)

/-- Every base state of an expression is well-formed. -/
def StabExpr.BasesWF : StabExpr → Prop
  | StabExpr.base t => t.WellFormed
  | StabExpr.directSum e1 e2 => e1.BasesWF ∧ e2.BasesWF

theorem map_contains_of_disjoint (Q : List Nat) (s : List Nat) (h : ∀ q ∈ Q, q ∉ s) :
    Q.map (fun q => s.contains q) = List.replicate Q.length false := by
  induction Q with
  | nil => rfl
  | cons q Q ih =>
      rw [List.map_cons, ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')), List.length_cons,
        List.replicate_succ]
      congr 1
      cases hc : s.contains q
      · rfl
      · exact absurd (List.contains_iff_mem.mp hc) (h q (List.mem_cons_self ..))

/-- The `X` part and the `Z` part over `Q` of a row, read separately. -/
def xPart (Q : List Nat) (r : PauliRow) : List Bool := Q.map (fun q => r.x.contains q)
def zPart (Q : List Nat) (r : PauliRow) : List Bool := Q.map (fun q => r.z.contains q)

theorem symVec_eq_parts (Q : List Nat) (r : PauliRow) : symVec Q r = xPart Q r ++ zPart Q r := rfl

/-- The symplectic form of two rows, by parts. -/
theorem omega_parts (Q : List Nat) (r r' : PauliRow) :
    dotPar (symVec Q r) (swapHalves Q.length (symVec Q r')) =
      dotPar (xPart Q r) (zPart Q r') + dotPar (zPart Q r) (xPart Q r') := by
  rw [symVec_eq_parts, symVec_eq_parts,
    swapHalves_append _ _ _ (by unfold xPart; rw [List.length_map]),
    dotPar_append _ _ _ _ (by unfold xPart zPart; rw [List.length_map, List.length_map])]

theorem xPart_append (Q₁ Q₂ : List Nat) (r : PauliRow) :
    xPart (Q₁ ++ Q₂) r = xPart Q₁ r ++ xPart Q₂ r := List.map_append ..
theorem zPart_append (Q₁ Q₂ : List Nat) (r : PauliRow) :
    zPart (Q₁ ++ Q₂) r = zPart Q₁ r ++ zPart Q₂ r := List.map_append ..

theorem length_xPart (Q : List Nat) (r : PauliRow) : (xPart Q r).length = Q.length :=
  List.length_map ..
theorem length_zPart (Q : List Nat) (r : PauliRow) : (zPart Q r).length = Q.length :=
  List.length_map ..

/-- A row whose supports avoid `Q` has zero parts over `Q`. -/
theorem parts_zero (Q : List Nat) (r : PauliRow) (hx : ∀ q ∈ Q, q ∉ r.x)
    (hz : ∀ q ∈ Q, q ∉ r.z) :
    xPart Q r = List.replicate Q.length false ∧ zPart Q r = List.replicate Q.length false :=
  ⟨map_contains_of_disjoint Q r.x hx, map_contains_of_disjoint Q r.z hz⟩

/-- The symplectic form over `Q₁ ++ Q₂` is the sum of the forms over each. -/
theorem omega_append (Q₁ Q₂ : List Nat) (r r' : PauliRow) :
    dotPar (symVec (Q₁ ++ Q₂) r) (swapHalves (Q₁ ++ Q₂).length (symVec (Q₁ ++ Q₂) r')) =
      dotPar (symVec Q₁ r) (swapHalves Q₁.length (symVec Q₁ r')) +
      dotPar (symVec Q₂ r) (swapHalves Q₂.length (symVec Q₂ r')) := by
  rw [omega_parts, omega_parts, omega_parts, xPart_append, zPart_append, xPart_append,
    zPart_append, dotPar_append _ _ _ _ (by rw [length_xPart, length_zPart]),
    dotPar_append _ _ _ _ (by rw [length_zPart, length_xPart])]
  omega

/-- The form vanishes over a block that one of the rows avoids. -/
theorem omega_zero_left (Q : List Nat) (r r' : PauliRow) (hx : ∀ q ∈ Q, q ∉ r.x)
    (hz : ∀ q ∈ Q, q ∉ r.z) :
    dotPar (symVec Q r) (swapHalves Q.length (symVec Q r')) = 0 := by
  rw [omega_parts]
  obtain ⟨h1, h2⟩ := parts_zero Q r hx hz
  rw [h1, h2, dotPar_comm, dotPar_replicate_false, dotPar_comm, dotPar_replicate_false]

theorem omega_zero_right (Q : List Nat) (r r' : PauliRow) (hx : ∀ q ∈ Q, q ∉ r'.x)
    (hz : ∀ q ∈ Q, q ∉ r'.z) :
    dotPar (symVec Q r) (swapHalves Q.length (symVec Q r')) = 0 := by
  rw [omega_parts]
  obtain ⟨h1, h2⟩ := parts_zero Q r' hx hz
  rw [h1, h2, dotPar_replicate_false, dotPar_replicate_false]

/-- The restriction of a vector over `Q₁ ++ Q₂` (of length `2 (n₁ + n₂)`) to
    the block `Q₁`: the first `n₁` entries of each half. -/
def restrictLeft (n₁ n₂ : Nat) (v : List Bool) : List Bool :=
  (v.take (n₁ + n₂)).take n₁ ++ (v.drop (n₁ + n₂)).take n₁

/-- The restriction to the block `Q₂`: the last `n₂` entries of each half. -/
def restrictRight (n₁ n₂ : Nat) (v : List Bool) : List Bool :=
  (v.take (n₁ + n₂)).drop n₁ ++ (v.drop (n₁ + n₂)).drop n₁

theorem additive_restrictLeft (n₁ n₂ : Nat) :
    AdditiveMap (2 * (n₁ + n₂)) (2 * n₁) (restrictLeft n₁ n₂) where
  add := fun a b ha hb => by
    unfold restrictLeft
    rw [xorVec_take _ a b (by rw [ha, hb]), xorVec_drop _ a b (by rw [ha, hb]),
      xorVec_take _ _ _ (by rw [List.length_take, List.length_take, ha, hb]),
      xorVec_take _ _ _ (by rw [List.length_drop, List.length_drop, ha, hb]),
      xorVec_append _ _ _ _ (by
        rw [List.length_take, List.length_take, List.length_take, List.length_take, ha, hb])]
  zero := by
    unfold restrictLeft
    rw [List.take_replicate, List.take_replicate, List.drop_replicate, List.take_replicate,
      List.replicate_append_replicate]
    congr 1
    omega
  len := fun a ha => by
    unfold restrictLeft
    rw [List.length_append, List.length_take, List.length_take, List.length_take,
      List.length_drop, ha]
    omega

theorem additive_restrictRight (n₁ n₂ : Nat) :
    AdditiveMap (2 * (n₁ + n₂)) (2 * n₂) (restrictRight n₁ n₂) where
  add := fun a b ha hb => by
    unfold restrictRight
    rw [xorVec_take _ a b (by rw [ha, hb]), xorVec_drop _ a b (by rw [ha, hb]),
      xorVec_drop _ _ _ (by rw [List.length_take, List.length_take, ha, hb]),
      xorVec_drop _ _ _ (by rw [List.length_drop, List.length_drop, ha, hb]),
      xorVec_append _ _ _ _ (by
        rw [List.length_drop, List.length_drop, List.length_take, List.length_take, ha, hb])]
  zero := by
    unfold restrictRight
    rw [List.take_replicate, List.drop_replicate, List.drop_replicate, List.drop_replicate,
      List.replicate_append_replicate]
    congr 1
    omega
  len := fun a ha => by
    unfold restrictRight
    rw [List.length_append, List.length_drop, List.length_drop, List.length_take,
      List.length_drop, ha]
    omega

theorem restrictLeft_symVec (Q₁ Q₂ : List Nat) (r : PauliRow) :
    restrictLeft Q₁.length Q₂.length (symVec (Q₁ ++ Q₂) r) = symVec Q₁ r := by
  unfold restrictLeft
  rw [symVec_eq_parts, symVec_eq_parts, xPart_append, zPart_append, ← List.length_append,
    show (Q₁ ++ Q₂).length = (xPart Q₁ r ++ xPart Q₂ r).length by
      rw [List.length_append, List.length_append, length_xPart, length_xPart],
    List.take_left, List.drop_left, List.take_left' (length_xPart Q₁ r),
    List.take_left' (length_zPart Q₁ r)]

theorem restrictRight_symVec (Q₁ Q₂ : List Nat) (r : PauliRow) :
    restrictRight Q₁.length Q₂.length (symVec (Q₁ ++ Q₂) r) = symVec Q₂ r := by
  unfold restrictRight
  rw [symVec_eq_parts, symVec_eq_parts, xPart_append, zPart_append, ← List.length_append,
    show (Q₁ ++ Q₂).length = (xPart Q₁ r ++ xPart Q₂ r).length by
      rw [List.length_append, List.length_append, length_xPart, length_xPart],
    List.take_left, List.drop_left, List.drop_left' (length_xPart Q₁ r),
    List.drop_left' (length_zPart Q₁ r)]

theorem symVec_zero_of_avoid (Q : List Nat) (r : PauliRow) (hx : ∀ q ∈ Q, q ∉ r.x)
    (hz : ∀ q ∈ Q, q ∉ r.z) : symVec Q r = List.replicate (2 * Q.length) false := by
  rw [symVec_eq_parts]
  obtain ⟨h1, h2⟩ := parts_zero Q r hx hz
  rw [h1, h2, List.replicate_append_replicate]
  congr 1
  omega

/-- The rows of `a` avoid the namespace of `b` when the namespaces are
    disjoint. -/
theorem avoid_of_disjoint {a b : StabState} (hQ : DisjointList a.Q b.Q) (ha : a.ListWF) :
    ∀ r ∈ a.rows, (∀ q ∈ b.Q, q ∉ r.x) ∧ (∀ q ∈ b.Q, q ∉ r.z) := by
  intro r hr
  obtain ⟨hx, hz⟩ := ha.2.2.2.1 r hr
  exact ⟨fun q hq hqx => hQ q (hx q hqx) hq, fun q hq hqz => hQ q (hz q hqz) hq⟩

theorem avoid_of_disjoint' {a b : StabState} (hQ : DisjointList a.Q b.Q) (hb : b.ListWF) :
    ∀ r ∈ b.rows, (∀ q ∈ a.Q, q ∉ r.x) ∧ (∀ q ∈ a.Q, q ∉ r.z) := by
  intro r hr
  obtain ⟨hx, hz⟩ := hb.2.2.2.1 r hr
  exact ⟨fun q hq hqx => hQ q hq (hx q hqx), fun q hq hqz => hQ q hq (hz q hqz)⟩

theorem stabDirectSumState_n (a b : StabState) :
    (stabDirectSumState a b).Q.length = a.Q.length + b.Q.length := List.length_append ..

/-- The direct sum of well-formed states with disjoint namespaces and
    disjoint `used` sets is well-formed (§4.92 (4)). -/
theorem wf_stabDirectSumState {a b : StabState} (hQ : DisjointList a.Q b.Q)
    (hU : DisjointList a.used b.used) (ha : a.WellFormed) (hb : b.WellFormed) :
    (stabDirectSumState a b).WellFormed := by
  have avA := avoid_of_disjoint hQ ha.1
  have avB := avoid_of_disjoint' hQ hb.1
  obtain ⟨⟨hQa, hidsa, huseda, hsupa, hsrta⟩, hJ1a, hJ2a⟩ := ha
  obtain ⟨⟨hQb, hidsb, husedb, hsupb, hsrtb⟩, hJ1b, hJ2b⟩ := hb
  -- identifiers of the two summands differ
  have hidne : ∀ r ∈ a.rows, ∀ r' ∈ b.rows, r.id ≠ r'.id := by
    intro r hr r' hr' he
    exact hU r.id (huseda r hr) (he ▸ husedb r' hr')
  have lenQ : (a.Q ++ b.Q).length = a.Q.length + b.Q.length := List.length_append ..
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact List.nodup_append.mpr ⟨hQa, hQb, fun x hx y hy he => hQ x hx (he ▸ hy)⟩
  · show ((a.rows ++ b.rows).map PauliRow.id).Nodup
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨hidsa, hidsb, ?_⟩
    intro x hx y hy he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hy
    exact hidne r hr r' hr' he
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (huseda r hr)
    · exact List.mem_append_right _ (husedb r hr)
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨hx, hz⟩ := hsupa r hr
      exact ⟨fun q hq => List.mem_append_left _ (hx q hq),
        fun q hq => List.mem_append_left _ (hz q hq)⟩
    · obtain ⟨hx, hz⟩ := hsupb r hr
      exact ⟨fun q hq => List.mem_append_right _ (hx q hq),
        fun q hq => List.mem_append_right _ (hz q hq)⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hsrta r hr
    · exact hsrtb r hr
  · intro r hr r' hr'
    show dotPar (symVec (a.Q ++ b.Q) r) (swapHalves (a.Q ++ b.Q).length
      (symVec (a.Q ++ b.Q) r')) % 2 = 0
    rw [omega_append]
    rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hr' with hr' | hr'
    · rw [omega_zero_left b.Q r r' (avA r hr).1 (avA r hr).2, Nat.add_zero]
      exact hJ1a r hr r' hr'
    · rw [omega_zero_left b.Q r r' (avA r hr).1 (avA r hr).2,
        omega_zero_right a.Q r r' (avB r' hr').1 (avB r' hr').2]
    · rw [omega_zero_left a.Q r r' (avB r hr).1 (avB r hr).2,
        omega_zero_right b.Q r r' (avA r' hr').1 (avA r' hr').2]
    · rw [omega_zero_left a.Q r r' (avB r hr).1 (avB r hr).2, Nat.zero_add]
      exact hJ1b r hr r' hr'
  · intro r hr
    show ¬ InSpan (2 * (a.Q ++ b.Q).length)
      (((a.rows ++ b.rows).filter (fun r' => r'.id ≠ r.id)).map (symVec (a.Q ++ b.Q)))
      (symVec (a.Q ++ b.Q) r)
    rw [lenQ, List.filter_append, List.map_append]
    have hlen : ∀ (rows : List PauliRow) (u : List Bool),
        u ∈ rows.map (symVec (a.Q ++ b.Q)) → u.length = 2 * (a.Q.length + b.Q.length) := by
      intro rows u hu
      rw [← lenQ]
      exact length_vecs_of _ rows u hu
    intro hin
    rcases List.mem_append.mp hr with hr | hr
    · have hall : b.rows.filter (fun r' => r'.id ≠ r.id) = b.rows :=
        List.filter_eq_self.mpr (fun r' hr' => decide_eq_true (fun he => hidne r hr r' hr' he.symm))
      rw [hall] at hin
      have := inSpan_proj_left (additive_restrictLeft a.Q.length b.Q.length) _ _
        (hlen _) (hlen _) (by
          intro u hu
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hu
          rw [restrictLeft_symVec]
          exact symVec_zero_of_avoid a.Q r' (avB r' hr').1 (avB r' hr').2) hin
      rw [restrictLeft_symVec, List.map_map] at this
      apply hJ2a r hr
      have e : (fun x => restrictLeft a.Q.length b.Q.length (symVec (a.Q ++ b.Q) x)) =
          symVec a.Q := funext (fun x => restrictLeft_symVec a.Q b.Q x)
      rw [Function.comp_def, e] at this
      exact this
    · have hall : a.rows.filter (fun r' => r'.id ≠ r.id) = a.rows :=
        List.filter_eq_self.mpr (fun r' hr' => decide_eq_true (fun he => hidne r' hr' r hr he))
      rw [hall] at hin
      have := inSpan_proj_right (additive_restrictRight a.Q.length b.Q.length) _ _
        (hlen _) (hlen _) (by
          intro u hu
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hu
          rw [restrictRight_symVec]
          exact symVec_zero_of_avoid b.Q r' (avA r' hr').1 (avA r' hr').2) hin
      rw [restrictRight_symVec, List.map_map] at this
      apply hJ2b r hr
      have e : (fun x => restrictRight a.Q.length b.Q.length (symVec (a.Q ++ b.Q) x)) =
          symVec b.Q := funext (fun x => restrictRight_symVec a.Q b.Q x)
      rw [Function.comp_def, e] at this
      exact this

/-- The `k` cell of the direct sum on the stabilizer sort: `k = k₁ + k₂`. -/
theorem stabDirectSumState_k {a b : StabState} (hQ : DisjointList a.Q b.Q)
    (hU : DisjointList a.used b.used) (ha : a.WellFormed) (hb : b.WellFormed) :
    (stabDirectSumState a b).k = a.k + b.k := by
  have hs := wf_stabDirectSumState hQ hU ha hb
  have e := (stabDirectSumState a b).vrank_eq_length hs.1.2.1 hs.2.2
  have ea := a.vrank_eq_length ha.1.2.1 ha.2.2
  have eb := b.vrank_eq_length hb.1.2.1 hb.2.2
  have la := a.vrank_le ha.2.1
  have lb := b.vrank_le hb.2.1
  have hrows : (stabDirectSumState a b).rows.length = a.rows.length + b.rows.length :=
    List.length_append ..
  unfold StabState.k
  rw [e, hrows, stabDirectSumState_n, ea, eb]
  rw [ea] at la
  rw [eb] at lb
  omega

/-- Expression-level well-formedness: an expression whose base states are
    well-formed evaluates to a well-formed state. -/
theorem stabEvalExpr_wf {e : StabExpr} {t : StabState} (h : StabEvalExpr e t)
    (hb : e.BasesWF) : t.WellFormed := by
  induction h with
  | base t => exact hb
  | directSum hQ hU _ _ ih1 ih2 => exact wf_stabDirectSumState hQ hU (ih1 hb.1) (ih2 hb.2)

/-! ## The kernel commands at the evaluation level -/

/-- `C-SKIP` on the stabilizer sort relates a state to itself only. -/
theorem xeval_sskip_iff (t : StabState) (y : SortedState) :
    XEval XCommand.sskip (SortedState.stab t) y ↔ y = SortedState.stab t := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact XEval.sskip

/-- Deletion on the stabilizer sort: well-formed output, `n' = n`, `k' = k + 1`. -/
theorem xeval_sdelete_wf {r : Nat} {t : StabState} {y : SortedState}
    (h : XEval (XCommand.sdelete r) (SortedState.stab t) y) (hwf : t.WellFormed) :
    ∃ t', y = SortedState.stab t' ∧ t'.WellFormed ∧ t'.Q.length = t.Q.length ∧
      t'.k = t.k + 1 := by
  cases h with
  | sdelete hr =>
      obtain ⟨row, hrow, hid, _⟩ := hr
      exact ⟨_, rfl, wf_stabDeleteState t r hwf, rfl,
        stabDeleteState_k t hwf ⟨row, hrow, hid⟩⟩

/-- Addition on the stabilizer sort: well-formed output, `n' = n`, `k = k' + 1`. -/
theorem xeval_sadd_wf {x z : List Nat} {t : StabState} {y : SortedState}
    (h : XEval (XCommand.sadd x z) (SortedState.stab t) y) (hwf : t.WellFormed) :
    ∃ t', y = SortedState.stab t' ∧ t'.WellFormed ∧ t'.Q.length = t.Q.length ∧
      t.k = t'.k + 1 := by
  cases h with
  | sadd h1 h2 h3 h4 h5 h6 h7 h8 _ =>
      have hp : AddPremise t x z := ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨_, rfl, wf_stabAddState t x z hwf hp, rfl, stabAddState_k t x z hwf hp⟩

theorem xeval_sdelete_det {r : Nat} {x y y' : SortedState}
    (h : XEval (XCommand.sdelete r) x y) (h' : XEval (XCommand.sdelete r) x y') : y = y' := by
  cases h; cases h'; rfl

theorem xeval_sadd_det {a b : List Nat} {x y y' : SortedState}
    (h : XEval (XCommand.sadd a b) x y) (h' : XEval (XCommand.sadd a b) x y') : y = y' := by
  cases h; cases h'; rfl

/-! ## Sequencing across sorts (`OBL-SEQUENCE-ASSOCIATIVITY` over sort-changing terms) -/

/-- **Associativity across sorts.** For any three commands of the two-sorted
    language and states of either sort, `(a ; b) ; c` and `a ; (b ; c)`
    relate the same pairs. No sort restriction is needed: the relation threads
    the intermediate state through whichever sort it has. -/
theorem xeval_xseq_assoc (a b c : XCommand) (x y : SortedState) :
    XEval (XCommand.xseq (XCommand.xseq a b) c) x y ↔
      XEval (XCommand.xseq a (XCommand.xseq b c)) x y := by
  constructor
  · intro h
    cases h with
    | xseq h1 h3 =>
        cases h1 with
        | xseq h1 h2 => exact XEval.xseq h1 (XEval.xseq h2 h3)
  · intro h
    cases h with
    | xseq h1 h23 =>
        cases h23 with
        | xseq h2 h3 => exact XEval.xseq (XEval.xseq h1 h2) h3

/-- Skip is a left identity on the stabilizer sort. -/
theorem xeval_sskip_xseq (m : XCommand) (t : StabState) (y : SortedState) :
    XEval (XCommand.xseq XCommand.sskip m) (SortedState.stab t) y ↔
      XEval m (SortedState.stab t) y := by
  constructor
  · intro h
    cases h with
    | xseq h1 h2 =>
        cases h1
        exact h2
  · intro h
    exact XEval.xseq XEval.sskip h

/-- Skip is a right identity into the stabilizer sort. -/
theorem xeval_xseq_sskip (m : XCommand) (x : SortedState) (t : StabState) :
    XEval (XCommand.xseq m XCommand.sskip) x (SortedState.stab t) ↔
      XEval m x (SortedState.stab t) := by
  constructor
  · intro h
    cases h with
    | xseq h1 h2 =>
        cases h2
        exact h1
  · intro h
    exact XEval.xseq h XEval.sskip

/-- The two sorts of line `stdStab-1`. -/
inductive SortTag where
  | css : SortTag
  | stab : SortTag
  deriving DecidableEq

/-- The sort of a state. -/
def _root_.CodeCalculus.SortedState.sort : SortedState → SortTag
  | SortedState.css _ => SortTag.css
  | SortedState.stab _ => SortTag.stab

/-- The sort signatures of `TERM_LANGUAGE.md` §10: every CSS command is
    CSS → CSS, `sdouble` stabilizer → CSS, `shalve` CSS → stabilizer, the
    stabilizer-sort kernel commands stabilizer → stabilizer, and `m₁ ; m₂`
    is typed when the target of `m₁` is the source of `m₂`. -/
inductive XTyped : XCommand → SortTag → SortTag → Prop where
  | css (c : Command) : XTyped (XCommand.css c) SortTag.css SortTag.css
  | sdouble : XTyped XCommand.sdouble SortTag.stab SortTag.css
  | shalve (π : List (Nat × Nat)) : XTyped (XCommand.shalve π) SortTag.css SortTag.stab
  | sskip : XTyped XCommand.sskip SortTag.stab SortTag.stab
  | sdelete (r : Nat) : XTyped (XCommand.sdelete r) SortTag.stab SortTag.stab
  | sadd (x z : List Nat) : XTyped (XCommand.sadd x z) SortTag.stab SortTag.stab
  | xseq {a b : XCommand} {σ τ υ : SortTag} :
      XTyped a σ τ → XTyped b τ υ → XTyped (XCommand.xseq a b) σ υ

/-- **Sort soundness.** A typed command relates a state of its source sort
    only to a state of its target sort. -/
theorem xeval_typed {m : XCommand} {σ τ : SortTag} (hm : XTyped m σ τ) :
    ∀ {x y : SortedState}, XEval m x y → x.sort = σ → y.sort = τ := by
  induction hm with
  | css c => intro x y h _; cases h; rfl
  | sdouble => intro x y h _; cases h; rfl
  | shalve π => intro x y h _; cases h; rfl
  | sskip => intro x y h hx; cases h; exact hx
  | sdelete r => intro x y h _; cases h; rfl
  | sadd x z => intro x y h _; cases h; rfl
  | xseq _ _ iha ihb =>
      intro x y h hx
      cases h with
      | xseq h1 h2 => exact ihb h2 (iha h1 hx)

/-- Typing is associative too: `(a ; b) ; c` and `a ; (b ; c)` have the same
    signatures. -/
theorem xtyped_xseq_assoc (a b c : XCommand) (σ υ : SortTag) :
    XTyped (XCommand.xseq (XCommand.xseq a b) c) σ υ ↔
      XTyped (XCommand.xseq a (XCommand.xseq b c)) σ υ := by
  constructor
  · intro h
    cases h with
    | xseq h1 h3 =>
        cases h1 with
        | xseq h1 h2 => exact XTyped.xseq h1 (XTyped.xseq h2 h3)
  · intro h
    cases h with
    | xseq h1 h23 =>
        cases h23 with
        | xseq h2 h3 => exact XTyped.xseq (XTyped.xseq h1 h2) h3

/-! ## Fragment exclusion (`VERSIONING.md` §4.2 item 6) -/

/-- A command that mentions no cross-sort and no stabilizer-sort command. -/
def _root_.CodeCalculus.XCommand.CrossFree : XCommand → Prop
  | XCommand.css _ => True
  | XCommand.xseq a b => a.CrossFree ∧ b.CrossFree
  | _ => False

/-- The CSS fragment is cross-free: no `CssOnly` command contains `sdouble`,
    `shalve` or a stabilizer-sort kernel command. -/
theorem cssOnly_crossFree {m : XCommand} (h : CssOnly m) : m.CrossFree := by
  induction h with
  | css _ => trivial
  | xseq _ _ ih1 ih2 => exact ⟨ih1, ih2⟩

theorem not_cssOnly_sdouble : ¬ CssOnly XCommand.sdouble := fun h => nomatch h
theorem not_cssOnly_shalve (π : List (Nat × Nat)) : ¬ CssOnly (XCommand.shalve π) :=
  fun h => nomatch h
theorem not_cssOnly_sskip : ¬ CssOnly XCommand.sskip := fun h => nomatch h
theorem not_cssOnly_sdelete (r : Nat) : ¬ CssOnly (XCommand.sdelete r) := fun h => nomatch h
theorem not_cssOnly_sadd (x z : List Nat) : ¬ CssOnly (XCommand.sadd x z) := fun h => nomatch h

/-- A sequence containing a command outside the fragment is outside it. -/
theorem not_cssOnly_xseq_left {a : XCommand} (b : XCommand) (ha : ¬ CssOnly a) :
    ¬ CssOnly (XCommand.xseq a b) := by
  intro h
  cases h with
  | xseq h1 _ => exact ha h1

theorem not_cssOnly_xseq_right (a : XCommand) {b : XCommand} (hb : ¬ CssOnly b) :
    ¬ CssOnly (XCommand.xseq a b) := by
  intro h
  cases h with
  | xseq _ h2 => exact hb h2

/-- No implicit coercion: a CSS command does not apply to a stabilizer-sort
    state. -/
theorem xeval_css_not_stab (c : Command) (t : StabState) (y : SortedState) :
    ¬ XEval (XCommand.css c) (SortedState.stab t) y := fun h => nomatch h

/-- `sdouble` does not apply to a CSS state. -/
theorem xeval_sdouble_not_css (s : CodeState) (y : SortedState) :
    ¬ XEval XCommand.sdouble (SortedState.css s) y := fun h => nomatch h

/-- `shalve` does not apply to a stabilizer-sort state. -/
theorem xeval_shalve_not_stab (π : List (Nat × Nat)) (t : StabState) (y : SortedState) :
    ¬ XEval (XCommand.shalve π) (SortedState.stab t) y := fun h => nomatch h

/-- The stabilizer-sort kernel commands do not apply to a CSS state. -/
theorem xeval_stabKernel_not_css (s : CodeState) (y : SortedState) :
    ¬ XEval XCommand.sskip (SortedState.css s) y ∧
      (∀ r, ¬ XEval (XCommand.sdelete r) (SortedState.css s) y) ∧
      (∀ x z, ¬ XEval (XCommand.sadd x z) (SortedState.css s) y) :=
  ⟨fun h => (nomatch h), fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

/-! ## The Pauli distance in `ExtNat` -/

/-- The Pauli distance of a stabilizer-sort state read in `ExtNat`: the least
    Pauli weight of a logical, or `+∞` when there is none. -/
def PauliDistExt (t : StabState) (e : ExtNat) : Prop :=
  (e = ExtNat.inf ∧ ∀ v, ¬ PauliLogical t.Q.length t.vecs v) ∨
    (∃ d, e = ExtNat.finite d ∧ t.PauliDistance d)

end StabilizerKernel

end CodeCalculus
