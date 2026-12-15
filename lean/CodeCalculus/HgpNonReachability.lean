import CodeCalculus.FamilyPaths

namespace CodeCalculus

/-!
# The HGP family is not transition complete for the elementary fragment

Mechanizes `spec/OPERATIONAL_SEMANTICS.md` §4.59, Proposition 6.

`hgp_not_elementary_transition_complete`: no elementary command evaluates the
value of `hgp([1], [1])` to a state with the code of `hgp([0], [0])` while
passing, after each atomic command, only through members of the HGP family.

Membership is code-level, as in `spec/TAXONOMY.md`, *Family-closure matrix*:
`HgpMember s` holds when some `hgp(H₁, H₂)` evaluates to a state `t` with
`CodeEquiv s t`, that is, some bijection of the qubits of `s` onto those of
`t` carries each sector's row space onto the other's. The states an
evaluation passes through are those of `Trace`, one per atomic command.

The proof follows the hand derivation.

* `codeEquiv_weightSig`: when each sector of `s` displays at most one row,
  `CodeEquiv s t` forces `t` to have the same number of qubits and, in each
  sector, the same number of rows with the same weights (`weightSig`).
* `hgp_small_sigs`: a kernel-checked enumeration of the 26 binary matrices
  with at most two rows and two columns. No `hgp` value on at most three
  qubits has the signature of a deletion from, or a one-qubit extension of,
  the value of `hgp([1], [1])`.
* `hgp11_step`: every atomic elementary command that applies to that value
  and lands on a member returns the value itself. Deletion and extension are
  excluded by the signature, puncture by the qubit count, and `C-ADD-CHECK`
  has no instance, since a third independent row does not fit on two qubits.

`machine/experiments/hgp_transition_search.py` and
`machine/test_hgp_transition_search.py` enumerate the same finite cases in the
consumer. They are a cross-check of the enumeration, not the proof: the proof
is the kernel-checked `decide` of `hgp_small_sigs` together with the lemmas
around it.

Not covered: the restricted statements for members with `k ≥ 1` or above a
size, which are open.
-/

/-! ### Code-level equivalence and membership -/

/-- Some bijection of the qubits of `s` onto those of `t` carries each
    sector's row space of `s` onto that of `t`. -/
def CodeEquiv (s t : CodeState) : Prop :=
  ∃ sig : List (Nat × Nat), relabel_ok s sig ∧
    (∀ q, q ∈ (relabelState s sig).Q ↔ q ∈ t.Q) ∧
    ∀ σ : Sector,
      SpanLE t.Q (sectorRows (relabelState s sig) σ) (sectorRows t σ) ∧
      SpanLE t.Q (sectorRows t σ) (sectorRows (relabelState s sig) σ)

/-- Code-level membership in the HGP family. -/
def HgpMember (s : CodeState) : Prop :=
  ∃ H1 H2 t, EvalExpr (StateExpr.hgp H1 H2) t ∧ CodeEquiv s t

/-- The number of qubits and the row weights of each sector, in display
    order. -/
def weightSig (s : CodeState) : Nat × List Nat × List Nat :=
  (s.Q.length,
    (sectorRows s Sector.X).map (fun r => r.support.length),
    (sectorRows s Sector.Z).map (fun r => r.support.length))

/-! ### Rows of a well-formed state -/

theorem pointCombine_replicate_false (sups : List (List Nat)) (q : Nat) :
    pointCombine sups (List.replicate sups.length false) q = false := by
  induction sups with
  | nil => simp [pointCombine]
  | cons s ss ih => simp [pointCombine, List.replicate_succ, ih]

/-- A support inside `Q` that contains no label of `Q` is empty. -/
theorem support_nil_of_all_false {Q S : List Nat} (hsub : ∀ q ∈ S, q ∈ Q)
    (h : ∀ q ∈ Q, S.contains q = false) : S = [] := by
  cases S with
  | nil => rfl
  | cons a rest =>
      have h1 := h a (hsub a (List.Mem.head _))
      rw [List.contains_iff_mem.mpr (List.Mem.head _)] at h1
      exact Bool.noConfusion h1

/-- A displayed row of a well-formed state has a nonempty support. -/
theorem support_ne_nil_of_wf {t : CodeState} (hwf : EncodingWellFormed t) {row : Row}
    (hrow : row ∈ t.rows) : row.support ≠ [] := by
  intro hnil
  have hI2 := hwf.2.2.2.2.2.2.2 row hrow
  refine (independentGenerator_iff t hwf.2.1 row hrow).mp hI2 ?_
  refine (inSpanRows_rowVector_iff _ _ _).mpr
    ⟨List.replicate _ false, List.length_replicate, fun q _ => ?_⟩
  have h := pointCombine_replicate_false
    ((t.rows.filter (fun r' => r'.sector = row.sector ∧ r'.id ≠ row.id)).map Row.support) q
  rw [List.length_map] at h
  rw [h, hnil]
  rfl

theorem sectorRows_relabelState (s : CodeState) (sig : List (Nat × Nat)) (σ : Sector) :
    sectorRows (relabelState s sig) σ = (sectorRows s σ).map (relabelRow sig) := by
  show (s.rows.map (relabelRow sig)).filter (fun r => r.sector = σ) =
    (s.rows.filter (fun r => r.sector = σ)).map (relabelRow sig)
  induction s.rows with
  | nil => rfl
  | cons r rs ih =>
      have hsec : (relabelRow sig r).sector = r.sector := rfl
      simp only [List.map_cons, List.filter_cons, hsec]
      split
      · rw [List.map_cons, ih]
      · exact ih

theorem relabelRow_support_length (sig : List (Nat × Nat)) (r : Row) :
    (relabelRow sig r).support.length = r.support.length := by
  show (sortNat (r.support.map (relabelLabel sig))).length = r.support.length
  rw [(sortNat_perm _).length_eq, List.length_map]

/-! ### What `CodeEquiv` preserves on sectors with at most one row -/

/-- A sector with no row on one side has no row on the other. -/
theorem sector_nil_of_spanLE_nil {t : CodeState} (hwf : EncodingWellFormed t) {σ : Sector}
    (h : SpanLE t.Q (sectorRows t σ) []) : sectorRows t σ = [] := by
  cases hrows : sectorRows t σ with
  | nil => rfl
  | cons τ rest =>
      have hτ : τ ∈ sectorRows t σ := by rw [hrows]; exact List.Mem.head _
      have hτrows := (mem_sectorRows hτ).1
      have hin := h _ (inSpanRows_of_mem t.Q hτ)
      obtain ⟨cs, _, hpt⟩ := (inSpanRows_rowVector_iff t.Q [] τ).mp hin
      have hall : ∀ q ∈ t.Q, τ.support.contains q = false := by
        intro q hq
        rw [← hpt q hq]
        simp [pointCombine]
      exact absurd (support_nil_of_all_false (supports_subset_of_wf hwf τ hτrows) hall)
        (support_ne_nil_of_wf hwf hτrows)

/-- A row in the span of one row is that row, read on `Q`, unless it is
    zero on `Q`. -/
theorem contains_eq_of_span_single {Q : List Nat} {r τ : Row}
    (h : inSpanRows Q [r] (rowVector Q τ)) :
    (∀ q ∈ Q, τ.support.contains q = false) ∨
      (∀ q ∈ Q, r.support.contains q = τ.support.contains q) := by
  obtain ⟨cs, hlen, hpt⟩ := (inSpanRows_rowVector_iff Q [r] τ).mp h
  match cs, hlen with
  | [c], _ =>
      cases c with
      | false =>
          left
          intro q hq
          rw [← hpt q hq]
          simp [pointCombine]
      | true =>
          right
          intro q hq
          rw [← hpt q hq]
          simp [pointCombine]

/-- A sector with one row on one side has one row on the other, of the same
    weight. -/
theorem sector_single_of_spanLE {s t : CodeState} (hs : EncodingWellFormed s)
    (ht : EncodingWellFormed t) (hQ : ∀ q, q ∈ s.Q ↔ q ∈ t.Q) {σ : Sector} {r : Row}
    (hr : sectorRows s σ = [r])
    (h1 : SpanLE t.Q (sectorRows s σ) (sectorRows t σ))
    (h2 : SpanLE t.Q (sectorRows t σ) (sectorRows s σ)) :
    ∃ τ, sectorRows t σ = [τ] ∧ τ.support.length = r.support.length := by
  have hrmem : r ∈ sectorRows s σ := by rw [hr]; exact List.Mem.head _
  have hrrows := (mem_sectorRows hrmem).1
  have hrsub : ∀ q ∈ r.support, q ∈ t.Q :=
    fun q hq => (hQ q).mp (supports_subset_of_wf hs r hrrows q hq)
  have hrne := support_ne_nil_of_wf hs hrrows
  -- every row of the sector of `t` agrees with `r` on `t.Q`
  have hagree : ∀ τ ∈ sectorRows t σ, ∀ q ∈ t.Q,
      r.support.contains q = τ.support.contains q := by
    intro τ hτ
    have hin := h2 _ (inSpanRows_of_mem t.Q hτ)
    rw [hr] at hin
    rcases contains_eq_of_span_single hin with hz | he
    · exact absurd
        (support_nil_of_all_false (supports_subset_of_wf ht τ (mem_sectorRows hτ).1) hz)
        (support_ne_nil_of_wf ht (mem_sectorRows hτ).1)
    · exact he
  cases hrows : sectorRows t σ with
  | nil =>
      have hin := h1 _ (inSpanRows_of_mem t.Q hrmem)
      rw [hrows] at hin
      obtain ⟨cs, _, hpt⟩ := (inSpanRows_rowVector_iff t.Q [] r).mp hin
      have hall : ∀ q ∈ t.Q, r.support.contains q = false := by
        intro q hq
        rw [← hpt q hq]
        simp [pointCombine]
      exact absurd (support_nil_of_all_false hrsub hall) hrne
  | cons τ1 rest =>
      have hτ1 : τ1 ∈ sectorRows t σ := by rw [hrows]; exact List.Mem.head _
      have hτ1rows := (mem_sectorRows hτ1).1
      cases rest with
      | cons τ2 rest' =>
          have hτ2 : τ2 ∈ sectorRows t σ := by
            rw [hrows]; exact List.mem_cons_of_mem _ (List.Mem.head _)
          have hτ2rows := (mem_sectorRows hτ2).1
          have hidnd : ((sectorRows t σ).map Row.id).Nodup :=
            ht.2.1.sublist ((List.filter_sublist).map Row.id)
          rw [hrows] at hidnd
          have hne : τ2.id ≠ τ1.id := by
            intro heq
            have h' := (List.nodup_cons.mp hidnd).1
            exact h' (List.mem_map.mpr ⟨τ2, List.Mem.head _, heq⟩)
          have hvec : rowVector t.Q τ1 = rowVector t.Q τ2 :=
            List.map_inj_left.mpr (fun q hq =>
              (hagree τ1 hτ1 q hq).symm.trans (hagree τ2 hτ2 q hq))
          have hpeer : τ2 ∈ t.rows.filter
              (fun r' => r'.sector = τ1.sector ∧ r'.id ≠ τ1.id) :=
            List.mem_filter.mpr ⟨hτ2rows, decide_eq_true
              ⟨(mem_sectorRows hτ2).2.trans (mem_sectorRows hτ1).2.symm, hne⟩⟩
          have hI2 := ht.2.2.2.2.2.2.2 τ1 hτ1rows
          exact absurd (hvec ▸ inSpanRows_of_mem t.Q hpeer)
            ((independentGenerator_iff t ht.2.1 τ1 hτ1rows).mp hI2)
      | nil =>
          refine ⟨τ1, rfl, ?_⟩
          have hτsub := supports_subset_of_wf ht τ1 hτ1rows
          have hrnd : r.support.Nodup :=
            of_decide_eq_true (List.all_eq_true.mp hs.2.2.2.2.1 r hrrows)
          have hτnd : τ1.support.Nodup :=
            of_decide_eq_true (List.all_eq_true.mp ht.2.2.2.2.1 τ1 hτ1rows)
          have hag := hagree τ1 hτ1
          have ha : τ1.support.length ≤ r.support.length :=
            nodup_subset_length_le _ _ hτnd (fun q hq =>
              List.contains_iff_mem.mp ((hag q (hτsub q hq)).trans
                (List.contains_iff_mem.mpr hq)))
          have hb : r.support.length ≤ τ1.support.length :=
            nodup_subset_length_le _ _ hrnd (fun q hq =>
              List.contains_iff_mem.mp ((hag q (hrsub q hq)).symm.trans
                (List.contains_iff_mem.mpr hq)))
          omega

/-- The signature of one sector is preserved. -/
theorem codeEquiv_sector {s' t : CodeState} (hs : EncodingWellFormed s')
    (ht : EncodingWellFormed t) (hQ : ∀ q, q ∈ s'.Q ↔ q ∈ t.Q) (σ : Sector)
    (hle : (sectorRows s' σ).length ≤ 1)
    (h1 : SpanLE t.Q (sectorRows s' σ) (sectorRows t σ))
    (h2 : SpanLE t.Q (sectorRows t σ) (sectorRows s' σ)) :
    (sectorRows t σ).map (fun r => r.support.length) =
      (sectorRows s' σ).map (fun r => r.support.length) := by
  cases hrows : sectorRows s' σ with
  | nil =>
      rw [hrows] at h2
      rw [sector_nil_of_spanLE_nil ht h2]
  | cons r rest =>
      cases rest with
      | nil =>
          obtain ⟨τ, hτ, hlen⟩ := sector_single_of_spanLE hs ht hQ hrows h1 h2
          rw [hτ]
          simp only [List.map_cons, List.map_nil, hlen]
      | cons r2 rest' =>
          rw [hrows] at hle
          simp only [List.length_cons] at hle
          omega

/-- `CodeEquiv` preserves the signature of a state whose sectors display at
    most one row each. -/
theorem codeEquiv_weightSig {s t : CodeState} (hs : EncodingWellFormed s)
    (ht : EncodingWellFormed t) (h : CodeEquiv s t)
    (hX : (sectorRows s Sector.X).length ≤ 1) (hZ : (sectorRows s Sector.Z).length ≤ 1) :
    weightSig t = weightSig s := by
  obtain ⟨sig, hok, hQ, hspan⟩ := h
  have hs' := wf_relabelState hs hok
  have hlenQ : (relabelState s sig).Q.length = s.Q.length := List.length_map _
  have hn : t.Q.length = s.Q.length := by
    have h1 := nodup_subset_length_le _ _ hs'.1 (fun q hq => (hQ q).mp hq)
    have h2 := nodup_subset_length_le _ _ ht.1 (fun q hq => (hQ q).mpr hq)
    omega
  have hsec : ∀ σ : Sector, (sectorRows s σ).length ≤ 1 →
      (sectorRows t σ).map (fun r => r.support.length) =
        (sectorRows s σ).map (fun r => r.support.length) := by
    intro σ hle
    have hle' : (sectorRows (relabelState s sig) σ).length ≤ 1 := by
      rw [sectorRows_relabelState, List.length_map]; exact hle
    rw [codeEquiv_sector hs' ht hQ σ hle' (hspan σ).1 (hspan σ).2,
      sectorRows_relabelState, List.map_map]
    exact List.map_congr_left (fun r _ => relabelRow_support_length sig r)
  unfold weightSig
  rw [hn, hsec Sector.X hX, hsec Sector.Z hZ]

/-! ### The small HGP inputs -/

def boolVecs1 : List (List Bool) := [[false], [true]]

def boolVecs2 : List (List Bool) :=
  [[false, false], [false, true], [true, false], [true, true]]

/-- Every binary matrix with one or two rows and one or two columns. -/
def smallMatrices : List (List (List Bool)) :=
  boolVecs1.map (fun a => [a]) ++
  boolVecs1.flatMap (fun a => boolVecs1.map (fun b => [a, b])) ++
  boolVecs2.map (fun a => [a]) ++
  boolVecs2.flatMap (fun a => boolVecs2.map (fun b => [a, b]))

theorem typed_pos {H : List (List Bool)} (h : binaryMatrixTyped H = true) :
    1 ≤ H.length ∧ 1 ≤ matCols H := by
  cases H with
  | nil => exact Bool.noConfusion h
  | cons r rs =>
      simp only [binaryMatrixTyped, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), h.1⟩

theorem typed_small {H : List (List Bool)} (h : binaryMatrixTyped H = true)
    (hm : H.length ≤ 2) (hn : matCols H ≤ 2) : H ∈ smallMatrices := by
  cases H with
  | nil => exact Bool.noConfusion h
  | cons r1 rs =>
      simp only [binaryMatrixTyped, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at h
      obtain ⟨hr1, hall⟩ := h
      have hn' : r1.length ≤ 2 := hn
      match r1, hr1, hn', hall with
      | [a], _, _, hall =>
          match rs, hm, hall with
          | [], _, _ => cases a <;> decide
          | [r2], _, hall =>
              have h2 : r2.length = 1 := hall r2 (List.Mem.head _)
              match r2, h2 with
              | [b], _ => cases a <;> cases b <;> decide
      | [a, b], _, _, hall =>
          match rs, hm, hall with
          | [], _, _ => cases a <;> cases b <;> decide
          | [r2], _, hall =>
              have h2 : r2.length = 2 := hall r2 (List.Mem.head _)
              match r2, h2 with
              | [c, d], _ => cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The signatures a member would need, to be a deletion from or a one-qubit
    extension of the value of `hgp([1], [1])`. -/
def badSig (x : Nat × List Nat × List Nat) : Prop :=
  x = (2, [], [2]) ∨ x = (2, [2], []) ∨ x = (3, [2], [2])

instance (x : Nat × List Nat × List Nat) : Decidable (badSig x) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- The enumeration: no small `hgp` value on at most three qubits has a bad
    signature. -/
theorem hgp_small_sigs :
    ∀ H1 ∈ smallMatrices, ∀ H2 ∈ smallMatrices,
      hgpQubits H1 H2 ≤ 3 → ¬ badSig (weightSig (hgpState H1 H2)) := by
  decide

/-- A well-formed state with at most one row per sector and a bad signature,
    or with fewer than two qubits, is not a member. -/
theorem not_member_of_sig {s : CodeState} (hs : EncodingWellFormed s)
    (hX : (sectorRows s Sector.X).length ≤ 1) (hZ : (sectorRows s Sector.Z).length ≤ 1)
    (hsig : badSig (weightSig s) ∨ s.Q.length ≤ 1) : ¬ HgpMember s := by
  rintro ⟨H1, H2, t, ht, heq⟩
  cases ht with
  | hgp h1 h2 _ =>
      have hw := codeEquiv_weightSig hs (wf_hgpState H1 H2) heq hX hZ
      have hn : hgpQubits H1 H2 = s.Q.length := by
        have hfst : (hgpState H1 H2).Q.length = s.Q.length := congrArg Prod.fst hw
        rw [hgpState_n] at hfst
        exact hfst
      obtain ⟨hm1, hn1⟩ := typed_pos h1
      obtain ⟨hm2, hn2⟩ := typed_pos h2
      have hcols : 1 ≤ matCols H1 * matCols H2 := Nat.mul_le_mul hn1 hn2
      have hrows : 1 ≤ H1.length * H2.length := Nat.mul_le_mul hm1 hm2
      have hq : hgpQubits H1 H2 = matCols H1 * matCols H2 + H1.length * H2.length := rfl
      rcases hsig with hbad | hsmall
      · have hle3 : s.Q.length ≤ 3 := by
          have h1' : (weightSig s).1 = s.Q.length := rfl
          rcases hbad with h | h | h <;> rw [h] at h1' <;> simp only at h1' <;> omega
        have hb1 : matCols H1 ≤ matCols H1 * matCols H2 := Nat.le_mul_of_pos_right _ hn2
        have hb2 : matCols H2 ≤ matCols H1 * matCols H2 := Nat.le_mul_of_pos_left _ hn1
        have hb3 : H1.length ≤ H1.length * H2.length := Nat.le_mul_of_pos_right _ hm2
        have hb4 : H2.length ≤ H1.length * H2.length := Nat.le_mul_of_pos_left _ hm1
        have hs1 := typed_small h1 (by omega) (by omega)
        have hs2 := typed_small h2 (by omega) (by omega)
        exact hgp_small_sigs H1 hs1 H2 hs2 (by omega) (hw ▸ hbad)
      · omega

/-! ### The value of `hgp([1], [1])` and its neighbours -/

/-- The value of `hgp([1], [1])`. -/
def hgp11 : CodeState :=
  { Q := [0, 1]
  , rows := [⟨0, Sector.X, [0, 1]⟩, ⟨1, Sector.Z, [0, 1]⟩]
  , used := [0, 1] }

theorem hgpState_11 : hgpState [[true]] [[true]] = hgp11 := by decide

theorem hgpState_00 : hgpState [[false]] [[false]] = ⟨[0, 1], [], []⟩ := by decide

theorem wf_hgp11 : EncodingWellFormed hgp11 := hgpState_11 ▸ wf_hgpState _ _

/-- Every atomic elementary command that applies to `hgp11` and lands on a
    member of the family returns `hgp11`. -/
theorem hgp11_step {m : Command} {t : CodeState} (hm : m.isSeq = false)
    (hel : Elementary m) (h : Eval m hgp11 t) (hmem : HgpMember t) : t = hgp11 := by
  cases h with
  | skip => rfl
  | seq _ _ => exact Bool.noConfusion hm
  | delete hgen _ heq =>
      obtain ⟨row, hrow, hid⟩ := hgen
      subst hid
      subst heq
      have hcases : row.id = 0 ∨ row.id = 1 := by
        rcases List.mem_cons.mp hrow with h | h
        · left; rw [h]
        · rcases List.mem_cons.mp h with h | h
          · right; rw [h]
          · cases h
      rcases hcases with h0 | h1
      · rw [h0] at hmem
        exact absurd hmem (not_member_of_sig (wf_deleteState _ _ wf_hgp11)
          (by decide) (by decide) (Or.inl (by decide)))
      · rw [h1] at hmem
        exact absurd hmem (not_member_of_sig (wf_deleteState _ _ wf_hgp11)
          (by decide) (by decide) (Or.inl (by decide)))
  | @add sector support _ _ hsub hnd hsort hcomm hspan heq _ =>
      subst heq
      have hwf := wf_addState hgp11 sector support wf_hgp11 hsub hnd hsort hcomm hspan
      have hk := stateK_add_rows_length _ hwf
      have hrows : (addState hgp11 sector support).rows.length = 3 := rfl
      have hQ : (addState hgp11 sector support).Q.length = 2 := rfl
      omega
  | @puncture q _ _ hq heq =>
      subst heq
      have hwf' := wf_punctureState _ q wf_hgp11 hq
      have hcases : q = 0 ∨ q = 1 := by
        rcases List.mem_cons.mp hq with h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inr h
          · cases h
      rcases hcases with h0 | h1
      · subst h0
        exact absurd hmem (not_member_of_sig hwf' (by decide) (by decide)
          (Or.inr (by decide)))
      · subst h1
        exact absurd hmem (not_member_of_sig hwf' (by decide) (by decide)
          (Or.inr (by decide)))
  | @extend delta adds _ _ hok heq hcap =>
      have hwf' := wf_extendState _ _ _ wf_hgp11 hok
      obtain ⟨hd, ha⟩ := hel
      subst ha
      have hn := eval_extend_n (Eval.extend hok heq hcap) wf_hgp11
      subst heq
      have hn3 : (extendState hgp11 delta []).Q.length = 3 := by
        rw [hn, hd]; rfl
      have hsig : weightSig (extendState hgp11 delta []) = (3, [2], [2]) := by
        unfold weightSig
        rw [hn3]
        rfl
      have hX : (sectorRows (extendState hgp11 delta []) Sector.X).length ≤ 1 :=
        Nat.le_refl 1
      have hZ : (sectorRows (extendState hgp11 delta []) Sector.Z).length ≤ 1 :=
        Nat.le_refl 1
      exact absurd hmem (not_member_of_sig hwf' hX hZ (Or.inl (Or.inr (Or.inr hsig))))
  | graft _ _ _ _ _ _ _ _ _ _ => exact False.elim hel
  | rebase _ _ _ _ => exact False.elim hel
  | hadamard _ _ => exact False.elim hel
  | hadamardSplit _ _ _ _ => exact False.elim hel
  | peel _ _ _ _ _ => exact False.elim hel
  | cnotSwap _ _ => exact False.elim hel
  | split _ _ _ _ _ _ => exact False.elim hel
  | relabel _ _ => exact False.elim hel
  | decouple _ _ _ _ _ => exact False.elim hel

/-- An elementary trace from `hgp11` through members only ends at `hgp11`. -/
theorem hgp11_trace {m : Command} {s t : CodeState} {cs : List CodeState}
    (h : Trace m s cs t) :
    s = hgp11 → Elementary m → (∀ x ∈ cs, HgpMember x) → t = hgp11 := by
  induction h with
  | step hm hstep =>
      intro hs hel hall
      subst hs
      exact hgp11_step hm hel hstep (hall _ (List.Mem.head _))
  | seq _ _ ih1 ih2 =>
      intro hs hel hall
      have hu := ih1 hs hel.1 (fun x hx => hall x (List.mem_append_left _ hx))
      exact ih2 hu hel.2 (fun x hx => hall x (List.mem_append_right _ hx))

/-! ### Both endpoints are members -/

theorem codeEquiv_of_fixed (s : CodeState) (sig : List (Nat × Nat)) (hok : relabel_ok s sig)
    (h : relabelState s sig = s) : CodeEquiv s s :=
  ⟨sig, hok, by rw [h]; exact fun _ => Iff.rfl,
    fun _ => by rw [h]; exact ⟨fun _ hv => hv, fun _ hv => hv⟩⟩

/-- The value of `hgp([1], [1])` is a member. -/
theorem hgpMember_11 : HgpMember hgp11 :=
  ⟨[[true]], [[true]], hgp11,
    hgpState_11 ▸ EvalExpr.hgp (by decide) (by decide) (by decide),
    codeEquiv_of_fixed hgp11 [(0, 0), (1, 1)]
      ⟨by decide, by decide, fun _ => Iff.rfl⟩ (by decide)⟩

/-- The value of `hgp([0], [0])` is a member. -/
theorem hgpMember_00 : HgpMember ⟨[0, 1], [], []⟩ :=
  ⟨[[false]], [[false]], ⟨[0, 1], [], []⟩,
    hgpState_00 ▸ EvalExpr.hgp (by decide) (by decide) (by decide),
    codeEquiv_of_fixed _ [(0, 0), (1, 1)]
      ⟨by decide, by decide, fun _ => Iff.rfl⟩ (by decide)⟩

/-! ### Proposition 6 -/

/-- §4.59, Proposition 6. No elementary command evaluates the value of
    `hgp([1], [1])` to a state with the code of `hgp([0], [0])` while passing,
    after each atomic command, only through members of the HGP family. -/
theorem hgp_not_elementary_transition_complete {c1 c0 : CodeState}
    (h1 : EvalExpr (StateExpr.hgp [[true]] [[true]]) c1)
    (h0 : EvalExpr (StateExpr.hgp [[false]] [[false]]) c0) :
    ¬ ∃ m cs t, Elementary m ∧ Trace m c1 cs t ∧ (∀ x ∈ cs, HgpMember x) ∧
      CodeEquiv t c0 := by
  rintro ⟨m, cs, t, hel, htr, hall, heq⟩
  cases h1 with
  | hgp _ _ _ =>
      cases h0 with
      | hgp _ _ _ =>
          have ht := hgp11_trace htr hgpState_11 hel hall
          subst ht
          have hw := codeEquiv_weightSig wf_hgp11 (wf_hgpState _ _) heq
            (by decide) (by decide)
          rw [hgpState_00] at hw
          exact absurd hw (by decide)

end CodeCalculus
