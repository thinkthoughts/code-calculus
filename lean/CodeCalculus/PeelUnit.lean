import CodeCalculus.ExactPeel

/-!
# `E-PEEL` at a qubit whose unit vector lies in the selected row space (§4.61)

`spec/OPERATIONAL_SEMANTICS.md` §4.61, Theorem 1: if
the unit vector `e_q` lies in the span `S_τ` of the displayed `τ`-rows
(premise (U), decided on the display by `peelUnitBool`), the peel at `q`
carries both sector distances and the full distance exactly:
`exactDist_peel_unit`, `exactDist s' = exactDist s`.

* Lemma 1 (`entry_false_of_orth`): under (U), a vector orthogonal to every
  `τ`-row is `0` at `q`. In particular every `σ`-row and every parent
  `σ`-logical avoids `q`.
* The selected sector (`isLogical_dropAt_unit`): dropping the peeled position
  of a parent `τ`-logical gives a child `τ`-logical. It is orthogonal to the
  child `σ`-rows because those avoid `q` (Lemma 1); if it were in the child
  `τ`-span, a `q`-free parent span member `z` would agree with it off `q`,
  so the parent logical would be `z` or `z + e_q`, both in `S_τ` under (U).
  With `exactDist_peel_relations` (`d_τ ≤ d_τ'`) this gives `d_τ' = d_τ`.
  This is §4.61 Lemma 2 read on the child; it needs no `k ≥ 1` case split.
* The opposite sector (`isLogical_insertAt_false_unit`): a child
  `σ`-logical lifts with parity bit `b` to a parent `σ`-logical (§4.28); by
  Lemma 1 that lift is `0` at `q`, so `b = false` and the weight is kept.
  With `d_σ' ≤ d_σ` this gives `d_σ' = d_σ`.

The full distance is the minimum of the two, so it is carried too. The cell
is `ExtDerives.instPeelUnitDX`, `instPeelUnitDZ`, `instPeelUnitD`
(`ExpandedSoundness.lean`), through the law `peel_unit_eq` of
`ExtMeasureLaws`.

No `sorry`; the module adds no dependency on `Classical.choice`.
-/

namespace CodeCalculus

/-- The unit vector of `q` over the namespace `Q`. -/
def unitVector (Q : List Nat) (q : Nat) : List Bool := Q.map (fun x => decide (x = q))

/-- Premise (U) of §4.61, decided on the display: `e_q ∈ S_τ`. -/
def peelUnitBool (s : CodeState) (τ : Sector) (q : Nat) : Bool :=
  inSpanRowsBool s.Q (sectorRows s τ) (unitVector s.Q q)

theorem dotPar_of_all_false : ∀ (a b : List Bool), (∀ x ∈ a, x = false) → dotPar a b = 0
  | [], b, _ => dotPar_nil_left b
  | _ :: _, [], _ => dotPar_nil_right _
  | x :: xs, y :: ys, h => by
    rw [dotPar_cons, h x (List.mem_cons_self ..), dotPar_of_all_false xs ys
      (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    simp

theorem leOpt_antisymm {a b : Option Nat} (h1 : leOpt a b) (h2 : leOpt b a) : a = b := by
  cases a <;> cases b <;> simp [leOpt] at * <;> omega

namespace PeelCtx

variable {s : CodeState} {q : Nat} {τ : Sector} {r : Row} {Q1 Q2 : List Nat}

theorem unit_eq (P : PeelCtx s q τ r Q1 Q2) :
    unitVector s.Q q = (Q1 ++ q :: Q2).map (fun x => decide (x = q)) := by
  unfold unitVector; rw [P.heq]

theorem length_unit (_P : PeelCtx s q τ r Q1 Q2) : (unitVector s.Q q).length = s.Q.length := by
  unfold unitVector; rw [List.length_map]

theorem entryAt_unit (P : PeelCtx s q τ r Q1 Q2) : entryAt Q1.length (unitVector s.Q q) = true := by
  rw [P.unit_eq, entryAt_append_length]
  simp

theorem dropAt_unit_false (P : PeelCtx s q τ r Q1 Q2) :
    ∀ x ∈ dropAt Q1.length (unitVector s.Q q), x = false := by
  rw [P.unit_eq, dropAt_append_length]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rcases List.mem_append.mp hy with hy | hy
  · exact decide_eq_false (fun he => P.h1 (he ▸ hy))
  · exact decide_eq_false (fun he => P.h2 (he ▸ hy))

/-- Pairing with the unit vector reads the entry at `q`. -/
theorem dotPar_unit (P : PeelCtx s q τ r Q1 Q2) (u : List Bool) (hu : u.length = s.Q.length) :
    dotPar u (unitVector s.Q q) = if entryAt Q1.length u then 1 else 0 := by
  have hi : Q1.length < u.length := by rw [hu, P.Q_length]; omega
  have hi' : Q1.length < (unitVector s.Q q).length := by rw [P.length_unit, P.Q_length]; omega
  rw [dotPar_dropAt_dropAt _ _ _ hi hi', P.entryAt_unit, Bool.and_true, dotPar_comm,
    dotPar_of_all_false _ _ P.dropAt_unit_false, Nat.add_zero]

/-- **Lemma 1 of §4.61.** Under (U), a vector orthogonal to every `τ`-row is
    `0` at the peeled position. -/
theorem entry_false_of_orth (P : PeelCtx s q τ r Q1 Q2)
    (hU : peelUnitBool s τ q = true) (u : List Bool) (hu : u.length = s.Q.length)
    (horth : ∀ w ∈ sectorRows s τ, dotPar u (rowVector s.Q w) % 2 = 0) :
    entryAt Q1.length u = false := by
  have hspan := (exact_inSpanRowsBool_iff _ _ _).mp hU
  have h := dotPar_even_of_inSpanRows s.Q (sectorRows s τ) u _ hspan horth
  rw [P.dotPar_unit u hu] at h
  cases he : entryAt Q1.length u
  · rfl
  · rw [he] at h; simp at h

/-- Lemma 1 for the displayed opposite-sector rows. -/
theorem opp_entry_false (P : PeelCtx s q τ r Q1 Q2) (hU : peelUnitBool s τ q = true)
    {x : Row} (hx : x ∈ sectorRows s (oppositeSector τ)) :
    entryAt Q1.length (rowVector s.Q x) = false := by
  obtain ⟨hx_rows, hxσ⟩ := (mem_sectorRows_iff s _ x).mp hx
  apply P.entry_false_of_orth hU _ (rowVector_length s.Q x)
  intro w hw
  obtain ⟨hw_rows, hwτ⟩ := (mem_sectorRows_iff s τ w).mp hw
  apply dotPar_rowVector_even_of_wf P.wf hx_rows hw_rows
  rw [hwτ, hxσ, oppositeSector_involutive]

/-- The selected sector: dropping the peeled position of a parent `τ`-logical
    gives a child `τ`-logical. -/
theorem isLogical_dropAt_unit (P : PeelCtx s q τ r Q1 Q2) (hU : peelUnitBool s τ q = true)
    (v : List Bool) (hlen : v.length = s.Q.length) (hv : isLogicalBool s τ v = true) :
    isLogicalBool (peelState s q r.id) τ (dropAt Q1.length v) = true := by
  have hi : Q1.length < v.length := by rw [hlen, P.Q_length]; omega
  unfold isLogicalBool at hv ⊢
  rw [Bool.and_eq_true, List.all_eq_true] at hv ⊢
  obtain ⟨horth, hspan⟩ := hv
  refine ⟨?_, ?_⟩
  · intro w' hw'
    rw [P.sectorRows_opp] at hw'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw'
    rw [P.rowVector_peel,
      dotPar_dropAt_of_entry_false _ _ _ hi (P.rowVector_lt x) (P.opp_entry_false hU hx)]
    exact horth x hx
  · rw [Bool.not_eq_true'] at hspan ⊢
    cases hb : inSpanRowsBool (peelState s q r.id).Q (sectorRows (peelState s q r.id) τ)
        (dropAt Q1.length v) with
    | false => rfl
    | true =>
      exfalso
      have hin := (exact_inSpanRowsBool_iff _ _ _).mp hb
      rw [sectorRows_peelState] at hin
      obtain ⟨z, hz, hdz⟩ := P.span_lift _ hin
      have hzlen : z.length = s.Q.length := length_of_inSpanRows hz
      have hiz : Q1.length < z.length := by rw [hzlen, P.Q_length]; omega
      -- `z` is a combination of `q`-free rows
      have hzq : entryAt Q1.length z = false := by
        obtain ⟨cs, _, hcomb⟩ := hz
        rw [← hcomb]
        apply entryAt_combineRows_false _ _ _ _ (rowVectors_length _ _)
        intro u hu
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
        obtain ⟨hwT, hwid⟩ := List.mem_filter.mp hw
        obtain ⟨hw_rows, hwτ⟩ := (mem_sectorRows_iff s τ w).mp hwT
        rw [P.entryAt_rowVector]
        exact P.qfree hw_rows hwτ (of_decide_eq_true hwid)
      have hzτ : inSpanRows s.Q (sectorRows s τ) z :=
        inSpanRows_of_sublist s.Q List.filter_sublist z hz
      have hvspan : inSpanRows s.Q (sectorRows s τ) v := by
        cases hvq : entryAt Q1.length v with
        | false =>
          have hvz : v = z := by
            rw [← insertAt_entryAt_dropAt Q1.length v hi, ← insertAt_entryAt_dropAt Q1.length z hiz,
              hvq, hzq, hdz]
          rw [hvz]; exact hzτ
        | true =>
          have hunit := (exact_inSpanRowsBool_iff _ _ _).mp hU
          have hxlen : (xorVec z (unitVector s.Q q)).length = s.Q.length := by
            rw [xorVec_length _ _ (by rw [hzlen, P.length_unit]), hzlen]
          have hix : Q1.length < (xorVec z (unitVector s.Q q)).length := by
            rw [hxlen, P.Q_length]; omega
          have hdrop : dropAt Q1.length (xorVec z (unitVector s.Q q)) = dropAt Q1.length v := by
            rw [dropAt_xorVec, ← hdz]
            have hl : (dropAt Q1.length (unitVector s.Q q)) =
                List.replicate (dropAt Q1.length z).length false := by
              rw [List.eq_replicate_iff]
              refine ⟨?_, P.dropAt_unit_false⟩
              rw [length_dropAt _ _ (by rw [P.length_unit, P.Q_length]; omega),
                length_dropAt _ _ hiz, hzlen, P.length_unit]
            rw [hl]
            exact xorVec_replicate_false_right _ _ rfl
          have hentry : entryAt Q1.length (xorVec z (unitVector s.Q q)) = true := by
            rw [entryAt_xorVec _ _ _ (by rw [hzlen, P.length_unit]), hzq, P.entryAt_unit]
            rfl
          have hvx : v = xorVec z (unitVector s.Q q) := by
            rw [← insertAt_entryAt_dropAt Q1.length v hi,
              ← insertAt_entryAt_dropAt Q1.length (xorVec z (unitVector s.Q q)) hix,
              hvq, hentry, hdrop]
          rw [hvx]
          exact inSpanRows_xor s.Q _ hzτ hunit
      have := (exact_inSpanRowsBool_iff _ _ _).mpr hvspan
      rw [hspan] at this
      exact Bool.false_ne_true this

/-- The opposite sector: a child `σ`-logical padded with `false` at the peeled
    position is a parent `σ`-logical of the same weight. -/
theorem isLogical_insertAt_false_unit (P : PeelCtx s q τ r Q1 Q2)
    (hU : peelUnitBool s τ q = true)
    (y : List Bool) (hlen : y.length = Q1.length + Q2.length)
    (hy : isLogicalBool (peelState s q r.id) (oppositeSector τ) y = true) :
    isLogicalBool s (oppositeSector τ) (insertAt Q1.length false y) = true := by
  have hi : Q1.length ≤ y.length := by rw [hlen]; exact Nat.le_add_right _ _
  rcases Nat.mod_two_eq_zero_or_one (dotPar y (dropAt Q1.length (rowVector s.Q r))) with h0 | h1
  · apply P.isLogical_insertAt_of_parity y hlen hy false
    show (0 + _) % 2 = 0
    rw [Nat.zero_add]; exact h0
  · exfalso
    have hv := P.isLogical_insertAt_of_parity y hlen hy true (by show (1 + _) % 2 = 0; omega)
    have hvlen : (insertAt Q1.length true y).length = s.Q.length := by
      rw [length_insertAt _ _ _ hi, hlen, P.Q_length]
    have horth : ∀ w ∈ sectorRows s τ,
        dotPar (insertAt Q1.length true y) (rowVector s.Q w) % 2 = 0 := by
      unfold isLogicalBool at hv
      rw [Bool.and_eq_true, List.all_eq_true, oppositeSector_involutive] at hv
      intro w hw
      exact beq_iff_eq.mp (hv.1 w hw)
    have he := P.entry_false_of_orth hU _ hvlen horth
    rw [entryAt_insertAt _ _ _ hi] at he
    exact Bool.noConfusion he

end PeelCtx

/-- **§4.61 Theorem 1.** Under (U), `E-PEEL` carries the two sector distances
    and the full distance exactly. -/
theorem exactDist_peel_unit {q : Nat} {τ : Sector} {r_id : Nat} {s s' : CodeState}
    (hwf : EncodingWellFormed s) (hEval : Eval (Command.peel q τ r_id) s s')
    (hU : peelUnitBool s τ q = true) :
    exactDist s' = exactDist s := by
  obtain ⟨hsel, hopp, _⟩ := exactDist_peel_relations hwf hEval
  have hpre : q ∈ s.Q ∧
      (∃ row, row ∈ s.rows ∧ row.id = r_id ∧ row.sector = τ ∧ row.support.contains q = true) ∧
      (touchingRows s τ q).length = 1 ∧ s' = peelState s q r_id := by
    cases hEval with
    | peel hq hrow hlen _ hs' => exact ⟨hq, hrow, hlen, hs'⟩
  obtain ⟨hq, ⟨r, hr, hrid, hrτ, hrq⟩, hlen1, hs'⟩ := hpre
  subst hrid
  subst hs'
  obtain ⟨Q1, Q2, heq, h1, h2⟩ := split_of_mem_nodup hq hwf.1
  have P : PeelCtx s q τ r Q1 Q2 :=
    ⟨hwf, hr, hrτ, hrq, touching_unique hr hrτ hrq hlen1, heq, h1, h2⟩
  -- the selected sector: `d_τ' ≤ d_τ`
  have hsel' : leOpt (exactDistOpt τ (peelState s q r.id)) (exactDistOpt τ s) := by
    rw [exactDistOpt_eq_exactDistance?, exactDistOpt_eq_exactDistance?]
    apply leOpt_exactDistance?_of_map
    intro v hv
    obtain ⟨hlen, hlog⟩ := (mem_logicalVectors_iff _ _ _).mp hv
    refine ⟨dropAt Q1.length v, ?_, weight_dropAt_le _ _⟩
    rw [mem_logicalVectors_iff]
    refine ⟨?_, P.isLogical_dropAt_unit hU v hlen hlog⟩
    rw [length_dropAt _ _ (by rw [hlen, P.Q_length]; omega), hlen, P.Q_length, P.peel_Q,
      List.length_append]
    omega
  -- the opposite sector: `d_σ ≤ d_σ'`
  have hopp' : leOpt (exactDistOpt (oppositeSector τ) s)
      (exactDistOpt (oppositeSector τ) (peelState s q r.id)) := by
    rw [exactDistOpt_eq_exactDistance?, exactDistOpt_eq_exactDistance?]
    apply leOpt_exactDistance?_of_map
    intro y hy
    obtain ⟨hlen, hlog⟩ := (mem_logicalVectors_iff _ _ _).mp hy
    rw [P.peel_Q, List.length_append] at hlen
    have hi : Q1.length ≤ y.length := by rw [hlen]; exact Nat.le_add_right _ _
    refine ⟨insertAt Q1.length false y, ?_, ?_⟩
    · rw [mem_logicalVectors_iff]
      refine ⟨?_, P.isLogical_insertAt_false_unit hU y hlen hlog⟩
      rw [length_insertAt _ _ _ hi, hlen, P.Q_length]
    · rw [weight_insertAt _ _ _ hi]
      show weight y + 0 ≤ weight y
      omega
  have ex : ∀ σ : Sector, exactDistOpt σ (peelState s q r.id) = exactDistOpt σ s := by
    intro σ
    cases τ <;> cases σ
    · exact leOpt_antisymm hsel' (by simpa [exactDist] using hsel)
    · exact leOpt_antisymm (by simpa [exactDist] using hopp) hopp'
    · exact leOpt_antisymm (by simpa [exactDist] using hopp) hopp'
    · exact leOpt_antisymm hsel' (by simpa [exactDist] using hsel)
  show ({ full := _, x := _, z := _ } : ExactDist) = { full := _, x := _, z := _ }
  rw [ex Sector.X, ex Sector.Z]

end CodeCalculus
