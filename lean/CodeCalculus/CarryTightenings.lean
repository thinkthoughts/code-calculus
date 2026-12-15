import CodeCalculus.PricedExact
import CodeCalculus.PunctureHolePrice

/-!
# The carry-cell tightenings T1–T3 over the exact distance

A design note on carry optimality proposed four tightenings of the distance carry
cells, derived in `spec/OPERATIONAL_SEMANTICS.md` §4.63 and §4.68 and
admitted on 2026-12-11 (§4.84). This module proves the three whose
analogous cell is already mechanized sound over the exact distance
`exactDist`:

* **T1, `E-GRAFT` lower endpoints.** Every distance of a graft's child is at
  least `2`: the coverage guard of `Eval.graft` puts every child qubit in a
  row of each sector, so no vector of weight at most one is a logical
  (`two_le_weight_of_coverage`, §4.63 Lemma 6). The non-spliced sector loses
  at most one: a child logical lifts to a parent logical with one more entry
  (`GraftCtx.logical_lift`), so `d_σ - 1 ≤ d_σ'`
  (`exactDist_graft_opp_pred`). `graftLowerLedger_sound_exact` is the
  unpriced cell and `graftPriced_floor_sound_exact` the priced cell, with the
  floor and the full lower endpoint raised to the minimum of the sector lower
  endpoints.
* **T2, `E-PUNCTURE` upper endpoints.** A sector distance of at least `2`
  does not rise under a puncture (§4.63 Lemma 11,
  `exactDistance?_puncture_le`): a least-weight parent logical with its entry
  at `q` dropped is a child logical, since otherwise the unit vector at `q`
  would be a parent logical of weight one. `punctureCapLedger_sound_exact` is
  the unpriced cell together with the one-minimum cap of the hole-price cell.
* **T3, the sector-upper clause of the reduced-product closure**
  (`spec/JUDGMENT_LAYER.md` §8.8): when `L_Z > U_d`, then `d_X ≤ U_d`
  (`closeSectorUppers_sound`).

T4 (the sector-aware gauging pin of `C-ADD-CHECK`) has no Lean counterpart:
the gauging cell itself has none (`PricedExact.lean`, *Not covered*), and the
pin is its hypothesis `d_σ' = w_σ` read as an interval.

The supplied prices stay inputs, as in `PricedExact.lean` and
`PunctureHolePrice.lean`: the priced graft is conditional on
`GraftExposeTrue`, and the hole-price cell on `HoleRelation` in each priced
sector.
-/

namespace CodeCalculus

/-! ## Vector helpers -/

theorem xorVec_self_replicate : ∀ v : List Bool, xorVec v v = List.replicate v.length false
  | [] => rfl
  | x :: xs => by
      rw [xorVec_cons, xorVec_self_replicate xs, List.length_cons, List.replicate_succ]
      cases x <;> rfl

theorem xorVec_xorVec_cancel : ∀ (a b : List Bool), a.length = b.length → xorVec (xorVec a b) b = a
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h.symm (Nat.succ_ne_zero _)
  | _ :: _, [], h => absurd h (Nat.succ_ne_zero _)
  | x :: xs, y :: ys, h => by
      have h' : xs.length = ys.length := Nat.succ.inj h
      rw [xorVec_cons, xorVec_cons, xorVec_xorVec_cancel xs ys h']
      cases x <;> cases y <;> rfl

theorem minOpt_le_left_none {d c : Option Nat} (h : leOpt d c) : leOpt d (minOpt none c) := by
  cases c <;> simp [minOpt] <;> exact h

/-! ## Weight-one vectors and coverage -/

theorem weight_eq_zero_eq_replicate : ∀ v : List Bool, weight v = 0 →
    v = List.replicate v.length false
  | [], _ => rfl
  | b :: bs, h => by
      rw [weight_cons] at h
      cases b with
      | true => simp at h
      | false =>
          have hbs : weight bs = 0 := by simpa using h
          rw [List.length_cons, List.replicate_succ, ← weight_eq_zero_eq_replicate bs hbs]

theorem dotPar_eq_zero_of_weight_zero : ∀ (v w : List Bool), weight v = 0 → dotPar v w = 0
  | [], w, _ => dotPar_nil_left w
  | _ :: _, [], _ => dotPar_nil_right _
  | b :: bs, c :: cs, h => by
      rw [weight_cons] at h
      rw [dotPar_cons]
      cases b with
      | true => simp at h
      | false =>
          have hbs : weight bs = 0 := by simpa using h
          rw [dotPar_eq_zero_of_weight_zero bs cs hbs]
          simp

/-- A weight-one vector over `Q` picks out one qubit `p ∈ Q`: its overlap
    with any row vector over `Q` is `1` exactly when the row contains `p`. -/
theorem exists_point_of_weight_one : ∀ (Q : List Nat) (v : List Bool),
    v.length = Q.length → weight v = 1 →
    ∃ p ∈ Q, ∀ f : Nat → Bool, dotPar v (Q.map f) = if f p then 1 else 0
  | [], [], _, h => absurd h (by decide)
  | [], _ :: _, hl, _ => absurd hl (Nat.succ_ne_zero _)
  | _ :: _, [], hl, _ => absurd hl.symm (Nat.succ_ne_zero _)
  | x :: Q, b :: v, hl, h => by
      have hl' : v.length = Q.length := Nat.succ.inj hl
      rw [weight_cons] at h
      cases b with
      | true =>
          have hv : weight v = 0 := Nat.succ.inj h
          refine ⟨x, List.mem_cons_self .., fun f => ?_⟩
          rw [List.map_cons, dotPar_cons, dotPar_eq_zero_of_weight_zero v _ hv]
          cases f x <;> rfl
      | false =>
          have hv : weight v = 1 := h
          obtain ⟨p, hp, hf⟩ := exists_point_of_weight_one Q v hl' hv
          refine ⟨p, List.mem_cons_of_mem _ hp, fun f => ?_⟩
          rw [List.map_cons, dotPar_cons, hf f]
          cases f p <;> rfl

/-- Combining rows with all-zero coefficients gives the zero vector. -/
theorem combineRows_replicate_false (n : Nat) : ∀ (vs : List (List Bool)),
    combineRows n vs (List.replicate vs.length false) = List.replicate n false
  | [] => rfl
  | _ :: vs => by
      rw [List.length_cons, List.replicate_succ]
      exact combineRows_replicate_false n vs

/-- Under coverage every logical has weight at least two: the zero vector is
    in every span, and a weight-one vector at `p` meets the opposite-sector
    row through `p` oddly (§4.63, Lemma 6). -/
theorem two_le_weight_of_coverage {s : CodeState} (hcov : coverage s) {σ : Sector}
    {v : List Bool} (hv : v ∈ logicalVectors s σ) : 2 ≤ weight v := by
  obtain ⟨hlen, hlog⟩ := (mem_logicalVectors_iff _ _ _).mp hv
  obtain ⟨horth, hspan⟩ := (isLogicalBool_iff_prop _ _ _).mp hlog
  have h0 : weight v ≠ 0 := by
    intro h
    apply hspan
    refine ⟨List.replicate (sectorRows s σ).length false, by simp, ?_⟩
    have hz := combineRows_replicate_false s.Q.length ((sectorRows s σ).map (rowVector s.Q))
    rw [List.length_map] at hz
    rw [hz, weight_eq_zero_eq_replicate v h, hlen]
  have h1 : weight v ≠ 1 := by
    intro h
    obtain ⟨p, hp, hf⟩ := exists_point_of_weight_one s.Q v hlen h
    have hcov' := hcov p hp
    obtain ⟨r, hr, hrσ, hrp⟩ : ∃ r ∈ s.rows, r.sector = oppositeSector σ ∧
        r.support.contains p = true := by
      cases σ with
      | X => exact hcov'.2
      | Z => exact hcov'.1
    have hmem : r ∈ sectorRows s (oppositeSector σ) := (mem_sectorRows_iff s _ r).mpr ⟨hr, hrσ⟩
    have he := horth r hmem
    unfold rowVector at he
    rw [hf, hrp] at he
    simp at he
  omega

/-- Under coverage every exact sector distance is at least two (or `+∞`). -/
theorem two_le_exactDistance?_of_coverage {s : CodeState} (hcov : coverage s) (σ : Sector) :
    leOpt (some 2) (exactDistance? σ s) := by
  cases h : exactDistance? σ s with
  | none => exact trivial
  | some m =>
      obtain ⟨v, hv, hw⟩ := minWeight?_attained _ _ h
      show 2 ≤ m
      rw [← hw]
      exact two_le_weight_of_coverage hcov hv

/-! ## T1: the graft floor and the non-spliced carry -/

theorem coverage_of_eval_graft {q : Nat} {τ : Sector} {ids : List Nat} {s s' : CodeState}
    (h : Eval (Command.graft q τ ids) s s') : coverage s' := by
  cases h with
  | graft _ _ _ _ _ _ hcov _ hs' _ => rw [hs']; exact hcov

/-- Every exact distance of a graft's child is at least two (§4.63, Lemma 6). -/
theorem exactDist_graft_floor {q : Nat} {τ : Sector} {ids : List Nat} {s s' : CodeState}
    (h : Eval (Command.graft q τ ids) s s') :
    leOpt (some 2) (exactDist s').x ∧ leOpt (some 2) (exactDist s').z := by
  have hcov := coverage_of_eval_graft h
  refine ⟨?_, ?_⟩
  · show leOpt (some 2) (exactDistOpt Sector.X s')
    rw [exactDistOpt_eq_exactDistance?]
    exact two_le_exactDistance?_of_coverage hcov _
  · show leOpt (some 2) (exactDistOpt Sector.Z s')
    rw [exactDistOpt_eq_exactDistance?]
    exact two_le_exactDistance?_of_coverage hcov _

/-- The non-spliced sector loses at most one under a graft (§4.63,
    Proposition 8(3)): the lift of a child logical adds at most one entry. -/
theorem exactDist_graft_opp_pred {q : Nat} {τ : Sector} {ids : List Nat} {s s' : CodeState}
    (hwf : EncodingWellFormed s) (hEval : Eval (Command.graft q τ ids) s s') :
    leOpt (predOpt (exactDistOpt (oppositeSector τ) s)) (exactDistOpt (oppositeSector τ) s') := by
  have hpre : q ∈ s.Q ∧ touchingRows s τ q ≠ [] ∧
      ids.length = (touchingRows s τ q).length ∧ ids.Nodup ∧
      (∀ id ∈ ids, id ∈ (touchingRows s τ q).map Row.id) ∧ s' = graftState s q τ ids := by
    cases hEval with
    | graft hq _ htouch hlen hnodup hids _ _ hs' _ => exact ⟨hq, htouch, hlen, hnodup, hids, hs'⟩
  obtain ⟨hq, htouch, hlen, hnodup, hids, hs'⟩ := hpre
  subst hs'
  obtain ⟨Q1, Q2, heq, h1, h2⟩ := split_of_mem_nodup hq hwf.1
  have G : GraftCtx s q τ ids Q1 Q2 := ⟨hwf, htouch, hlen, hnodup, hids, heq, h1, h2⟩
  obtain ⟨r1, rest, hchain⟩ : ∃ r1 rest, graftChain s ids = r1 :: rest := by
    cases h : graftChain s ids with
    | nil => exact absurd h G.chain_ne_nil
    | cons r1 rest => exact ⟨r1, rest, rfl⟩
  rw [exactDistOpt_eq_exactDistance?, exactDistOpt_eq_exactDistance?]
  apply leOpt_predOpt_exactDistance?_of_map
  intro v' hv'
  obtain ⟨b, hz⟩ := G.logical_lift hchain hv'
  have hlen' := ((mem_logicalVectors_iff _ _ _).mp hv').1
  rw [G.graft_Q, List.length_append] at hlen'
  have hi : Q1.length ≤ v'.length := by rw [hlen']; exact Nat.le_add_right _ _
  refine ⟨insertAt Q1.length b v', hz, ?_⟩
  rw [weight_insertAt _ _ _ hi]
  cases b <;> simp

/-- The graft floor `2` on a lower endpoint; `none` (`+∞`) stays. -/
def graftFloor : Option Nat → Option Nat
  | none => none
  | some n => some (max 2 n)

theorem graftFloor_le {a d : Option Nat} (ha : leOpt a d) (h2 : leOpt (some 2) d) :
    leOpt (graftFloor a) d := by
  cases a <;> cases d <;> simp [graftFloor, leOpt] at * <;> omega

/-- Raise every lower endpoint of a ledger to the graft floor. -/
def floorLedger (L : DistanceLedger) : DistanceLedger :=
  { full := ⟨graftFloor L.full.lower, L.full.upper⟩
  , x := ⟨graftFloor L.x.lower, L.x.upper⟩
  , z := ⟨graftFloor L.z.lower, L.z.upper⟩ }

theorem leOpt_two_minOpt {a b : Option Nat} (ha : leOpt (some 2) a) (hb : leOpt (some 2) b) :
    leOpt (some 2) (minOpt a b) := by
  cases a <;> cases b <;> simp [leOpt, minOpt] at * <;> omega

/-- Flooring keeps a ledger sound for a state whose sector distances are at
    least two. -/
theorem floorLedger_sound {δ : ExactDist} (hmin : δ.full = minOpt δ.x δ.z)
    (hx : leOpt (some 2) δ.x) (hz : leOpt (some 2) δ.z) {L : DistanceLedger}
    (hL : LedgerSound δ L) : LedgerSound δ (floorLedger L) := by
  obtain ⟨hf, hlx, hlz⟩ := hL
  have hfull : leOpt (some 2) δ.full := by rw [hmin]; exact leOpt_two_minOpt hx hz
  exact ⟨⟨graftFloor_le hf.1 hfull, hf.2⟩, ⟨graftFloor_le hlx.1 hx, hlx.2⟩,
    ⟨graftFloor_le hlz.1 hz, hlz.2⟩⟩

/-- T1, the unpriced graft cell before the floor: the spliced sector carries
    its lower endpoint, the non-spliced sector its upper endpoint and its
    lower endpoint less one, and the full distance the minimum of the two. -/
def graftPredLedger (τ : Sector) (L : DistanceLedger) : DistanceLedger :=
  let spliced := if τ = Sector.X then L.x else L.z
  let other := if τ = Sector.X then L.z else L.x
  let S : Interval := ⟨spliced.lower, none⟩
  let O : Interval := ⟨predOpt other.lower, other.upper⟩
  if τ = Sector.X
  then { full := ⟨minOpt S.lower O.lower, other.upper⟩, x := S, z := O }
  else { full := ⟨minOpt O.lower S.lower, other.upper⟩, x := O, z := S }

/-- T1 (§2b `E-GRAFT`, admitted 2026-12-11): the unpriced graft cell. -/
def graftLowerLedger (τ : Sector) (L : DistanceLedger) : DistanceLedger :=
  floorLedger (graftPredLedger τ L)

theorem graftPredLedger_sound_exact {q : Nat} {τ : Sector} {ids : List Nat} {s s' : CodeState}
    (hwf : EncodingWellFormed s) (hEval : Eval (Command.graft q τ ids) s s')
    {L : DistanceLedger} (hL : LedgerSound (exactDist s) L) :
    LedgerSound (exactDist s') (graftPredLedger τ L) := by
  have hrel := exactDist_graft_relations hwf hEval
  have hpred := exactDist_graft_opp_pred hwf hEval
  obtain ⟨_, hLx, hLz⟩ := hL
  cases τ with
  | X =>
      rw [ite_eq_left rfl, ite_eq_left rfl] at hrel
      obtain ⟨hsel, hopp⟩ := hrel
      have hpred' : leOpt (predOpt (exactDist s).z) (exactDist s').z := hpred
      have hx : (Interval.mk L.x.lower none).contains (exactDist s').x :=
        ⟨leOpt_trans hLx.1 hsel, leOpt_none _⟩
      have hz : (Interval.mk (predOpt L.z.lower) L.z.upper).contains (exactDist s').z :=
        ⟨leOpt_trans (predOpt_monotone hLz.1) hpred', leOpt_trans hopp hLz.2⟩
      refine ⟨?_, hx, hz⟩
      show (Interval.mk (minOpt L.x.lower (predOpt L.z.lower)) L.z.upper).contains
        (minOpt (exactDist s').x (exactDist s').z)
      exact ⟨minOpt_monotone hx.1 hz.1, leOpt_trans (minOpt_le_right _ _) hz.2⟩
  | Z =>
      have hne : ¬ (Sector.Z = Sector.X) := by decide
      rw [ite_eq_right hne, ite_eq_right hne] at hrel
      obtain ⟨hsel, hopp⟩ := hrel
      have hpred' : leOpt (predOpt (exactDist s).x) (exactDist s').x := hpred
      have hz : (Interval.mk L.z.lower none).contains (exactDist s').z :=
        ⟨leOpt_trans hLz.1 hsel, leOpt_none _⟩
      have hx : (Interval.mk (predOpt L.x.lower) L.x.upper).contains (exactDist s').x :=
        ⟨leOpt_trans (predOpt_monotone hLx.1) hpred', leOpt_trans hopp hLx.2⟩
      show LedgerSound (exactDist s')
        { full := ⟨minOpt (predOpt L.x.lower) L.z.lower, L.x.upper⟩,
          x := ⟨predOpt L.x.lower, L.x.upper⟩, z := ⟨L.z.lower, none⟩ }
      refine ⟨?_, hx, hz⟩
      show (Interval.mk (minOpt (predOpt L.x.lower) L.z.lower) L.x.upper).contains
        (minOpt (exactDist s').x (exactDist s').z)
      exact ⟨minOpt_monotone hx.1 hz.1, leOpt_trans (minOpt_le_left _ _) hx.2⟩

/-- T1 is sound over the exact distance: from a sound parent ledger, the
    unpriced graft cell with the floor is sound for the child. -/
theorem graftLowerLedger_sound_exact {q : Nat} {τ : Sector} {ids : List Nat} {s s' : CodeState}
    (hwf : EncodingWellFormed s) (hEval : Eval (Command.graft q τ ids) s s')
    {L : DistanceLedger} (hL : LedgerSound (exactDist s) L) :
    LedgerSound (exactDist s') (graftLowerLedger τ L) := by
  obtain ⟨hx, hz⟩ := exactDist_graft_floor hEval
  exact floorLedger_sound (exactDist_full s') hx hz (graftPredLedger_sound_exact hwf hEval hL)

/-- The larger of two lower endpoints; `none` (`+∞`) absorbs. -/
def maxLow : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | _, _ => none

theorem maxLow_le {a b d : Option Nat} (ha : leOpt a d) (hb : leOpt b d) :
    leOpt (maxLow a b) d := by
  cases a <;> cases b <;> cases d <;> simp [maxLow, leOpt] at * <;> omega

theorem le_maxLow_left (a b : Option Nat) : leOpt a (maxLow a b) := by
  cases a <;> cases b <;> simp [maxLow, leOpt]
  exact Nat.le_max_left _ _

/-- Raise the full-distance lower endpoint to the minimum of the sector lower
    endpoints, since `d = min(d_X, d_Z)`. -/
def closeFullLower (L : DistanceLedger) : DistanceLedger :=
  { L with full := ⟨maxLow L.full.lower (minOpt L.x.lower L.z.lower), L.full.upper⟩ }

theorem closeFullLower_sound {δ : ExactDist} (hmin : δ.full = minOpt δ.x δ.z)
    {L : DistanceLedger} (hL : LedgerSound δ L) : LedgerSound δ (closeFullLower L) := by
  obtain ⟨hf, hlx, hlz⟩ := hL
  have hsec : leOpt (minOpt L.x.lower L.z.lower) δ.full := by
    rw [hmin]; exact minOpt_monotone hlx.1 hlz.1
  exact ⟨⟨maxLow_le hf.1 hsec, hf.2⟩, hlx, hlz⟩

/-- Closing the full lower endpoint never makes a ledger coarser. -/
theorem closeFullLower_refines (L : DistanceLedger) : (closeFullLower L).refines L :=
  ⟨⟨le_maxLow_left _ _, leOpt_refl _⟩, Interval.refines_refl _, Interval.refines_refl _⟩

/-- The priced graft cell (§2a `E-GRAFT`, with T1): the floor on every lower
    endpoint, and the full lower endpoint raised to the minimum of the spliced
    lower endpoint and the priced non-spliced lower endpoint
    (`d' ≥ min(L_τ, L_τ̄, w)`), so that a price never leaves the full lower
    endpoint coarser than the sector lower endpoints allow (a review
    finding). -/
def graftPricedLedger (q : Nat) (τ : Sector) (ids : List Nat) (s s' : CodeState)
    (L : DistanceLedger) (p : Nat) : DistanceLedger :=
  closeFullLower
    (floorLedger (propagateCmdK (Command.graft q τ ids) s s' L { graftPrice := some p }))

/-- The priced graft cell, with the floor and the closed full lower endpoint,
    is sound, conditional on the exposure price (`GraftExposeTrue`). -/
theorem graftPriced_floor_sound_exact {q p : Nat} {τ : Sector} {ids : List Nat} {s s' : CodeState}
    (hwf : EncodingWellFormed s) (h : Eval (Command.graft q τ ids) s s')
    (hp : GraftExposeTrue s q τ p) {L : DistanceLedger} (hL : LedgerSound (exactDist s) L) :
    LedgerSound (exactDist s') (graftPricedLedger q τ ids s s' L p) := by
  obtain ⟨hx, hz⟩ := exactDist_graft_floor h
  exact closeFullLower_sound (exactDist_full s')
    (floorLedger_sound (exactDist_full s') hx hz (priced_graft_sound_exact hwf h hp L hL))

/-- T1 refines the unpriced graft transport of `propagateCmd`. -/
theorem graftLowerLedger_refines (q : Nat) (τ : Sector) (ids : List Nat) (s s' : CodeState)
    (L : DistanceLedger) :
    (graftLowerLedger τ L).refines (propagateCmd (Command.graft q τ ids) s s' L {}) := by
  cases τ with
  | X =>
      refine ⟨⟨some_zero_leOpt _, leOpt_refl _⟩, ⟨?_, leOpt_refl _⟩, ⟨some_zero_leOpt _, leOpt_refl _⟩⟩
      cases h : L.x.lower <;> simp [graftLowerLedger, floorLedger, graftPredLedger, graftFloor,
        propagateCmd, leOpt, h] <;> omega
  | Z =>
      refine ⟨⟨some_zero_leOpt _, leOpt_refl _⟩, ⟨some_zero_leOpt _, leOpt_refl _⟩, ⟨?_, leOpt_refl _⟩⟩
      cases h : L.z.lower <;> simp [graftLowerLedger, floorLedger, graftPredLedger, graftFloor,
        propagateCmd, leOpt, h] <;> omega

/-! ## T2: the puncture's conditional upper carry (§4.63, Lemma 11) -/

/-- The data of one puncture: `q` sits at position `|Q1|` of the parent's
    namespace. -/
structure PunctureCtx (s : CodeState) (q : Nat) (Q1 Q2 : List Nat) : Prop where
  wf : EncodingWellFormed s
  heq : s.Q = Q1 ++ q :: Q2
  h1 : q ∉ Q1
  h2 : q ∉ Q2

namespace PunctureCtx

variable {s : CodeState} {q : Nat} {Q1 Q2 : List Nat}

theorem Q_length (P : PunctureCtx s q Q1 Q2) : s.Q.length = Q1.length + Q2.length + 1 := by
  rw [P.heq, List.length_append, List.length_cons]
  omega

theorem puncture_Q (P : PunctureCtx s q Q1 Q2) : (punctureState s q).Q = Q1 ++ Q2 := by
  show s.Q.filter (fun qa => qa ≠ q) = Q1 ++ Q2
  rw [P.heq]
  exact filter_ne_split Q1 Q2 q P.h1 P.h2

theorem mem_sectorRows (_P : PunctureCtx s q Q1 Q2) {σ : Sector} {w : Row}
    (hw : w ∈ sectorRows (punctureState s q) σ) :
    w ∈ sectorRows s σ ∧ w.support.contains q = false := by
  obtain ⟨hw1, hwσ⟩ := (mem_sectorRows_iff _ σ w).mp hw
  have hw2 := List.mem_filter.mp hw1
  refine ⟨(mem_sectorRows_iff s σ w).mpr ⟨hw2.1, hwσ⟩, ?_⟩
  simpa using hw2.2

theorem sectorRows_sublist (_P : PunctureCtx s q Q1 Q2) (σ : Sector) :
    (sectorRows (punctureState s q) σ).Sublist (sectorRows s σ) := by
  unfold sectorRows punctureState
  exact List.Sublist.filter _ List.filter_sublist

theorem rowVector_puncture (P : PunctureCtx s q Q1 Q2) (w : Row) :
    rowVector (punctureState s q).Q w = dropAt Q1.length (rowVector s.Q w) := by
  rw [P.puncture_Q, P.heq]
  exact rowVector_dropAt Q1 Q2 q w

theorem entryAt_rowVector (P : PunctureCtx s q Q1 Q2) (w : Row) :
    entryAt Q1.length (rowVector s.Q w) = w.support.contains q := by
  rw [P.heq]
  exact entryAt_rowVector_mid Q1 Q2 q w

theorem rowVector_lt (P : PunctureCtx s q Q1 Q2) (w : Row) :
    Q1.length < (rowVector s.Q w).length := by
  rw [rowVector_length, P.Q_length]
  omega

/-- Lemma 11 of §4.63, at the level of logicals: when the parent has no
    `σ`-logical of weight one, dropping the entry at `q` from a parent
    `σ`-logical gives a child `σ`-logical. -/
theorem logical_dropAt (P : PunctureCtx s q Q1 Q2) {σ : Sector}
    (hno1 : ∀ e ∈ logicalVectors s σ, 2 ≤ weight e)
    {u : List Bool} (hu : u ∈ logicalVectors s σ) :
    dropAt Q1.length u ∈ logicalVectors (punctureState s q) σ := by
  obtain ⟨hlen, hlog⟩ := (mem_logicalVectors_iff _ _ _).mp hu
  obtain ⟨horth, hspan⟩ := (isLogicalBool_iff_prop _ _ _).mp hlog
  have hlt : Q1.length < u.length := by rw [hlen, P.Q_length]; omega
  refine (mem_logicalVectors_iff _ _ _).mpr ⟨?_, (isLogicalBool_iff_prop _ _ _).mpr ⟨?_, ?_⟩⟩
  · rw [length_dropAt _ _ hlt, hlen, P.Q_length, P.puncture_Q, List.length_append]
    omega
  · -- orthogonal to the child's opposite-sector rows, which avoid `q`
    intro w hw
    obtain ⟨hwp, hwq⟩ := P.mem_sectorRows hw
    rw [P.rowVector_puncture]
    have he : entryAt Q1.length (rowVector s.Q w) = false := by
      rw [P.entryAt_rowVector]; exact hwq
    rw [dotPar_dropAt_of_entry_false _ _ _ hlt (P.rowVector_lt w) he]
    exact horth w hwp
  · -- outside the child's `σ`-span
    intro hin
    obtain ⟨cs, hcs, hcomb⟩ := hin
    let R := sectorRows (punctureState s q) σ
    let y := combineRows s.Q.length (R.map (rowVector s.Q)) cs
    have hRlen : ∀ v ∈ R.map (rowVector s.Q), v.length = s.Q.length :=
      rowVectors_length s.Q R
    have hRlen' : ∀ v ∈ R.map (rowVector s.Q), v.length = Q1.length + Q2.length + 1 := by
      intro v hv; rw [hRlen v hv, P.Q_length]
    have hy_span : inSpanRows s.Q (sectorRows s σ) y :=
      spanLE_of_sublist s.Q (P.sectorRows_sublist σ) y ⟨cs, hcs, rfl⟩
    have hylen : y.length = s.Q.length := combineRows_length _ _ _ hRlen
    have hy_drop : dropAt Q1.length y = dropAt Q1.length u := by
      show dropAt Q1.length (combineRows s.Q.length (R.map (rowVector s.Q)) cs) = _
      rw [P.Q_length, combineRows_dropAt Q1.length (Q1.length + Q2.length)
        (Nat.le_add_right _ _) _ _ hRlen', ← hcomb]
      have hmap : (R.map (rowVector s.Q)).map (dropAt Q1.length) =
          R.map (rowVector (punctureState s q).Q) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro w _
        exact (P.rowVector_puncture w).symm
      rw [hmap, P.puncture_Q, List.length_append]
    have hy_entry : entryAt Q1.length y = false := by
      apply entryAt_combineRows_false _ _ _ _ hRlen
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      rw [P.entryAt_rowVector]
      exact (P.mem_sectorRows hw).2
    have hylt : Q1.length < y.length := by rw [hylen, P.Q_length]; omega
    cases hue : entryAt Q1.length u with
    | false =>
        -- `u` agrees with `y` everywhere, so it lies in the parent span
        apply hspan
        have hu' := insertAt_entryAt_dropAt Q1.length u hlt
        have hy' := insertAt_entryAt_dropAt Q1.length y hylt
        rw [hue] at hu'
        rw [hy_entry, hy_drop, hu'] at hy'
        rw [hy']
        exact hy_span
    | true =>
        -- `e = u + y` is the unit vector at `q`, a parent logical of weight one
        let e := xorVec u y
        have hely : u.length = y.length := by rw [hlen, hylen]
        have hedrop : dropAt Q1.length e = List.replicate (Q1.length + Q2.length) false := by
          show dropAt Q1.length (xorVec u y) = _
          rw [dropAt_xorVec, hy_drop]
          have hdl : (dropAt Q1.length u).length = Q1.length + Q2.length := by
            rw [length_dropAt _ _ hlt, hlen, P.Q_length]; omega
          rw [← hdl]
          exact xorVec_self_replicate _
        have heentry : entryAt Q1.length e = true := by
          show entryAt Q1.length (xorVec u y) = true
          rw [entryAt_xorVec _ _ _ hely, hue, hy_entry]
          rfl
        have helen : e.length = s.Q.length := by
          show (xorVec u y).length = _
          rw [xorVec_length _ _ hely, hlen]
        have helt : Q1.length < e.length := by rw [helen, P.Q_length]; omega
        have hew : weight e = 1 := by
          have h := weight_insertAt Q1.length (entryAt Q1.length e) (dropAt Q1.length e)
            (by rw [length_dropAt _ _ helt, helen, P.Q_length]; omega)
          rw [insertAt_entryAt_dropAt _ _ helt, hedrop, heentry] at h
          rw [h, weight_replicate_false]
          rfl
        have helog : e ∈ logicalVectors s σ := by
          refine (mem_logicalVectors_iff _ _ _).mpr ⟨helen, (isLogicalBool_iff_prop _ _ _).mpr ⟨?_, ?_⟩⟩
          · intro w hw
            obtain ⟨hwr, hwσ⟩ := (mem_sectorRows_iff s _ w).mp hw
            have hwlen : (rowVector s.Q w).length = s.Q.length := rowVector_length _ _
            show dotPar (xorVec u y) (rowVector s.Q w) % 2 = 0
            rw [dotPar_comm, dotPar_xorVec _ _ _ hely, dotPar_comm (rowVector s.Q w) u,
              dotPar_comm (rowVector s.Q w) y]
            have hu0 := horth w hw
            have hy0 : dotPar (rowVector s.Q w) y % 2 = 0 := by
              apply dotPar_even_of_inSpanRows s.Q (sectorRows s σ) _ y hy_span
              intro r hr
              obtain ⟨hrr, hrσ⟩ := (mem_sectorRows_iff s _ r).mp hr
              apply dotPar_rowVector_even_of_wf P.wf hwr hrr
              rw [hrσ, hwσ, oppositeSector_involutive]
            rw [dotPar_comm] at hy0
            omega
          · intro he_span
            apply hspan
            have hxx : xorVec e y = u := by
              show xorVec (xorVec u y) y = u
              exact xorVec_xorVec_cancel u y hely
            rw [← hxx]
            exact inSpanRows_xor s.Q _ he_span hy_span
        have := hno1 e helog
        omega

end PunctureCtx

/-- §4.63, Lemma 11: a sector distance of at least two does not rise under a
    puncture. -/
theorem exactDistance?_puncture_le {q : Nat} {s s' : CodeState} (hwf : EncodingWellFormed s)
    (h : Eval (Command.puncture q) s s') (σ : Sector)
    (h2 : leOpt (some 2) (exactDistance? σ s)) :
    leOpt (exactDistance? σ s') (exactDistance? σ s) := by
  have hpre : q ∈ s.Q ∧ s' = punctureState s q := by
    cases h with
    | puncture hq hs' => exact ⟨hq, hs'⟩
  obtain ⟨hq, hs'⟩ := hpre
  subst hs'
  obtain ⟨Q1, Q2, heq, h1, h2'⟩ := split_of_mem_nodup hq hwf.1
  have P : PunctureCtx s q Q1 Q2 := ⟨hwf, heq, h1, h2'⟩
  have hno1 : ∀ e ∈ logicalVectors s σ, 2 ≤ weight e := by
    intro e he
    obtain ⟨m, hm, hle⟩ := exactDistance?_le_of_mem he
    rw [hm] at h2
    exact Nat.le_trans h2 hle
  apply leOpt_exactDistance?_of_map
  intro u hu
  exact ⟨dropAt Q1.length u, P.logical_dropAt hno1 hu, weight_dropAt_le _ _⟩

/-- The T2 cap of a sector: the parent's upper endpoint when the carried
    lower endpoint is at least two, and `+∞` otherwise. -/
def punctureCap (I : Interval) : Option Nat :=
  match I.lower with
  | some l => if 2 ≤ l then I.upper else none
  | none => none

theorem punctureCap_sound {q : Nat} {s s' : CodeState} (hwf : EncodingWellFormed s)
    (h : Eval (Command.puncture q) s s') (σ : Sector) {I : Interval}
    (hI : I.contains (exactDistOpt σ s)) :
    leOpt (exactDistOpt σ s') (punctureCap I) := by
  unfold punctureCap
  cases hl : I.lower with
  | none => exact leOpt_none _
  | some l =>
      by_cases h2 : 2 ≤ l
      · show leOpt _ (if 2 ≤ l then I.upper else none)
        rw [ite_eq_left h2]
        have hlow := hI.1
        rw [hl] at hlow
        have h2' : leOpt (some 2) (exactDistance? σ s) := by
          rw [← exactDistOpt_eq_exactDistance?]
          exact leOpt_trans (show leOpt (some 2) (some l) from h2) hlow
        have := exactDistance?_puncture_le hwf h σ h2'
        rw [← exactDistOpt_eq_exactDistance?, ← exactDistOpt_eq_exactDistance?] at this
        exact leOpt_trans this hI.2
      · show leOpt _ (if 2 ≤ l then I.upper else none)
        rw [ite_eq_right h2]
        exact leOpt_none _

/-- One sector of the puncture cell with T2: both minima give the point;
    otherwise the §2a/§2b interval with its upper endpoint capped by
    `punctureCap` (with neither minimum, the unpriced `[0, cap]`). -/
def holeSectorCapped (I : Interval) (avoid hole : Option (Option Nat)) : Interval :=
  match avoid, hole with
  | some a, some h => Interval.mk (minOpt a h) (minOpt a h)
  | _, _ =>
      let J := holeSector I avoid hole
      Interval.mk J.lower (minOpt J.upper (punctureCap I))

/-- T2 (§2b `E-PUNCTURE`, admitted 2026-12-11), with the hole-price cell of
    §2a: each sector by `holeSectorCapped`, the full distance the minimum of
    the two. With `P = {}` it is the unpriced cell. -/
def punctureCapLedger (P : PunctureHoleHyp) (L : DistanceLedger) : DistanceLedger :=
  { full := minInterval (holeSectorCapped L.x P.avoidX P.holeX)
      (holeSectorCapped L.z P.avoidZ P.holeZ)
  , x := holeSectorCapped L.x P.avoidX P.holeX
  , z := holeSectorCapped L.z P.avoidZ P.holeZ }

theorem holeSectorCapped_sound {I : Interval} {d d' : Option Nat}
    {avoid hole : Option (Option Nat)} (hI : I.contains d)
    (hrel : avoid ≠ none ∨ hole ≠ none → HoleRelation d d' avoid hole)
    (hcap : leOpt d' (punctureCap I)) :
    (holeSectorCapped I avoid hole).contains d' := by
  cases avoid with
  | none =>
      cases hole with
      | none => exact ⟨some_zero_leOpt _, minOpt_le_left_none hcap⟩
      | some h =>
          have hs := holeSector_sound hI (hrel (Or.inr (by simp)))
          exact ⟨hs.1, leOpt_min _ _ _ hs.2 hcap⟩
  | some a =>
      cases hole with
      | none =>
          have hs := holeSector_sound hI (hrel (Or.inl (by simp)))
          exact ⟨hs.1, leOpt_min _ _ _ hs.2 hcap⟩
      | some h => exact holeSector_sound hI (hrel (Or.inl (by simp)))

/-- T2 is sound over the exact distance: the unpriced cell (`P = {}`) needs
    nothing beyond a sound parent ledger, and a priced sector needs the
    hole-price relation of `PunctureHolePrice.lean` (§4.29). -/
theorem punctureCapLedger_sound_exact {q : Nat} {s s' : CodeState}
    (hwf : EncodingWellFormed s) (h : Eval (Command.puncture q) s s') (P : PunctureHoleHyp)
    (hX : P.avoidX ≠ none ∨ P.holeX ≠ none →
      HoleRelation (exactDist s).x (exactDist s').x P.avoidX P.holeX)
    (hZ : P.avoidZ ≠ none ∨ P.holeZ ≠ none →
      HoleRelation (exactDist s).z (exactDist s').z P.avoidZ P.holeZ)
    {L : DistanceLedger} (hL : LedgerSound (exactDist s) L) :
    LedgerSound (exactDist s') (punctureCapLedger P L) := by
  have hx := holeSectorCapped_sound hL.2.1 hX (punctureCap_sound hwf h Sector.X hL.2.1)
  have hz := holeSectorCapped_sound hL.2.2 hZ (punctureCap_sound hwf h Sector.Z hL.2.2)
  refine ⟨?_, hx, hz⟩
  rw [exactDist_full s']
  exact minInterval_contains hx hz

/-- The unpriced T2 cell refines the reset of `propagateGate6`. -/
theorem punctureCapLedger_refines_reset (L : DistanceLedger) :
    (punctureCapLedger {} L).refines resetLedger :=
  refines_resetLedger _

/-! ## T3: the sector-upper clause of the reduced-product closure -/

/-- `l > u` on `Option Nat` with `none` read as `+∞`; `false` when `u = +∞`. -/
def exceedsOpt : Option Nat → Option Nat → Bool
  | _, none => false
  | none, some _ => true
  | some a, some b => decide (b < a)

/-- T3 (`spec/JUDGMENT_LAYER.md` §8.8, admitted 2026-12-11): when
    `L_Z > U_d`, lower `U_X` to `min(U_X, U_d)`, and symmetrically. -/
def closeSectorUppers (L : DistanceLedger) : DistanceLedger :=
  { full := L.full
  , x := if exceedsOpt L.z.lower L.full.upper
      then ⟨L.x.lower, minOpt L.x.upper L.full.upper⟩ else L.x
  , z := if exceedsOpt L.x.lower L.full.upper
      then ⟨L.z.lower, minOpt L.z.upper L.full.upper⟩ else L.z }

/-- The clause's arithmetic: `min(x, z) ≤ u` and `z ≥ l > u` give `x ≤ u`. -/
theorem leOpt_of_minOpt_exceeds {x z l u : Option Nat} (hmin : leOpt (minOpt x z) u)
    (hz : leOpt l z) (hex : exceedsOpt l u = true) : leOpt x u := by
  cases x <;> cases z <;> cases l <;> cases u <;>
    simp [exceedsOpt, leOpt, minOpt] at * <;> omega

theorem minOpt_comm' (a b : Option Nat) : minOpt a b = minOpt b a := by
  cases a <;> cases b <;> simp [minOpt, Nat.min_comm]

/-- T3 is sound for any distance reading with `d = min(d_X, d_Z)`. -/
theorem closeSectorUppers_sound {δ : ExactDist} (hmin : δ.full = minOpt δ.x δ.z)
    {L : DistanceLedger} (hL : LedgerSound δ L) : LedgerSound δ (closeSectorUppers L) := by
  obtain ⟨hf, hx, hz⟩ := hL
  have hfu : leOpt (minOpt δ.x δ.z) L.full.upper := by rw [← hmin]; exact hf.2
  refine ⟨hf, ?_, ?_⟩
  · show (if exceedsOpt L.z.lower L.full.upper
        then Interval.mk L.x.lower (minOpt L.x.upper L.full.upper) else L.x).contains δ.x
    split
    · rename_i hex
      exact ⟨hx.1, leOpt_min _ _ _ hx.2 (leOpt_of_minOpt_exceeds hfu hz.1 hex)⟩
    · exact hx
  · show (if exceedsOpt L.x.lower L.full.upper
        then Interval.mk L.z.lower (minOpt L.z.upper L.full.upper) else L.z).contains δ.z
    split
    · rename_i hex
      rw [minOpt_comm'] at hfu
      exact ⟨hz.1, leOpt_min _ _ _ hz.2 (leOpt_of_minOpt_exceeds hfu hx.1 hex)⟩
    · exact hz

/-- T3 over the exact distance. -/
theorem closeSectorUppers_sound_exact (s : CodeState) {L : DistanceLedger}
    (hL : LedgerSound (exactDist s) L) : LedgerSound (exactDist s) (closeSectorUppers L) :=
  closeSectorUppers_sound (exactDist_full s) hL

/-- T3 only tightens. -/
theorem closeSectorUppers_refines (L : DistanceLedger) : (closeSectorUppers L).refines L := by
  refine ⟨Interval.refines_refl _, ?_, ?_⟩
  · show (if exceedsOpt L.z.lower L.full.upper
        then Interval.mk L.x.lower (minOpt L.x.upper L.full.upper) else L.x).refines L.x
    split
    · exact ⟨leOpt_refl _, minOpt_le_left _ _⟩
    · exact Interval.refines_refl _
  · show (if exceedsOpt L.x.lower L.full.upper
        then Interval.mk L.z.lower (minOpt L.z.upper L.full.upper) else L.z).refines L.z
    split
    · exact ⟨leOpt_refl _, minOpt_le_left _ _⟩
    · exact Interval.refines_refl _

end CodeCalculus
