import CodeCalculus.Gate6Exact
import CodeCalculus.Refinement
import CodeCalculus.EvalWellFormedness

namespace CodeCalculus

/-!
# Priced-interval soundness for the exact distance (`OBL-PRICED-INTERVAL-SOUNDNESS`)

`priced_interval_soundness` (`PricedInterval.lean`) is stated over an
uninterpreted distance reading, with the §4.13 relations as hypotheses, and
the priced cells read their prices through `HypTrue`. This module
instantiates the statement with the exact sector distance, discharges
the priced deletion cell from a definition of its price, and brings witness
tightening and the §2b verdicts into the Lean slice.

* `priced_interval_soundness_exact`: `priced_interval_soundness` for the exact
  distance. Every distance relation is a theorem (`exactDist_delete`,
  `exactDist_add`, `exactDist_graft_relations`, `exactDist_k0`), so the only
  hypothesis left is `HypTrue`, the truth of the supplied prices. The Gate 6
  instance is `gate6_interval_soundness_exact` (`Gate6Exact.lean`).
* `exactDistance?_of_logical_subset`: when every `σ`-logical of `s` is a
  `σ`-logical of `t` on a namespace of the same length, the exact distance of
  `t` is the minimum of that of `s` and of the lightest `σ`-logical of `t`
  that is not one of `s` (`newLogicals`).
* `hypTrue_delete_exact`: for `C-DELETE-CHECK`, a price that is the pair of
  those minima, in the deleted sector and in the opposite one
  (`DeletionPriceTrue`), makes `HypTrue` a theorem. `priced_delete_sound_exact`
  is then the priced deletion cell with no hypothesis beyond the price
  definition.
* `GraftCtx.exactDistance?_opp_eq`: for `E-GRAFT` at `q` in sector `τ`, the
  opposite sector's exact distance of the child is the minimum of the
  parent's and the exposure price `w_expose`, the least weight of a parent
  opposite-sector logical with a one at `q`, less one (`GraftExposeTrue`).
  The upper half drops `q` from a parent logical (`GraftCtx.logical_drop`).
  The lower half lifts a child logical by inserting at `q` the parity of its
  overlap with the first chain row (`GraftCtx.logical_lift`): the lift is
  orthogonal to that row and to the child's `τ`-rows, whose span contains
  every parent `τ`-row (`GraftCtx.spanLE_chain`). `hypTrue_graft_exact` and
  `priced_graft_sound_exact` are the priced graft cell.
* `tightenWitness_sound`: lowering an upper endpoint to the weight of a
  vector that is a logical of the state keeps the ledger sound, and
  `witness_ge_lower` says such a weight is never below a sound lower
  endpoint, which is the consumer's refusal of a witness below a carried
  bound.
* `ledgerVerdict_certify_sound`, `ledgerVerdict_prune_sound`: the §2b
  verdicts on the full-distance interval are sound. `verdict_after_step_exact`
  combines them with the Gate 6 transport.

The priced inputs stay inputs. `DeletionPriceTrue` says what a true price
is; nothing here computes one, and the consumer does not check one. The
Lean price ranges over the logicals of the child that are not logicals of
the parent. On a well-formed parent that set is the one both minima of
`spec/JUDGMENT_LAYER.md` §2c range over: a promoted `τ`-stabilizer commutes
with the opposite sector by I1, and a newly exposed opposite-sector
normalizer element lies outside the opposite span because that span commutes
with every parent `τ`-row. That identification is argued here, by hand, and
not proved in Lean. `GraftExposeTrue` is stated in the terms of §2c directly.

Not covered: the two `E-PEEL` prices stay hypotheses (`HypTrue`) of the
Gate 6 transport. Strict improvement for `C-ADD-CHECK` has no Lean cell. A
witness in the consumer is a support; here it is a vector over the
namespace.
-/

/-! ## `minOpt` algebra -/

theorem minOpt_assoc (a b c : Option Nat) :
    minOpt (minOpt a b) c = minOpt a (minOpt b c) := by
  cases a <;> cases b <;> cases c <;> simp [minOpt, Nat.min_assoc]

theorem minOpt_none_left (a : Option Nat) : minOpt none a = a := by
  cases a <;> rfl

theorem minOpt_none_right (a : Option Nat) : minOpt a none = a := by
  cases a <;> rfl

theorem minOpt_four (a b : Option Nat) (p q : Nat) :
    minOpt (minOpt a (some p)) (minOpt b (some q)) = minOpt (minOpt a b) (some (min p q)) := by
  cases a <;> cases b <;> simp [minOpt] <;> omega

/-! ## Minimum weight over a filtered list -/

theorem minWeight?_cons_eq (v : List Bool) (vs : List (List Bool)) :
    minWeight? (v :: vs) = minOpt (some (weight v)) (minWeight? vs) := by
  rw [minWeight?_cons]
  cases minWeight? vs <;> rfl

/-- Splitting a filter into an inner filter and the rest: when `p` implies
    `q` on the list, the minimum over `q` is the minimum over `p` met with the
    minimum over `q` and not `p`. -/
theorem minWeight?_filter_split (p q : List Bool → Bool) :
    ∀ l : List (List Bool), (∀ v ∈ l, p v = true → q v = true) →
      minWeight? (l.filter q) =
        minOpt (minWeight? (l.filter p)) (minWeight? (l.filter (fun v => q v && !p v))) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons v l ih =>
      intro hpq
      have ih' := ih (fun w hw => hpq w (List.mem_cons_of_mem _ hw))
      cases hp : p v <;> cases hq : q v
      · simp only [List.filter_cons, hp, hq, Bool.false_and, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte]
        exact ih'
      · simp only [List.filter_cons, hp, hq, Bool.not_false, Bool.and_self,
          ↓reduceIte, Bool.false_eq_true]
        rw [minWeight?_cons_eq, minWeight?_cons_eq, ih', ← minOpt_assoc, ← minOpt_assoc,
          minOpt_comm (some (weight v))]
      · exact absurd (hpq v (List.Mem.head _) hp) (by rw [hq]; decide)
      · simp only [List.filter_cons, hp, hq, Bool.not_true, Bool.and_false,
          ↓reduceIte, Bool.false_eq_true]
        rw [minWeight?_cons_eq, minWeight?_cons_eq, ih', minOpt_assoc]

/-! ## Distances under an inclusion of logicals -/

/-- The `σ`-logicals of `t` that are not `σ`-logicals of `s`, over `t`'s
    namespace length. -/
def newLogicals (s t : CodeState) (σ : Sector) : List (List Bool) :=
  (allBoolLists t.Q.length).filter (fun v => isLogicalBool t σ v && !isLogicalBool s σ v)

/-- When every `σ`-logical of `s` is a `σ`-logical of `t`, the exact
    distance of `t` is the minimum of that of `s` and of the lightest new
    logical. -/
theorem exactDistance?_of_logical_subset {s t : CodeState} {σ : Sector}
    (hQ : t.Q.length = s.Q.length)
    (hsub : ∀ v, v.length = s.Q.length → isLogicalBool s σ v = true →
      isLogicalBool t σ v = true) :
    exactDistance? σ t = minOpt (exactDistance? σ s) (minWeight? (newLogicals s t σ)) := by
  unfold exactDistance? logicalVectors newLogicals
  rw [hQ]
  refine minWeight?_filter_split (isLogicalBool s σ) (isLogicalBool t σ) _ ?_
  intro v hv hp
  exact hsub v ((exact_mem_allBoolLists _ _).mp hv) hp

/-! ## The priced deletion cell -/

/-- Every logical of the parent is a logical of the child of a deletion. -/
theorem isLogical_of_delete {r : Nat} {s s' : CodeState} (h : Eval (Command.delete r) s s')
    (σ : Sector) (v : List Bool) (hv : isLogicalBool s σ v = true) :
    isLogicalBool s' σ v = true := by
  rw [eval_delete_eq h]
  have hsub : (deleteState s r).rows.Sublist s.rows := List.filter_sublist
  exact isLogical_mono s (deleteState s r) σ rfl
    (spanLE_of_sublist _ (hsub.filter _)) (spanLE_of_sublist _ (hsub.filter _)) v hv

theorem delete_Q_length {r : Nat} {s s' : CodeState} (h : Eval (Command.delete r) s s') :
    s'.Q.length = s.Q.length := by
  rw [eval_delete_eq h]
  rfl

/-- The exact distance after a deletion, in each sector. -/
theorem exactDistOpt_delete {r : Nat} {s s' : CodeState} (h : Eval (Command.delete r) s s')
    (σ : Sector) :
    exactDistOpt σ s' = minOpt (exactDistOpt σ s) (minWeight? (newLogicals s s' σ)) := by
  rw [exactDistOpt_eq_exactDistance?, exactDistOpt_eq_exactDistance?]
  exact exactDistance?_of_logical_subset (delete_Q_length h)
    (fun v _ hv => isLogical_of_delete h σ v hv)

/-- A true deletion price: `wd` is the least weight of a new logical in the
    deleted row's sector, and `we` the least weight of a new logical in the
    opposite sector. -/
def DeletionPriceTrue (s s' : CodeState) (r wd we : Nat) : Prop :=
  match rowById s r with
  | some row =>
      minWeight? (newLogicals s s' row.sector) = some wd ∧
        minWeight? (newLogicals s s' (oppositeSector row.sector)) = some we
  | none => False

/-- A true deletion price makes the priced cell's relations theorems. -/
theorem hypTrue_delete_exact {r wd we : Nat} {s s' : CodeState}
    (h : Eval (Command.delete r) s s') (hp : DeletionPriceTrue s s' r wd we) :
    HypTrue exactDist { deletionPrice := some (wd, we) } (Command.delete r) s s' := by
  intro wd' we' heq
  have hinj : (wd, we) = (wd', we') := Option.some.inj heq
  cases hinj
  unfold DeletionPriceTrue at hp
  cases hrow : rowById s r with
  | none => rw [hrow] at hp; exact False.elim hp
  | some row =>
      rw [hrow] at hp
      obtain ⟨hd, he⟩ := hp
      have hX := exactDistOpt_delete h Sector.X
      have hZ := exactDistOpt_delete h Sector.Z
      cases hsec : row.sector with
      | X =>
          rw [hsec] at hd he
          change minWeight? (newLogicals s s' Sector.Z) = some we at he
          rw [hd] at hX
          rw [he] at hZ
          refine ⟨?_, ?_⟩
          · show minOpt (exactDistOpt Sector.X s') (exactDistOpt Sector.Z s') =
              minOpt (minOpt (exactDistOpt Sector.X s) (exactDistOpt Sector.Z s)) (some (min wd we))
            rw [hX, hZ, minOpt_four]
          · dsimp only
            rw [ite_eq_left hsec]
            exact ⟨hX, hZ⟩
      | Z =>
          rw [hsec] at hd he
          change minWeight? (newLogicals s s' Sector.X) = some we at he
          rw [hd] at hZ
          rw [he] at hX
          refine ⟨?_, ?_⟩
          · show minOpt (exactDistOpt Sector.X s') (exactDistOpt Sector.Z s') =
              minOpt (minOpt (exactDistOpt Sector.X s) (exactDistOpt Sector.Z s)) (some (min wd we))
            rw [hX, hZ, minOpt_four, Nat.min_comm]
          · have hne : ¬ (row.sector = Sector.X) := by rw [hsec]; decide
            dsimp only
            rw [ite_eq_right hne]
            exact ⟨hZ, hX⟩

/-! ## The `E-GRAFT` exposure price -/

/-- The entry of a vector over `Q` at the label `q`, `false` when `q` is not
    in `Q`. -/
def entryOf : List Nat → Nat → List Bool → Bool
  | [], _, _ => false
  | _ :: _, _, [] => false
  | a :: Q, q, b :: z => if a = q then b else entryOf Q q z

theorem entryOf_mid : ∀ (Q1 : List Nat) (q : Nat) (Q2 : List Nat) (z : List Bool),
    q ∉ Q1 → Q1.length < z.length → entryOf (Q1 ++ q :: Q2) q z = entryAt Q1.length z
  | [], q, Q2, [], _, h => absurd h (by rw [List.length_nil]; exact Nat.lt_irrefl _)
  | [], q, Q2, b :: z, _, _ => by
      show (if q = q then b else entryOf Q2 q z) = b
      rw [ite_eq_left rfl]
  | a :: Q1, q, Q2, [], _, h => absurd h (by rw [List.length_nil]; exact Nat.not_lt_zero _)
  | a :: Q1, q, Q2, b :: z, hq, h => by
      have haq : ¬ (a = q) := fun hh => hq (hh ▸ List.Mem.head _)
      show (if a = q then b else entryOf (Q1 ++ q :: Q2) q z) = entryAt Q1.length z
      rw [ite_eq_right haq]
      rw [List.length_cons, List.length_cons] at h
      exact entryOf_mid Q1 q Q2 z (fun hh => hq (List.mem_cons_of_mem _ hh)) (by omega)

/-- The parent `σ`-logicals with a one at the grafted qubit. -/
def exposedLogicals (s : CodeState) (q : Nat) (σ : Sector) : List (List Bool) :=
  (logicalVectors s σ).filter (fun z => entryOf s.Q q z)

/-- A true exposure price `p` for a graft at `q` in sector `τ`: the lightest
    parent logical of the opposite sector with a one at `q` has weight
    `p + 1`, so `p` is the `w_expose` of `spec/JUDGMENT_LAYER.md` §2c. -/
def GraftExposeTrue (s : CodeState) (q : Nat) (τ : Sector) (p : Nat) : Prop :=
  minWeight? (exposedLogicals s q (oppositeSector τ)) = some (p + 1)

theorem minWeight?_le_of_mem : ∀ {vs : List (List Bool)} {v : List Bool} {a : Nat},
    v ∈ vs → minWeight? vs = some a → a ≤ weight v
  | [], _, _, hv, _ => nomatch hv
  | w :: ws, v, a, hv, h => by
      rw [minWeight?_cons] at h
      cases hm : minWeight? ws with
      | none =>
          rw [hm] at h
          have ha : weight w = a := Option.some.inj h
          rcases List.mem_cons.mp hv with hv | hv
          · rw [hv, ha]; exact Nat.le_refl _
          · exact absurd ((minWeight?_eq_none_iff ws).mp hm ▸ hv) (by simp)
      | some m =>
          rw [hm] at h
          have ha : min (weight w) m = a := Option.some.inj h
          rcases List.mem_cons.mp hv with hv | hv
          · rw [hv, ← ha]; exact Nat.min_le_left _ _
          · have := minWeight?_le_of_mem hv hm
            rw [← ha]
            exact Nat.le_trans (Nat.min_le_right _ _) this

namespace GraftCtx

variable {s : CodeState} {q : Nat} {τ : Sector} {ids Q1 Q2 : List Nat}

/-- Span membership restricts through the graft. -/
theorem inSpanRows_dropAt (G : GraftCtx s q τ ids Q1 Q2) (rows : List Row) {z : List Bool}
    (hz : inSpanRows s.Q rows z) :
    inSpanRows (graftState s q τ ids).Q (rows.map (graftShorten q τ)) (dropAt Q1.length z) := by
  obtain ⟨cs, hcs, hcomb⟩ := hz
  refine ⟨cs, by rw [hcs, List.length_map], ?_⟩
  have hvec : (rows.map (graftShorten q τ)).map (rowVector (graftState s q τ ids).Q) =
      (rows.map (rowVector s.Q)).map (dropAt Q1.length) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro w _
    show rowVector (graftState s q τ ids).Q (graftShorten q τ w) =
      dropAt Q1.length (rowVector s.Q w)
    rw [G.graft_Q, rowVector_graftShorten _ _ _ _ G.qnot, G.heq]
    exact rowVector_dropAt Q1 Q2 q w
  rw [hvec, G.graft_Q, List.length_append]
  have hmlen : ∀ u ∈ rows.map (rowVector s.Q), u.length = Q1.length + Q2.length + 1 := by
    intro u hu
    rw [← G.Q_length]
    exact rowVectors_length _ _ u hu
  rw [← combineRows_dropAt Q1.length (Q1.length + Q2.length) (Nat.le_add_right _ _) _ _ hmlen,
    ← G.Q_length, hcomb]

/-- The lift of a child logical of the opposite sector: inserting at `q` the
    parity of its overlap with the first chain row gives a parent logical. -/
theorem logical_lift (G : GraftCtx s q τ ids Q1 Q2) {r1 : Row} {rest : List Row}
    (hchain : graftChain s ids = r1 :: rest) {v' : List Bool}
    (hv' : v' ∈ logicalVectors (graftState s q τ ids) (oppositeSector τ)) :
    ∃ b, insertAt Q1.length b v' ∈ logicalVectors s (oppositeSector τ) := by
  obtain ⟨hlen', hlog'⟩ := (mem_logicalVectors_iff _ _ _).mp hv'
  obtain ⟨horth', hspan'⟩ := (isLogicalBool_iff_prop _ _ _).mp hlog'
  rw [oppositeSector_involutive] at horth'
  rw [G.graft_Q, List.length_append] at hlen'
  have hi : Q1.length ≤ v'.length := by rw [hlen']; exact Nat.le_add_right _ _
  have hlt : ∀ w : Row, Q1.length < (rowVector s.Q w).length := by
    intro w
    rw [rowVector_length, G.Q_length]
    omega
  have hr1 : r1 ∈ graftChain s ids := by rw [hchain]; exact List.Mem.head _
  have he1 : entryAt Q1.length (rowVector s.Q r1) = true := by
    rw [G.heq, entryAt_rowVector_mid]
    exact (G.chain_mem hr1).2.2
  let c := dotPar v' (dropAt Q1.length (rowVector s.Q r1))
  let b : Bool := c % 2 == 1
  refine ⟨b, (mem_logicalVectors_iff _ _ _).mpr ⟨?_, ?_⟩⟩
  · rw [length_insertAt _ _ _ hi, hlen', G.Q_length]
  · rw [isLogicalBool_iff_prop, oppositeSector_involutive]
    refine ⟨?_, ?_⟩
    · -- orthogonal to the first chain row and to the output's `τ`-rows, so
      -- to their span, which contains every input `τ`-row
      have hgen : ∀ g ∈ r1 :: (graftUntouched s q τ ++ graftMintedRows s q τ ids),
          dotPar (insertAt Q1.length b v') (rowVector s.Q g) % 2 = 0 := by
        intro g hg
        rw [dotPar_insertAt _ _ _ _ hi (hlt g)]
        rcases List.mem_cons.mp hg with hg | hg
        · rw [hg, he1, Bool.and_true]
          rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
          · have hb : b = false := by
              show (c % 2 == 1) = false
              rw [h0]; rfl
            rw [hb]
            show (0 + c) % 2 = 0
            omega
          · have hb : b = true := by
              show (c % 2 == 1) = true
              rw [h1]; rfl
            rw [hb]
            show (1 + c) % 2 = 0
            omega
        · have hfree : entryAt Q1.length (rowVector s.Q g) = false := by
            rw [G.heq, entryAt_rowVector_mid]
            exact G.same_q hg
          rw [hfree, Bool.and_false]
          show (0 + dotPar v' (dropAt Q1.length (rowVector s.Q g))) % 2 = 0
          rw [Nat.zero_add]
          have hmem : g ∈ sectorRows (graftState s q τ ids) τ := by
            rw [G.sectorRows_same]; exact hg
          have h0 := horth' g hmem
          rw [G.graft_Q, rowVector_dropAt Q1 Q2 q g, ← G.heq] at h0
          exact h0
      intro w hw
      exact dotPar_even_of_inSpanRows s.Q _ _ _ (G.spanLE_chain hchain _
        (inSpanRows_of_mem s.Q hw)) hgen
    · intro hin
      have hchild := G.inSpanRows_dropAt _ hin
      rw [dropAt_insertAt _ _ _ hi, ← G.sectorRows_opp] at hchild
      exact hspan' hchild

/-- Dropping the grafted qubit from a parent logical with a one there loses
    exactly one unit of weight. -/
theorem weight_dropAt_of_entry {i : Nat} {z : List Bool} (hlt : i < z.length)
    (he : entryAt i z = true) : weight (dropAt i z) + 1 = weight z := by
  have hz := insertAt_entryAt_dropAt i z hlt
  have hle : i ≤ (dropAt i z).length := by rw [length_dropAt _ _ hlt]; omega
  have hw := weight_insertAt i (entryAt i z) (dropAt i z) hle
  rw [hz, he] at hw
  rw [hw]
  rfl

/-- §4.13 with the exposure price: the opposite sector's exact distance after
    the graft is the minimum of the parent's and `w_expose`. -/
theorem exactDistance?_opp_eq (G : GraftCtx s q τ ids Q1 Q2) {p : Nat}
    (hp : GraftExposeTrue s q τ p) :
    exactDistance? (oppositeSector τ) (graftState s q τ ids) =
      minOpt (exactDistance? (oppositeSector τ) s) (some p) := by
  obtain ⟨r1, rest, hchain⟩ : ∃ r1 rest, graftChain s ids = r1 :: rest := by
    cases h : graftChain s ids with
    | nil => exact absurd h G.chain_ne_nil
    | cons r1 rest => exact ⟨r1, rest, rfl⟩
  have hidx : ∀ z ∈ logicalVectors s (oppositeSector τ),
      entryOf s.Q q z = entryAt Q1.length z := by
    intro z hz
    have hl := ((mem_logicalVectors_iff _ _ _).mp hz).1
    rw [G.heq]
    exact entryOf_mid Q1 q Q2 z G.h1 (by rw [hl, G.Q_length]; omega)
  apply leOpt_antisymm
  · -- the child distance is at most both
    apply leOpt_min
    · apply leOpt_exactDistance?_of_map
      intro u hu
      exact ⟨dropAt Q1.length u, G.logical_drop hu, weight_dropAt_le _ _⟩
    · obtain ⟨z, hz, hwz⟩ := minWeight?_attained _ _ hp
      have hz' := (List.mem_filter.mp hz)
      have hzl := ((mem_logicalVectors_iff _ _ _).mp hz'.1).1
      have hlt : Q1.length < z.length := by rw [hzl, G.Q_length]; omega
      have he : entryAt Q1.length z = true := by rw [← hidx z hz'.1]; exact hz'.2
      obtain ⟨m, hm, hle⟩ := exactDistance?_le_of_mem (G.logical_drop hz'.1)
      rw [hm]
      have hw := weight_dropAt_of_entry hlt he
      show m ≤ p
      omega
  · -- the child distance is at least the minimum, by the lift
    cases hc : exactDistance? (oppositeSector τ) (graftState s q τ ids) with
    | none => exact leOpt_none _
    | some m =>
        obtain ⟨v', hv', hwv'⟩ := minWeight?_attained _ _ hc
        obtain ⟨b, hz⟩ := G.logical_lift hchain hv'
        have hlen' := ((mem_logicalVectors_iff _ _ _).mp hv').1
        rw [G.graft_Q, List.length_append] at hlen'
        have hi : Q1.length ≤ v'.length := by rw [hlen']; exact Nat.le_add_right _ _
        have hw := weight_insertAt Q1.length b v' hi
        cases b with
        | false =>
            obtain ⟨m0, hm0, hle0⟩ := exactDistance?_le_of_mem hz
            rw [hm0]
            show min m0 p ≤ m
            rw [hw] at hle0
            have : m0 ≤ m := by rw [← hwv']; simpa using hle0
            omega
        | true =>
            have hex : insertAt Q1.length true v' ∈ exposedLogicals s q (oppositeSector τ) := by
              refine List.mem_filter.mpr ⟨hz, ?_⟩
              rw [hidx _ hz, entryAt_insertAt _ _ _ hi]
            have hle := minWeight?_le_of_mem hex hp
            rw [hw] at hle
            cases hpar : exactDistance? (oppositeSector τ) s with
            | none =>
                show p ≤ m
                rw [← hwv']
                simp at hle
                omega
            | some d =>
                show min d p ≤ m
                rw [← hwv']
                simp at hle
                omega

end GraftCtx

/-- A true exposure price makes the priced graft cell's relation a theorem. -/
theorem hypTrue_graft_exact {q p : Nat} {τ : Sector} {ids : List Nat} {s s' : CodeState}
    (hwf : EncodingWellFormed s) (h : Eval (Command.graft q τ ids) s s')
    (hp : GraftExposeTrue s q τ p) :
    HypTrue exactDist { graftPrice := some p } (Command.graft q τ ids) s s' := by
  intro p' heq
  have hpp : p = p' := Option.some.inj heq
  subst hpp
  have hpre : q ∈ s.Q ∧ touchingRows s τ q ≠ [] ∧
      ids.length = (touchingRows s τ q).length ∧ ids.Nodup ∧
      (∀ id ∈ ids, id ∈ (touchingRows s τ q).map Row.id) ∧ s' = graftState s q τ ids := by
    cases h with
    | graft hq _ htouch hlen hnodup hids _ _ hs' _ => exact ⟨hq, htouch, hlen, hnodup, hids, hs'⟩
  obtain ⟨hq, htouch, hlen, hnodup, hids, hs'⟩ := hpre
  subst hs'
  obtain ⟨Q1, Q2, heq, h1, h2⟩ := split_of_mem_nodup hq hwf.1
  have G : GraftCtx s q τ ids Q1 Q2 := ⟨hwf, htouch, hlen, hnodup, hids, heq, h1, h2⟩
  have hopp := G.exactDistance?_opp_eq hp
  rw [← exactDistOpt_eq_exactDistance?, ← exactDistOpt_eq_exactDistance?] at hopp
  cases τ with
  | X =>
      rw [ite_eq_left rfl]
      exact hopp
  | Z =>
      have hne : ¬ (Sector.Z = Sector.X) := by decide
      rw [ite_eq_right hne]
      exact hopp


/-! ## The kernel transport for the exact distance -/

/-- `priced_interval_soundness` for the exact distance: every distance
    relation is a theorem, and the truth of the supplied prices (`HypTrue`)
    is the only hypothesis left. -/
theorem priced_interval_soundness_exact (H : Hyp) :
    ∀ (L : DistanceLedger) (s s' : CodeState) (m : Command),
      EncodingWellFormed s → Eval m s s' → HypTrue exactDist H m s s' →
      LedgerSound (exactDist s) L → LedgerSound (exactDist s') (propagateCmdK m s s' L H) :=
  priced_interval_soundness exactDist exactDist_full exactDist_k0
    (fun _ _ _ _ h => exactDist_delete h)
    (fun _ _ _ _ _ h => exactDist_add h)
    (fun _ _ _ _ _ hwf h => exactDist_graft_relations hwf h) evalPreservesWF H

/-- The priced deletion cell for the exact distance, conditional only on the
    price being the one `DeletionPriceTrue` defines. -/
theorem priced_delete_sound_exact {r wd we : Nat} {s s' : CodeState}
    (hwf : EncodingWellFormed s) (h : Eval (Command.delete r) s s')
    (hp : DeletionPriceTrue s s' r wd we) (L : DistanceLedger)
    (hL : LedgerSound (exactDist s) L) :
    LedgerSound (exactDist s')
      (propagateCmdK (Command.delete r) s s' L { deletionPrice := some (wd, we) }) :=
  priced_interval_soundness_exact _ L s s' _ hwf h (hypTrue_delete_exact h hp) hL

/-- The priced graft cell for the exact distance, conditional only on the
    exposure price being the one `GraftExposeTrue` defines. -/
theorem priced_graft_sound_exact {q p : Nat} {τ : Sector} {ids : List Nat} {s s' : CodeState}
    (hwf : EncodingWellFormed s) (h : Eval (Command.graft q τ ids) s s')
    (hp : GraftExposeTrue s q τ p) (L : DistanceLedger) (hL : LedgerSound (exactDist s) L) :
    LedgerSound (exactDist s')
      (propagateCmdK (Command.graft q τ ids) s s' L { graftPrice := some p }) :=
  priced_interval_soundness_exact _ L s s' _ hwf h (hypTrue_graft_exact hwf h hp) hL

/-! ## Witness tightening -/

/-- Lower the upper endpoint of sector `σ`, and of the full distance, to the
    weight of `v` when `v` is a `σ`-logical of `s`; otherwise leave the
    ledger as it is. -/
def tightenWitness (s : CodeState) (σ : Sector) (v : List Bool) (L : DistanceLedger) :
    DistanceLedger :=
  if (v.length == s.Q.length && isLogicalBool s σ v) = true then
    match σ with
    | Sector.X =>
        { full := Interval.mk L.full.lower (minOpt L.full.upper (some (weight v)))
        , x := Interval.mk L.x.lower (minOpt L.x.upper (some (weight v)))
        , z := L.z }
    | Sector.Z =>
        { full := Interval.mk L.full.lower (minOpt L.full.upper (some (weight v)))
        , x := L.x
        , z := Interval.mk L.z.lower (minOpt L.z.upper (some (weight v))) }
  else L

/-- A logical's weight bounds the exact distance of its sector. -/
theorem exactDistOpt_le_weight {s : CodeState} {σ : Sector} {v : List Bool}
    (hlen : v.length = s.Q.length) (hlog : isLogicalBool s σ v = true) :
    leOpt (exactDistOpt σ s) (some (weight v)) := by
  obtain ⟨m, hm, hle⟩ := exactDistance?_le_of_mem ((mem_logicalVectors_iff s σ v).mpr ⟨hlen, hlog⟩)
  rw [exactDistOpt_eq_exactDistance?, hm]
  exact hle

/-- Witness tightening keeps a sound ledger sound. -/
theorem tightenWitness_sound (s : CodeState) (σ : Sector) (v : List Bool) (L : DistanceLedger)
    (hL : LedgerSound (exactDist s) L) : LedgerSound (exactDist s) (tightenWitness s σ v L) := by
  unfold tightenWitness
  split
  · rename_i hc
    rw [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hlen, hlog⟩ := hc
    have hw := exactDistOpt_le_weight hlen hlog
    obtain ⟨⟨hfl, hfu⟩, ⟨hxl, hxu⟩, ⟨hzl, hzu⟩⟩ := hL
    cases σ with
    | X =>
        have hfw : leOpt (exactDist s).full (some (weight v)) :=
          leOpt_trans (minOpt_le_left _ _) hw
        exact ⟨⟨hfl, leOpt_min _ _ _ hfu hfw⟩, ⟨hxl, leOpt_min _ _ _ hxu hw⟩, ⟨hzl, hzu⟩⟩
    | Z =>
        have hfw : leOpt (exactDist s).full (some (weight v)) :=
          leOpt_trans (minOpt_le_right _ _) hw
        exact ⟨⟨hfl, leOpt_min _ _ _ hfu hfw⟩, ⟨hxl, hxu⟩, ⟨hzl, leOpt_min _ _ _ hzu hw⟩⟩
  · exact hL

/-- A logical of the state is never lighter than a sound lower endpoint of
    its sector: a witness below a carried lower bound contradicts the ledger,
    which is why the consumer refuses it. -/
theorem witness_ge_lower {s : CodeState} {σ : Sector} {v : List Bool} {I : Interval}
    (hlen : v.length = s.Q.length) (hlog : isLogicalBool s σ v = true)
    (hI : I.contains (exactDistOpt σ s)) : leOpt I.lower (some (weight v)) :=
  leOpt_trans hI.1 (exactDistOpt_le_weight hlen hlog)

/-! ## The §2b verdicts -/

/-- The §2b decision rule on the full-distance interval, as
    `DistanceLedger.decide` of `machine/intervals.py` reads it: `certify`
    when the lower endpoint is `+∞` or reaches the target, `prune` when the
    upper endpoint is finite and below the target, and `re-measure`
    otherwise. -/
def ledgerVerdict (I : Interval) (t : Nat) : Verdict :=
  match I.lower with
  | none => .certify
  | some l =>
      if t ≤ l then .certify
      else match I.upper with
        | some u => if u < t then .prune else .remeasure
        | none => .remeasure

/-- `certify` is sound: the distance reaches the target (`none` is `+∞`). -/
theorem ledgerVerdict_certify_sound {I : Interval} {t : Nat} {d : Option Nat}
    (hI : I.contains d) (h : ledgerVerdict I t = .certify) : leOpt (some t) d := by
  obtain ⟨hlo, _⟩ := hI
  cases hl : I.lower with
  | none =>
      rw [hl] at hlo
      cases d with
      | none => trivial
      | some _ => exact False.elim hlo
  | some l =>
      rw [hl] at hlo
      simp only [ledgerVerdict, hl] at h
      by_cases ht : t ≤ l
      · cases d with
        | none => trivial
        | some e =>
            have hle : l ≤ e := hlo
            show t ≤ e
            omega
      · rw [ite_eq_right ht] at h
        cases hu : I.upper with
        | none => simp only [hu] at h; exact Verdict.noConfusion h
        | some u =>
            simp only [hu] at h
            by_cases hut : u < t
            · rw [ite_eq_left hut] at h; exact Verdict.noConfusion h
            · rw [ite_eq_right hut] at h; exact Verdict.noConfusion h

/-- `prune` is sound: the distance is finite and below the target. -/
theorem ledgerVerdict_prune_sound {I : Interval} {t : Nat} {d : Option Nat}
    (hI : I.contains d) (h : ledgerVerdict I t = .prune) : ∃ e, d = some e ∧ e < t := by
  obtain ⟨_, hup⟩ := hI
  cases hl : I.lower with
  | none => simp only [ledgerVerdict, hl] at h; exact Verdict.noConfusion h
  | some l =>
      simp only [ledgerVerdict, hl] at h
      by_cases ht : t ≤ l
      · rw [ite_eq_left ht] at h; exact Verdict.noConfusion h
      · rw [ite_eq_right ht] at h
        cases hu : I.upper with
        | none => simp only [hu] at h; exact Verdict.noConfusion h
        | some u =>
            simp only [hu] at h
            rw [hu] at hup
            by_cases hut : u < t
            · cases d with
              | none => exact False.elim hup
              | some e =>
                  have hle : e ≤ u := hup
                  exact ⟨e, rfl, by omega⟩
            · rw [ite_eq_right hut] at h; exact Verdict.noConfusion h

/-- After one step of the Gate 6 transport for the exact distance, a
    `certify` verdict means the child's distance reaches the target, and a
    `prune` verdict means it is finite and below it. The priced inputs of
    `Hyp` are the only hypotheses. -/
theorem verdict_after_step_exact (H : Hyp) {L : DistanceLedger} {s s' : CodeState}
    {m : Command} (t : Nat) (hwf : EncodingWellFormed s) (h : Eval m s s')
    (hH : HypTrue exactDist H m s s') (hL : LedgerSound (exactDist s) L) :
    (ledgerVerdict (propagateGate6K m s s' L H).full t = .certify →
        leOpt (some t) (exactDist s').full) ∧
      (ledgerVerdict (propagateGate6K m s s' L H).full t = .prune →
        ∃ e, (exactDist s').full = some e ∧ e < t) := by
  have hS := gate6_interval_soundness_exact H L s s' m hwf h hH hL
  exact ⟨fun hc => ledgerVerdict_certify_sound hS.1 hc,
    fun hp => ledgerVerdict_prune_sound hS.1 hp⟩

end CodeCalculus
