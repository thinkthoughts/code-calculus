import CodeCalculus.Relabel

/-!
# The `E-GRAFT` clause of the relabeling conjugation law

`spec/OPERATIONAL_SEMANTICS.md` §4.25 and §4.56, `OBL-PRESENTATION-CONJUGATION`.
The graft at `q` removes `q` from the namespace, so the relabeling after it is
`σ` restricted to `Q \ {q}` (`relabelRestrict σ q`). The transported command
grafts at `σ q`, with the same sector and the same identifier list.

The main step is the state identity `relabelState_graftState`: transporting
the graft's output along the restriction gives the graft of the transported
state at `σ q`. Coverage and `k` transport along any applicable relabeling
of a state whose supports lie in its namespace (`coverage_relabel_iff`,
`stateK_relabelState`), and the graft's output has that property
(`graftState_support_sub`).
-/

namespace CodeCalculus

/-! ## `k` and coverage under a relabeling -/

/-- With a namespace mapped injectively, a transported qubit sits at the
    parent's index. -/
theorem indexOfQubit_map (f : Nat → Nat) (q : Nat) :
    ∀ (Q : List Nat), (∀ x ∈ Q, f x = f q → x = q) →
      indexOfQubit (Q.map f) (f q) = indexOfQubit Q q
  | [], _ => rfl
  | x :: xs, hinj => by
      have ih := indexOfQubit_map f q xs (fun y hy => hinj y (List.mem_cons_of_mem _ hy))
      show (if f x = f q then some 0 else (indexOfQubit (xs.map f) (f q)).map (· + 1)) =
        (if x = q then some 0 else (indexOfQubit xs q).map (· + 1))
      rw [ih]
      by_cases hx : x = q
      · rw [if_pos (congrArg f hx), if_pos hx]
      · have hfx : f x ≠ f q := fun h => hx (hinj x List.mem_cons_self h)
        rw [if_neg hfx, if_neg hx]

theorem foldl_congr_mem {f g : Nat → Nat → Nat} :
    ∀ (l : List Nat) (acc : Nat), (∀ a, ∀ x ∈ l, f a x = g a x) → l.foldl f acc = l.foldl g acc
  | [], _, _ => rfl
  | x :: xs, acc, h => by
      show xs.foldl f (f acc x) = xs.foldl g (g acc x)
      rw [h acc x List.mem_cons_self]
      exact foldl_congr_mem xs _ (fun a y hy => h a y (List.mem_cons_of_mem _ hy))

/-- `relabel_contains`, read on a transported row. -/
theorem relabelRow_contains {s : CodeState} {σ : List (Nat × Nat)} (hok : relabel_ok s σ)
    {r : Row} (hr : ∀ q ∈ r.support, q ∈ s.Q) {q : Nat} (hq : q ∈ s.Q) :
    (relabelRow σ r).support.contains (relabelLabel σ q) = r.support.contains q :=
  relabel_contains hok hr hq

/-- The bitmask of a transported row over the transported namespace is the
    parent's. -/
theorem rowBitmask_relabel {s : CodeState} {σ : List (Nat × Nat)} (hok : relabel_ok s σ)
    {r : Row} (hr : ∀ q ∈ r.support, q ∈ s.Q) :
    rowBitmask (s.Q.map (relabelLabel σ)) (relabelRow σ r) = rowBitmask s.Q r := by
  rw [rowBitmask_eq_maskOfSupport, rowBitmask_eq_maskOfSupport]
  show maskOfSupport _ (sortNat (r.support.map (relabelLabel σ))) = _
  rw [maskOfSupport_perm _ (sortNat_perm _)]
  unfold maskOfSupport
  rw [List.foldl_map]
  apply foldl_congr_mem
  intro acc q hq
  unfold addSupportBit
  rw [indexOfQubit_map _ q s.Q (fun x hx h => relabelLabel_inj hok hx (hr q hq) h)]

theorem sectorRank_relabel {s : CodeState} {σ : List (Nat × Nat)} (hok : relabel_ok s σ)
    (hsub : ∀ r ∈ s.rows, ∀ q ∈ r.support, q ∈ s.Q) (sec : Sector) :
    sectorRank (s.Q.map (relabelLabel σ)) (s.rows.map (relabelRow σ)) sec =
      sectorRank s.Q s.rows sec := by
  unfold sectorRank
  rw [List.filter_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  exact rowBitmask_relabel hok (hsub r (List.mem_filter.mp hr).1)

/-- `k` is invariant under an applicable relabeling of a state whose
    supports lie in its namespace. No well-formedness is assumed. -/
theorem stateK_relabelState {s : CodeState} {σ : List (Nat × Nat)} (hok : relabel_ok s σ)
    (hsub : ∀ r ∈ s.rows, ∀ q ∈ r.support, q ∈ s.Q) :
    stateK (relabelState s σ) = stateK s := by
  show (s.Q.map (relabelLabel σ)).length -
      sectorRank (s.Q.map (relabelLabel σ)) (s.rows.map (relabelRow σ)) Sector.X -
      sectorRank (s.Q.map (relabelLabel σ)) (s.rows.map (relabelRow σ)) Sector.Z = _
  rw [List.length_map, sectorRank_relabel hok hsub, sectorRank_relabel hok hsub]
  rfl

/-- Coverage is invariant under an applicable relabeling of a state whose
    supports lie in its namespace. -/
theorem coverage_relabel_iff {s : CodeState} {σ : List (Nat × Nat)} (hok : relabel_ok s σ)
    (hsub : ∀ r ∈ s.rows, ∀ q ∈ r.support, q ∈ s.Q) :
    coverage (relabelState s σ) ↔ coverage s := by
  have hone : ∀ (sec : Sector) (q : Nat), q ∈ s.Q →
      ((∃ r ∈ (relabelState s σ).rows, r.sector = sec ∧
          r.support.contains (relabelLabel σ q)) ↔
        (∃ r ∈ s.rows, r.sector = sec ∧ r.support.contains q)) := by
    intro sec q hq
    constructor
    · rintro ⟨r', hr', hsec, hc⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      refine ⟨r, hr, hsec, ?_⟩
      have h := relabelRow_contains hok (hsub r hr) hq
      exact h ▸ hc
    · rintro ⟨r, hr, hsec, hc⟩
      refine ⟨relabelRow σ r, List.mem_map.mpr ⟨r, hr, rfl⟩, hsec, ?_⟩
      rw [relabelRow_contains hok (hsub r hr) hq]
      exact hc
  constructor
  · intro h q hq
    have h' := h (relabelLabel σ q) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    exact ⟨(hone _ q hq).mp h'.1, (hone _ q hq).mp h'.2⟩
  · intro h q' hq'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    exact ⟨(hone _ q hq).mpr (h q hq).1, (hone _ q hq).mpr (h q hq).2⟩

/-! ## The restriction of `σ` to the graft's child namespace -/

/-- `σ` with the pair at `q` removed: its sources are `Q \ {q}`. -/
def relabelRestrict (σ : List (Nat × Nat)) (q : Nat) : List (Nat × Nat) :=
  σ.filter (fun p => p.1 ≠ q)

theorem relabelLabel_restrict_of_ne (q : Nat) {x : Nat} (hx : x ≠ q) :
    ∀ σ : List (Nat × Nat), relabelLabel (relabelRestrict σ q) x = relabelLabel σ x
  | [] => rfl
  | (a, b) :: rest => by
      have ih := relabelLabel_restrict_of_ne q hx rest
      unfold relabelLabel at ih ⊢
      unfold relabelRestrict at ih ⊢
      by_cases ha : a = q
      · have hf : List.filter (fun p : Nat × Nat => decide (p.1 ≠ q)) ((a, b) :: rest) =
            List.filter (fun p : Nat × Nat => decide (p.1 ≠ q)) rest := by
          rw [List.filter_cons, if_neg (by simp [ha])]
        rw [hf, ih]
        have hxa : (x == a) = false := beq_false_of_ne (fun h => hx (h.trans ha))
        show _ = ((match x == a with
          | true => some b
          | false => List.lookup x rest).getD x)
        rw [hxa]
      · have hf : List.filter (fun p : Nat × Nat => decide (p.1 ≠ q)) ((a, b) :: rest) =
            (a, b) :: List.filter (fun p : Nat × Nat => decide (p.1 ≠ q)) rest := by
          rw [List.filter_cons, if_pos (by simp [ha])]
        rw [hf]
        show ((match x == a with
          | true => some b
          | false => List.lookup x (List.filter _ rest)).getD x) =
          ((match x == a with
          | true => some b
          | false => List.lookup x rest).getD x)
        cases x == a
        · exact ih
        · rfl

/-- The restriction is applicable to the graft's child. -/
theorem relabel_ok_restrict_graft {s : CodeState} {σ : List (Nat × Nat)} (hok : relabel_ok s σ)
    (q : Nat) (τ : Sector) (ids : List Nat) :
    relabel_ok (graftState s q τ ids) (relabelRestrict σ q) := by
  obtain ⟨h1, h2, h3⟩ := hok
  refine ⟨h1.sublist (List.filter_sublist.map _), h2.sublist (List.filter_sublist.map _), ?_⟩
  intro x
  rw [graftState_Q']
  unfold relabelRestrict
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hp' := List.mem_filter.mp hp
    exact List.mem_filter.mpr ⟨(h3 p.1).mp (List.mem_map.mpr ⟨p, hp'.1, rfl⟩), hp'.2⟩
  · intro hx
    have hx' := List.mem_filter.mp hx
    obtain ⟨p, hp, hpx⟩ := List.mem_map.mp ((h3 x).mpr hx'.1)
    refine List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, hpx⟩
    rw [hpx]
    exact hx'.2

/-! ## The graft's output and the transported graft -/

/-- Under the graft's identifier premises, a kept row of the graft sector
    does not touch `q`. -/
theorem graftNonChain_same_not_touch {s : CodeState} {q : Nat} {τ : Sector} {ids : List Nat}
    (hwf : EncodingWellFormed s)
    (hlen : ids.length = (touchingRows s τ q).length) (hnodup : ids.Nodup)
    (hids : ∀ id ∈ ids, id ∈ (touchingRows s τ q).map Row.id) :
    ∀ r ∈ graftNonChain s ids, r.sector = τ → r.support.contains q = false := by
  intro r hr hsec
  obtain ⟨hrs, hrid⟩ := mem_graftNonChain hr
  have hiff := graft_ids_iff s q τ ids hwf.2.1 hlen hnodup hids r hrs
  rw [Bool.eq_false_iff]
  intro hc
  exact hrid (hiff.mpr ⟨hsec, hc⟩)

/-- The supports of the graft's output lie in its namespace. -/
theorem graftState_support_sub {s : CodeState} {q : Nat} {τ : Sector} {ids : List Nat}
    (hsub : ∀ r ∈ s.rows, ∀ x ∈ r.support, x ∈ s.Q)
    (hnc : ∀ r ∈ graftNonChain s ids, r.sector = τ → r.support.contains q = false) :
    ∀ r ∈ (graftState s q τ ids).rows, ∀ x ∈ r.support, x ∈ (graftState s q τ ids).Q := by
  intro u hu x hx
  rw [graftState_Q']
  rcases mem_graftState_rows hu with ⟨r, hr, rfl⟩ | hm
  · have hrs := (mem_graftNonChain hr).1
    unfold graftShorten at hx
    split at hx
    · rename_i hcond
      rw [shortenRow_support_of_contains q r hcond.2] at hx
      have hx' := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨hsub r hrs x hx'.1, hx'.2⟩
    · rename_i hcond
      refine List.mem_filter.mpr ⟨hsub r hrs x hx, decide_eq_true ?_⟩
      intro hxq
      subst hxq
      have hc : r.support.contains x = true := List.contains_iff_mem.mpr hx
      rcases sector_eq_or_opp r.sector τ with hs | hs
      · rw [hnc r hr hs] at hc
        exact Bool.false_ne_true hc
      · exact hcond ⟨hs, hc⟩
  · obtain ⟨L, R, id, _, _, _, rfl⟩ := mem_graftMintedRows hm
    rw [graftMintedRow_support] at hx
    exact (List.mem_filter.mp ((sortNat_perm _).mem_iff.mp hx)).1

section transport

variable {s : CodeState} {σ : List (Nat × Nat)} {q : Nat}

/-- The transported namespace minus `σ q` is the transported `Q \ {q}`. -/
theorem relabel_Q_filter (hok : relabel_ok s σ) (hq : q ∈ s.Q) :
    (s.Q.map (relabelLabel σ)).filter (fun y => y ≠ relabelLabel σ q) =
      (s.Q.filter (fun y => y ≠ q)).map (relabelLabel σ) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x hx
  simp only [Function.comp_apply]
  apply decide_eq_decide.mpr
  constructor
  · intro h hxq
    exact h (congrArg _ hxq)
  · intro h hfx
    exact h (relabelLabel_inj hok hx hq hfx)

theorem relabel_restrict_map_eq {l : List Nat} (hl : ∀ x ∈ l, x ≠ q) :
    l.map (relabelLabel (relabelRestrict σ q)) = l.map (relabelLabel σ) :=
  List.map_congr_left (fun x hx => relabelLabel_restrict_of_ne q (hl x hx) σ)

theorem rowById_relabel (s : CodeState) (σ : List (Nat × Nat)) (i : Nat) :
    rowById (relabelState s σ) i = (rowById s i).map (relabelRow σ) := by
  unfold rowById
  show (s.rows.map (relabelRow σ)).find? _ = _
  rw [List.find?_map]
  rfl

theorem graftChain_relabel (s : CodeState) (σ : List (Nat × Nat)) (ids : List Nat) :
    graftChain (relabelState s σ) ids = (graftChain s ids).map (relabelRow σ) := by
  unfold graftChain
  rw [List.map_filterMap]
  apply congrArg (fun f => List.filterMap f ids)
  funext i
  exact rowById_relabel s σ i

theorem graftNonChain_relabel (s : CodeState) (σ : List (Nat × Nat)) (ids : List Nat) :
    graftNonChain (relabelState s σ) ids = (graftNonChain s ids).map (relabelRow σ) := by
  unfold graftNonChain
  show (s.rows.map (relabelRow σ)).filter _ = _
  rw [List.filter_map]
  rfl

theorem touchingRows_relabel (hok : relabel_ok s σ) (hq : q ∈ s.Q)
    (hsub : ∀ r ∈ s.rows, ∀ x ∈ r.support, x ∈ s.Q) (τ : Sector) :
    touchingRows (relabelState s σ) τ (relabelLabel σ q) =
      (touchingRows s τ q).map (relabelRow σ) := by
  unfold touchingRows
  show (s.rows.map (relabelRow σ)).filter _ = _
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro r hr
  simp only [Function.comp_apply]
  show decide (r.sector = τ ∧ (relabelRow σ r).support.contains (relabelLabel σ q) = true) =
    decide (r.sector = τ ∧ r.support.contains q = true)
  rw [relabelRow_contains hok (hsub r hr) hq]

/-- A kept row transports to the transported graft's kept row. -/
theorem graftShorten_relabel (hok : relabel_ok s σ) (hq : q ∈ s.Q) (τ : Sector) {r : Row}
    (hr : ∀ x ∈ r.support, x ∈ s.Q)
    (hnc : r.sector = τ → r.support.contains q = false) :
    relabelRow (relabelRestrict σ q) (graftShorten q τ r) =
      graftShorten (relabelLabel σ q) τ (relabelRow σ r) := by
  have hc := relabelRow_contains hok hr hq
  unfold graftShorten
  by_cases hcond : r.sector = oppositeSector τ ∧ r.support.contains q = true
  · have hcond' : (relabelRow σ r).sector = oppositeSector τ ∧
        (relabelRow σ r).support.contains (relabelLabel σ q) = true := by
      rw [hc]; exact hcond
    rw [if_pos hcond, if_pos hcond']
    unfold shortenRow
    rw [if_pos hcond.2, if_pos hcond'.2]
    show Row.mk r.id r.sector
        (sortNat ((r.support.filter (fun x => x ≠ q)).map (relabelLabel (relabelRestrict σ q)))) =
      Row.mk r.id r.sector
        ((sortNat (r.support.map (relabelLabel σ))).filter (fun x => x ≠ relabelLabel σ q))
    congr 1
    rw [relabel_restrict_map_eq (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)]
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
      (sortNat_sorted _) ((sortNat_sorted _).filter _)
    refine (sortNat_perm _).trans ?_
    refine List.Perm.trans ?_ ((sortNat_perm _).filter _).symm
    rw [List.filter_map]
    apply List.Perm.of_eq
    congr 1
    apply List.filter_congr
    intro x hx
    simp only [Function.comp_apply]
    apply decide_eq_decide.mpr
    constructor
    · intro h hfx
      exact h (relabelLabel_inj hok (hr x hx) hq hfx)
    · intro h hxq
      exact h (congrArg _ hxq)
  · have hcond' : ¬ ((relabelRow σ r).sector = oppositeSector τ ∧
        (relabelRow σ r).support.contains (relabelLabel σ q) = true) := by
      rw [hc]; exact hcond
    rw [if_neg hcond, if_neg hcond']
    have hnq : ∀ x ∈ r.support, x ≠ q := by
      intro x hx hxq
      subst hxq
      have hcx : r.support.contains x = true := List.contains_iff_mem.mpr hx
      rcases sector_eq_or_opp r.sector τ with hs | hs
      · rw [hnc hs] at hcx
        exact Bool.false_ne_true hcx
      · exact hcond ⟨hs, hcx⟩
    show Row.mk r.id r.sector (sortNat (r.support.map (relabelLabel (relabelRestrict σ q)))) =
      Row.mk r.id r.sector (sortNat (r.support.map (relabelLabel σ)))
    rw [relabel_restrict_map_eq hnq]

/-- A minted row transports to the transported graft's minted row. -/
theorem graftMintedRow_relabel (hok : relabel_ok s σ) (hq : q ∈ s.Q) (τ : Sector)
    {L R : Row} (hL : ∀ x ∈ L.support, x ∈ s.Q) (hR : ∀ x ∈ R.support, x ∈ s.Q) (id : Nat) :
    relabelRow (relabelRestrict σ q) (graftMintedRow s q τ ((L, R), id)) =
      graftMintedRow (relabelState s σ) (relabelLabel σ q) τ
        ((relabelRow σ L, relabelRow σ R), id) := by
  show Row.mk id τ (sortNat ((sortNat ((s.Q.filter (fun y => y ≠ q)).filter (fun y =>
        L.support.contains y ≠ R.support.contains y))).map (relabelLabel (relabelRestrict σ q)))) =
    Row.mk id τ (sortNat (((s.Q.map (relabelLabel σ)).filter
      (fun y => y ≠ relabelLabel σ q)).filter (fun y =>
        (relabelRow σ L).support.contains y ≠ (relabelRow σ R).support.contains y)))
  congr 1
  apply sortNat_eq_of_perm
  refine ((sortNat_perm _).map _).trans ?_
  rw [relabel_restrict_map_eq (fun x hx =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hx).1).2)]
  rw [relabel_Q_filter hok hq, List.filter_map]
  apply List.Perm.of_eq
  congr 1
  apply List.filter_congr
  intro x hx
  have hxQ := (List.mem_filter.mp hx).1
  simp only [Function.comp_apply]
  rw [relabelRow_contains hok hL hxQ, relabelRow_contains hok hR hxQ]

/-- The graft commutes with the relabeling on states, with the restriction
    after the graft and the graft at `σ q` after the relabeling. -/
theorem relabelState_graftState (hok : relabel_ok s σ) (hq : q ∈ s.Q)
    (hsub : ∀ r ∈ s.rows, ∀ x ∈ r.support, x ∈ s.Q) (τ : Sector) (ids : List Nat)
    (hnc : ∀ r ∈ graftNonChain s ids, r.sector = τ → r.support.contains q = false) :
    relabelState (graftState s q τ ids) (relabelRestrict σ q) =
      graftState (relabelState s σ) (relabelLabel σ q) τ ids := by
  have hQ : (graftState s q τ ids).Q.map (relabelLabel (relabelRestrict σ q)) =
      (graftState (relabelState s σ) (relabelLabel σ q) τ ids).Q := by
    rw [graftState_Q', graftState_Q']
    show _ = (s.Q.map (relabelLabel σ)).filter _
    rw [relabel_Q_filter hok hq]
    exact relabel_restrict_map_eq (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  have hrows : (graftState s q τ ids).rows.map (relabelRow (relabelRestrict σ q)) =
      (graftState (relabelState s σ) (relabelLabel σ q) τ ids).rows := by
    rw [graftState_rows, graftState_rows, List.map_append, graftNonChain_relabel, List.map_map,
      List.map_map]
    congr 1
    · apply List.map_congr_left
      intro r hr
      exact graftShorten_relabel hok hq τ (hsub r (mem_graftNonChain hr).1) (hnc r hr)
    · unfold graftMintedRows
      rw [graftChain_relabel, ← List.map_drop, List.zip_map, List.zip_map_left, List.map_map,
        List.map_map]
      apply List.map_congr_left
      intro x hx
      obtain ⟨⟨L, R⟩, id⟩ := x
      have h1 := List.of_mem_zip hx
      have h2 := List.of_mem_zip h1.1
      have hL := (mem_graftChain h2.1).1
      have hR := (mem_graftChain ((List.drop_sublist 1 _).subset h2.2)).1
      exact graftMintedRow_relabel hok hq τ (hsub L hL) (hsub R hR) id
  show CodeState.mk _ _ _ = CodeState.mk _ _ _
  rw [hQ, hrows]
  rfl

end transport

/-! ## The clause -/

/-- `E-GRAFT` clause, forward: a graft at `q` is a graft of `σ C` at `σ q`,
    with the same sector and identifiers, whose output is the transport of
    the parent graft's output along the restriction of `σ`. -/
theorem eval_graft_relabel {s t : CodeState} {σ : List (Nat × Nat)} {q : Nat} {τ : Sector}
    {ids : List Nat} (hwf : EncodingWellFormed s) (hok : relabel_ok s σ)
    (h : Eval (Command.graft q τ ids) s t) :
    Eval (Command.graft (relabelLabel σ q) τ ids) (relabelState s σ)
      (relabelState t (relabelRestrict σ q)) := by
  have hsub := wf_support_sub hwf
  cases h with
  | graft hq hopp htouch hlen hnodup hids hcov hk hs' hcap =>
      subst hs'
      have hnc := graftNonChain_same_not_touch hwf hlen hnodup hids
      have hG := relabelState_graftState hok hq hsub τ ids hnc
      have hT := touchingRows_relabel hok hq hsub τ
      have htsub := graftState_support_sub hsub hnc
      have hok' := relabel_ok_restrict_graft hok q τ ids
      refine Eval.graft (List.mem_map.mpr ⟨q, hq, rfl⟩) ?_ ?_ ?_ hnodup ?_ ?_ ?_ hG hcap
      · obtain ⟨r, hr, hsec, hc⟩ := hopp
        refine ⟨relabelRow σ r, List.mem_map.mpr ⟨r, hr, rfl⟩, hsec, ?_⟩
        rw [relabelRow_contains hok (hsub r hr) hq]
        exact hc
      · rw [hT]
        intro hnil
        exact htouch (List.map_eq_nil_iff.mp hnil)
      · rw [hT, List.length_map]
        exact hlen
      · rw [hT, List.map_map]
        exact hids
      · rw [← hG]
        exact (coverage_relabel_iff hok' htsub).mpr hcov
      · rw [← hG, stateK_relabelState hok' htsub, hk, stateK_relabelState hok hsub]

/-- `E-GRAFT` clause, backward, for `q` in the namespace: every graft of
    `σ C` at `σ q` is the transport of a graft of `C` at `q`. -/
theorem eval_graft_of_relabel {s t' : CodeState} {σ : List (Nat × Nat)} {q : Nat} {τ : Sector}
    {ids : List Nat} (hwf : EncodingWellFormed s) (hok : relabel_ok s σ) (hq : q ∈ s.Q)
    (h : Eval (Command.graft (relabelLabel σ q) τ ids) (relabelState s σ) t') :
    ∃ t, Eval (Command.graft q τ ids) s t ∧ t' = relabelState t (relabelRestrict σ q) := by
  have hsub := wf_support_sub hwf
  have hT := touchingRows_relabel hok hq hsub τ
  cases h with
  | graft _ hopp htouch hlen hnodup hids hcov hk hs' hcap =>
      rw [hT, List.length_map] at hlen
      rw [hT, List.map_map] at hids
      have hids' : ∀ id ∈ ids, id ∈ (touchingRows s τ q).map Row.id := hids
      have hnc := graftNonChain_same_not_touch hwf hlen hnodup hids'
      have hG := relabelState_graftState hok hq hsub τ ids hnc
      have htsub := graftState_support_sub hsub hnc
      have hok' := relabel_ok_restrict_graft hok q τ ids
      refine ⟨graftState s q τ ids, Eval.graft hq ?_ ?_ hlen hnodup hids' ?_ ?_ rfl hcap, ?_⟩
      · obtain ⟨r', hr', hsec, hc⟩ := hopp
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
        refine ⟨r, hr, hsec, ?_⟩
        rw [← relabelRow_contains hok (hsub r hr) hq]
        exact hc
      · rw [hT] at htouch
        intro hnil
        rw [hnil] at htouch
        exact htouch rfl
      · rw [← hG] at hcov
        exact (coverage_relabel_iff hok' htsub).mp hcov
      · rw [← hG, stateK_relabelState hok' htsub, stateK_relabelState hok hsub] at hk
        exact hk
      · rw [hs', hG]

/-- The `E-GRAFT` clause of the conjugation law (§4.25, §4.56): on a
    well-formed state to which `σ` is applicable, and for `q` in its
    namespace, `graft_{q,τ,ids} ; relabel_{σ|Q∖q}` and
    `relabel_σ ; graft_{σ q,τ,ids}` have the same evaluations. -/
theorem relabel_graft_comm {s t : CodeState} {σ : List (Nat × Nat)} {q : Nat} {τ : Sector}
    {ids : List Nat} (hwf : EncodingWellFormed s) (hok : relabel_ok s σ) (hq : q ∈ s.Q) :
    Eval (Command.seq (Command.graft q τ ids) (Command.relabel (relabelRestrict σ q))) s t ↔
      Eval (Command.seq (Command.relabel σ) (Command.graft (relabelLabel σ q) τ ids)) s t := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h2 with
        | relabel _ hs2 =>
            subst hs2
            exact Eval.seq (Eval.relabel hok rfl) (eval_graft_relabel hwf hok h1)
  · intro h
    cases h with
    | seq h1 h2 =>
        cases h1 with
        | relabel _ hs1 =>
            subst hs1
            obtain ⟨t0, h0, ht⟩ := eval_graft_of_relabel hwf hok hq h2
            subst ht
            have hok0 : relabel_ok t0 (relabelRestrict σ q) := by
              cases h0 with
              | graft _ _ _ _ _ _ _ _ hs0 _ =>
                  subst hs0
                  exact relabel_ok_restrict_graft hok q τ ids
            exact Eval.seq h0 (Eval.relabel hok0 rfl)

end CodeCalculus
