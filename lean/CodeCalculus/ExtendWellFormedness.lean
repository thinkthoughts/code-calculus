import CodeCalculus.SplitHadamardWellFormedness
import CodeCalculus.CnotWellFormedness
import CodeCalculus.Gate6Exact

/-!
# Derived output well-formedness for `E-EXTEND`

`Eval.extend` has no output well-formedness premise (decided 2026-12-11).
This module proves the child well formed from the well-formedness of the
parent and the applicability premise `extend_ok`
(`spec/OPERATIONAL_SEMANTICS.md` §4.30): `wf_extendState`, with the
introduction lemma `eval_extend_of_wf`. Mint capacity stays a premise of the
rule and of the introduction lemma.

`extend_ok` checks each added row over bitmasks indexed by qubit label, while
well-formedness reads rows over positions in `Q`. The proof moves independence
between the two readings and shows that the checks carry along the list of
additions.
-/

namespace CodeCalculus

/-! ## Label masks -/

theorem testBit_labelFold (sup : List Nat) : ∀ (acc i : Nat),
    (sup.foldl (fun m q => m ||| (1 <<< q)) acc).testBit i =
      (acc.testBit i || sup.contains i) := by
  induction sup with
  | nil => intro acc i; simp
  | cons q qs ih =>
      intro acc i
      rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        List.contains_cons, Bool.or_assoc]
      congr 2
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, beq_iff_eq]
      exact eq_comm

theorem testBit_supportMaskOfList (sup : List Nat) (i : Nat) :
    (supportMaskOfList sup).testBit i = sup.contains i := by
  unfold supportMaskOfList
  rw [testBit_labelFold, Nat.zero_testBit, Bool.false_or]

theorem supportMaskOfList_perm {a b : List Nat} (p : a.Perm b) :
    supportMaskOfList a = supportMaskOfList b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_supportMaskOfList, testBit_supportMaskOfList]
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, List.contains_iff_mem]
  exact p.mem_iff

/-! ## Parity of popcounts -/

theorem popcountNat_step (n : Nat) : popcountNat n = popcountNat (n / 2) + n % 2 := by
  cases n with
  | zero => rfl
  | succ n =>
      have hge : n ≥ (n + 1) / 2 := by omega
      show popcountNatFuel (n + 1) (n + 1) = _
      rw [popcountNatFuel, if_neg (Nat.succ_ne_zero n), popcountNatFuel_ge hge]
      rfl

theorem xor_div_two (a b : Nat) : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ,
    Nat.testBit_xor]

theorem xor_mod_two (a b : Nat) : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
  have h := Nat.testBit_xor a b 0
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hc | hc <;>
    rw [ha, hb, hc] at h <;> rw [ha, hb, hc] <;> exact absurd h (by decide)

theorem popcountNat_xor_parity (a b : Nat) :
    popcountNat (a ^^^ b) % 2 = (popcountNat a + popcountNat b) % 2 := by
  have key : ∀ n a b : Nat, a + b = n →
      popcountNat (a ^^^ b) % 2 = (popcountNat a + popcountNat b) % 2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro a b hn
        by_cases h0 : n = 0
        · have ha : a = 0 := by omega
          have hb : b = 0 := by omega
          subst ha; subst hb
          rfl
        · have h := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
          rw [popcountNat_step (a ^^^ b), popcountNat_step a, popcountNat_step b,
            xor_div_two, xor_mod_two]
          omega
  exact key _ a b rfl

theorem popcountNat_two_pow : ∀ q : Nat, popcountNat (2 ^ q) = 1
  | 0 => rfl
  | q + 1 => by
      rw [Nat.pow_succ, Nat.mul_comm, popcountNat_mul2]
      exact popcountNat_two_pow q

theorem two_pow_and (q m : Nat) : 2 ^ q &&& m = if m.testBit q then 2 ^ q else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases h : q = i
  · subst h
    cases hm : m.testBit q <;> simp
  · cases m.testBit q <;> simp [h]

/-- The overlap of a repeat-free support with a mask, read mod 2. -/
theorem popcount_labelMask_and (m : Nat) : ∀ a : List Nat, a.Nodup →
    popcountNat (supportMaskOfList a &&& m) % 2 = (a.filter (fun q => m.testBit q)).length % 2
  | [], _ => by
      show popcountNat (0 &&& m) % 2 = 0
      rw [Nat.zero_and]
      rfl
  | q :: qs, h => by
      rw [List.nodup_cons] at h
      have e : supportMaskOfList (q :: qs) = 2 ^ q ^^^ supportMaskOfList qs := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_xor, Nat.testBit_two_pow, testBit_supportMaskOfList,
          testBit_supportMaskOfList, List.contains_cons]
        by_cases hi : q = i
        · subst hi
          have : qs.contains q = false :=
            Bool.eq_false_iff.mpr (fun hc => h.1 (List.contains_iff_mem.mp hc))
          rw [this, decide_eq_true (rfl : q = q), Bool.or_false, Bool.xor_false]
          exact beq_iff_eq.mpr rfl
        · have h1 : (i == q) = false := beq_eq_false_iff_ne.mpr (fun e => hi e.symm)
          rw [h1, decide_eq_false hi, Bool.false_or, Bool.false_xor]
      have ih := popcount_labelMask_and m qs h.2
      rw [e, Nat.and_xor_distrib_right, popcountNat_xor_parity, two_pow_and, List.filter_cons]
      cases hm : m.testBit q with
      | true =>
          simp only [↓reduceIte, popcountNat_two_pow, List.length_cons]
          omega
      | false =>
          have h0 : popcountNat 0 = 0 := rfl
          simp only [Bool.false_eq_true, ↓reduceIte, h0, Nat.zero_add]
          exact ih

theorem popcount_labelMasks_parity (a b : List Nat) (ha : a.Nodup) :
    popcountNat (supportMaskOfList a &&& supportMaskOfList b) % 2 =
      supportIntersectionSize a b % 2 := by
  rw [popcount_labelMask_and _ a ha, supportIntersectionSize_eq_length_filter]
  congr 2
  exact List.filter_congr (fun q _ => testBit_supportMaskOfList b q)

/-- The two masks have even overlap. -/
def EvenOverlap (a v : Nat) : Prop := popcountNat (a &&& v) % 2 = 0

theorem evenOverlap_comm {a b : Nat} (h : EvenOverlap a b) : EvenOverlap b a := by
  unfold EvenOverlap at *
  rwa [Nat.and_comm]

theorem evenOverlap_combine (a : Nat) : ∀ (xs cs : List Nat),
    (∀ x ∈ xs, EvenOverlap a x) → EvenOverlap a (combineMasks xs cs)
  | [], _, _ => by
      show popcountNat (a &&& 0) % 2 = 0
      rw [Nat.and_zero]; rfl
  | _ :: _, [], _ => by
      show popcountNat (a &&& 0) % 2 = 0
      rw [Nat.and_zero]; rfl
  | m :: ms, c :: cs, h => by
      have ih := evenOverlap_combine a ms cs (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have hm : EvenOverlap a (if c = 1 then m else 0) := by
        split
        · exact h m (List.mem_cons_self ..)
        · show popcountNat (a &&& 0) % 2 = 0
          rw [Nat.and_zero]; rfl
      unfold EvenOverlap at *
      simp only [combineMasks]
      rw [Nat.and_xor_distrib_left, popcountNat_xor_parity]
      omega

theorem evenOverlap_span {a v : Nat} {xs : List Nat} (h : ∀ x ∈ xs, EvenOverlap a x)
    (hv : inSpanMasks xs v) : EvenOverlap a v := by
  obtain ⟨cs, _, _, hc⟩ := hv
  rw [← hc]
  exact evenOverlap_combine a xs cs h

/-! ## Moving independence between two readings of a support -/

theorem testBit_combine_congr {α : Type} (f g : α → Nat) (i j : Nat) :
    ∀ (l : List α) (cs : List Nat), (∀ x ∈ l, (f x).testBit i = (g x).testBit j) →
      (combineMasks (l.map f) cs).testBit i = (combineMasks (l.map g) cs).testBit j
  | [], _, _ => by simp [combineMasks, Nat.zero_testBit]
  | _ :: _, [], _ => by simp [combineMasks, Nat.zero_testBit]
  | x :: xs, c :: cs, h => by
      simp only [List.map_cons, combineMasks, Nat.testBit_xor]
      rw [testBit_combine_congr f g i j xs cs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      congr 1
      split
      · exact h x (List.mem_cons_self ..)
      · rw [Nat.zero_testBit, Nat.zero_testBit]

/-- Independence passes from `f` to `g` when every bit of `f` is either unused
    or a bit of `g`. -/
theorem fullRank_transfer {α : Type} (f g : α → Nat) (l : List α)
    (h : ∀ i, (∀ x ∈ l, (f x).testBit i = false) ∨
      ∃ j, ∀ x ∈ l, (f x).testBit i = (g x).testBit j)
    (hf : FullRank (l.map f)) : FullRank (l.map g) := by
  unfold FullRank at *
  rw [rankBitmasks_eq_length_iff_indep] at *
  intro cs hlen h01 hzero
  refine hf cs (by simpa using hlen) h01 ?_
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  rcases h i with h0 | ⟨j, hj⟩
  · have hz : ∀ x ∈ l, (f x).testBit i = ((fun _ => 0) x : Nat).testBit 0 := by
      intro x hx
      rw [h0 x hx, Nat.zero_testBit]
    rw [testBit_combine_congr f (fun _ => 0) i 0 l cs hz]
    have : BitsWithin (fun _ => False) (combineMasks (l.map (fun _ => 0)) cs) := by
      apply bitsWithin_combine
      intro x hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      intro k hk
      rw [Nat.zero_testBit] at hk
      exact Bool.noConfusion hk
    exact Bool.eq_false_iff.mpr (fun hk => this 0 hk)
  · rw [testBit_combine_congr f g i j l cs hj, hzero, Nat.zero_testBit]

theorem fullRank_label_of_position (Q : List Nat) (hQ : Q.Nodup) (rows : List Row)
    (h : FullRank (rows.map (rowBitmask Q))) :
    FullRank (rows.map (fun r => supportMaskOfList r.support)) := by
  refine fullRank_transfer _ _ rows (fun i => ?_) h
  cases hq : Q[i]? with
  | none =>
      left
      intro r _
      rw [testBit_rowBitmask Q hQ]
      unfold qubitBit
      rw [hq]
  | some q =>
      right
      refine ⟨q, fun r _ => ?_⟩
      rw [testBit_rowBitmask Q hQ, testBit_supportMaskOfList]
      unfold qubitBit
      rw [hq]

theorem fullRank_position_of_label (Q : List Nat) (hQ : Q.Nodup) (rows : List Row)
    (hsub : ∀ r ∈ rows, ∀ q ∈ r.support, q ∈ Q)
    (h : FullRank (rows.map (fun r => supportMaskOfList r.support))) :
    FullRank (rows.map (rowBitmask Q)) := by
  refine fullRank_transfer _ _ rows (fun q => ?_) h
  by_cases hq : q ∈ Q
  · right
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
    refine ⟨i, fun r _ => ?_⟩
    rw [testBit_rowBitmask Q hQ, testBit_supportMaskOfList]
    unfold qubitBit
    rw [hi]
  · left
    intro r hr
    rw [testBit_supportMaskOfList]
    exact Bool.eq_false_iff.mpr (fun hc => hq (hsub r hr q (List.contains_iff_mem.mp hc)))

/-! ## The cumulative checks of `E-EXTEND` -/

/-- What the checks maintain: each sector independent, and the two sectors
    pairwise even. -/
def ExtendInv (L : Sector → List Nat) : Prop :=
  (∀ σ, FullRank (L σ)) ∧ ∀ x ∈ L Sector.X, ∀ z ∈ L Sector.Z, EvenOverlap x z

/-- The label masks the additions send to sector `σ`. -/
def addMasks (σ : Sector) (adds : List (Sector × List Nat)) : List Nat :=
  (adds.filter (fun rec => decide (rec.1 = σ))).map (fun rec => supportMaskOfList rec.2)

theorem checked_span {m : Nat} {l : List Nat}
    (h : (l.foldl insertBasis []).all (fun b => popcountNat (m &&& b) % 2 = 0) = true) :
    ∀ y ∈ l, EvenOverlap m y := by
  intro y hy
  refine evenOverlap_span (xs := l.foldl insertBasis []) (fun b hb => ?_)
    ((spanEq_foldl_insertBasis_nil l y).mpr (inSpanMasks_of_mem hy))
  show popcountNat (m &&& b) % 2 = 0
  exact of_decide_eq_true (List.all_eq_true.mp h b hb)

theorem extendStep_inv (L : Sector → List Nat) (rec : Sector × List Nat)
    (res : List Nat × List Nat) (hL : ExtendInv L)
    (h : extendStep (basesOf L).1 (basesOf L).2 rec = Except.ok res) :
    res = basesOf (addTo L rec.1 [supportMaskOfList rec.2]) ∧
      ExtendInv (addTo L rec.1 [supportMaskOfList rec.2]) := by
  obtain ⟨σ, sup⟩ := rec
  have hfull : ∀ {τ : Sector},
      reduceByBasis ((L τ).foldl insertBasis []) (supportMaskOfList sup) ≠ 0 →
      ∀ ρ, FullRank (addTo L τ [supportMaskOfList sup] ρ) := by
    intro τ hz ρ
    unfold addTo
    by_cases e : τ = ρ
    · subst e
      rw [if_pos rfl]
      exact fullRank_append_singleton _ _ (hL.1 τ) hz
    · rw [if_neg e]
      exact hL.1 ρ
  unfold extendStep at h
  split at h
  · cases h
  · cases σ with
    | X =>
        dsimp only at h
        split at h
        · cases h
        · rename_i hall
          split at h
          · cases h
          · rename_i hz
            cases h
            have heven := checked_span (Decidable.not_not.mp hall)
            refine ⟨?_, hfull hz, ?_⟩
            · simp [basesOf, addTo, List.foldl_append]
            · intro x hx z hz'
              simp only [addTo, reduceCtorEq, ↓reduceIte, List.mem_append,
                List.mem_singleton] at hx hz'
              rcases hx with hx | rfl
              · exact hL.2 x hx z hz'
              · exact heven z hz'
    | Z =>
        dsimp only at h
        split at h
        · cases h
        · rename_i hall
          split at h
          · cases h
          · rename_i hz
            cases h
            have heven := checked_span (Decidable.not_not.mp hall)
            refine ⟨?_, hfull hz, ?_⟩
            · simp [basesOf, addTo, List.foldl_append]
            · intro x hx z hz'
              simp only [addTo, reduceCtorEq, ↓reduceIte, List.mem_append,
                List.mem_singleton] at hx hz'
              rcases hz' with hz' | rfl
              · exact hL.2 x hx z hz'
              · exact evenOverlap_comm (heven x hx)

/-- The fold `extendRun` runs over the additions. -/
def extendFold (run : Except String (List Nat × List Nat))
    (adds : List (Sector × List Nat)) : Except String (List Nat × List Nat) :=
  adds.foldl (fun run rec =>
    match run with
    | Except.error e => Except.error e
    | Except.ok (x, z) => extendStep x z rec) run

theorem extendFold_error (e : String) : ∀ adds : List (Sector × List Nat),
    extendFold (Except.error e) adds = Except.error e
  | [] => rfl
  | _ :: rest => extendFold_error e rest

theorem extendFold_inv : ∀ (adds : List (Sector × List Nat)) (L : Sector → List Nat)
    (res : List Nat × List Nat), ExtendInv L →
    extendFold (Except.ok (basesOf L)) adds = Except.ok res →
    ExtendInv (fun σ => L σ ++ addMasks σ adds)
  | [], L, _, hL, _ => by
      have e : (fun σ => L σ ++ addMasks σ []) = L := by
        funext σ
        simp [addMasks]
      rw [e]
      exact hL
  | rec :: rest, L, res, hL, h => by
      have h' : extendFold (extendStep (basesOf L).1 (basesOf L).2 rec) rest =
          Except.ok res := h
      cases hstep : extendStep (basesOf L).1 (basesOf L).2 rec with
      | error e =>
          rw [hstep, extendFold_error] at h'
          cases h'
      | ok b =>
          obtain ⟨hb, hinv⟩ := extendStep_inv L rec b hL hstep
          rw [hstep, hb] at h'
          have ih := extendFold_inv rest _ res hinv h'
          have e : (fun σ => L σ ++ addMasks σ (rec :: rest)) =
              (fun σ => addTo L rec.1 [supportMaskOfList rec.2] σ ++ addMasks σ rest) := by
            funext σ
            unfold addTo addMasks
            by_cases hσ : rec.1 = σ
            · simp [hσ]
            · simp [hσ]
          rw [e]
          exact ih

theorem extend_delta_fold (Q : List Nat) (p : List Nat × List Nat) :
    ∀ (delta : List Nat) (run : Except String (List Nat × List Nat)),
      run = Except.ok p ∨ (∃ e, run = Except.error e) →
      let out := delta.foldl (fun run q =>
        match run with
        | Except.error e => Except.error e
        | Except.ok run' => if Q.contains q then Except.error "new qubit overlaps Q"
                            else Except.ok run') run
      out = Except.ok p ∨ ∃ e, out = Except.error e
  | [], _, h => h
  | q :: qs, run, h => by
      refine extend_delta_fold Q p qs _ ?_
      rcases h with rfl | ⟨e, rfl⟩
      · by_cases hq : Q.contains q = true
        · exact Or.inr ⟨_, if_pos hq⟩
        · exact Or.inl (if_neg hq)
      · exact Or.inr ⟨e, rfl⟩

/-- The label masks of the parent's sector `σ`. -/
def parentMasks (s : CodeState) (σ : Sector) : List Nat :=
  (sectorRows s σ).map (fun r => supportMaskOfList r.support)

theorem extendRun_inv (s : CodeState) (delta : List Nat) (adds : List (Sector × List Nat))
    (res : List Nat × List Nat) (h0 : ExtendInv (parentMasks s))
    (h : extendRun s delta adds = Except.ok res) :
    ExtendInv (fun σ => parentMasks s σ ++ addMasks σ adds) := by
  have hseed : ∀ σ, (sectorRows s σ).foldl
      (fun b r => insertBasis b (supportMaskOfList r.support)) [] =
      (parentMasks s σ).foldl insertBasis [] := by
    intro σ
    unfold parentMasks
    rw [List.foldl_map]
  unfold extendRun at h
  rw [hseed, hseed] at h
  dsimp only at h
  split at h
  · cases h
  · rename_i bases hbases
    have hd := extend_delta_fold s.Q (basesOf (parentMasks s)) delta _ (Or.inl rfl)
    have e : bases = basesOf (parentMasks s) := by
      rcases hd with hd | ⟨_, hd⟩
      · exact Except.ok.inj (hbases.symm.trans hd)
      · cases hbases.symm.trans hd
    rw [e] at h
    exact extendFold_inv adds (parentMasks s) res h0 h

/-! ## The theorems -/

theorem extendMintedRows_pairs (s : CodeState) (adds : List (Sector × List Nat)) :
    (extendMintedRows s adds).map (fun r => (r.sector, supportMaskOfList r.support)) =
      adds.map (fun rec => (rec.1, supportMaskOfList rec.2)) := by
  unfold extendMintedRows
  have hlen : adds.length ≤ (mintFresh s.used adds.length).length := by
    rw [mintFresh_length]
    exact Nat.le_refl _
  rw [List.map_map]
  have e : ((fun r : Row => (r.sector, supportMaskOfList r.support)) ∘
        fun rec_id : (Sector × List Nat) × Nat =>
          (⟨rec_id.2, rec_id.1.1, sortNat rec_id.1.2⟩ : Row)) =
      (fun rec : Sector × List Nat => (rec.1, supportMaskOfList rec.2)) ∘ Prod.fst := by
    funext x
    show (x.1.1, supportMaskOfList (sortNat x.1.2)) = _
    rw [supportMaskOfList_perm (sortNat_perm _)]
    rfl
  rw [e, ← List.map_map, List.map_fst_zip hlen]

theorem extend_child_masks (s : CodeState) (delta : List Nat)
    (adds : List (Sector × List Nat)) (σ : Sector) :
    (sectorRows (extendState s delta adds) σ).map (fun r => supportMaskOfList r.support) =
      parentMasks s σ ++ addMasks σ adds := by
  show ((s.rows ++ extendMintedRows s adds).filter (fun r => decide (r.sector = σ))).map _ = _
  rw [List.filter_append, List.map_append]
  congr 1
  have key : ∀ l : List Row,
      (l.filter (fun r => decide (r.sector = σ))).map (fun r => supportMaskOfList r.support) =
        ((l.map (fun r => (r.sector, supportMaskOfList r.support))).filter
          (fun p => decide (p.1 = σ))).map Prod.snd := by
    intro l
    rw [List.filter_map, List.map_map]
    rfl
  have rhs : addMasks σ adds =
      ((adds.map (fun rec => (rec.1, supportMaskOfList rec.2))).filter
        (fun p => decide (p.1 = σ))).map Prod.snd := by
    rw [List.filter_map, List.map_map]
    rfl
  rw [key, rhs, extendMintedRows_pairs]

theorem extendMintedRows_ids (s : CodeState) (adds : List (Sector × List Nat)) :
    (extendMintedRows s adds).map Row.id = mintFresh s.used adds.length := by
  unfold extendMintedRows
  rw [List.map_map]
  have hlen : (mintFresh s.used adds.length).length ≤ adds.length := by
    rw [mintFresh_length]
    exact Nat.le_refl _
  exact List.map_snd_zip hlen

theorem mem_extendMintedRows {s : CodeState} {adds : List (Sector × List Nat)} {r : Row}
    (h : r ∈ extendMintedRows s adds) : ∃ rec ∈ adds, r.support = sortNat rec.2 := by
  unfold extendMintedRows at h
  obtain ⟨⟨rec, i⟩, hm, rfl⟩ := List.mem_map.mp h
  exact ⟨rec, (List.of_mem_zip hm).1, rfl⟩

/-- `E-EXTEND` preserves well-formedness under its applicability premise
    (§4.30). -/
theorem wf_extendState (s : CodeState) (delta : List Nat) (adds : List (Sector × List Nat))
    (hwf : EncodingWellFormed s) (hok : extend_ok s delta adds) :
    EncodingWellFormed (extendState s delta adds) := by
  obtain ⟨hdisj, hndDelta, hrecs, hrun⟩ := hok
  have hndApp : (s.Q ++ delta).Nodup := by
    rw [List.nodup_append]
    refine ⟨hwf.1, hndDelta, fun x hx y hy hxy => ?_⟩
    subst hxy
    exact hdisj x hy (List.contains_iff_mem.mpr hx)
  have hperm : (extendState s delta adds).Q.Perm (s.Q ++ delta) := by
    show (sortNat ((s.Q ++ delta).eraseDups)).Perm (s.Q ++ delta)
    rw [eraseDups_of_nodup _ hndApp]
    exact sortNat_perm _
  have hQ : (extendState s delta adds).Q.Nodup := hperm.nodup_iff.mpr hndApp
  have hused : ∀ r ∈ s.rows, r.id ∈ s.used := fun r hr =>
    List.contains_iff_mem.mp (List.all_eq_true.mp hwf.2.2.1 r.id (List.mem_map.mpr ⟨r, hr, rfl⟩))
  have hrows : (extendState s delta adds).rows = s.rows ++ extendMintedRows s adds := rfl
  have hids : ((extendState s delta adds).rows.map Row.id).Nodup := by
    rw [hrows, List.map_append, extendMintedRows_ids, List.nodup_append]
    refine ⟨hwf.2.1, mintFresh_nodup _ _, fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact mintFresh_not_mem _ _ _ hy (hused r hr)
  -- the three support conditions, for retained and minted rows
  have hsupp : ∀ r ∈ (extendState s delta adds).rows,
      (∀ q ∈ r.support, q ∈ (extendState s delta adds).Q) ∧ r.support.Nodup ∧
        r.support.Pairwise (· ≤ ·) := by
    intro r hr
    rcases List.mem_append.mp (hrows ▸ hr) with h | h
    · refine ⟨fun q hq => hperm.mem_iff.mpr
          (List.mem_append_left _ (supports_subset_of_wf hwf r h q hq)),
        support_nodup_of_wf hwf h,
        of_decide_eq_true (List.all_eq_true.mp hwf.2.2.2.2.2.1 r h)⟩
    · obtain ⟨rec, hrec, he⟩ := mem_extendMintedRows h
      obtain ⟨hnd, _, _, hsub⟩ := hrecs rec hrec
      rw [he]
      refine ⟨fun q hq => hperm.mem_iff.mpr (hsub q ((sortNat_perm _).mem_iff.mp hq)),
        (sortNat_perm _).nodup_iff.mpr hnd, sortNat_sorted _⟩
  have h0 : ExtendInv (parentMasks s) := by
    refine ⟨fun σ => ?_, fun x hx z hz => ?_⟩
    · apply fullRank_label_of_position s.Q hwf.1
      have h := sectorRank_eq_length_of_I2 s hwf.1 hwf.2.1 hwf.2.2.2.2.2.2.2 σ
      unfold FullRank
      rw [List.length_map]
      exact h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
      obtain ⟨ha', haX⟩ := mem_sectorRows ha
      obtain ⟨hb', hbZ⟩ := mem_sectorRows hb
      unfold EvenOverlap
      rw [popcount_labelMasks_parity _ _ (support_nodup_of_wf hwf ha')]
      exact hwf.2.2.2.2.2.2.1 a b ha' hb' haX hbZ
  have hinv : ExtendInv (fun σ => parentMasks s σ ++ addMasks σ adds) := by
    cases hr : extendRun s delta adds with
    | error e =>
        rw [hr] at hrun
        exact hrun.elim
    | ok res => exact extendRun_inv s delta adds res h0 hr
  refine ⟨hQ, hids, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.all_eq_true]
    intro x hx
    apply List.contains_iff_mem.mpr
    show x ∈ s.used ++ mintFresh s.used adds.length
    rw [hrows, List.map_append, extendMintedRows_ids] at hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      exact List.mem_append_left _ (hused r hr)
    · exact List.mem_append_right _ h
  · rw [List.all_eq_true]
    intro r hr
    rw [List.all_eq_true]
    intro q hq
    exact List.contains_iff_mem.mpr ((hsupp r hr).1 q hq)
  · rw [List.all_eq_true]
    intro r hr
    exact decide_eq_true (hsupp r hr).2.1
  · rw [List.all_eq_true]
    intro r hr
    exact decide_eq_true (hsupp r hr).2.2
  · intro rX rZ hX hZ hsX hsZ
    rw [← popcount_labelMasks_parity _ _ (hsupp rX hX).2.1]
    refine hinv.2 _ ?_ _ ?_
    · show _ ∈ parentMasks s Sector.X ++ addMasks Sector.X adds
      rw [← extend_child_masks s delta]
      exact List.mem_map.mpr ⟨rX, List.mem_filter.mpr ⟨hX, decide_eq_true hsX⟩, rfl⟩
    · show _ ∈ parentMasks s Sector.Z ++ addMasks Sector.Z adds
      rw [← extend_child_masks s delta]
      exact List.mem_map.mpr ⟨rZ, List.mem_filter.mpr ⟨hZ, decide_eq_true hsZ⟩, rfl⟩
  · apply i2_of_full_rank (extendState s delta adds) hQ hids
    intro σ
    have h := hinv.1 σ
    dsimp only at h
    rw [← extend_child_masks s delta] at h
    have h' := fullRank_position_of_label (extendState s delta adds).Q hQ _
      (fun r hr => (hsupp r (mem_sectorRows hr).1).1) h
    unfold FullRank at h'
    rw [List.length_map] at h'
    exact h'

/-- `Eval.extend` has no output well-formedness premise (2026-12-11); the
    child's well-formedness is `wf_extendState`. The parent hypothesis is
    kept so the statement is unchanged for its callers. -/
theorem eval_extend_of_wf (s : CodeState) (delta : List Nat) (adds : List (Sector × List Nat))
    (_hwf : EncodingWellFormed s) (hok : extend_ok s delta adds)
    (hcap : MintsWithinCapacity s.used adds.length) :
    Eval (Command.extend delta adds) s (extendState s delta adds) :=
  Eval.extend hok rfl hcap

end CodeCalculus
