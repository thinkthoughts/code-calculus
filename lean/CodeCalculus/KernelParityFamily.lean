import CodeCalculus.KernelSchemata

namespace CodeCalculus

/-!
# A parity family against first-order schemata

`spec/OPERATIONAL_SEMANTICS.md` §4.98.

For `b ≥ 1` and `n ≥ 1` let the *block* be the qubits `[b, b+n)`, and

* `B = {0} ∪ [b, b+n)`, `C = [b, b+n)`, `E = {0}`;
* `L = addStab X B; addStab Z C; delete 0; addStab Z E`;
* `R = addStab X B; delete 0; addStab Z C; addStab Z E`.

`R` deletes the first row before it adds `C`, so it never checks that `C`
commutes with `B`; `L` checks it, and `|B ∩ C| = n`. The final addition of
`E`, whose overlap with `B` is odd, makes both commands fail unless the
deletion removed the row minted for `B`.

What is here:

* **The family** (`parL`, `parR`): `L ≅ R` exactly when `n` is even
  (`cmdEquiv_par_even`, `not_cmdEquiv_par_odd`). The same holds for the
  three-atom prefixes (`not_cmdEquiv_par3_odd`).
* **The class of `L`** (`parClass`): for even `n`, every atom list whose
  command is `≅ L` is `L` or `R`.
* **The critical step** (`not_sysDerivable_par`): a sound law set none of
  whose instances relates `L` to `R`, or their three-atom prefixes, in
  either orientation, does not derive `L = R`. The windows of every other
  step from `L` to `R` are unsound (`not_cmdEquiv_short2`,
  `not_cmdEquiv_short3`).
* **The twin** (`schemata_not_derive_par`): for schemata whose fixed atoms
  avoid qubit `b`, the instance on the critical step, with one more qubit
  `b+n` added to every support that contains `b`, is an instance of the
  odd family, which is unsound. So a finite list of sound schemata derives
  `L = R` only if some schema accepts an instantiation of a critical pair
  and rejects its bumped twin. §4.98 shows by hand that a first-order side
  condition (Variant B of §4.91.4) of quantifier rank `r` cannot do that
  once `n ≥ 2^r` and `b` exceeds its constants.
* **No normal form** (`schemata_no_normal_form_par`): under the same
  hypotheses, no rewriting relation whose steps the system derives gives `L`
  and `R` a common reduct.

Nothing here uses `sorry`, an axiom, or `Classical.choice`.
-/

/-! ## The block -/

/-- `[b, b+n)`, increasing. -/
def blk : Nat → Nat → List Nat
  | _, 0 => []
  | b, n + 1 => b :: blk (b + 1) n

theorem mem_blk : ∀ (b n x : Nat), x ∈ blk b n ↔ b ≤ x ∧ x < b + n
  | _, 0, _ => ⟨fun h => absurd h List.not_mem_nil, fun ⟨h1, h2⟩ => absurd h2 (by omega)⟩
  | b, n + 1, x => by
      show x ∈ b :: blk (b + 1) n ↔ _
      rw [List.mem_cons, mem_blk (b + 1) n x]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · subst h
          exact ⟨Nat.le_refl _, by omega⟩
        · exact ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩
        cases Nat.decEq x b with
        | isTrue h => exact Or.inl h
        | isFalse h => exact Or.inr ⟨by omega, by omega⟩

theorem length_blk : ∀ (b n : Nat), (blk b n).length = n
  | _, 0 => rfl
  | b, n + 1 => by
      show (blk (b + 1) n).length + 1 = n + 1
      rw [length_blk (b + 1) n]

theorem blk_succ : ∀ (b n : Nat), blk b (n + 1) = blk b n ++ [b + n]
  | _, 0 => rfl
  | b, n + 1 => by
      show b :: blk (b + 1) (n + 1) = b :: (blk (b + 1) n ++ [b + (n + 1)])
      rw [blk_succ (b + 1) n, show b + 1 + n = b + (n + 1) by omega]

theorem blk_nodup : ∀ (b n : Nat), (blk b n).Nodup
  | _, 0 => List.nodup_nil
  | b, n + 1 => List.nodup_cons.mpr
      ⟨fun h => by have := (mem_blk (b + 1) n b).mp h; omega, blk_nodup (b + 1) n⟩

theorem blk_sorted : ∀ (b n : Nat), (blk b n).Pairwise (· ≤ ·)
  | _, 0 => List.Pairwise.nil
  | b, n + 1 => List.pairwise_cons.mpr
      ⟨fun y hy => by have := (mem_blk (b + 1) n y).mp hy; omega, blk_sorted (b + 1) n⟩

/-! ## The family -/

/-- `B = {0} ∪ [b, b+n)`. -/
def parB (b n : Nat) : List Nat := 0 :: blk b n

/-- `C = [b, b+n)`. -/
def parC (b n : Nat) : List Nat := blk b n

/-- `E = {0}`. -/
def parE : List Nat := [0]

/-- The atoms of `L`. -/
def parL (b n : Nat) : List KAtom :=
  [KAtom.add Sector.X (parB b n), KAtom.add Sector.Z (parC b n), KAtom.del 0,
    KAtom.add Sector.Z parE]

/-- The atoms of `R`: the deletion moved before the addition of `C`. -/
def parR (b n : Nat) : List KAtom :=
  [KAtom.add Sector.X (parB b n), KAtom.del 0, KAtom.add Sector.Z (parC b n),
    KAtom.add Sector.Z parE]

/-- The first three atoms of `L`. -/
def parL3 (b n : Nat) : List KAtom :=
  [KAtom.add Sector.X (parB b n), KAtom.add Sector.Z (parC b n), KAtom.del 0]

/-- The first three atoms of `R`. -/
def parR3 (b n : Nat) : List KAtom :=
  [KAtom.add Sector.X (parB b n), KAtom.del 0, KAtom.add Sector.Z (parC b n)]

/-- `L` as a command. -/
def parLeft (b n : Nat) : Command := cmdOf (parL b n)

/-- `R` as a command. -/
def parRight (b n : Nat) : Command := cmdOf (parR b n)

theorem parB_nodup {b : Nat} (hb : 1 ≤ b) (n : Nat) : (parB b n).Nodup :=
  List.nodup_cons.mpr ⟨fun h => by have := (mem_blk b n 0).mp h; omega, blk_nodup b n⟩

theorem parB_sorted (b n : Nat) : (parB b n).Pairwise (· ≤ ·) :=
  List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, blk_sorted b n⟩

theorem mem_parB_lt {b n x : Nat} (hn : 1 ≤ n) (h : x ∈ parB b n) : x < b + n := by
  rcases List.mem_cons.mp h with h | h
  · omega
  · exact ((mem_blk b n x).mp h).2

theorem mem_parC_lt {b n x : Nat} (h : x ∈ parC b n) : x < b + n := ((mem_blk b n x).mp h).2

theorem zero_not_mem_parC {b n : Nat} (hb : 1 ≤ b) : 0 ∉ parC b n := fun h => by
  have := (mem_blk b n 0).mp h
  omega

theorem b_mem_parC {b n : Nat} (hn : 1 ≤ n) : b ∈ parC b n := (mem_blk b n b).mpr ⟨Nat.le_refl b, by omega⟩

/-! ## Overlaps -/

theorem cnt_all : ∀ (a : List Nat) (f : Nat → Bool), (∀ q ∈ a, f q = true) → cnt a f = a.length
  | [], _, _ => rfl
  | q :: a, f, h => by
      rw [cnt_cons, cnt_all a f (fun x hx => h x (List.mem_cons_of_mem q hx)),
        h q List.mem_cons_self]
      rfl

/-- `|C ∩ B| = n`. -/
theorem sIS_C_B (b n : Nat) : supportIntersectionSize (parC b n) (parB b n) = n := by
  rw [supportIntersectionSize_eq_cnt]
  exact (cnt_all (parC b n) (fun q => (parB b n).contains q) (fun q hq =>
    List.contains_iff_mem.mpr (List.mem_cons_of_mem 0 hq))).trans (length_blk b n)

/-- `|E ∩ B| = 1`. -/
theorem sIS_E_B (b n : Nat) : supportIntersectionSize parE (parB b n) = 1 := by
  rw [supportIntersectionSize_eq_cnt]
  exact cnt_all parE (fun q => (parB b n).contains q) (fun q hq => by
    rw [List.mem_singleton.mp hq]
    exact List.contains_iff_mem.mpr List.mem_cons_self)

/-! ## States along the runs -/

theorem addState_range (Q : List Nat) (rows : List Row) (j : Nat) (σ : Sector) (S : List Nat) :
    addState ⟨Q, rows, List.range j⟩ σ S = ⟨Q, rows ++ [⟨j, σ, S⟩], List.range (j + 1)⟩ := by
  show CodeState.mk Q (rows ++ [⟨canonicalMint (List.range j), σ, S⟩])
    (List.range j ++ [canonicalMint (List.range j)]) = _
  rw [canonicalMint_range, List.range_succ]

theorem emptyState_eq (m : Nat) : emptyState m = ⟨List.range m, [], List.range 0⟩ := rfl

theorem total_ge_four : 4 ≤ totalIdentifiers := by decide

/-- The mint after the addition of `B` is never `0`. -/
theorem mint2_ne_zero (s : CodeState) (σ : Sector) (S : List Nat) :
    canonicalMint (addState s σ S).used ≠ 0 := by
  intro h0
  have hm : 0 ∉ s.used ++ [canonicalMint s.used] := by
    have := mint_not_mem (s.used ++ [canonicalMint s.used])
    rw [show canonicalMint (s.used ++ [canonicalMint s.used]) = 0 from h0] at this
    exact this
  have h1 : canonicalMint s.used ≠ 0 := fun h =>
    hm (List.mem_append_right _ (by rw [h]; exact List.mem_singleton_self 0))
  have h2 := canonicalMint_least s.used 0 (Nat.pos_of_ne_zero h1)
  exact hm (List.mem_append_left _ (List.contains_iff_mem.mp h2))

/-- Deleting `0` commutes with an addition whose mint is not `0`. -/
theorem delete0_add_comm (u : CodeState) (σ : Sector) (S : List Nat)
    (h : canonicalMint u.used ≠ 0) :
    deleteState (addState u σ S) 0 = addState (deleteState u 0) σ S := by
  show CodeState.mk u.Q ((u.rows ++ [(⟨canonicalMint u.used, σ, S⟩ : Row)]).filter
      (fun row : Row => decide (row.id ≠ 0))) (u.used ++ [canonicalMint u.used]) =
    CodeState.mk u.Q (u.rows.filter (fun row : Row => decide (row.id ≠ 0)) ++
      [(⟨canonicalMint u.used, σ, S⟩ : Row)]) (u.used ++ [canonicalMint u.used])
  rw [List.filter_append, List.filter_cons_of_pos (p := fun row : Row => decide (row.id ≠ 0))
    (show decide (canonicalMint u.used ≠ 0) = true from decide_eq_true h)]
  rfl

/-- The results of `L` and `R` coincide on every input, admitted or not. -/
theorem kRes_par (b n : Nat) (s : CodeState) : kRes s (parL b n) = kRes s (parR b n) := by
  show addState (deleteState (addState (addState s Sector.X (parB b n)) Sector.Z (parC b n)) 0)
      Sector.Z parE =
    addState (addState (deleteState (addState s Sector.X (parB b n)) 0) Sector.Z (parC b n))
      Sector.Z parE
  rw [delete0_add_comm _ _ _ (mint2_ne_zero s Sector.X (parB b n))]

theorem displayed_add_iff (u : CodeState) (σ : Sector) (S : List Nat)
    (h : canonicalMint u.used ≠ 0) :
    DisplayedGenerator 0 (addState u σ S) ↔ DisplayedGenerator 0 u := by
  constructor
  · rintro ⟨row, hrow, hid⟩
    rcases List.mem_append.mp hrow with h1 | h1
    · exact ⟨row, h1, hid⟩
    · rw [List.mem_singleton.mp h1] at hid
      exact absurd hid h
  · rintro ⟨row, hrow, hid⟩
    exact ⟨row, List.mem_append_left _ hrow, hid⟩

/-- A row `(i, X, B)` with `i ≠ 0` blocks the final addition of `E`. -/
theorem not_addE_of_B {u : CodeState} {i b n : Nat}
    (hρ : (⟨i, Sector.X, parB b n⟩ : Row) ∈ u.rows) : ¬ AddPremises u Sector.Z parE := by
  intro hp
  have := hp.2.2.2.1 _ hρ rfl
  rw [sIS_E_B] at this
  exact absurd this (by decide)

/-! ## `L ≅ R` for even `n` -/

theorem par_run_iff {b n : Nat} (hn : n % 2 = 0) {s : CodeState} (hwf : EncodingWellFormed s) :
    KRunOK s (parL b n) ↔ KRunOK s (parR b n) := by
  have eL : KRunOK s (parL b n) ↔ AddPremises s Sector.X (parB b n) ∧
      AddPremises (addState s Sector.X (parB b n)) Sector.Z (parC b n) ∧
      DisplayedGenerator 0 (addState (addState s Sector.X (parB b n)) Sector.Z (parC b n)) ∧
      AddPremises (deleteState (addState (addState s Sector.X (parB b n)) Sector.Z (parC b n)) 0)
        Sector.Z parE :=
    ⟨fun ⟨a1, a2, a3, a4, _⟩ => ⟨a1, a2, a3, a4⟩, fun ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3, a4, trivial⟩⟩
  have eR : KRunOK s (parR b n) ↔ AddPremises s Sector.X (parB b n) ∧
      DisplayedGenerator 0 (addState s Sector.X (parB b n)) ∧
      AddPremises (deleteState (addState s Sector.X (parB b n)) 0) Sector.Z (parC b n) ∧
      AddPremises (addState (deleteState (addState s Sector.X (parB b n)) 0) Sector.Z (parC b n))
        Sector.Z parE :=
    ⟨fun ⟨a1, a2, a3, a4, _⟩ => ⟨a1, a2, a3, a4⟩, fun ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3, a4, trivial⟩⟩
  rw [eL, eR]
  have hm2 := mint2_ne_zero s Sector.X (parB b n)
  have hrows1 : (addState s Sector.X (parB b n)).rows =
      s.rows ++ [⟨canonicalMint s.used, Sector.X, parB b n⟩] := rfl
  generalize addState s Sector.X (parB b n) = s1 at hm2 hrows1 ⊢
  rw [delete0_add_comm s1 _ _ hm2, displayed_add_iff s1 _ _ hm2]
  have hB : (⟨canonicalMint s.used, Sector.X, parB b n⟩ : Row) ∈ s1.rows := by
    rw [hrows1]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  cases Nat.decEq (canonicalMint s.used) 0 with
  | isFalse h1 =>
      -- the row of `B` survives the deletion, and blocks the addition of `E`
      have hB' : (⟨canonicalMint s.used, Sector.X, parB b n⟩ : Row) ∈
          (addState (deleteState s1 0) Sector.Z (parC b n)).rows :=
        List.mem_append_left _ (mem_deleteState_rows.mpr ⟨hB, h1⟩)
      exact ⟨fun ⟨_, _, _, h4⟩ => absurd h4 (not_addE_of_B hB'),
        fun ⟨_, _, _, h4⟩ => absurd h4 (not_addE_of_B hB')⟩
  | isTrue h1 =>
      -- the input has no row `0`; deleting `0` removes the row of `B`
      have hrows : (deleteState s1 0).rows = s.rows := by
        show s1.rows.filter (fun row : Row => decide (row.id ≠ 0)) = s.rows
        rw [hrows1, List.filter_append, h1,
          filter_eq_self_of_all' (p := fun row : Row => decide (row.id ≠ 0)) (fun ρ hρ =>
            decide_eq_true (fun he => mint_not_mem s.used (by
              rw [h1, ← he]
              exact id_mem_used_of_wf hwf hρ))),
          List.filter_cons_of_neg (p := fun row : Row => decide (row.id ≠ 0))
            (show ¬ decide ((0 : Nat) ≠ 0) = true from fun h => (of_decide_eq_true h) rfl),
          List.filter_nil, List.append_nil]
      have hsec : sectorRows s1 Sector.Z = sectorRows (deleteState s1 0) Sector.Z := by
        unfold sectorRows
        rw [hrows, hrows1, List.filter_append]
        show _ ++ [] = _
        rw [List.append_nil]
      have hdisp : DisplayedGenerator 0 s1 := ⟨_, hB, h1⟩
      have hapC : AddPremises s1 Sector.Z (parC b n) ↔
          AddPremises (deleteState s1 0) Sector.Z (parC b n) := by
        constructor
        · intro h
          refine ⟨h.1, h.2.1, h.2.2.1, fun row hrow hs => h.2.2.2.1 row
            (by rw [hrows] at hrow; rw [hrows1]; exact List.mem_append_left _ hrow) hs, ?_,
            h.2.2.2.2.2⟩
          show ¬ inSpanRows s1.Q (sectorRows (deleteState s1 0) Sector.Z) _
          rw [← hsec]
          exact h.2.2.2.2.1
        · intro h
          refine ⟨h.1, h.2.1, h.2.2.1, fun row hrow hs => ?_, ?_, h.2.2.2.2.2⟩
          · rw [hrows1] at hrow
            rcases List.mem_append.mp hrow with h' | h'
            · exact h.2.2.2.1 row (by rw [hrows]; exact h') hs
            · rw [List.mem_singleton.mp h']
              show supportIntersectionSize (parC b n) (parB b n) % 2 = 0
              rw [sIS_C_B]
              exact hn
          · show ¬ inSpanRows s1.Q (sectorRows s1 Sector.Z) _
            rw [hsec]
            exact h.2.2.2.2.1
      exact ⟨fun ⟨h1', h2, _, h4⟩ => ⟨h1', hdisp, hapC.mp h2, h4⟩,
        fun ⟨h1', _, h3, h4⟩ => ⟨h1', hapC.mpr h3, hdisp, h4⟩⟩

/-- **`L ≅ R` for even `n`.** -/
theorem cmdEquiv_par_even {b n : Nat} (hn : n % 2 = 0) : CmdEquiv (parLeft b n) (parRight b n) :=
  cmdEquiv_cmdOf_iff.mpr (fun _ hs =>
    ⟨par_run_iff hn hs, fun _ _ => codeStateEquiv_of_eq (kRes_par b n _)⟩)

/-! ## Runs on the empty state -/

theorem total_gt (j : Nat) (h : j < 4) : j < totalIdentifiers :=
  Nat.lt_of_lt_of_le h total_ge_four

theorem no_rows_fresh {Q : List Nat} {σ : Sector} {S : List Nat} {q j : Nat}
    (hq : q ∈ Q) (hqS : q ∈ S) : ¬ InSpanF Q (sectorRows ⟨Q, [], List.range j⟩ σ)
      (fun x => S.contains x) :=
  not_inSpanF_of_fresh hq (List.contains_iff_mem.mpr hqS)
    (fun _ hr => absurd (mem_sectorRows_sw.mp hr).1 List.not_mem_nil)

/-- `R` is defined on the empty state `[0, b+n)`. -/
theorem kRunOK_parR_empty {b n : Nat} (hb : 1 ≤ b) (hn : 1 ≤ n) :
    KRunOK (emptyState (b + n)) (parR b n) := by
  rw [emptyState_eq]
  refine ⟨addPremises_mk (fun q hq => List.mem_range.mpr (mem_parB_lt hn hq)) (parB_nodup hb n)
    (parB_sorted b n) (fun _ h => absurd h List.not_mem_nil)
    (no_rows_fresh (List.mem_range.mpr (by omega)) List.mem_cons_self)
    (by rw [canonicalMint_range]; exact total_gt 0 (by decide)), ?_⟩
  rw [addState_range]
  refine ⟨⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩, ?_⟩
  rw [show deleteState (⟨List.range (b + n), [] ++ [⟨0, Sector.X, parB b n⟩], List.range (0 + 1)⟩ :
      CodeState) 0 = ⟨List.range (b + n), [], List.range 1⟩ from rfl]
  refine ⟨addPremises_mk (fun q hq => List.mem_range.mpr (mem_parC_lt hq)) (blk_nodup b n)
    (blk_sorted b n) (fun _ h => absurd h List.not_mem_nil)
    (no_rows_fresh (List.mem_range.mpr (by omega)) (b_mem_parC hn))
    (by rw [canonicalMint_range]; exact total_gt 1 (by decide)), ?_⟩
  rw [addState_range]
  refine ⟨addPremises_mk (fun q hq => List.mem_range.mpr (by
      rw [List.mem_singleton.mp hq]; omega)) (single_nodup 0) (single_sorted 0) ?_ ?_
    (by rw [canonicalMint_range]; exact total_gt 2 (by decide)), trivial⟩
  · intro row hrow hs
    rcases List.mem_append.mp hrow with h | h
    · exact absurd h List.not_mem_nil
    · rw [List.mem_singleton.mp h] at hs
      exact absurd hs (fun h => Sector.noConfusion h)
  · refine not_inSpanF_of_fresh (q := 0) (List.mem_range.mpr (by omega))
      (contains_single_self 0) (fun r hr => ?_)
    rcases List.mem_append.mp (mem_sectorRows_sw.mp hr).1 with h | h
    · exact absurd h List.not_mem_nil
    · rw [List.mem_singleton.mp h]
      exact zero_not_mem_parC hb

/-- The second atom of `L` fails on the empty state when `n` is odd. -/
theorem not_kRunOK_parL3_odd {b n : Nat} (hn : n % 2 = 1) (w : List KAtom) :
    ¬ KRunOK (emptyState (b + n))
      (KAtom.add Sector.X (parB b n) :: KAtom.add Sector.Z (parC b n) :: w) := by
  rintro ⟨_, h2, _⟩
  have := h2.2.2.2.1 ⟨canonicalMint [], Sector.X, parB b n⟩
    (List.mem_append_right _ (List.mem_singleton_self _)) rfl
  change supportIntersectionSize (parC b n) (parB b n) % 2 = 0 at this
  rw [sIS_C_B, hn] at this
  exact absurd this (by decide)

/-- **`L ≇ R` for odd `n`.** -/
theorem not_cmdEquiv_par_odd {b n : Nat} (hb : 1 ≤ b) (hn : n % 2 = 1) :
    ¬ CmdEquiv (cmdOf (parL b n)) (cmdOf (parR b n)) := fun h =>
  not_kRunOK_parL3_odd hn _ ((cmdEquiv_cmdOf_iff.mp h _ (emptyState_wf _)).1.mpr
    (kRunOK_parR_empty hb (by omega)))

/-- The three-atom prefixes are not equivalent for odd `n` either. -/
theorem not_cmdEquiv_par3_odd {b n : Nat} (hb : 1 ≤ b) (hn : n % 2 = 1) :
    ¬ CmdEquiv (cmdOf (parL3 b n)) (cmdOf (parR3 b n)) := fun h =>
  not_kRunOK_parL3_odd hn _ ((cmdEquiv_cmdOf_iff.mp h _ (emptyState_wf _)).1.mpr
    ((kRunOK_append (parR3 b n) [KAtom.add Sector.Z parE] _).mp
      (kRunOK_parR_empty hb (by omega))).1)

/-! ## The windows that move the deletion without the first atom -/

/-- `addStab Z C; delete 0`. -/
def parS2L (b n : Nat) : List KAtom := [KAtom.add Sector.Z (parC b n), KAtom.del 0]

/-- `delete 0; addStab Z C`. -/
def parS2R (b n : Nat) : List KAtom := [KAtom.del 0, KAtom.add Sector.Z (parC b n)]

/-- `addStab Z C; delete 0; addStab Z E`. -/
def parS3L (b n : Nat) : List KAtom :=
  [KAtom.add Sector.Z (parC b n), KAtom.del 0, KAtom.add Sector.Z parE]

/-- `delete 0; addStab Z C; addStab Z E`. -/
def parS3R (b n : Nat) : List KAtom :=
  [KAtom.del 0, KAtom.add Sector.Z (parC b n), KAtom.add Sector.Z parE]

theorem kRunOK_parS3L_empty {b n : Nat} (hb : 1 ≤ b) (hn : 1 ≤ n) :
    KRunOK (emptyState (b + n)) (parS3L b n) := by
  rw [emptyState_eq]
  refine ⟨addPremises_mk (fun q hq => List.mem_range.mpr (mem_parC_lt hq)) (blk_nodup b n)
    (blk_sorted b n) (fun _ h => absurd h List.not_mem_nil)
    (no_rows_fresh (List.mem_range.mpr (by omega)) (b_mem_parC hn))
    (by rw [canonicalMint_range]; exact total_gt 0 (by decide)), ?_⟩
  rw [addState_range]
  refine ⟨⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩, ?_⟩
  rw [show deleteState (⟨List.range (b + n), [] ++ [⟨0, Sector.Z, parC b n⟩], List.range (0 + 1)⟩ :
      CodeState) 0 = ⟨List.range (b + n), [], List.range 1⟩ from rfl]
  exact ⟨addPremises_mk (fun q hq => List.mem_range.mpr (by
      rw [List.mem_singleton.mp hq]; omega)) (single_nodup 0) (single_sorted 0)
    (fun _ h => absurd h List.not_mem_nil)
    (no_rows_fresh (List.mem_range.mpr (by omega)) List.mem_cons_self)
    (by rw [canonicalMint_range]; exact total_gt 1 (by decide)), trivial⟩

theorem not_kRunOK_del_empty (m : Nat) (w : List KAtom) :
    ¬ KRunOK (emptyState m) (KAtom.del 0 :: w) := fun ⟨⟨_, h, _⟩, _⟩ => absurd h List.not_mem_nil

theorem not_cmdEquiv_short2 {b n : Nat} (hb : 1 ≤ b) (hn : 1 ≤ n) :
    ¬ CmdEquiv (cmdOf (parS2L b n)) (cmdOf (parS2R b n)) := fun h =>
  not_kRunOK_del_empty (b + n) _ ((cmdEquiv_cmdOf_iff.mp h _ (emptyState_wf _)).1.mp
    ((kRunOK_append (parS2L b n) [KAtom.add Sector.Z parE] _).mp
      (kRunOK_parS3L_empty hb hn)).1)

theorem not_cmdEquiv_short3 {b n : Nat} (hb : 1 ≤ b) (hn : 1 ≤ n) :
    ¬ CmdEquiv (cmdOf (parS3L b n)) (cmdOf (parS3R b n)) := fun h =>
  not_kRunOK_del_empty (b + n) _ ((cmdEquiv_cmdOf_iff.mp h _ (emptyState_wf _)).1.mp
    (kRunOK_parS3L_empty hb hn))

/-! ## The probe: one more `Z` row `(N, {q, f})` on a fresh qubit `f` -/

/-- `u` with one more qubit `f` and one more `Z` row `(N, {q, f})`. -/
def extStateZ (f N q : Nat) (u : CodeState) : CodeState :=
  ⟨u.Q ++ [f], ⟨N, Sector.Z, [q, f]⟩ :: u.rows, N :: u.used⟩

/-- A run whose `X` additions avoid `q` survives the extra row. -/
theorem kRunOK_extZ (f N q : Nat) : ∀ (l : List KAtom) (u : CodeState) (j : Nat),
    EncodingWellFormed u → u.used = List.range j → j + l.length ≤ N → f ∉ u.Q →
    (∀ x ∈ kAdds l, x.1 = Sector.X → q ∉ x.2) → KRunOK u l → KRunOK (extStateZ f N q u) l
  | [], _, _, _, _, _, _, _, _ => trivial
  | KAtom.del r :: l, u, j, hwf, hu, hN, hf, hX, ⟨hd, hrest⟩ => by
      have hN' : j + (l.length + 1) ≤ N := hN
      have hr : r ≠ N := by
        obtain ⟨row, hrow, hrid⟩ := hd
        have h1 := id_mem_used_of_wf hwf hrow
        rw [hu, hrid] at h1
        have h2 := List.mem_range.mp h1
        omega
      refine ⟨?_, ?_⟩
      · obtain ⟨row, hrow, hrid⟩ := hd
        exact ⟨row, List.mem_cons_of_mem _ hrow, hrid⟩
      · have heq : deleteState (extStateZ f N q u) r = extStateZ f N q (deleteState u r) := by
          show CodeState.mk (u.Q ++ [f]) ((⟨N, Sector.Z, [q, f]⟩ :: u.rows).filter
            (fun row : Row => decide (row.id ≠ r))) (N :: u.used) = _
          rw [List.filter_cons_of_pos (p := fun row : Row => decide (row.id ≠ r))
            (show decide (N ≠ r) = true from decide_eq_true (Ne.symm hr))]
          rfl
        rw [heq]
        exact kRunOK_extZ f N q l (deleteState u r) j (wf_deleteState u r hwf) hu (by omega) hf
          hX hrest
  | KAtom.add σ S :: l, u, j, hwf, hu, hN, hf, hX, ⟨hp, hrest⟩ => by
      have hN' : j + (l.length + 1) ≤ N := hN
      have hm : canonicalMint u.used = j := by rw [hu, canonicalMint_range]
      have hm' : canonicalMint (N :: u.used) = j := by
        refine canonicalMint_eq_of (fun n hn => List.mem_cons_of_mem _ ?_) (fun h => ?_)
        · rw [hu]
          exact List.mem_range.mpr hn
        · rcases List.mem_cons.mp h with h | h
          · omega
          · rw [hu] at h
            exact Nat.lt_irrefl j (List.mem_range.mp h)
      have hsupp : ∀ ρ ∈ u.rows, f ∉ ρ.support := fun ρ hρ hfρ =>
        hf (List.contains_iff_mem.mp
          (List.all_eq_true.mp (List.all_eq_true.mp hwf.2.2.2.1 ρ hρ) f hfρ))
      have hSf : f ∉ S := fun h => hf (hp.1 f h)
      refine ⟨addPremises_mk (fun x hx => List.mem_append_left _ (hp.1 x hx)) hp.2.1 hp.2.2.1
        ?_ ?_ ?_, ?_⟩
      · intro row hrow hsec
        rcases List.mem_cons.mp hrow with h | h
        · rw [h] at hsec
          have hσ : σ = Sector.X := by
            cases σ with
            | X => rfl
            | Z => exact absurd hsec (fun h => Sector.noConfusion h)
          have hqS : q ∉ S := hX (σ, S) List.mem_cons_self hσ
          rw [h]
          show supportIntersectionSize S [q, f] % 2 = 0
          rw [supportIntersectionSize_eq_cnt, cnt_pair_zero (q := q) (n := f) S (fun x hx =>
            ⟨fun e => hqS (e ▸ hx), fun e => hSf (e ▸ hx)⟩)]
        · exact hp.2.2.2.1 row h hsec
      · intro hspan
        have hspan' : InSpanF (u.Q ++ [f])
            (⟨N, Sector.Z, [q, f]⟩ :: sectorRows u σ) (fun x => S.contains x) :=
          inSpanF_mono (fun ρ hρ => by
            obtain ⟨h1, h2⟩ := mem_sectorRows_sw.mp hρ
            rcases List.mem_cons.mp h1 with h | h
            · rw [h]
              exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (mem_sectorRows_sw.mpr ⟨h, h2⟩)) hspan
        rcases inSpanF_cons_cases hspan' with h | h
        · obtain ⟨c, hc⟩ := h
          exact span_of_addPremises hp ⟨c, fun x hx => hc x (List.mem_append_left _ hx)⟩
        · obtain ⟨c, hc⟩ := h
          have h1 := hc f (List.mem_append_right _ (List.mem_singleton_self f))
          rw [comboAt_eq_false_of_fresh _ c (fun r hr => hsupp r (mem_sectorRows_sw.mp hr).1)]
            at h1
          change false = (S.contains f != [q, f].contains f) at h1
          rw [contains_false_of_not_mem hSf, show [q, f].contains f = true from
            List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.mem_singleton_self f))] at h1
          exact absurd h1 (by decide)
      · show canonicalMint (N :: u.used) < totalIdentifiers
        rw [hm', ← hm]
        exact hp.2.2.2.2.2
      · have heq : addState (extStateZ f N q u) σ S =
            extStateZ f N q (addState u σ S) := by
          show CodeState.mk (u.Q ++ [f])
            ((⟨N, Sector.Z, [q, f]⟩ :: u.rows) ++ [⟨canonicalMint (N :: u.used), σ, S⟩])
            ((N :: u.used) ++ [canonicalMint (N :: u.used)]) =
            CodeState.mk (u.Q ++ [f])
            (⟨N, Sector.Z, [q, f]⟩ :: (u.rows ++ [⟨canonicalMint u.used, σ, S⟩]))
            (N :: (u.used ++ [canonicalMint u.used]))
          rw [hm', hm]
          rfl
        rw [heq]
        exact kRunOK_extZ f N q l (addState u σ S) (j + 1) (wf_addState_of_premises hwf hp)
          (by show u.used ++ [canonicalMint u.used] = _; rw [hm, hu, List.range_succ])
          (by omega) hf (fun x hx => hX x (List.mem_cons_of_mem _ hx)) hrest

/-- The probe is well-formed. -/
theorem extStateZ_empty_wf {n N q : Nat} (hq : q < n) :
    EncodingWellFormed (extStateZ n N q (emptyState n)) := by
  have hQ : List.range n ++ [n] = List.range (n + 1) := (List.range_succ).symm
  have hrow : ∀ ρ, ρ ∈ (extStateZ n N q (emptyState n)).rows → ρ = ⟨N, Sector.Z, [q, n]⟩ :=
    fun ρ h => List.mem_singleton.mp h
  have hids : ((extStateZ n N q (emptyState n)).rows.map Row.id).Nodup := single_nodup N
  refine ⟨?_, hids, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (List.range n ++ [n]).Nodup
    rw [hQ]
    exact nodup_range_cf (n + 1)
  · refine List.all_eq_true.mpr (fun x hx => ?_)
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
    rw [hrow ρ hρ]
    exact List.contains_iff_mem.mpr (List.mem_singleton_self N)
  · refine List.all_eq_true.mpr (fun ρ hρ => List.all_eq_true.mpr (fun x hx => ?_))
    rw [hrow ρ hρ] at hx
    refine List.contains_iff_mem.mpr ?_
    show x ∈ List.range n ++ [n]
    rcases List.mem_cons.mp hx with h | h
    · rw [h]
      exact List.mem_append_left _ (List.mem_range.mpr hq)
    · exact List.mem_append_right _ h
  · refine List.all_eq_true.mpr (fun ρ hρ => ?_)
    rw [hrow ρ hρ]
    exact decide_eq_true (List.nodup_cons.mpr ⟨mem_single_ne (Nat.ne_of_lt hq), single_nodup n⟩)
  · refine List.all_eq_true.mpr (fun ρ hρ => ?_)
    rw [hrow ρ hρ]
    exact decide_eq_true (List.pairwise_cons.mpr
      ⟨fun b hb => by rw [List.mem_singleton.mp hb]; exact Nat.le_of_lt hq,
        List.pairwise_singleton _ n⟩)
  · intro rX rZ hX _ hsX _
    rw [hrow rX hX] at hsX
    exact Sector.noConfusion hsX
  · intro row hr
    unfold IndependentGenerator
    rw [rowById_of_mem _ hids row hr]
    refine not_inSpanRows_of_fresh (q := q) (List.mem_append_left _ (List.mem_range.mpr hq))
      (by rw [hrow row hr]; exact List.mem_cons_self) ?_
    intro r hr' _
    obtain ⟨hr1, hne⟩ := List.mem_filter.mp hr'
    have hne' : r.id ≠ row.id := (of_decide_eq_true hne).2
    exact hne' (by rw [hrow r hr1, hrow row hr])

/-- On the probe, an `X` addition whose support holds `q` but not `f` fails. -/
theorem not_addX_probe {f N q : Nat} {u : CodeState} {S : List Nat} (hqS : q ∈ S) (hfS : f ∉ S)
    (hnd : S.Nodup) : ¬ AddPremises (extStateZ f N q u) Sector.X S := fun hp => by
  have h1 := hp.2.2.2.1 ⟨N, Sector.Z, [q, f]⟩ List.mem_cons_self rfl
  change supportIntersectionSize S [q, f] % 2 = 0 at h1
  rw [supportIntersectionSize_eq_cnt, cnt_pair_one S hnd hqS hfS] at h1
  exact absurd h1 (by decide)

/-! ## The class of `L`: list facts -/

theorem length_kAdds_kLits : ∀ (l : List KAtom), l.length = (kAdds l).length + (kLits l).length
  | [] => rfl
  | KAtom.del r :: l => by
      show l.length + 1 = (kAdds l).length + ((kLits l).length + 1)
      rw [length_kAdds_kLits l, Nat.add_assoc]
  | KAtom.add σ S :: l => by
      show l.length + 1 = ((kAdds l).length + 1) + (kLits l).length
      rw [length_kAdds_kLits l]
      omega

/-- On an admitted run, the deleted literals are distinct, and each is an
    identifier displayed at the start or one minted along the run. -/
theorem kLits_run : ∀ (l : List KAtom) (u : CodeState) (j : Nat), u.used = List.range j →
    (∀ ρ ∈ u.rows, ρ.id < j) → KRunOK u l →
    (kLits l).Nodup ∧ ∀ r ∈ kLits l,
      (∃ ρ ∈ u.rows, ρ.id = r) ∨ (j ≤ r ∧ r < j + (kAdds l).length)
  | [], _, _, _, _, _ => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | KAtom.del r :: l, u, j, hu, hid, ⟨hd, hrest⟩ => by
      obtain ⟨hnd, hb⟩ := kLits_run l (deleteState u r) j hu
        (fun ρ hρ => hid ρ (mem_deleteState_rows.mp hρ).1) hrest
      have hrj : r < j := by
        obtain ⟨row, hrow, hrid⟩ := hd
        rw [← hrid]
        exact hid row hrow
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, fun r' hr' => ?_⟩
      · rcases hb r hm with ⟨ρ, hρ, he⟩ | ⟨h1, _⟩
        · exact (mem_deleteState_rows.mp hρ).2 he
        · omega
      · rcases List.mem_cons.mp hr' with e | e
        · rw [e]
          exact Or.inl hd
        · rcases hb r' e with ⟨ρ, hρ, he⟩ | h
          · exact Or.inl ⟨ρ, (mem_deleteState_rows.mp hρ).1, he⟩
          · exact Or.inr h
  | KAtom.add σ S :: l, u, j, hu, hid, ⟨_, hrest⟩ => by
      have hm : canonicalMint u.used = j := by rw [hu, canonicalMint_range]
      obtain ⟨hnd, hb⟩ := kLits_run l (addState u σ S) (j + 1)
        (by show u.used ++ [canonicalMint u.used] = _; rw [hm, hu, List.range_succ])
        (fun ρ hρ => by
          rcases List.mem_append.mp hρ with h | h
          · exact Nat.lt_succ_of_lt (hid ρ h)
          · rw [List.mem_singleton.mp h]
            show canonicalMint u.used < j + 1
            rw [hm]
            exact Nat.lt_succ_self j) hrest
      refine ⟨hnd, fun r hr => ?_⟩
      have hlen : (kAdds (KAtom.add σ S :: l)).length = (kAdds l).length + 1 := rfl
      rw [hlen]
      rcases hb r hr with ⟨ρ, hρ, he⟩ | ⟨h1, h2⟩
      · rcases List.mem_append.mp hρ with h | h
        · exact Or.inl ⟨ρ, h, he⟩
        · rw [List.mem_singleton.mp h] at he
          have : r = j := by rw [← he]; exact hm
          exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩

theorem lits_eq_zero : ∀ {L : List Nat}, (∀ r ∈ L, r = 0) → L.Nodup → 0 ∈ L → L = [0]
  | [], _, _, h => absurd h List.not_mem_nil
  | [a], hz, _, _ => by rw [hz a List.mem_cons_self]
  | a :: c :: L, hz, hnd, _ => by
      have ha := hz a List.mem_cons_self
      have hc := hz c (List.mem_cons_of_mem _ List.mem_cons_self)
      exact absurd (List.mem_cons_self (a := c) (l := L))
        (fun hm => (List.nodup_cons.mp hnd).1 (by rw [ha, ← hc]; exact hm))

theorem eq_map_of_noLits : ∀ (l : List KAtom), kLits l = [] →
    l = (kAdds l).map (fun x => KAtom.add x.1 x.2)
  | [], _ => rfl
  | KAtom.del _ :: _, h => absurd h (List.cons_ne_nil _ _)
  | KAtom.add σ S :: l, h => by
      show KAtom.add σ S :: l = KAtom.add σ S :: (kAdds l).map _
      rw [← eq_map_of_noLits l h]

theorem pair_inj {σ τ : Sector} {S T : List Nat} {A B : List (Sector × List Nat)}
    (h : (σ, S) :: A = (τ, T) :: B) : σ = τ ∧ S = T ∧ A = B :=
  ⟨(Prod.mk.inj (List.cons.inj h).1).1, (Prod.mk.inj (List.cons.inj h).1).2, (List.cons.inj h).2⟩

/-- The three places for the deletion. -/
theorem shape_tail {C E : List Nat} : ∀ {t : List KAtom},
    kAdds t = [(Sector.Z, C), (Sector.Z, E)] → kLits t = [0] →
    t = [KAtom.del 0, KAtom.add Sector.Z C, KAtom.add Sector.Z E] ∨
    t = [KAtom.add Sector.Z C, KAtom.del 0, KAtom.add Sector.Z E] ∨
    t = [KAtom.add Sector.Z C, KAtom.add Sector.Z E, KAtom.del 0]
  | [], hA, _ => absurd hA (fun h => List.cons_ne_nil _ _ h.symm)
  | KAtom.del r :: t', hA, hL => by
      have hr : r = 0 := (List.cons.inj hL).1
      have hL' : kLits t' = [] := (List.cons.inj hL).2
      have ht := eq_map_of_noLits t' hL'
      change kAdds t' = _ at hA
      rw [hA] at ht
      rw [hr, ht]
      exact Or.inl rfl
  | KAtom.add σ S :: t', hA, hL => by
      obtain ⟨hσ, hS, hA'⟩ := pair_inj hA
      change kLits t' = [0] at hL
      subst hσ hS
      match t', hA', hL with
      | [], h, _ => exact absurd h (fun h => List.cons_ne_nil _ _ h.symm)
      | KAtom.del r :: t'', hA'', hL'' =>
          have hr : r = 0 := (List.cons.inj hL'').1
          have ht := eq_map_of_noLits t'' (List.cons.inj hL'').2
          change kAdds t'' = _ at hA''
          rw [hA''] at ht
          rw [hr, ht]
          exact Or.inr (Or.inl rfl)
      | KAtom.add σ' S' :: t'', hA'', hL'' =>
          obtain ⟨hσ', hS', hA3⟩ := pair_inj hA''
          subst hσ' hS'
          change kLits t'' = [0] at hL''
          match t'', hA3, hL'' with
          | [], _, h => exact absurd h (fun h => List.cons_ne_nil _ _ h.symm)
          | KAtom.add _ _ :: _, h, _ => exact absurd h (List.cons_ne_nil _ _)
          | KAtom.del r :: t3, hA4, hL4 =>
              have hr : r = 0 := (List.cons.inj hL4).1
              have ht := eq_map_of_noLits t3 (List.cons.inj hL4).2
              change kAdds t3 = [] at hA4
              rw [hA4] at ht
              rw [hr, ht]
              exact Or.inr (Or.inr rfl)

theorem pairwise_lt_of : ∀ {S : List Nat}, S.Nodup → S.Pairwise (· ≤ ·) → S.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | _ :: _, hnd, hle => List.pairwise_cons.mpr
      ⟨fun y hy => Nat.lt_of_le_of_ne ((List.pairwise_cons.mp hle).1 y hy)
        (fun e => (List.nodup_cons.mp hnd).1 (e ▸ hy)),
        pairwise_lt_of (List.nodup_cons.mp hnd).2 (List.pairwise_cons.mp hle).2⟩

theorem eq_of_sorted_mem : ∀ {S T : List Nat}, S.Pairwise (· < ·) → T.Pairwise (· < ·) →
    (∀ q, q ∈ S ↔ q ∈ T) → S = T
  | [], [], _, _, _ => rfl
  | [], c :: _, _, _, h => absurd ((h c).mpr List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, h => absurd ((h a).mp List.mem_cons_self) List.not_mem_nil
  | a :: S, c :: T, hS, hT, h => by
      have hS' := List.pairwise_cons.mp hS
      have hT' := List.pairwise_cons.mp hT
      have hac : a = c := by
        rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with e | e
        · exact e
        · rcases List.mem_cons.mp ((h c).mpr List.mem_cons_self) with e' | e'
          · exact e'.symm
          · have h1 := hT'.1 a e
            have h2 := hS'.1 c e'
            omega
      subst hac
      have hrest : S = T := eq_of_sorted_mem hS'.2 hT'.2 (fun q => ⟨fun hq => ?_, fun hq => ?_⟩)
      · rw [hrest]
      · rcases List.mem_cons.mp ((h q).mp (List.mem_cons_of_mem _ hq)) with e | e
        · have := hS'.1 q hq
          omega
        · exact e
      · rcases List.mem_cons.mp ((h q).mpr (List.mem_cons_of_mem _ hq)) with e | e
        · have := hT'.1 q hq
          omega
        · exact e

/-! ## The class of `L` -/

/-- An atom list is in the class of `L` when its command is `≅ L`. -/
def InP (b n : Nat) (l : List KAtom) : Prop := CmdEquiv (cmdOf l) (parLeft b n)

theorem kRunOK_parL_empty {b n : Nat} (hb : 1 ≤ b) (hn : n % 2 = 0) (hn1 : 1 ≤ n) :
    KRunOK (emptyState (b + n)) (parL b n) :=
  (par_run_iff hn (emptyState_wf _)).mpr (kRunOK_parR_empty hb hn1)

theorem kRes_parL_empty (b n : Nat) :
    kRes (emptyState (b + n)) (parL b n) =
      ⟨List.range (b + n), [⟨1, Sector.Z, parC b n⟩, ⟨2, Sector.Z, parE⟩], List.range 3⟩ := by
  rw [kRes_par]
  show addState (addState (deleteState (addState (emptyState (b + n)) Sector.X (parB b n)) 0)
    Sector.Z (parC b n)) Sector.Z parE = _
  rw [emptyState_eq, addState_range,
    show deleteState (⟨List.range (b + n), [] ++ [⟨0, Sector.X, parB b n⟩], List.range (0 + 1)⟩ :
      CodeState) 0 = ⟨List.range (b + n), [], List.range 1⟩ from rfl, addState_range,
    addState_range]
  rfl

theorem inP_run {b n : Nat} (hb : 1 ≤ b) (hn : n % 2 = 0) (hn1 : 1 ≤ n) {l : List KAtom}
    (h : InP b n l) : KRunOK (emptyState (b + n)) l :=
  (cmdEquiv_cmdOf_iff.mp h _ (emptyState_wf _)).1.mpr (kRunOK_parL_empty hb hn hn1)

/-- A run on the empty state, moved to the probe. -/
theorem probe_run {b n q : Nat} (_hq : q < b + n) {w : List KAtom} (hlen : w.length ≤ 4)
    (hX : ∀ x ∈ kAdds w, x.1 = Sector.X → q ∉ x.2) (hw : KRunOK (emptyState (b + n)) w) :
    KRunOK (extStateZ (b + n) 4 q (emptyState (b + n))) w :=
  kRunOK_extZ (b + n) 4 q w _ 0 (emptyState_wf _) rfl (by omega)
    (fun h => Nat.lt_irrefl _ (List.mem_range.mp h)) hX hw


/-- **The class of `L`.** For even `n`, an atom list whose command is `≅ L`
    is `L` or `R`. -/
theorem parClass {b n : Nat} (hb : 1 ≤ b) (hn : n % 2 = 0) (hn1 : 1 ≤ n) {l : List KAtom}
    (h : InP b n l) : l = parL b n ∨ l = parR b n := by
  have hag : ∀ v, EncodingWellFormed v → KAgree l (parL b n) v := cmdEquiv_cmdOf_iff.mp h
  have hwe := emptyState_wf (b + n)
  have hLe := kRunOK_parL_empty hb hn hn1
  have hle : KRunOK (emptyState (b + n)) l := (hag _ hwe).1.mpr hLe
  have heq := (hag _ hwe).2 hle hLe
  rw [kRes_parL_empty] at heq
  obtain ⟨hU, hR⟩ := kRes_structure l (emptyState (b + n)) 0 rfl
    (fun ρ hρ => absurd hρ List.not_mem_nil) hle
  -- three additions (Step 1 of §4.91.2 on the empty state)
  have hu : ∀ x, x ∈ List.range (0 + (kAdds l).length) ↔ x < 3 := fun x => by
    rw [← hU, codeStateEquiv_used_mem heq x]
    exact List.mem_range
  have hlen : (kAdds l).length = 3 := by
    have h2 := List.mem_range.mp ((hu 2).mpr (by decide))
    rcases Nat.lt_or_ge (kAdds l).length 4 with h4 | h4
    · omega
    · exact absurd ((hu 3).mp (List.mem_range.mpr (by omega))) (by decide)
  have hrows : ∀ ρ, ρ ∈ (kRes (emptyState (b + n)) l).rows ↔
      ρ = ⟨1, Sector.Z, parC b n⟩ ∨ ρ = ⟨2, Sector.Z, parE⟩ := fun ρ => by
    rw [codeStateEquiv_rows_mem heq ρ]
    show ρ ∈ [_, _] ↔ _
    rw [List.mem_cons, List.mem_singleton]
  have hmint : ∀ ρ, ρ ∈ (kRes (emptyState (b + n)) l).rows →
      ρ ∈ mintedFrom 0 (kAdds l) ∧ ρ.id ∉ kLits l := fun ρ hρ => by
    obtain ⟨h1, h2⟩ := (hR ρ).mp hρ
    rcases h1 with h1 | h1
    · exact absurd h1 List.not_mem_nil
    · exact ⟨h1, h2⟩
  obtain ⟨hnd, hbd⟩ := kLits_run l (emptyState (b + n)) 0 rfl
    (fun ρ hρ => absurd hρ List.not_mem_nil) hle
  -- the first atom is an addition
  obtain ⟨σ, D, t, rfl⟩ : ∃ σ D t, l = KAtom.add σ D :: t := by
    cases l with
    | nil => exact absurd hlen (by decide)
    | cons a t =>
      cases a with
      | del r =>
          obtain ⟨⟨_, hm, _⟩, _⟩ := hle
          exact absurd hm List.not_mem_nil
      | add σ D => exact ⟨σ, D, t, rfl⟩
  have hlt : (kAdds t).length = 2 := by
    change (kAdds t).length + 1 = 3 at hlen
    omega
  obtain ⟨⟨s1, S1⟩, ⟨s2, S2⟩, hA⟩ : ∃ x1 x2, kAdds t = [x1, x2] := by
    cases hA : kAdds t with
    | nil => rw [hA] at hlt; simp at hlt
    | cons x1 t1 =>
      cases t1 with
      | nil => rw [hA] at hlt; simp at hlt
      | cons x2 t2 =>
        cases t2 with
        | nil => exact ⟨x1, x2, rfl⟩
        | cons _ _ => rw [hA] at hlt; simp at hlt
  have hA0 : mintedFrom 0 (kAdds (KAtom.add σ D :: t)) =
      [⟨0, σ, D⟩, ⟨1, s1, S1⟩, ⟨2, s2, S2⟩] := by
    show mintedFrom 0 ((σ, D) :: kAdds t) = _
    rw [hA]
    rfl
  have hm1 := hmint _ ((hrows _).mpr (Or.inl rfl))
  have hm2 := hmint _ ((hrows _).mpr (Or.inr rfl))
  rw [hA0] at hm1 hm2
  -- the second and third additions are `Z C` and `Z E`
  have hx1 : s1 = Sector.Z ∧ S1 = parC b n := by
    rcases List.mem_cons.mp hm1.1 with e | e
    · exact absurd (Row.mk.inj e).1 (by decide)
    rcases List.mem_cons.mp e with e | e
    · exact ⟨(Row.mk.inj e).2.1.symm, (Row.mk.inj e).2.2.symm⟩
    rcases List.mem_cons.mp e with e | e
    · exact absurd (Row.mk.inj e).1 (by decide)
    · exact absurd e List.not_mem_nil
  have hx2 : s2 = Sector.Z ∧ S2 = parE := by
    rcases List.mem_cons.mp hm2.1 with e | e
    · exact absurd (Row.mk.inj e).1 (by decide)
    rcases List.mem_cons.mp e with e | e
    · exact absurd (Row.mk.inj e).1 (by decide)
    rcases List.mem_cons.mp e with e | e
    · exact ⟨(Row.mk.inj e).2.1.symm, (Row.mk.inj e).2.2.symm⟩
    · exact absurd e List.not_mem_nil
  obtain ⟨rfl, rfl⟩ := hx1
  obtain ⟨rfl, rfl⟩ := hx2
  -- the deleted literals are exactly `[0]`
  have h0 : 0 ∈ kLits t := by
    match (inferInstance : Decidable (0 ∈ kLits t)) with
    | isTrue h => exact h
    | isFalse hn0 =>
        exfalso
        have hρ : (⟨0, σ, D⟩ : Row) ∈ (kRes (emptyState (b + n)) (KAtom.add σ D :: t)).rows :=
          (hR _).mpr ⟨Or.inr (by rw [hA0]; exact List.mem_cons_self), hn0⟩
        rcases (hrows _).mp hρ with e | e
        · exact absurd (Row.mk.inj e).1 (by decide)
        · exact absurd (Row.mk.inj e).1 (by decide)
  have hL : kLits t = [0] := by
    refine lits_eq_zero (fun r hr => ?_) hnd h0
    rcases hbd r hr with ⟨ρ, hρ, _⟩ | ⟨_, h2⟩
    · exact absurd hρ List.not_mem_nil
    · change r < 0 + ((kAdds t).length + 1) at h2
      have hr1 : r ≠ 1 := fun e => hm1.2 (e ▸ hr)
      have hr2 : r ≠ 2 := fun e => hm2.2 (e ▸ hr)
      omega
  have hlenl : (KAtom.add σ D :: t).length ≤ 4 := by
    rw [length_kAdds_kLits]
    change (kAdds t).length + 1 + (kLits t).length ≤ 4
    rw [hlt, hL]
    decide
  -- the first atom is `addStab X B` (the probe of §4.98)
  have hDQ : ∀ q ∈ D, q < b + n := fun q hq => List.mem_range.mp (hle.1.1 q hq)
  have hDnd : D.Nodup := hle.1.2.1
  have hDs : D.Pairwise (· ≤ ·) := hle.1.2.2.1
  have hagP : ∀ q, q < b + n →
      KAgree (KAtom.add σ D :: t) (parL b n) (extStateZ (b + n) 4 q (emptyState (b + n))) :=
    fun q hq => hag _ (extStateZ_empty_wf hq)
  have hBfresh : b + n ∉ parB b n := fun h => Nat.lt_irrefl _ (mem_parB_lt hn1 h)
  have hXL : ∀ q, q ∉ parB b n → ∀ x ∈ kAdds (parL b n), x.1 = Sector.X → q ∉ x.2 :=
    fun q hq x hx hs => by
      change x ∈ [(Sector.X, parB b n), (Sector.Z, parC b n), (Sector.Z, parE)] at hx
      rcases List.mem_cons.mp hx with e | e
      · rw [e]
        exact hq
      rcases List.mem_cons.mp e with e | e
      · rw [e] at hs
        exact absurd hs (fun h => Sector.noConfusion h)
      rcases List.mem_cons.mp e with e | e
      · rw [e] at hs
        exact absurd hs (fun h => Sector.noConfusion h)
      · exact absurd e List.not_mem_nil
  have hXl : ∀ q, (σ = Sector.X → q ∉ D) →
      ∀ x ∈ kAdds (KAtom.add σ D :: t), x.1 = Sector.X → q ∉ x.2 := fun q hq x hx hs => by
    change x ∈ (σ, D) :: kAdds t at hx
    rw [hA] at hx
    rcases List.mem_cons.mp hx with e | e
    · rw [e] at hs ⊢
      exact hq hs
    rcases List.mem_cons.mp e with e | e
    · rw [e] at hs
      exact absurd hs (fun h => Sector.noConfusion h)
    rcases List.mem_cons.mp e with e | e
    · rw [e] at hs
      exact absurd hs (fun h => Sector.noConfusion h)
    · exact absurd e List.not_mem_nil
  have hσD : σ = Sector.X ∧ D = parB b n := by
    cases σ with
    | Z =>
        exfalso
        have hq0 : 0 < b + n := by omega
        have hrun := probe_run hq0 hlenl (hXl 0 (fun h => Sector.noConfusion h)) hle
        exact not_addX_probe List.mem_cons_self hBfresh (parB_nodup hb n)
          ((hagP 0 hq0).1.mp hrun).1
    | X =>
        refine ⟨rfl, eq_of_sorted_mem (pairwise_lt_of hDnd hDs)
          (pairwise_lt_of (parB_nodup hb n) (parB_sorted b n)) (fun q => ⟨fun hqD => ?_,
            fun hqB => ?_⟩)⟩
        · match (inferInstance : Decidable (q ∈ parB b n)) with
          | isTrue h => exact h
          | isFalse hqB =>
              exfalso
              have hq := hDQ q hqD
              have hrun := probe_run hq (show (parL b n).length ≤ 4 from Nat.le_refl 4) (hXL q hqB) hLe
              exact not_addX_probe hqD (fun h => Nat.lt_irrefl _ (hDQ _ h)) hDnd
                ((hagP q hq).1.mpr hrun).1
        · match (inferInstance : Decidable (q ∈ D)) with
          | isTrue h => exact h
          | isFalse hqD =>
              exfalso
              have hq := mem_parB_lt hn1 hqB
              have hrun := probe_run hq hlenl (hXl q (fun _ => hqD)) hle
              exact not_addX_probe hqB hBfresh (parB_nodup hb n) ((hagP q hq).1.mp hrun).1
  obtain ⟨rfl, rfl⟩ := hσD
  -- the three places of the deletion
  rcases shape_tail hA hL with rfl | rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exfalso
    exact not_addE_of_B (List.mem_append_left _ (List.mem_append_right _
      (List.mem_singleton_self _))) hle.2.2.1

/-! ## Where a step can move the deletion -/

theorem app_cons {α : Type} {w : α} {ws a s : List α} (h : a ++ s = w :: ws) :
    (a = [] ∧ s = w :: ws) ∨ ∃ a', a = w :: a' ∧ a' ++ s = ws := by
  cases a with
  | nil => exact Or.inl ⟨rfl, h⟩
  | cons c a' => exact Or.inr ⟨a', by rw [(List.cons.inj h).1], (List.cons.inj h).2⟩

theorem app_nil {α : Type} {a s : List α} (h : a ++ s = []) : a = [] ∧ s = [] := by
  cases a with
  | nil => exact ⟨rfl, h⟩
  | cons _ _ => exact absurd h (List.cons_ne_nil _ _)

theorem split3 {α : Type} {y z w : α} {a s : List α} (h : a ++ s = [y, z, w]) :
    (a = [] ∧ s = [y, z, w]) ∨ (a = [y] ∧ s = [z, w]) ∨ (a = [y, z] ∧ s = [w]) ∨
      (a = [y, z, w] ∧ s = []) := by
  rcases app_cons h with ⟨rfl, rfl⟩ | ⟨a1, rfl, h1⟩
  · exact Or.inl ⟨rfl, rfl⟩
  rcases app_cons h1 with ⟨rfl, rfl⟩ | ⟨a2, rfl, h2⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  rcases app_cons h2 with ⟨rfl, rfl⟩ | ⟨a3, rfl, h3⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨rfl, rfl⟩ := app_nil h3
  exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

theorem split4 {α : Type} {x y z w : α} {a s : List α} (h : a ++ s = [x, y, z, w]) :
    (a = [] ∧ s = [x, y, z, w]) ∨ (a = [x] ∧ s = [y, z, w]) ∨ (a = [x, y] ∧ s = [z, w]) ∨
      (a = [x, y, z] ∧ s = [w]) ∨ (a = [x, y, z, w] ∧ s = []) := by
  rcases app_cons h with ⟨rfl, rfl⟩ | ⟨a1, rfl, h1⟩
  · exact Or.inl ⟨rfl, rfl⟩
  rcases split3 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

/-- Two lists `[x, y, z, w]` and `[x, z, y, w]` with `y ≠ z`, written as one
    context around two windows: the windows are the whole lists, the first
    three atoms, the middle two, or the last three. -/
theorem window_cases {α : Type} {x y z w : α} (hyz : y ≠ z) {p a1 a2 s : List α}
    (h1 : p ++ a1 ++ s = [x, y, z, w]) (h2 : p ++ a2 ++ s = [x, z, y, w]) :
    (a1 = [x, y, z, w] ∧ a2 = [x, z, y, w]) ∨ (a1 = [x, y, z] ∧ a2 = [x, z, y]) ∨
      (a1 = [y, z] ∧ a2 = [z, y]) ∨ (a1 = [y, z, w] ∧ a2 = [z, y, w]) := by
  rw [List.append_assoc] at h1 h2
  cases p with
  | nil =>
      have h1' : a1 ++ s = [x, y, z, w] := h1
      have h2' : a2 ++ s = [x, z, y, w] := h2
      rcases split4 h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases split4 h2' with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;>
        first
        | (have hl := congrArg List.length e; simp at hl; done)
        | exact absurd e (fun e => hyz (List.cons.inj e).1)
        | exact absurd e (fun e => hyz (List.cons.inj (List.cons.inj e).2).1)
        | exact absurd e (fun e => hyz (List.cons.inj e).1.symm)
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | cons x' p' =>
    cases p' with
    | nil =>
        have h1' : a1 ++ s = [y, z, w] := (List.cons.inj h1).2
        have h2' : a2 ++ s = [z, y, w] := (List.cons.inj h2).2
        rcases split3 h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases split3 h2' with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;>
          first
          | (have hl := congrArg List.length e; simp at hl; done)
          | exact absurd e (fun e => hyz (List.cons.inj e).1)
          | exact absurd e (fun e => hyz (List.cons.inj e).1.symm)
          | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    | cons y' p'' =>
        have e1 : y' = y := (List.cons.inj (List.cons.inj h1).2).1
        have e2 : y' = z := (List.cons.inj (List.cons.inj h2).2).1
        exact absurd (e1.symm.trans e2) hyz

/-! ## The invariant: no step but a critical one turns `L` into `R` -/

/-- `(a₁, a₂)` is `(L, R)` or the pair of their three-atom prefixes. -/
def CritPair (b n : Nat) (a1 a2 : List KAtom) : Prop :=
  (a1 = parL b n ∧ a2 = parR b n) ∨ (a1 = parL3 b n ∧ a2 = parR3 b n)

/-- No instance of `Λ` is a critical pair, in either orientation. -/
def NoCrit (b n : Nat) (Λ : LawSet) : Prop :=
  ∀ m1 m2, Λ m1 m2 → ¬ CritPair b n (kAtoms m1) (kAtoms m2) ∧
    ¬ CritPair b n (kAtoms m2) (kAtoms m1)

/-- What every derivable pair satisfies: in every context, the two lists are
    in the class of `L` together, and then one is `R` exactly when the other
    is. -/
def ParInv (b n : Nat) (m1 m2 : Command) : Prop :=
  ∀ p s : List KAtom,
    (InP b n (p ++ kAtoms m1 ++ s) ↔ InP b n (p ++ kAtoms m2 ++ s)) ∧
    (InP b n (p ++ kAtoms m1 ++ s) →
      (p ++ kAtoms m1 ++ s = parR b n ↔ p ++ kAtoms m2 ++ s = parR b n))

theorem parInv_of_atoms_eq {b n : Nat} {m1 m2 : Command} (h : kAtoms m1 = kAtoms m2) :
    ParInv b n m1 m2 := by
  intro p s
  rw [h]
  exact ⟨Iff.rfl, fun _ => Iff.rfl⟩

theorem not_inP_of_neverDefined {b n : Nat} (hb : 1 ≤ b) (hn : n % 2 = 0) (hn1 : 1 ≤ n)
    {m : Command} (hm : KernelCmd m) (hnd : NeverDefined m) (p s : List KAtom) :
    ¬ InP b n (p ++ kAtoms m ++ s) := by
  intro h
  have hrun := inP_run hb hn hn1 h
  obtain ⟨hp, hm'⟩ := (kRunOK_append p _ _).mp ((kRunOK_append (p ++ kAtoms m) s _).mp hrun).1
  have hwf := wf_kRes (emptyState_wf (b + n)) hp
  exact hnd _ hwf _ ((eval_kAtoms_iff hm hwf _).mpr ⟨hm', rfl⟩)

theorem ne_parR_of_two_dels {b n : Nat} (p s : List KAtom) (r1 r2 : Nat) :
    p ++ [KAtom.del r1, KAtom.del r2] ++ s ≠ parR b n := by
  intro e
  have h := congrArg (fun l => (kLits l).length) e
  change (kLits (p ++ [KAtom.del r1, KAtom.del r2] ++ s)).length = (kLits (parR b n)).length at h
  rw [kLits_append, kLits_append, List.length_append, List.length_append] at h
  change (kLits p).length + 2 + (kLits s).length = 1 at h
  omega

/-- **The invariant.** Every pair derivable in the system of a sound law set
    with no critical instance satisfies `ParInv`. -/
theorem parInv_of_sysDerivable {b n : Nat} (hb : 1 ≤ b) (hn : n % 2 = 0) (hn1 : 1 ≤ n)
    {Λ : LawSet} (hs : Λ.Sound) (hnc : NoCrit b n Λ) {m1 m2 : Command}
    (h : SysDerivable Λ m1 m2) : ParInv b n m1 m2 := by
  induction h with
  | refl _ => exact parInv_of_atoms_eq rfl
  | symm _ ih =>
      intro p s
      obtain ⟨h1, h2⟩ := ih p s
      exact ⟨h1.symm, fun h => (h2 (h1.mpr h)).symm⟩
  | trans _ _ ih1 ih2 =>
      intro p s
      obtain ⟨h1, h2⟩ := ih1 p s
      obtain ⟨h3, h4⟩ := ih2 p s
      exact ⟨h1.trans h3, fun h => (h2 h).trans (h4 (h1.mp h))⟩
  | @seqLeft a a' c _ _ ih =>
      intro p s
      have e : ∀ x : Command, p ++ kAtoms (Command.seq x c) ++ s =
          p ++ kAtoms x ++ (kAtoms c ++ s) := by
        intro x
        show (p ++ (kAtoms x ++ kAtoms c)) ++ s = _
        simp only [List.append_assoc]
      rw [e a, e a']
      exact ih p _
  | @seqRight a c c' _ _ ih =>
      intro p s
      have e : ∀ x : Command, p ++ kAtoms (Command.seq a x) ++ s =
          (p ++ kAtoms a) ++ kAtoms x ++ s := by
        intro x
        show (p ++ (kAtoms a ++ kAtoms x)) ++ s = _
        simp only [List.append_assoc]
      rw [e c, e c']
      exact ih _ s
  | skipSeq _ => exact parInv_of_atoms_eq rfl
  | seqSkip _ => exact parInv_of_atoms_eq (List.append_nil _)
  | assoc _ _ _ => exact parInv_of_atoms_eq (List.append_assoc _ _ _)
  | deleteDelete r1 r2 =>
      intro p s
      have hd : CmdEquiv (cmdOf [KAtom.del r1, KAtom.del r2])
          (cmdOf [KAtom.del r2, KAtom.del r1]) :=
        cmdEquiv_cmdOf_kAtoms (KernelCmd.seq (KernelCmd.delete r1) (KernelCmd.delete r2))
          (KernelCmd.seq (KernelCmd.delete r2) (KernelCmd.delete r1))
          (cmdEquiv_of_cmdAgree (cmdAgree_delete_delete r1 r2))
      have hc := cmdEquiv_ctx p s hd
      exact ⟨⟨fun h => cmdEquiv_trans (cmdEquiv_symm hc) h, fun h => cmdEquiv_trans hc h⟩,
        fun _ => ⟨fun e => absurd e (ne_parR_of_two_dels p s r1 r2),
          fun e => absurd e (ne_parR_of_two_dels p s r2 r1)⟩⟩
  | failure h1 h2 hn1' hn2' =>
      intro p s
      exact ⟨⟨fun h => absurd h (not_inP_of_neverDefined hb hn hn1 h1 hn1' p s),
        fun h => absurd h (not_inP_of_neverDefined hb hn hn1 h2 hn2' p s)⟩,
        fun h => absurd h (not_inP_of_neverDefined hb hn hn1 h1 hn1' p s)⟩
  | @law m1 m2 hl =>
      intro p s
      obtain ⟨hk1, hk2, he⟩ := hs _ _ hl
      have he' : CmdEquiv (cmdOf (kAtoms m1)) (cmdOf (kAtoms m2)) :=
        cmdEquiv_cmdOf_kAtoms hk1 hk2 he
      have hc := cmdEquiv_ctx p s he'
      have hiff : InP b n (p ++ kAtoms m1 ++ s) ↔ InP b n (p ++ kAtoms m2 ++ s) :=
        ⟨fun h => cmdEquiv_trans (cmdEquiv_symm hc) h, fun h => cmdEquiv_trans hc h⟩
      refine ⟨hiff, fun hc1 => ?_⟩
      have hyz : KAtom.add Sector.Z (parC b n) ≠ KAtom.del 0 := fun h => KAtom.noConfusion h
      rcases parClass hb hn hn1 hc1 with e1 | e1 <;>
        rcases parClass hb hn hn1 (hiff.mp hc1) with e2 | e2
      · rw [e1, e2]
      · exfalso
        rcases window_cases hyz e1 e2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hnc _ _ hl).1 (Or.inl ⟨h1, h2⟩)
        · exact (hnc _ _ hl).1 (Or.inr ⟨h1, h2⟩)
        · rw [h1, h2] at he'
          exact not_cmdEquiv_short2 hb hn1 he'
        · rw [h1, h2] at he'
          exact not_cmdEquiv_short3 hb hn1 he'
      · exfalso
        rcases window_cases hyz e2 e1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hnc _ _ hl).2 (Or.inl ⟨h1, h2⟩)
        · exact (hnc _ _ hl).2 (Or.inr ⟨h1, h2⟩)
        · rw [h1, h2] at he'
          exact not_cmdEquiv_short2 hb hn1 (cmdEquiv_symm he')
        · rw [h1, h2] at he'
          exact not_cmdEquiv_short3 hb hn1 (cmdEquiv_symm he')
      · rw [e1, e2]

/-- **The critical step.** For even `n ≥ 1`, a sound law set none of whose
    instances is a critical pair, in either orientation, does not derive
    `L = R`. -/
theorem not_sysDerivable_par {b n : Nat} (hb : 1 ≤ b) (hn : n % 2 = 0) (hn1 : 1 ≤ n)
    {Λ : LawSet} (hs : Λ.Sound) (hnc : NoCrit b n Λ) :
    ¬ SysDerivable Λ (parLeft b n) (parRight b n) := by
  intro h
  have hinv := (parInv_of_sysDerivable hb hn hn1 hs hnc h) [] []
  have e : ∀ l : List KAtom, [] ++ kAtoms (cmdOf l) ++ [] = l := by
    intro l
    rw [kAtoms_cmdOf, List.nil_append, List.append_nil]
  have hc : InP b n ([] ++ kAtoms (parLeft b n) ++ []) := by
    show InP b n ([] ++ kAtoms (cmdOf (parL b n)) ++ [])
    rw [e]
    exact cmdEquiv_refl _
  have hh := (hinv.2 hc).mpr (e (parR b n))
  change [] ++ kAtoms (cmdOf (parL b n)) ++ [] = parR b n at hh
  rw [e] at hh
  exact KAtom.noConfusion (List.cons.inj (List.cons.inj hh).2).1

theorem kernelDefined_parLeft {b n : Nat} (hb : 1 ≤ b) (hn : n % 2 = 0) (hn1 : 1 ≤ n) :
    KernelDefined (parLeft b n) := by
  refine ⟨kernelCmd_cmdOf _, fun hnd => hnd _ (emptyState_wf (b + n)) _
    ((eval_kAtoms_iff (kernelCmd_cmdOf _) (emptyState_wf _) _).mpr ⟨?_, rfl⟩)⟩
  show KRunOK _ (kAtoms (cmdOf (parL b n)))
  rw [kAtoms_cmdOf]
  exact kRunOK_parL_empty hb hn hn1

/-- The same for the system of §4.69.2, whose rules are not restricted to
    kernel commands. -/
theorem not_lawDerivableWith_par {b n : Nat} (hb : 1 ≤ b) (hn : n % 2 = 0) (hn1 : 1 ≤ n)
    {Λ : LawSet} (hs : Λ.Sound) (hnc : NoCrit b n Λ) :
    ¬ LawDerivableWith Λ (parLeft b n) (parRight b n) := fun h =>
  not_sysDerivable_par hb hn hn1 hs hnc
    (sysDerivable_of_lawDerivableWith hs h (Or.inl (kernelDefined_parLeft hb hn hn1)))

/-! ## The twin: one more qubit in the block -/

/-- Add qubit `t` to every support that contains qubit `c`. -/
def bumpA (c t : Nat) : KAtom → KAtom
  | KAtom.del r => KAtom.del r
  | KAtom.add σ S => cond (S.contains c) (KAtom.add σ (S ++ [t])) (KAtom.add σ S)

/-- The bumped instantiation. -/
def bumpInst {k : Nat} (c t : Nat) (σ : Fin k → List KAtom) : Fin k → List KAtom :=
  fun i => (σ i).map (bumpA c t)

theorem instPat_bump {k : Nat} (c t : Nat) (σ : Fin k → List KAtom) :
    ∀ (P : List (PatItem k)), (∀ a, PatItem.atom a ∈ P → bumpA c t a = a) →
      instPat (bumpInst c t σ) P = (instPat σ P).map (bumpA c t)
  | [], _ => rfl
  | PatItem.atom a :: ps, h => by
      show a :: instPat _ ps = (a :: instPat σ ps).map _
      rw [List.map_cons, h a List.mem_cons_self,
        instPat_bump c t σ ps (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]
  | PatItem.var i :: ps, h => by
      show bumpInst c t σ i ++ instPat _ ps = (σ i ++ instPat σ ps).map _
      rw [List.map_append, instPat_bump c t σ ps (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]
      rfl

theorem bumpA_of_not_mem {c t : Nat} {a : KAtom} (h : ∀ σ S, a = KAtom.add σ S → c ∉ S) :
    bumpA c t a = a := by
  cases a with
  | del r => rfl
  | add σ S =>
      show cond (S.contains c) _ _ = _
      rw [contains_false_of_not_mem (h σ S rfl)]
      rfl

theorem bump_B {b n : Nat} (hn : 1 ≤ n) :
    bumpA b (b + n) (KAtom.add Sector.X (parB b n)) = KAtom.add Sector.X (parB b (n + 1)) := by
  show cond ((parB b n).contains b) _ _ = _
  rw [show (parB b n).contains b = true from
    List.contains_iff_mem.mpr (List.mem_cons_of_mem 0 (b_mem_parC hn))]
  show KAtom.add Sector.X ((0 :: blk b n) ++ [b + n]) = KAtom.add Sector.X (0 :: blk b (n + 1))
  rw [blk_succ]
  rfl

theorem bump_C {b n : Nat} (hn : 1 ≤ n) :
    bumpA b (b + n) (KAtom.add Sector.Z (parC b n)) = KAtom.add Sector.Z (parC b (n + 1)) := by
  show cond ((parC b n).contains b) _ _ = _
  rw [show (parC b n).contains b = true from List.contains_iff_mem.mpr (b_mem_parC hn)]
  show KAtom.add Sector.Z (blk b n ++ [b + n]) = KAtom.add Sector.Z (blk b (n + 1))
  rw [blk_succ]

theorem bump_E {b t : Nat} (hb : 1 ≤ b) :
    bumpA b t (KAtom.add Sector.Z parE) = KAtom.add Sector.Z parE :=
  bumpA_of_not_mem (fun _ _ e => by
    rw [← (KAtom.add.inj e).2]
    exact mem_single_ne (by omega))

theorem bump_parL {b n : Nat} (hb : 1 ≤ b) (hn : 1 ≤ n) :
    (parL b n).map (bumpA b (b + n)) = parL b (n + 1) := by
  show [bumpA b (b + n) _, bumpA b (b + n) _, bumpA b (b + n) (KAtom.del 0),
    bumpA b (b + n) _] = _
  rw [bump_B hn, bump_C hn, bump_E hb]
  rfl

theorem bump_parR {b n : Nat} (hb : 1 ≤ b) (hn : 1 ≤ n) :
    (parR b n).map (bumpA b (b + n)) = parR b (n + 1) := by
  show [bumpA b (b + n) _, bumpA b (b + n) (KAtom.del 0), bumpA b (b + n) _,
    bumpA b (b + n) _] = _
  rw [bump_B hn, bump_C hn, bump_E hb]
  rfl

theorem bump_parL3 {b n : Nat} (hn : 1 ≤ n) :
    (parL3 b n).map (bumpA b (b + n)) = parL3 b (n + 1) := by
  show [bumpA b (b + n) _, bumpA b (b + n) _, bumpA b (b + n) (KAtom.del 0)] = _
  rw [bump_B hn, bump_C hn]
  rfl

theorem bump_parR3 {b n : Nat} (hn : 1 ≤ n) :
    (parR3 b n).map (bumpA b (b + n)) = parR3 b (n + 1) := by
  show [bumpA b (b + n) _, bumpA b (b + n) (KAtom.del 0), bumpA b (b + n) _] = _
  rw [bump_B hn, bump_C hn]
  rfl

/-- An instantiation of a schema whose instance is a critical pair, in
    either orientation. -/
def CritInst (b n : Nat) (S : Schema) (σ : Fin S.n → List KAtom) : Prop :=
  CritPair b n (instPat σ S.lhs) (instPat σ S.rhs) ∨
    CritPair b n (instPat σ S.rhs) (instPat σ S.lhs)

/-- **The twin.** Let `n ≥ 1` be even, and let a finite list of sound schemata
    have fixed atoms whose supports avoid qubit `b`. If every condition that
    accepts an instantiation of a critical pair also accepts its bumped twin,
    the system does not derive `L = R`. -/
theorem schemata_not_derive_par {b n : Nat} (hb : 1 ≤ b) (hn : n % 2 = 0) (hn1 : 1 ≤ n)
    {Ss : List Schema} (hs : (Schema.laws Ss).Sound)
    (hfix : ∀ S ∈ Ss, ∀ a, (PatItem.atom a ∈ S.lhs ∨ PatItem.atom a ∈ S.rhs) →
      ∀ σ T, a = KAtom.add σ T → b ∉ T)
    (hinv : ∀ S ∈ Ss, ∀ σ, S.cond σ = true → CritInst b n S σ →
      S.cond (bumpInst b (b + n) σ) = true) :
    ¬ SysDerivable (Schema.laws Ss) (parLeft b n) (parRight b n) := by
  refine not_sysDerivable_par hb hn hn1 hs (fun m1 m2 hl => ?_)
  obtain ⟨S, hS, σ, hc, rfl, rfl⟩ := hl
  rw [kAtoms_cmdOf, kAtoms_cmdOf]
  have hodd : (n + 1) % 2 = 1 := by omega
  have hL := instPat_bump b (b + n) σ S.lhs (fun a ha => bumpA_of_not_mem (hfix S hS a (Or.inl ha)))
  have hR := instPat_bump b (b + n) σ S.rhs (fun a ha => bumpA_of_not_mem (hfix S hS a (Or.inr ha)))
  have htwin : CritInst b n S σ → False := fun hci => by
    have hsnd := (hs _ _ ⟨S, hS, bumpInst b (b + n) σ, hinv S hS σ hc hci, rfl, rfl⟩).2.2
    rw [hL, hR] at hsnd
    rcases hci with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, h2, bump_parL hb hn1, bump_parR hb hn1] at hsnd
      exact not_cmdEquiv_par_odd hb hodd hsnd
    · rw [h1, h2, bump_parL3 hn1, bump_parR3 hn1] at hsnd
      exact not_cmdEquiv_par3_odd hb hodd hsnd
    · rw [h1, h2, bump_parL hb hn1, bump_parR hb hn1] at hsnd
      exact not_cmdEquiv_par_odd hb hodd (cmdEquiv_symm hsnd)
    · rw [h1, h2, bump_parL3 hn1, bump_parR3 hn1] at hsnd
      exact not_cmdEquiv_par3_odd hb hodd (cmdEquiv_symm hsnd)
  exact ⟨fun h => htwin (Or.inl h), fun h => htwin (Or.inr h)⟩

/-- The same for the system of §4.69.2; hence such a list of schemata is not
    complete for `≅` on the kernel fragment, since `L ≅ R`
    (`cmdEquiv_par_even`). -/
theorem schemata_not_complete_par {b n : Nat} (hb : 1 ≤ b) (hn : n % 2 = 0) (hn1 : 1 ≤ n)
    {Ss : List Schema} (hs : (Schema.laws Ss).Sound)
    (hfix : ∀ S ∈ Ss, ∀ a, (PatItem.atom a ∈ S.lhs ∨ PatItem.atom a ∈ S.rhs) →
      ∀ σ T, a = KAtom.add σ T → b ∉ T)
    (hinv : ∀ S ∈ Ss, ∀ σ, S.cond σ = true → CritInst b n S σ →
      S.cond (bumpInst b (b + n) σ) = true) :
    CmdEquiv (parLeft b n) (parRight b n) ∧
      ¬ LawDerivableWith (Schema.laws Ss) (parLeft b n) (parRight b n) :=
  ⟨cmdEquiv_par_even hn, fun h => schemata_not_derive_par hb hn hn1 hs hfix hinv
    (sysDerivable_of_lawDerivableWith hs h (Or.inl (kernelDefined_parLeft hb hn hn1)))⟩


/-- **No normal form by rewriting with such schemata.** If every step of a
    rewriting relation is derivable in the system of such a list of
    schemata, some two `≅`-equivalent kernel commands, `L` and `R`, have no
    common reduct. -/
theorem schemata_no_normal_form_par {b n : Nat} (hb : 1 ≤ b) (hn : n % 2 = 0) (hn1 : 1 ≤ n)
    {Ss : List Schema} (hs : (Schema.laws Ss).Sound)
    (hfix : ∀ S ∈ Ss, ∀ a, (PatItem.atom a ∈ S.lhs ∨ PatItem.atom a ∈ S.rhs) →
      ∀ σ T, a = KAtom.add σ T → b ∉ T)
    (hinv : ∀ S ∈ Ss, ∀ σ, S.cond σ = true → CritInst b n S σ →
      S.cond (bumpInst b (b + n) σ) = true)
    (step : Command → Command → Prop)
    (hstep : ∀ m m', step m m' → SysDerivable (Schema.laws Ss) m m') :
    ¬ ∃ m, Reduces step (parLeft b n) m ∧ Reduces step (parRight b n) m := by
  rintro ⟨m, h1, h2⟩
  exact schemata_not_derive_par hb hn hn1 hs hfix hinv (SysDerivable.trans
    (sysDerivable_of_reduces hs hstep h1 (kernelCmd_cmdOf _))
    (SysDerivable.symm (sysDerivable_of_reduces hs hstep h2 (kernelCmd_cmdOf _))))

end CodeCalculus
