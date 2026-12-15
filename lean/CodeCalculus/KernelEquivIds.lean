import CodeCalculus.KernelEquivCompress

namespace CodeCalculus

/-!
# Theorem 8, Reduction 3: identifiers

`spec/OPERATIONAL_SEMANTICS.md` §4.73 (Theorem 8) and §4.78.

A run reads `used` only through its mints: the `i`-th addition of any run from
a state with used set `U` mints `mintAt U i`, the `i`-th identifier outside
`U` in mint order (`kRun_bridge`). The premises other than capacity read the
rows only through their sectors, their supports, and which literal names which
row. So a run is a run of the rows against an explicit mint stream (`mRunOK`,
`mRes`), and renaming the identifiers of the rows and of the stream by a map
that fixes every literal leaves it unchanged (`mRun_ren`).

* **The mints of the reduced used set.** Let `M` bound the literals, `P` be
  the total number of additions, `κ = M + P`, and `U` the used identifiers
  below `M`. For `i < P`, the `i`-th mint of `U ∪ {κ}` equals that of the
  input when the latter is below `M`, and otherwise lies in `[M, κ)` and is
  never larger (`mintAt_reduced`).
* **Reduction 3** (`reduction3`). Give the kept row the identifier `κ`, map
  each mint of the input to the mint of the same index, and replace `used` by
  `U ∪ {κ}`. The non-capacity premises are unchanged, and capacity only
  improves; if it turns a failing run into an admitted one, that run makes
  more additions than the other, so the results differ in `used`. A
  disagreement survives in every case.
-/

/-! ## The mint stream of a used set -/

/-- The first `n` mints from the used set `U`. -/
def mintList (U : List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => mintList U n ++ [canonicalMint (U ++ mintList U n)]

/-- The `i`-th mint from the used set `U`. -/
def mintAt (U : List Nat) (i : Nat) : Nat := canonicalMint (U ++ mintList U i)

theorem mem_mintList {U : List Nat} {x : Nat} : ∀ {n : Nat}, x ∈ mintList U n ↔ ∃ i, i < n ∧ x = mintAt U i
  | 0 => ⟨(fun h => nomatch h), (fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _))⟩
  | n + 1 => by
      show x ∈ mintList U n ++ [mintAt U n] ↔ _
      rw [List.mem_append, mem_mintList, List.mem_singleton]
      constructor
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_or_ge i n with h | h
        · exact Or.inl ⟨i, h, rfl⟩
        · exact Or.inr (by rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) h])

theorem mintAt_fresh (U : List Nat) (i : Nat) : mintAt U i ∉ U ++ mintList U i :=
  fun h => canonicalMint_fresh _ (List.contains_iff_mem.mpr h)

theorem mintAt_not_mem (U : List Nat) (i : Nat) : mintAt U i ∉ U :=
  fun h => mintAt_fresh U i (List.mem_append_left _ h)

theorem mintAt_inj {U : List Nat} {i j : Nat} (h : mintAt U i = mintAt U j) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact absurd (List.mem_append_right U (mem_mintList.mpr ⟨i, hij, h.symm⟩)) (mintAt_fresh U j)
  · exact hij
  · exact absurd (List.mem_append_right U (mem_mintList.mpr ⟨j, hij, h⟩)) (mintAt_fresh U i)

theorem mintList_used_iff {U : List Nat} {p1 p2 : Nat}
    (h : ∀ x, x ∈ U ++ mintList U p1 ↔ x ∈ U ++ mintList U p2) : p1 = p2 := by
  rcases Nat.lt_trichotomy p1 p2 with hlt | heq | hgt
  · exact absurd ((h _).mpr (List.mem_append_right U (mem_mintList.mpr ⟨p1, hlt, rfl⟩)))
      (mintAt_fresh U p1)
  · exact heq
  · exact absurd ((h _).mp (List.mem_append_right U (mem_mintList.mpr ⟨p2, hgt, rfl⟩)))
      (mintAt_fresh U p2)

/-! ## The mints of the reduced used set -/

section Reduced

variable (M P : Nat) (Ux : List Nat)

/-- The used identifiers below `M`. -/
def lowUsed : List Nat := (List.range M).filter (fun x => Ux.contains x)

/-- The reduced used set `U ∪ {κ}` with `κ = M + P`. -/
def redUsed : List Nat := lowUsed M Ux ++ [M + P]

theorem mem_lowUsed {x : Nat} : x ∈ lowUsed M Ux ↔ x < M ∧ x ∈ Ux := by
  unfold lowUsed
  rw [List.mem_filter, List.mem_range, List.contains_iff_mem]

/-- The invariant relating the two mint streams after `i` mints. -/
structure MintInv (i : Nat) : Prop where
  low : ∀ z, z < M → (z ∈ Ux ++ mintList Ux i ↔ z ∈ redUsed M P Ux ++ mintList (redUsed M P Ux) i)
  high : ∃ h, h ≤ i ∧ (∀ z, M ≤ z → (z ∈ redUsed M P Ux ++ mintList (redUsed M P Ux) i ↔
      z < M + h ∨ z = M + P)) ∧ M + h ≤ canonicalMint ((Ux ++ mintList Ux i) ++ List.range M)

theorem mintInv_zero : MintInv M P Ux 0 := by
  refine ⟨fun z hz => ?_, ⟨0, Nat.le_refl _, fun z hz => ?_, ?_⟩⟩
  · show z ∈ Ux ++ [] ↔ z ∈ redUsed M P Ux ++ []
    rw [List.append_nil, List.append_nil]
    unfold redUsed
    rw [List.mem_append, mem_lowUsed, List.mem_singleton]
    exact ⟨fun h => Or.inl ⟨hz, h⟩, fun h => h.elim (fun h' => h'.2)
      (fun h' => absurd (h' ▸ hz) (Nat.not_lt_of_le (Nat.le_add_right _ _)))⟩
  · show z ∈ redUsed M P Ux ++ [] ↔ _
    rw [List.append_nil]
    unfold redUsed
    rw [List.mem_append, mem_lowUsed, List.mem_singleton, Nat.add_zero]
    exact ⟨fun h => h.elim (fun h' => absurd h'.1 (Nat.not_lt_of_le hz)) Or.inr,
      fun h => h.elim (fun h' => absurd h' (Nat.not_lt_of_le hz)) Or.inr⟩
  · rw [Nat.add_zero]
    exact mint_range_ge _ M

theorem mem_used_succ (U : List Nat) (i z : Nat) :
    z ∈ U ++ mintList U (i + 1) ↔ z ∈ U ++ mintList U i ∨ z = mintAt U i := by
  show z ∈ U ++ (mintList U i ++ [mintAt U i]) ↔ _
  rw [← List.append_assoc, List.mem_append, List.mem_singleton]

theorem mintAt_step {i : Nat} (hi : i < P) (hinv : MintInv M P Ux i) :
    (mintAt Ux i < M → mintAt (redUsed M P Ux) i = mintAt Ux i) ∧
    (M ≤ mintAt Ux i → M ≤ mintAt (redUsed M P Ux) i) ∧
    mintAt (redUsed M P Ux) i ≤ mintAt Ux i ∧
    mintAt (redUsed M P Ux) i < M + P ∧
    MintInv M P Ux (i + 1) := by
  obtain ⟨h, hhi, hhigh, hcap⟩ := hinv.high
  have hlow : ∀ z, z < M → (z ∈ redUsed M P Ux ++ mintList (redUsed M P Ux) i ↔
      z ∈ Ux ++ mintList Ux i) := fun z hz => (hinv.low z hz).symm
  have hκ : M + h ≠ M + P := fun he => Nat.lt_irrefl _
    (Nat.lt_of_le_of_lt hhi (Nat.add_left_cancel he ▸ hi))
  have hA : mintAt Ux i = canonicalMint (Ux ++ mintList Ux i) := rfl
  have hB : mintAt (redUsed M P Ux) i =
      canonicalMint (redUsed M P Ux ++ mintList (redUsed M P Ux) i) := rfl
  rcases Nat.lt_or_ge (mintAt Ux i) M with hlt | hge
  · have he : mintAt (redUsed M P Ux) i = mintAt Ux i := by
      rw [hA, hB]; exact mint_low_eq hlow hlt
    refine ⟨fun _ => he, fun h' => absurd hlt (Nat.not_lt_of_le h'), Nat.le_of_eq he,
      Nat.lt_of_lt_of_le (he ▸ hlt) (Nat.le_add_right _ _),
      ⟨fun z hz => ?_, ⟨h, Nat.le_succ_of_le hhi, fun z hz => ?_, ?_⟩⟩⟩
    · rw [mem_used_succ, mem_used_succ, he, hinv.low z hz]
    · rw [mem_used_succ, ← hhigh z hz, he]
      exact ⟨fun h' => h'.elim id (fun h'' => absurd (h'' ▸ hlt) (Nat.not_lt_of_le hz)),
        fun h' => Or.inl h'⟩
    · rw [canonicalMint_congr (b := (Ux ++ mintList Ux i) ++ List.range M) (fun z => by
        rw [List.mem_append (s := Ux ++ mintList Ux (i + 1)), mem_used_succ,
          List.mem_append (s := Ux ++ mintList Ux i), List.mem_range]
        constructor
        · rintro ((h1 | h1) | h1)
          · exact Or.inl h1
          · exact Or.inr (h1 ▸ hlt)
          · exact Or.inr h1
        · rintro (h1 | h1)
          · exact Or.inl (Or.inl h1)
          · exact Or.inr h1)]
      exact hcap
  · have hV : mintAt (redUsed M P Ux) i = M + h := by
      rw [hB]
      refine canonicalMint_eq_of (fun n hn => ?_) (fun hm => ?_)
      · rcases Nat.lt_or_ge n M with hnM | hnM
        · exact (hlow n hnM).mpr (all_lt_mem_of_le_mint (hA ▸ hge) n hnM)
        · exact (hhigh n hnM).mpr (Or.inl hn)
      · rcases (hhigh _ (Nat.le_add_right M h)).mp hm with h1 | h1
        · exact Nat.lt_irrefl _ h1
        · exact hκ h1
    have hWM : canonicalMint ((Ux ++ mintList Ux i) ++ List.range M) = mintAt Ux i :=
      mint_append_range_eq (hA ▸ hge)
    have hle : M + h ≤ mintAt Ux i := hWM ▸ hcap
    refine ⟨fun h' => absurd h' (Nat.not_lt_of_le hge), fun _ => by rw [hV]; exact Nat.le_add_right M h,
      by rw [hV]; exact hle, by rw [hV]; exact Nat.add_lt_add_left (Nat.lt_of_le_of_lt hhi hi) M,
      ⟨fun z hz => ?_, ⟨h + 1, Nat.succ_le_succ hhi, fun z hz => ?_, ?_⟩⟩⟩
    · rw [mem_used_succ, mem_used_succ, hV, hinv.low z hz]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact absurd (h1 ▸ hz) (Nat.not_lt_of_le hge)
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact absurd (h1 ▸ hz) (Nat.not_lt_of_le (Nat.le_add_right M h))
    · rw [mem_used_succ, hhigh z hz, hV]
      constructor
      · rintro ((h1 | h1) | h1)
        · exact Or.inl (Nat.lt_succ_of_lt h1)
        · exact Or.inr h1
        · exact Or.inl (h1 ▸ Nat.lt_succ_self _)
      · rintro (h1 | h1)
        · rcases Nat.lt_or_ge z (M + h) with h2 | h2
          · exact Or.inl (Or.inl h2)
          · exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ h1) h2)
        · exact Or.inl (Or.inr h1)
    · have hlt := canonicalMint_lt_next ((Ux ++ mintList Ux i) ++ List.range M)
      rw [hWM] at hlt
      rw [canonicalMint_congr (b := ((Ux ++ mintList Ux i) ++ List.range M) ++ [mintAt Ux i])
        (fun z => by
          rw [List.mem_append (s := Ux ++ mintList Ux (i + 1)), mem_used_succ,
            List.mem_append (s := Ux ++ mintList Ux i ++ List.range M),
            List.mem_append (s := Ux ++ mintList Ux i), List.mem_singleton]
          constructor
          · rintro ((h1 | h1) | h1)
            · exact Or.inl (Or.inl h1)
            · exact Or.inr h1
            · exact Or.inl (Or.inr h1)
          · rintro ((h1 | h1) | h1)
            · exact Or.inl (Or.inl h1)
            · exact Or.inr h1
            · exact Or.inl (Or.inr h1))]
      exact Nat.lt_of_le_of_lt hle hlt

theorem mintInv_all : ∀ i, i ≤ P → MintInv M P Ux i
  | 0, _ => mintInv_zero M P Ux
  | i + 1, h => ((mintAt_step M P Ux h (mintInv_all i (Nat.le_of_succ_le h))).2.2.2.2)

/-- The mints of the reduced used set, against those of the input. -/
theorem mintAt_reduced {i : Nat} (hi : i < P) :
    (mintAt Ux i < M → mintAt (redUsed M P Ux) i = mintAt Ux i) ∧
    (M ≤ mintAt Ux i → M ≤ mintAt (redUsed M P Ux) i) ∧
    mintAt (redUsed M P Ux) i ≤ mintAt Ux i ∧
    mintAt (redUsed M P Ux) i < M + P :=
  let h := mintAt_step M P Ux hi (mintInv_all M P Ux i (Nat.le_of_lt hi))
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end Reduced

/-! ## Runs against an explicit mint stream -/

/-- The number of additions of an atom list. -/
def nAdds : List KAtom → Nat
  | [] => 0
  | KAtom.del _ :: l => nAdds l
  | KAtom.add _ _ :: l => nAdds l + 1

/-- The premises of an addition other than capacity, on a namespace and rows. -/
def AddNC (Q : List Nat) (rows : List Row) (σ : Sector) (S : List Nat) : Prop :=
  (∀ q ∈ S, q ∈ Q) ∧ S.Nodup ∧ S.Pairwise (· ≤ ·) ∧
  (∀ row ∈ rows, row.sector = oppositeSector σ →
    supportIntersectionSize S row.support % 2 = 0) ∧
  ¬ inSpanRows Q (rows.filter (fun r => r.sector = σ)) (rowVector Q ⟨0, σ, S⟩)

/-- The run of the atoms on rows, minting `f j, f (j+1), …`; capacity is not
    checked. -/
def mRunOK (Q : List Nat) (f : Nat → Nat) : List Row → Nat → List KAtom → Prop
  | _, _, [] => True
  | rows, j, KAtom.del r :: l => r ∈ rows.map Row.id ∧
      mRunOK Q f (rows.filter (fun ρ => ρ.id ≠ r)) j l
  | rows, j, KAtom.add σ S :: l => AddNC Q rows σ S ∧ mRunOK Q f (rows ++ [⟨f j, σ, S⟩]) (j + 1) l

/-- The rows the run reaches. -/
def mRes (f : Nat → Nat) : List Row → Nat → List KAtom → List Row
  | rows, _, [] => rows
  | rows, j, KAtom.del r :: l => mRes f (rows.filter (fun ρ => ρ.id ≠ r)) j l
  | rows, j, KAtom.add σ S :: l => mRes f (rows ++ [⟨f j, σ, S⟩]) (j + 1) l

/-- Capacity along a run: the mints `j, …, j + n - 1` of `U` are in range. -/
def CapOK (U : List Nat) (j n : Nat) : Prop :=
  ∀ i, j ≤ i → i < j + n → mintAt U i < totalIdentifiers

theorem rowVector_id (Q : List Nat) (a b : Nat) (σ : Sector) (S : List Nat) :
    rowVector Q ⟨a, σ, S⟩ = rowVector Q ⟨b, σ, S⟩ := rfl

/-- A kernel run is a run against the mint stream of its used set, with the
    capacity of the mints it uses. -/
theorem kRun_bridge (U : List Nat) : ∀ (l : List KAtom) (s : CodeState) (j : Nat),
    s.used = U ++ mintList U j →
    (KRunOK s l ↔ mRunOK s.Q (mintAt U) s.rows j l ∧ CapOK U j (nAdds l)) ∧
    kRes s l = ⟨s.Q, mRes (mintAt U) s.rows j l, U ++ mintList U (j + nAdds l)⟩
  | [], s, j, hu => by
      refine ⟨⟨fun _ => ⟨trivial, ?_⟩, fun _ => trivial⟩, ?_⟩
      · intro i h1 h2
        exact absurd h2 (Nat.not_lt_of_le h1)
      · show s = ⟨s.Q, s.rows, U ++ mintList U (j + 0)⟩
        rw [Nat.add_zero, ← hu]
  | KAtom.del r :: l, s, j, hu => by
      obtain ⟨h1, h2⟩ := kRun_bridge U l (deleteState s r) j hu
      refine ⟨?_, h2⟩
      show (DisplayedGenerator r s ∧ KRunOK (deleteState s r) l) ↔
        (r ∈ s.rows.map Row.id ∧ mRunOK s.Q (mintAt U) (s.rows.filter (fun ρ => ρ.id ≠ r)) j l) ∧
          CapOK U j (nAdds l)
      rw [h1, displayed_iff_mem_ids]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
  | KAtom.add σ S :: l, s, j, hu => by
      have hm : canonicalMint s.used = mintAt U j := by rw [hu]; rfl
      have hu' : (addState s σ S).used = U ++ mintList U (j + 1) := by
        show s.used ++ [canonicalMint s.used] = U ++ (mintList U j ++ [mintAt U j])
        rw [hm, hu, List.append_assoc]
      obtain ⟨h1, h2⟩ := kRun_bridge U l (addState s σ S) (j + 1) hu'
      have hrows : (addState s σ S).rows = s.rows ++ [⟨mintAt U j, σ, S⟩] := by
        show s.rows ++ [⟨canonicalMint s.used, σ, S⟩] = _
        rw [hm]
      refine ⟨?_, ?_⟩
      · show (AddPremises s σ S ∧ KRunOK (addState s σ S) l) ↔
          (AddNC s.Q s.rows σ S ∧ mRunOK s.Q (mintAt U) (s.rows ++ [⟨mintAt U j, σ, S⟩]) (j + 1) l) ∧
            CapOK U j (nAdds l + 1)
        rw [h1, hrows]
        have hcap : CapOK U j (nAdds l + 1) ↔ mintAt U j < totalIdentifiers ∧ CapOK U (j + 1) (nAdds l) := by
          constructor
          · intro hc
            exact ⟨hc j (Nat.le_refl _) (by omega), fun i hi1 hi2 => hc i (by omega) (by omega)⟩
          · rintro ⟨hc0, hc⟩ i hi1 hi2
            rcases Nat.lt_or_ge j i with h' | h'
            · exact hc i h' (by omega)
            · rw [← Nat.le_antisymm hi1 h']; exact hc0
        rw [hcap]
        constructor
        · rintro ⟨⟨a, b, c, d, e, f⟩, ⟨g, k⟩⟩
          exact ⟨⟨⟨a, b, c, d, e⟩, g⟩, hm ▸ f, k⟩
        · rintro ⟨⟨⟨a, b, c, d, e⟩, g⟩, f, k⟩
          exact ⟨⟨a, b, c, d, e, hm ▸ f⟩, g, k⟩
      · show kRes (addState s σ S) l = _
        rw [h2]
        show (⟨(addState s σ S).Q, mRes (mintAt U) (addState s σ S).rows (j + 1) l,
          U ++ mintList U (j + 1 + nAdds l)⟩ : CodeState) =
          ⟨s.Q, mRes (mintAt U) (s.rows ++ [⟨mintAt U j, σ, S⟩]) (j + 1) l,
            U ++ mintList U (j + (nAdds l + 1))⟩
        rw [hrows, Nat.add_assoc, Nat.add_comm 1 (nAdds l)]
        rfl

/-! ## Renaming identifiers -/

/-- A row with its identifier renamed. -/
def ren (φ : Nat → Nat) (ρ : Row) : Row := ⟨φ ρ.id, ρ.sector, ρ.support⟩

theorem filter_sector_map_ren (φ : Nat → Nat) (σ : Sector) : ∀ l : List Row,
    (l.map (ren φ)).filter (fun r => r.sector = σ) = (l.filter (fun r => r.sector = σ)).map (ren φ)
  | [] => rfl
  | ρ :: l => by
      rw [List.map_cons]
      by_cases h : ρ.sector = σ
      · rw [List.filter_cons_of_pos (p := fun r : Row => decide (r.sector = σ)) (a := ren φ ρ)
            (decide_eq_true h),
          List.filter_cons_of_pos (p := fun r : Row => decide (r.sector = σ)) (a := ρ) (decide_eq_true h),
          List.map_cons, filter_sector_map_ren φ σ l]
      · rw [List.filter_cons_of_neg (p := fun r : Row => decide (r.sector = σ)) (a := ren φ ρ)
            (fun h' => h (of_decide_eq_true h')),
          List.filter_cons_of_neg (p := fun r : Row => decide (r.sector = σ)) (a := ρ)
            (fun h' => h (of_decide_eq_true h')), filter_sector_map_ren φ σ l]

theorem filter_id_map_ren {φ : Nat → Nat} {r : Nat} (hφ : ∀ x, φ x = r ↔ x = r) : ∀ l : List Row,
    (l.map (ren φ)).filter (fun ρ => ρ.id ≠ r) = (l.filter (fun ρ => ρ.id ≠ r)).map (ren φ)
  | [] => rfl
  | ρ :: l => by
      rw [List.map_cons]
      by_cases h : ρ.id = r
      · rw [List.filter_cons_of_neg (p := fun ρ : Row => decide (ρ.id ≠ r))
            (fun h' => of_decide_eq_true h' ((hφ ρ.id).mpr h)),
          List.filter_cons_of_neg (p := fun ρ : Row => decide (ρ.id ≠ r))
            (fun h' => of_decide_eq_true h' h), filter_id_map_ren hφ l]
      · rw [List.filter_cons_of_pos (p := fun ρ : Row => decide (ρ.id ≠ r))
            (decide_eq_true (fun h' => h ((hφ ρ.id).mp h'))),
          List.filter_cons_of_pos (p := fun ρ : Row => decide (ρ.id ≠ r)) (decide_eq_true h),
          List.map_cons, filter_id_map_ren hφ l]

theorem inSpanRows_map_ren (φ : Nat → Nat) (Q : List Nat) (R : List Row) (t : List Bool) :
    inSpanRows Q (R.map (ren φ)) t ↔ inSpanRows Q R t := by
  unfold inSpanRows
  have h : (R.map (ren φ)).map (rowVector Q) = R.map (rowVector Q) := by
    rw [List.map_map]; rfl
  rw [h, List.length_map]

theorem addNC_map_ren (φ : Nat → Nat) (Q : List Nat) (rows : List Row) (σ : Sector) (S : List Nat) :
    AddNC Q (rows.map (ren φ)) σ S ↔ AddNC Q rows σ S := by
  unfold AddNC
  rw [filter_sector_map_ren, inSpanRows_map_ren]
  constructor
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨a, b, c, fun row hrow hs => d (ren φ row) (List.mem_map.mpr ⟨row, hrow, rfl⟩) hs, e⟩
  · rintro ⟨a, b, c, d, e⟩
    refine ⟨a, b, c, fun row hrow hs => ?_, e⟩
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hrow
    exact d ρ hρ hs

/-- Renaming identifiers by a map that fixes the literals, consistently on the
    rows and on the mint stream, changes neither the run nor its result beyond
    the renaming. -/
theorem mRun_ren (Q : List Nat) (φ : Nat → Nat) (f f' : Nat → Nat) :
    ∀ (l : List KAtom) (rows : List Row) (j : Nat),
      (∀ r ∈ kLits l, ∀ x, φ x = r ↔ x = r) →
      (∀ i, j ≤ i → i < j + nAdds l → f' i = φ (f i)) →
      (mRunOK Q f rows j l ↔ mRunOK Q f' (rows.map (ren φ)) j l) ∧
      mRes f' (rows.map (ren φ)) j l = (mRes f rows j l).map (ren φ)
  | [], _, _, _, _ => ⟨Iff.rfl, rfl⟩
  | KAtom.del r :: l, rows, j, hφ, hf => by
      have hr : ∀ x, φ x = r ↔ x = r := hφ r List.mem_cons_self
      obtain ⟨h1, h2⟩ := mRun_ren Q φ f f' l (rows.filter (fun ρ => ρ.id ≠ r)) j
        (fun r' hr' => hφ r' (List.mem_cons_of_mem _ hr')) hf
      have hmem : r ∈ (rows.map (ren φ)).map Row.id ↔ r ∈ rows.map Row.id := by
        rw [List.map_map]
        constructor
        · intro h
          obtain ⟨ρ, hρ, he⟩ := List.mem_map.mp h
          exact List.mem_map.mpr ⟨ρ, hρ, (hr ρ.id).mp he⟩
        · intro h
          obtain ⟨ρ, hρ, he⟩ := List.mem_map.mp h
          exact List.mem_map.mpr ⟨ρ, hρ, (hr ρ.id).mpr he⟩
      refine ⟨?_, ?_⟩
      · show (r ∈ rows.map Row.id ∧ _) ↔ (r ∈ (rows.map (ren φ)).map Row.id ∧
          mRunOK Q f' ((rows.map (ren φ)).filter (fun ρ => ρ.id ≠ r)) j l)
        rw [hmem, filter_id_map_ren hr, ← h1]
      · show mRes f' ((rows.map (ren φ)).filter (fun ρ => ρ.id ≠ r)) j l = _
        rw [filter_id_map_ren hr, h2]
        rfl
  | KAtom.add σ S :: l, rows, j, hφ, hf => by
      have hj : f' j = φ (f j) := hf j (Nat.le_refl _) (by show j < j + (nAdds l + 1); omega)
      have hnew : (rows ++ [(⟨f j, σ, S⟩ : Row)]).map (ren φ) =
          rows.map (ren φ) ++ [(⟨f' j, σ, S⟩ : Row)] := by
        rw [List.map_append, hj]; rfl
      obtain ⟨h1, h2⟩ := mRun_ren Q φ f f' l (rows ++ [(⟨f j, σ, S⟩ : Row)]) (j + 1) hφ
        (fun i hi1 hi2 => hf i (by omega) (by show i < j + (nAdds l + 1); omega))
      rw [hnew] at h1 h2
      refine ⟨?_, ?_⟩
      · show (AddNC Q rows σ S ∧ _) ↔ (AddNC Q (rows.map (ren φ)) σ S ∧ _)
        rw [addNC_map_ren, h1]
      · show mRes f' (rows.map (ren φ) ++ [⟨f' j, σ, S⟩]) (j + 1) l = _
        rw [h2]
        rfl

/-- The rows a run reaches are input rows or mints of the run. -/
theorem mem_mRes (f : Nat → Nat) : ∀ (l : List KAtom) (rows : List Row) (j : Nat) (ρ : Row),
    ρ ∈ mRes f rows j l → ρ ∈ rows ∨ ∃ i, j ≤ i ∧ i < j + nAdds l ∧ ρ.id = f i
  | [], _, _, _, h => Or.inl h
  | KAtom.del r :: l, rows, j, ρ, h => by
      rcases mem_mRes f l _ j ρ h with h' | h'
      · exact Or.inl (List.mem_filter.mp h').1
      · exact Or.inr h'
  | KAtom.add σ S :: l, rows, j, ρ, h => by
      rcases mem_mRes f l _ (j + 1) ρ h with h' | ⟨i, hi1, hi2, he⟩
      · rcases List.mem_append.mp h' with h'' | h''
        · exact Or.inl h''
        · refine Or.inr ⟨j, Nat.le_refl _, ?_, ?_⟩
          · show j < j + (nAdds l + 1); omega
          · rw [List.mem_singleton.mp h'']
      · refine Or.inr ⟨i, by omega, ?_, he⟩
        show i < j + (nAdds l + 1); omega

/-! ## The renaming of Reduction 3 -/

/-- The index-matched mint of `Uy` for a mint of `Ux` among the first `n`. -/
def mintLookup (Ux Uy : List Nat) (x : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => match mintLookup Ux Uy x n with
    | some y => some y
    | none => if mintAt Ux n = x then some (mintAt Uy n) else none

theorem mintLookup_some {Ux Uy : List Nat} {x y : Nat} : ∀ {n : Nat},
    mintLookup Ux Uy x n = some y → ∃ i, i < n ∧ mintAt Ux i = x ∧ y = mintAt Uy i
  | 0, h => nomatch h
  | n + 1, h => by
      unfold mintLookup at h
      cases hl : mintLookup Ux Uy x n with
      | some y' =>
        rw [hl] at h
        obtain ⟨i, hi, hx, hy⟩ := mintLookup_some hl
        cases h
        exact ⟨i, Nat.lt_succ_of_lt hi, hx, hy⟩
      | none =>
        rw [hl] at h
        by_cases he : mintAt Ux n = x
        · rw [if_pos he] at h
          cases h
          exact ⟨n, Nat.lt_succ_self n, he, rfl⟩
        · rw [if_neg he] at h
          cases h

theorem mintLookup_of {Ux Uy : List Nat} {i : Nat} : ∀ {n : Nat}, i < n →
    mintLookup Ux Uy (mintAt Ux i) n = some (mintAt Uy i)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
      unfold mintLookup
      cases hl : mintLookup Ux Uy (mintAt Ux i) n with
      | some y =>
        obtain ⟨i', _, hx, hy⟩ := mintLookup_some hl
        rw [hy, mintAt_inj hx]
      | none =>
        rcases Nat.lt_or_ge i n with h' | h'
        · rw [mintLookup_of h'] at hl
          cases hl
        · have hin : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) h'
          subst hin
          rw [if_pos rfl]

section Reduction3

variable (M P : Nat) (Ux : List Nat) (k : Option Nat)

/-- The renaming of Reduction 3: the kept identifier goes to `κ = M + P`,
    identifiers below `M` stay, and the `i`-th mint of the input goes to the
    `i`-th mint of the reduced used set. -/
def phi (x : Nat) : Nat :=
  if k = some x then M + P
  else if x < M then x
  else (mintLookup Ux (redUsed M P Ux) x P).getD x

theorem phi_high {x : Nat} (hk : k ≠ some x) (hx : M ≤ x) : M ≤ phi M P Ux k x := by
  unfold phi
  rw [if_neg hk, if_neg (Nat.not_lt_of_le hx)]
  cases hl : mintLookup Ux (redUsed M P Ux) x P with
  | none => exact hx
  | some y =>
    obtain ⟨i, hi, hxi, rfl⟩ := mintLookup_some hl
    exact (mintAt_reduced M P Ux hi).2.1 (hxi ▸ hx)

theorem phi_lit {L : List Nat} (hkL : ∀ x, k = some x → x ∉ L) (hM : ∀ r ∈ L, r < M) {r : Nat} (hr : r ∈ L)
    (x : Nat) : phi M P Ux k x = r ↔ x = r := by
  have hrM := hM r hr
  by_cases hk : k = some x
  · have hxL := hkL x hk
    unfold phi
    rw [if_pos hk]
    exact ⟨fun h => absurd (h ▸ hrM) (Nat.not_lt_of_le (Nat.le_add_right _ _)),
      fun h => absurd (h ▸ hr) hxL⟩
  · rcases Nat.lt_or_ge x M with hx | hx
    · unfold phi
      rw [if_neg hk, if_pos hx]
    · exact ⟨fun h => absurd (h ▸ hrM) (Nat.not_lt_of_le (phi_high M P Ux k hk hx)),
        fun h => absurd (h ▸ hrM) (Nat.not_lt_of_le hx)⟩

theorem phi_mint (hkU : ∀ x, k = some x → x ∈ Ux) {i : Nat} (hi : i < P) :
    phi M P Ux k (mintAt Ux i) = mintAt (redUsed M P Ux) i := by
  have hk : k ≠ some (mintAt Ux i) := fun h => mintAt_not_mem Ux i (hkU _ h)
  unfold phi
  rw [if_neg hk]
  rcases Nat.lt_or_ge (mintAt Ux i) M with hx | hx
  · rw [if_pos hx]
    exact ((mintAt_reduced M P Ux hi).1 hx).symm
  · rw [if_neg (Nat.not_lt_of_le hx), mintLookup_of hi]
    rfl

/-- The identifiers the renaming must keep apart: literal identifiers in use,
    the kept identifier, and the first `P` mints. -/
def RelId (L : List Nat) (x : Nat) : Prop :=
  (x ∈ L ∧ x ∈ Ux) ∨ k = some x ∨ ∃ i, i < P ∧ x = mintAt Ux i

theorem phi_cases {L : List Nat} (hkL : ∀ x, k = some x → x ∉ L) (hkU : ∀ x, k = some x → x ∈ Ux)
    (hM : ∀ r ∈ L, r < M) {x : Nat} (hx : RelId P Ux k L x) :
    (x < M ∧ x ∈ Ux ∧ phi M P Ux k x = x) ∨ (k = some x ∧ phi M P Ux k x = M + P) ∨
      (∃ i, i < P ∧ x = mintAt Ux i ∧ phi M P Ux k x = mintAt (redUsed M P Ux) i) := by
  rcases hx with ⟨hxL, hxU⟩ | hk | ⟨i, hi, rfl⟩
  · refine Or.inl ⟨hM x hxL, hxU, ?_⟩
    unfold phi
    rw [if_neg (fun h => hkL x h hxL), if_pos (hM x hxL)]
  · refine Or.inr (Or.inl ⟨hk, ?_⟩)
    unfold phi
    rw [if_pos hk]
  · exact Or.inr (Or.inr ⟨i, hi, rfl, phi_mint M P Ux k hkU hi⟩)

theorem phi_inj {L : List Nat} (hkL : ∀ x, k = some x → x ∉ L) (hkU : ∀ x, k = some x → x ∈ Ux)
    (hM : ∀ r ∈ L, r < M) {a b : Nat} (ha : RelId P Ux k L a) (hb : RelId P Ux k L b)
    (h : phi M P Ux k a = phi M P Ux k b) : a = b := by
  have hlowmem : ∀ x, x < M → x ∈ Ux → x ∈ redUsed M P Ux := fun x h1 h2 =>
    List.mem_append_left _ ((mem_lowUsed M Ux).mpr ⟨h1, h2⟩)
  have hκmem : M + P ∈ redUsed M P Ux := List.mem_append_right _ (List.mem_singleton_self _)
  have hmintlt : ∀ i, i < P → mintAt (redUsed M P Ux) i < M + P := fun i hi =>
    (mintAt_reduced M P Ux hi).2.2.2
  rcases phi_cases M P Ux k hkL hkU hM ha with ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha3⟩ | ⟨i, hi, ha1, ha3⟩ <;>
    rcases phi_cases M P Ux k hkL hkU hM hb with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb3⟩ | ⟨j, hj, hb1, hb3⟩ <;>
    rw [ha3, hb3] at h
  · exact h
  · exact absurd (h ▸ ha1) (Nat.not_lt_of_le (Nat.le_add_right _ _))
  · exact absurd (h ▸ hlowmem a ha1 ha2) (mintAt_not_mem _ j)
  · exact absurd (h ▸ hb1) (Nat.not_lt_of_le (Nat.le_add_right _ _))
  · exact Option.some.inj (ha1.symm.trans hb1)
  · exact absurd (h ▸ hmintlt j hj) (Nat.lt_irrefl _)
  · exact absurd (h.symm ▸ hlowmem b hb1 hb2) (mintAt_not_mem _ i)
  · exact absurd (h.symm ▸ hmintlt i hi) (Nat.lt_irrefl _)
  · rw [ha1, hb1, mintAt_inj h]

end Reduction3

/-! ## Reduction 3 -/

/-- The reduced input: renamed rows, and used set `U ∪ {κ}`. -/
def redState (M P : Nat) (k : Option Nat) (v : CodeState) : CodeState :=
  { Q := v.Q, rows := v.rows.map (ren (phi M P v.used k)), used := redUsed M P v.used }

theorem ren_inj {φ : Nat → Nat} {a b : Row} (hid : φ a.id = φ b.id → a.id = b.id)
    (h : ren φ a = ren φ b) : a = b := by
  have h1 : φ a.id = φ b.id := congrArg Row.id h
  have h2' : (ren φ a).sector = (ren φ b).sector := congrArg Row.sector h
  have h3' : (ren φ a).support = (ren φ b).support := congrArg Row.support h
  have h2 : a.sector = b.sector := h2'
  have h3 : a.support = b.support := h3'
  have h4 := hid h1
  cases a
  cases b
  cases h4
  cases h2
  cases h3
  rfl

theorem nodup_map_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hf, h => by
      have h' := List.nodup_cons.mp h
      refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_on
        (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) h'.2⟩
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      exact h'.1 (hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self he ▸ hb)

theorem comboAt_map_ren (φ : Nat → Nat) : ∀ (Rs : List Row) (c : List Bool) (q : Nat),
    comboAt (Rs.map (ren φ)) c q = comboAt Rs c q
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | ρ :: Rs, true :: cs, q => by
      show (ρ.support.contains q != comboAt (Rs.map (ren φ)) cs q) = _
      rw [comboAt_map_ren φ Rs cs q]
      rfl
  | _ :: Rs, false :: cs, q => comboAt_map_ren φ Rs cs q

/-- **Reduction 3.** Let every row of a well-formed input carry a literal
    identifier or the kept identifier `k`, which is used and not a literal. A
    disagreement survives on the input with the kept row renamed to
    `κ = M + P`, the mints renamed index by index, and `used` replaced by
    `U ∪ {κ}`, which is well-formed. -/
theorem reduction3 {l1 l2 : List KAtom} {v : CodeState} {k : Option Nat}
    (hwf : EncodingWellFormed v) (h : ¬ KAgree l1 l2 v)
    (hrows : ∀ ρ ∈ v.rows, ρ.id ∈ litsOf l1 l2 ∨ k = some ρ.id)
    (hkL : ∀ x, k = some x → x ∉ litsOf l1 l2) (hkU : ∀ x, k = some x → x ∈ v.used) :
    let M := bound (litsOf l1 l2)
    let P := nAdds l1 + nAdds l2
    EncodingWellFormed (redState M P k v) ∧ ¬ KAgree l1 l2 (redState M P k v) := by
  intro M P
  let L := litsOf l1 l2
  let Ux := v.used
  let Uy := redUsed M P Ux
  let φ := phi M P Ux k
  have hM : ∀ r ∈ L, r < M := fun r hr => mem_lt_bound L r hr
  have hlit : ∀ r ∈ L, ∀ x, φ x = r ↔ x = r := fun r hr x => phi_lit M P Ux k hkL hM hr x
  have hrel : ∀ ρ ∈ v.rows, RelId P Ux k L ρ.id := by
    intro ρ hρ
    rcases hrows ρ hρ with h1 | h1
    · exact Or.inl ⟨h1, ids_subset_used_of_wf hwf ρ hρ⟩
    · exact Or.inr (Or.inl h1)
  have hinj : ∀ a b, RelId P Ux k L a → RelId P Ux k L b → φ a = φ b → a = b :=
    fun a b ha hb he => phi_inj M P Ux k hkL hkU hM ha hb he
  -- the bridges
  have hux : v.used = Ux ++ mintList Ux 0 := (List.append_nil _).symm
  have huy : (redState M P k v).used = Uy ++ mintList Uy 0 := (List.append_nil _).symm
  have hn1 : nAdds l1 ≤ P := Nat.le_add_right _ _
  have hn2 : nAdds l2 ≤ P := Nat.le_add_left _ _
  have run : ∀ l : List KAtom, (∀ r ∈ kLits l, r ∈ L) → nAdds l ≤ P →
      (KRunOK v l ↔ mRunOK v.Q (mintAt Ux) v.rows 0 l ∧ CapOK Ux 0 (nAdds l)) ∧
      (KRunOK (redState M P k v) l ↔ mRunOK v.Q (mintAt Ux) v.rows 0 l ∧ CapOK Uy 0 (nAdds l)) ∧
      kRes v l = ⟨v.Q, mRes (mintAt Ux) v.rows 0 l, Ux ++ mintList Ux (0 + nAdds l)⟩ ∧
      kRes (redState M P k v) l = ⟨v.Q, (mRes (mintAt Ux) v.rows 0 l).map (ren φ),
        Uy ++ mintList Uy (0 + nAdds l)⟩ := by
    intro l hlL hnl
    obtain ⟨b1, b2⟩ := kRun_bridge Ux l v 0 hux
    obtain ⟨c1, c2⟩ := kRun_bridge Uy l (redState M P k v) 0 huy
    obtain ⟨r1, r2⟩ := mRun_ren v.Q φ (mintAt Ux) (mintAt Uy) l v.rows 0
      (fun r hr x => hlit r (hlL r hr) x)
      (fun i _ hi => (phi_mint M P Ux k hkU (Nat.lt_of_lt_of_le hi (by rw [Nat.zero_add]; exact hnl))).symm)
    refine ⟨b1, ?_, b2, ?_⟩
    · rw [c1]
      show (mRunOK v.Q (mintAt Uy) (v.rows.map (ren φ)) 0 l ∧ _) ↔ _
      rw [← r1]
    · rw [c2]
      show (⟨v.Q, mRes (mintAt Uy) (v.rows.map (ren φ)) 0 l, _⟩ : CodeState) = _
      rw [r2]
  have hL1 : ∀ r ∈ kLits l1, r ∈ L := fun r hr => List.mem_append_left _ hr
  have hL2 : ∀ r ∈ kLits l2, r ∈ L := fun r hr => List.mem_append_right _ hr
  obtain ⟨v1, w1, e1, f1⟩ := run l1 hL1 hn1
  obtain ⟨v2, w2, e2, f2⟩ := run l2 hL2 hn2
  have capxy : ∀ n, n ≤ P → CapOK Ux 0 n → CapOK Uy 0 n := fun n hn hc i h0 hi =>
    Nat.lt_of_le_of_lt (mintAt_reduced M P Ux (Nat.lt_of_lt_of_le hi (by rw [Nat.zero_add]; exact hn))).2.2.1
      (hc i h0 hi)
  have caple : ∀ U n n', n' ≤ n → CapOK U 0 n → CapOK U 0 n' := fun _ _ _ hle hc i h0 hi =>
    hc i h0 (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left hle 0))
  -- results on the reduced input
  have hmemR : ∀ l : List KAtom, nAdds l ≤ P → ∀ ρ ∈ mRes (mintAt Ux) v.rows 0 l, RelId P Ux k L ρ.id := by
    intro l hnl ρ hρ
    rcases mem_mRes (mintAt Ux) l v.rows 0 ρ hρ with h1 | ⟨i, _, hi, he⟩
    · exact hrel ρ h1
    · exact Or.inr (Or.inr ⟨i, Nat.lt_of_lt_of_le hi (by rw [Nat.zero_add]; exact hnl), he⟩)
  refine ⟨?_, fun ha => h ?_⟩
  · -- well-formedness of the reduced input
    obtain ⟨hQn, hidn, hids, hsupp, hsnd, hsrt, hI1, hI2⟩ := hwf
    have hwf' : EncodingWellFormed v := ⟨hQn, hidn, hids, hsupp, hsnd, hsrt, hI1, hI2⟩
    have hpre : ∀ row ∈ (redState M P k v).rows, ∃ ρ ∈ v.rows, row = ren φ ρ := fun row hrow => by
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hrow
      exact ⟨ρ, hρ, rfl⟩
    have hidsR : ((redState M P k v).rows.map Row.id).Nodup := by
      show ((v.rows.map (ren φ)).map Row.id).Nodup
      rw [List.map_map]
      exact nodup_map_on (fun a ha b hb he => eq_of_mem_of_id_eq hidn ha hb
        (hinj _ _ (hrel a ha) (hrel b hb) he)) (nodup_of_nodup_map_id hidn)
    refine ⟨hQn, hidsR, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine List.all_eq_true.mpr (fun x hx => ?_)
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hx
      obtain ⟨ρ, hρ, rfl⟩ := hpre row hrow
      refine List.contains_iff_mem.mpr ?_
      rcases phi_cases M P Ux k hkL hkU hM (hrel ρ hρ) with ⟨h1, h2, h3⟩ | ⟨_, h3⟩ | ⟨i, _, he, _⟩
      · show phi M P Ux k ρ.id ∈ Uy
        rw [h3]
        exact List.mem_append_left _ ((mem_lowUsed M Ux).mpr ⟨h1, h2⟩)
      · show phi M P Ux k ρ.id ∈ Uy
        rw [h3]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact absurd (he ▸ ids_subset_used_of_wf hwf' ρ hρ) (mintAt_not_mem Ux i)
    · refine List.all_eq_true.mpr (fun row hrow => ?_)
      obtain ⟨ρ, hρ, rfl⟩ := hpre row hrow
      exact List.all_eq_true.mp hsupp ρ hρ
    · refine List.all_eq_true.mpr (fun row hrow => ?_)
      obtain ⟨ρ, hρ, rfl⟩ := hpre row hrow
      exact List.all_eq_true.mp hsnd ρ hρ
    · refine List.all_eq_true.mpr (fun row hrow => ?_)
      obtain ⟨ρ, hρ, rfl⟩ := hpre row hrow
      exact List.all_eq_true.mp hsrt ρ hρ
    · intro rX rZ hX hZ hsX hsZ
      obtain ⟨a, ha, rfl⟩ := hpre rX hX
      obtain ⟨b, hb, rfl⟩ := hpre rZ hZ
      exact hI1 a b ha hb hsX hsZ
    · refine i2_of_inSpanF hidsR (fun row hrow R hR hspan => ?_)
      obtain ⟨a, ha, rfl⟩ := hpre row hrow
      let Rs := v.rows.filter (fun x => R.contains (ren φ x))
      have hRs : ∀ x ∈ R, x ∈ Rs.map (ren φ) := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := hpre x (hR x hx).1
        exact List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy, (rows_contains_iff _ _).mpr hx⟩, rfl⟩
      obtain ⟨c, hc⟩ := inSpanF_mono hRs hspan
      refine indepF_of_wf hwf' a.sector a (List.mem_filter.mpr ⟨ha, decide_eq_true rfl⟩) Rs
        (fun x hx => ?_) ⟨c, fun q hq => by rw [← comboAt_map_ren φ]; exact hc q hq⟩
      obtain ⟨hxv, hxR⟩ := List.mem_filter.mp hx
      obtain ⟨_, hxs, hxid⟩ := hR _ ((rows_contains_iff _ _).mp hxR)
      exact ⟨List.mem_filter.mpr ⟨hxv, decide_eq_true hxs⟩, fun he => hxid (by
        show φ x.id = φ a.id
        rw [he])⟩
  · -- agreement on the reduced input gives agreement on the input
    have usedx : ∀ {n1 n2 : Nat}, (∀ x, x ∈ Uy ++ mintList Uy (0 + n1) ↔ x ∈ Uy ++ mintList Uy (0 + n2)) →
        n1 = n2 := fun he => by
      have := mintList_used_iff he
      rw [Nat.zero_add, Nat.zero_add] at this
      exact this
    have hboth : KRunOK (redState M P k v) l1 → KRunOK (redState M P k v) l2 → nAdds l1 = nAdds l2 := by
      intro a1 a2
      have he := ha.2 a1 a2
      rw [f1, f2] at he
      exact usedx (fun x => by
        have := codeStateEquiv_used_mem he x
        exact this)
    refine ⟨⟨fun a1 => ?_, fun a2 => ?_⟩, fun a1 a2 => ?_⟩
    · obtain ⟨m1, cx1⟩ := v1.mp a1
      have ar1 : KRunOK (redState M P k v) l1 := w1.mpr ⟨m1, capxy _ hn1 cx1⟩
      have ar2 := ha.1.mp ar1
      obtain ⟨m2, _⟩ := w2.mp ar2
      exact v2.mpr ⟨m2, caple Ux _ _ (Nat.le_of_eq (hboth ar1 ar2).symm) cx1⟩
    · obtain ⟨m2, cx2⟩ := v2.mp a2
      have ar2 : KRunOK (redState M P k v) l2 := w2.mpr ⟨m2, capxy _ hn2 cx2⟩
      have ar1 := ha.1.mpr ar2
      obtain ⟨m1, _⟩ := w1.mp ar1
      exact v1.mpr ⟨m1, caple Ux _ _ (Nat.le_of_eq (hboth ar1 ar2)) cx2⟩
    · obtain ⟨m1, cx1⟩ := v1.mp a1
      obtain ⟨m2, cx2⟩ := v2.mp a2
      have ar1 : KRunOK (redState M P k v) l1 := w1.mpr ⟨m1, capxy _ hn1 cx1⟩
      have ar2 : KRunOK (redState M P k v) l2 := w2.mpr ⟨m2, capxy _ hn2 cx2⟩
      have hn := hboth ar1 ar2
      have he := ha.2 ar1 ar2
      rw [f1, f2] at he
      rw [e1, e2, hn]
      refine codeStateEquiv_of_mem (fun _ => Iff.rfl) (fun ρ => ?_) (fun _ => Iff.rfl)
      have hr := codeStateEquiv_rows_mem he
      show ρ ∈ mRes (mintAt Ux) v.rows 0 l1 ↔ ρ ∈ mRes (mintAt Ux) v.rows 0 l2
      constructor
      · intro hρ
        obtain ⟨ρ', hρ', he'⟩ := List.mem_map.mp ((hr (ren φ ρ)).mp (List.mem_map.mpr ⟨ρ, hρ, rfl⟩))
        rw [← ren_inj (fun hh => hinj _ _ (hmemR l2 hn2 ρ' hρ') (hmemR l1 hn1 ρ hρ) hh) he']
        exact hρ'
      · intro hρ
        obtain ⟨ρ', hρ', he'⟩ := List.mem_map.mp ((hr (ren φ ρ)).mpr (List.mem_map.mpr ⟨ρ, hρ, rfl⟩))
        rw [← ren_inj (fun hh => hinj _ _ (hmemR l1 hn1 ρ' hρ') (hmemR l2 hn2 ρ hρ) hh) he']
        exact hρ'

end CodeCalculus
