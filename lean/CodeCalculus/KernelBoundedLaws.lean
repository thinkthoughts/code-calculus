import CodeCalculus.KernelSwapFamily

namespace CodeCalculus

/-!
# Bounded laws are not complete for `≅` on the kernel fragment

`spec/OPERATIONAL_SEMANTICS.md` §4.91.2, Theorem 9 item 2 and Corollary 9.1′.

A *law set* `Λ` is a set of pairs of commands, its instances. It is *sound*
when every instance relates two kernel commands with `m₁ ≅ m₂`, and
*`k`-bounded* when every instance has at most `k` atoms on each side. A finite
set of atom-level schemata, whatever its side conditions, is `k`-bounded for
`k` its longest pattern. `SysDerivable Λ` is the least equivalence relation on
kernel commands that contains the structural laws (skip identity on both
sides, associativity), the commutation of two deletions, the failure law, and
the instances of `Λ`, and that is closed under the congruences for `seq`.

What is here:

* **Soundness of the system** (`sound_of_sysDerivable`).
* **The invariant** (`headInv_of_sysDerivable`). For every derivable pair
  `(m₁, m₂)` and every context of kernel atoms `p, s`: the atom list
  `p ++ atoms m₁ ++ s` is in the class of `L_k` (its command is `≅ L_k`)
  exactly when `p ++ atoms m₂ ++ s` is, and then the two lists have the same
  head sector, the sector of their first atom. The only step that can change
  the head is a law instance at the front, and there the head is fixed by the
  run from the empty state (`kRes_structure`, Step 1 of §4.91.2), by the pad
  rows every list of the class displays (`inClass_pads`, Step 2), and by the
  probe that defeats a `Z` head (`probe_separates`, Step 3).
* **Theorem 9, item 2** (`not_sysDerivable_swap`): for every `k` with
  `k + 4` within the identifier capacity and every sound `k`-bounded `Λ`, the
  system does not derive `L_k = R_k`, although `L_k ≅ R_k`
  (`cmdEquiv_swap`). Hence the system is not complete
  (`sysDerivable_not_complete`).
* **Corollary 9.1′** (`no_bounded_normal_form`): no rewriting relation whose
  steps are derivable in such a system sends every two `≅`-equivalent kernel
  commands to a common reduct.
* The decided law of §4.91.1 (`KernelAxiomatization.lean`) is therefore not
  bounded (`decidedLaw_not_bounded`).
* **The system of §4.69.2.** `LawDerivableWith Λ` is `LawDerivable` with the
  instances of `Λ`; its rules are not restricted to kernel commands. A
  derivation in it with one end a kernel command defined somewhere restricts
  to `SysDerivable Λ` (`sysDerivable_of_lawDerivableWith`), and `L_k` is such
  a command, so Theorem 9, item 2, holds for it too
  (`not_lawDerivableWith_swap`, `lawDerivableWith_not_complete`).

Every result for bounded law sets assumes `k + 4 ≤ totalIdentifiers`, so it
covers bounds up to `totalIdentifiers - 4`. A complete bounded system exists
vacuously at about `2 * totalIdentifiers` atoms (§4.91.2, a hand argument
not mechanized here).

Nothing here uses `sorry`, an axiom, or `Classical.choice`.
-/

/-! ## Step 1: runs from a range state -/

/-- The additions of an atom list, as (sector, support) pairs. -/
def kAdds : List KAtom → List (Sector × List Nat)
  | [] => []
  | KAtom.del _ :: l => kAdds l
  | KAtom.add σ S :: l => (σ, S) :: kAdds l

theorem kAdds_append : ∀ (l l' : List KAtom), kAdds (l ++ l') = kAdds l ++ kAdds l'
  | [], _ => rfl
  | KAtom.del _ :: l, l' => kAdds_append l l'
  | KAtom.add σ S :: l, l' => by
      show (σ, S) :: kAdds (l ++ l') = (σ, S) :: (kAdds l ++ kAdds l')
      rw [kAdds_append l l']

theorem kAdds_length_le : ∀ (l : List KAtom), (kAdds l).length ≤ l.length
  | [] => Nat.le_refl 0
  | KAtom.del _ :: l => Nat.le_succ_of_le (kAdds_length_le l)
  | KAtom.add _ _ :: l => Nat.succ_le_succ (kAdds_length_le l)

/-- The rows minted by a list of additions, with consecutive identifiers from
    `j`. -/
def mintedFrom : Nat → List (Sector × List Nat) → List Row
  | _, [] => []
  | j, p :: A => ⟨j, p.1, p.2⟩ :: mintedFrom (j + 1) A

theorem mintedFrom_append : ∀ (j : Nat) (A B : List (Sector × List Nat)),
    mintedFrom j (A ++ B) = mintedFrom j A ++ mintedFrom (j + A.length) B
  | j, [], B => by
      show mintedFrom j B = [] ++ mintedFrom (j + 0) B
      rw [Nat.add_zero]
      rfl
  | j, p :: A, B => by
      show (⟨j, p.1, p.2⟩ : Row) :: mintedFrom (j + 1) (A ++ B) =
        ⟨j, p.1, p.2⟩ :: (mintedFrom (j + 1) A ++ mintedFrom (j + (A.length + 1)) B)
      rw [mintedFrom_append (j + 1) A B, show j + 1 + A.length = j + (A.length + 1) by omega]

theorem mintedFrom_id_bounds : ∀ (j : Nat) (A : List (Sector × List Nat)) (ρ : Row),
    ρ ∈ mintedFrom j A → j ≤ ρ.id ∧ ρ.id < j + A.length
  | _, [], _, h => absurd h List.not_mem_nil
  | j, p :: A, ρ, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨Nat.le_refl j, by show j < j + (A.length + 1); omega⟩
      · have := mintedFrom_id_bounds (j + 1) A ρ h'
        exact ⟨by omega, by show ρ.id < j + (A.length + 1); omega⟩

theorem mintedFrom_eq_of_id : ∀ (j : Nat) (A : List (Sector × List Nat)) (ρ ρ' : Row),
    ρ ∈ mintedFrom j A → ρ' ∈ mintedFrom j A → ρ.id = ρ'.id → ρ = ρ'
  | _, [], _, _, h, _, _ => absurd h List.not_mem_nil
  | j, p :: A, ρ, ρ', h, h', hid => by
      rcases List.mem_cons.mp h with rfl | h1 <;> rcases List.mem_cons.mp h' with rfl | h2
      · rfl
      · have := (mintedFrom_id_bounds (j + 1) A ρ' h2).1
        have e : j = ρ'.id := hid
        omega
      · have := (mintedFrom_id_bounds (j + 1) A ρ h1).1
        have e : ρ.id = j := hid
        omega
      · exact mintedFrom_eq_of_id (j + 1) A ρ ρ' h1 h2 hid

theorem exists_mintedFrom_of_mem : ∀ (j : Nat) (A : List (Sector × List Nat))
    (x : Sector × List Nat), x ∈ A →
    ∃ ρ ∈ mintedFrom j A, ρ.sector = x.1 ∧ j ≤ ρ.id ∧ ρ.id < j + A.length
  | _, [], _, h => absurd h List.not_mem_nil
  | j, p :: A, x, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨⟨j, x.1, x.2⟩, List.mem_cons_self, rfl, Nat.le_refl j,
          by show j < j + (A.length + 1); omega⟩
      · obtain ⟨ρ, hρ, hs, h1, h2⟩ := exists_mintedFrom_of_mem (j + 1) A x h'
        exact ⟨ρ, List.mem_cons_of_mem _ hρ, hs, by omega,
          by show ρ.id < j + (A.length + 1); omega⟩

/-- **Step 1 of §4.91.2.** On an admitted run from a state whose used list is
    `[0, j)` and whose rows carry identifiers below `j`, the `i`-th addition
    mints `j + i`, and a row is displayed at the end exactly when it was
    displayed at the start or minted, and its identifier is never deleted. -/
theorem kRes_structure : ∀ (l : List KAtom) (u : CodeState) (j : Nat),
    u.used = List.range j → (∀ ρ ∈ u.rows, ρ.id < j) → KRunOK u l →
    (kRes u l).used = List.range (j + (kAdds l).length) ∧
    ∀ ρ, ρ ∈ (kRes u l).rows ↔ (ρ ∈ u.rows ∨ ρ ∈ mintedFrom j (kAdds l)) ∧ ρ.id ∉ kLits l
  | [], u, j, hu, _, _ =>
      ⟨by show u.used = List.range (j + 0); rw [hu]; rfl, fun ρ =>
        ⟨fun h => ⟨Or.inl h, fun h' => absurd h' List.not_mem_nil⟩,
         fun ⟨h, _⟩ => h.elim id (fun h' => absurd h' List.not_mem_nil)⟩⟩
  | KAtom.del r :: l, u, j, hu, hid, ⟨hd, hrest⟩ => by
      have hr : r < j := by
        obtain ⟨row, hrow, hrid⟩ := hd
        rw [← hrid]
        exact hid row hrow
      obtain ⟨h1, h2⟩ := kRes_structure l (deleteState u r) j hu
        (fun ρ hρ => hid ρ (mem_deleteState_rows.mp hρ).1) hrest
      refine ⟨h1, fun ρ => ?_⟩
      show ρ ∈ (kRes (deleteState u r) l).rows ↔
        (ρ ∈ u.rows ∨ ρ ∈ mintedFrom j (kAdds l)) ∧ ρ.id ∉ r :: kLits l
      rw [h2 ρ, mem_deleteState_rows]
      constructor
      · rintro ⟨h | h, hn⟩
        · exact ⟨Or.inl h.1, fun hm => (List.mem_cons.mp hm).elim h.2 hn⟩
        · refine ⟨Or.inr h, fun hm => (List.mem_cons.mp hm).elim (fun he => ?_) hn⟩
          have := (mintedFrom_id_bounds j _ ρ h).1
          omega
      · rintro ⟨h | h, hn⟩
        · exact ⟨Or.inl ⟨h, fun he => hn (by rw [he]; exact List.mem_cons_self)⟩,
            fun hm => hn (List.mem_cons_of_mem _ hm)⟩
        · exact ⟨Or.inr h, fun hm => hn (List.mem_cons_of_mem _ hm)⟩
  | KAtom.add σ S :: l, u, j, hu, hid, ⟨_, hrest⟩ => by
      have hm : canonicalMint u.used = j := by rw [hu, canonicalMint_range]
      obtain ⟨h1, h2⟩ := kRes_structure l (addState u σ S) (j + 1)
        (by show u.used ++ [canonicalMint u.used] = _; rw [hm, hu, List.range_succ])
        (fun ρ hρ => by
          rcases List.mem_append.mp hρ with h | h
          · exact Nat.lt_succ_of_lt (hid ρ h)
          · rw [List.mem_singleton.mp h]
            show canonicalMint u.used < j + 1
            rw [hm]
            exact Nat.lt_succ_self j) hrest
      refine ⟨?_, fun ρ => ?_⟩
      · show (kRes (addState u σ S) l).used = List.range (j + ((kAdds l).length + 1))
        rw [h1]
        exact congrArg List.range (by omega)
      show ρ ∈ (kRes (addState u σ S) l).rows ↔
        (ρ ∈ u.rows ∨ ρ ∈ (⟨j, σ, S⟩ : Row) :: mintedFrom (j + 1) (kAdds l)) ∧ ρ.id ∉ kLits l
      rw [h2 ρ]
      show ((ρ ∈ u.rows ++ [⟨canonicalMint u.used, σ, S⟩]) ∨ _) ∧ _ ↔ _
      rw [hm]
      constructor
      · rintro ⟨h | h, hn⟩
        · rcases List.mem_append.mp h with h' | h'
          · exact ⟨Or.inl h', hn⟩
          · exact ⟨Or.inr (by rw [List.mem_singleton.mp h']; exact List.mem_cons_self), hn⟩
        · exact ⟨Or.inr (List.mem_cons_of_mem _ h), hn⟩
      · rintro ⟨h | h, hn⟩
        · exact ⟨Or.inl (List.mem_append_left _ h), hn⟩
        · rcases List.mem_cons.mp h with h' | h'
          · exact ⟨Or.inl (List.mem_append_right _ (by rw [h']; exact List.mem_singleton_self _)),
              hn⟩
          · exact ⟨Or.inr h', hn⟩

theorem kRes_used_mono : ∀ (l : List KAtom) (u : CodeState) {x : Nat}, x ∈ u.used →
    x ∈ (kRes u l).used
  | [], _, _, h => h
  | KAtom.del r :: l, u, _, h => kRes_used_mono l (deleteState u r) h
  | KAtom.add σ S :: l, u, _, h => kRes_used_mono l (addState u σ S) (List.mem_append_left _ h)

theorem wf_kRes {l : List KAtom} {u : CodeState} (hwf : EncodingWellFormed u)
    (h : KRunOK u l) : EncodingWellFormed (kRes u l) :=
  kernelCmd_preserves_wf (kernelCmd_kAtoms l) ((eval_ofAtoms_kRes l u hwf _).mpr ⟨h, rfl⟩) hwf

/-! ## Step 3: the probe -/

/-- `u` with one more qubit `f` and one more `X` row `(N, {q, f})`. -/
def extState (f N q : Nat) (u : CodeState) : CodeState :=
  ⟨u.Q ++ [f], ⟨N, Sector.X, [q, f]⟩ :: u.rows, N :: u.used⟩

/-- A run whose additions are all in sector `X` survives the extra row. -/
theorem kRunOK_ext (f N q : Nat) : ∀ (l : List KAtom) (u : CodeState) (j : Nat),
    EncodingWellFormed u → u.used = List.range j → j + l.length ≤ N → f ∉ u.Q →
    (∀ x ∈ kAdds l, x.1 = Sector.X) → KRunOK u l → KRunOK (extState f N q u) l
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
      · have heq : deleteState (extState f N q u) r = extState f N q (deleteState u r) := by
          show CodeState.mk (u.Q ++ [f]) ((⟨N, Sector.X, [q, f]⟩ :: u.rows).filter
            (fun row : Row => decide (row.id ≠ r))) (N :: u.used) = _
          rw [List.filter_cons_of_pos (p := fun row : Row => decide (row.id ≠ r))
            (show decide (N ≠ r) = true from decide_eq_true (Ne.symm hr))]
          rfl
        rw [heq]
        exact kRunOK_ext f N q l (deleteState u r) j (wf_deleteState u r hwf) hu (by omega) hf
          hX hrest
  | KAtom.add σ S :: l, u, j, hwf, hu, hN, hf, hX, ⟨hp, hrest⟩ => by
      have hσ : σ = Sector.X := hX (σ, S) List.mem_cons_self
      subst hσ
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
          exact absurd hsec (fun h => Sector.noConfusion h)
        · exact hp.2.2.2.1 row h hsec
      · intro hspan
        have hspan' : InSpanF (u.Q ++ [f])
            (⟨N, Sector.X, [q, f]⟩ :: sectorRows u Sector.X) (fun x => S.contains x) :=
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
      · have heq : addState (extState f N q u) Sector.X S =
            extState f N q (addState u Sector.X S) := by
          show CodeState.mk (u.Q ++ [f])
            ((⟨N, Sector.X, [q, f]⟩ :: u.rows) ++ [⟨canonicalMint (N :: u.used), Sector.X, S⟩])
            ((N :: u.used) ++ [canonicalMint (N :: u.used)]) =
            CodeState.mk (u.Q ++ [f])
            (⟨N, Sector.X, [q, f]⟩ :: (u.rows ++ [⟨canonicalMint u.used, Sector.X, S⟩]))
            (N :: (u.used ++ [canonicalMint u.used]))
          rw [hm', hm]
          rfl
        rw [heq]
        exact kRunOK_ext f N q l (addState u Sector.X S) (j + 1) (wf_addState_of_premises hwf hp)
          (by show u.used ++ [canonicalMint u.used] = _; rw [hm, hu, List.range_succ])
          (by omega) hf (fun x hx => hX x (List.mem_cons_of_mem _ hx)) hrest

/-- The probe of Step 3 is well-formed. -/
theorem extState_empty_wf {n N q : Nat} (hq : q < n) :
    EncodingWellFormed (extState n N q (emptyState n)) := by
  have hQ : List.range n ++ [n] = List.range (n + 1) := (List.range_succ).symm
  have hrow : ∀ ρ, ρ ∈ (extState n N q (emptyState n)).rows → ρ = ⟨N, Sector.X, [q, n]⟩ :=
    fun ρ h => List.mem_singleton.mp h
  have hids : ((extState n N q (emptyState n)).rows.map Row.id).Nodup := single_nodup N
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
  · intro rX rZ _ hZ _ hsZ
    rw [hrow rZ hZ] at hsZ
    exact Sector.noConfusion hsZ
  · intro row hr
    unfold IndependentGenerator
    rw [rowById_of_mem _ hids row hr]
    refine not_inSpanRows_of_fresh (q := q) (List.mem_append_left _ (List.mem_range.mpr hq))
      (by rw [hrow row hr]; exact List.mem_cons_self) ?_
    intro r hr' _
    obtain ⟨hr1, hne⟩ := List.mem_filter.mp hr'
    have hne' : r.id ≠ row.id := (of_decide_eq_true hne).2
    exact hne' (by rw [hrow r hr1, hrow row hr])

theorem cnt_pair_zero {q n : Nat} : ∀ (B : List Nat), (∀ x ∈ B, x ≠ q ∧ x ≠ n) →
    cnt B (fun x => [q, n].contains x) = 0
  | [], _ => rfl
  | b :: B, h => by
      rw [cnt_cons, cnt_pair_zero B (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      have hb := h b List.mem_cons_self
      rw [contains_false_of_not_mem (l := [q, n]) (fun hm => by
        rcases List.mem_cons.mp hm with e | e
        · exact hb.1 e
        · exact hb.2 (List.mem_singleton.mp e))]
      rfl

theorem cnt_pair_one {q n : Nat} : ∀ (B : List Nat), B.Nodup → q ∈ B → n ∉ B →
    cnt B (fun x => [q, n].contains x) = 1
  | [], _, h, _ => absurd h List.not_mem_nil
  | b :: B, hnd, hq, hn => by
      have hnd' := List.nodup_cons.mp hnd
      rw [cnt_cons]
      rcases List.mem_cons.mp hq with e | e
      · subst e
        rw [cnt_pair_zero B (fun x hx => ⟨fun h => hnd'.1 (by rw [← h]; exact hx),
          fun h => hn (List.mem_cons_of_mem _ (by rw [← h]; exact hx))⟩),
          show [q, n].contains q = true from List.contains_iff_mem.mpr List.mem_cons_self]
        rfl
      · rw [cnt_pair_one B hnd'.2 e (fun h => hn (List.mem_cons_of_mem _ h))]
        have hbq : b ≠ q := fun h => hnd'.1 (by rw [h]; exact e)
        have hbn : b ≠ n := fun h => hn (by rw [h]; exact List.mem_cons_self)
        rw [contains_false_of_not_mem (l := [q, n]) (fun hm => by
          rcases List.mem_cons.mp hm with e' | e'
          · exact hbq e'
          · exact hbn (List.mem_singleton.mp e'))]
        rfl

/-- **Step 3 of §4.91.2.** A list whose additions are all in sector `X` and a
    list whose first atom adds a `Z` row, both admitted on the empty state,
    disagree on a well-formed probe. -/
theorem probe_separates {n : Nat} {w w' : List KAtom} {B' : List Nat}
    (hw : KRunOK (emptyState n) w) (hX : ∀ x ∈ kAdds w, x.1 = Sector.X)
    (hw' : KRunOK (emptyState n) (KAtom.add Sector.Z B' :: w')) :
    ¬ ∀ v, EncodingWellFormed v → KAgree w (KAtom.add Sector.Z B' :: w') v := by
  intro hagree
  have hp' : AddPremises (emptyState n) Sector.Z B' := hw'.1
  cases B' with
  | nil =>
      exact span_of_addPremises hp' (inSpanF_congr (fun _ _ => rfl) (inSpanF_zero _ _))
  | cons q B'' =>
      have hq : q < n := List.mem_range.mp (hp'.1 q List.mem_cons_self)
      have hwf := extState_empty_wf (N := w.length) hq
      have hrun : KRunOK (extState n w.length q (emptyState n)) w :=
        kRunOK_ext n w.length q w (emptyState n) 0 (emptyState_wf n) rfl (by omega)
          (fun h => Nat.lt_irrefl n (List.mem_range.mp h)) hX hw
      obtain ⟨hp1, _⟩ := ((hagree _ hwf).1.mp hrun)
      have h1 := hp1.2.2.2.1 ⟨w.length, Sector.X, [q, n]⟩ List.mem_cons_self rfl
      rw [supportIntersectionSize_eq_cnt, cnt_pair_one (q :: B'') hp'.2.1 List.mem_cons_self
        (fun h => Nat.lt_irrefl n (List.mem_range.mp (hp'.1 n h)))] at h1
      exact absurd h1 (by decide)

/-! ## The class of `L_k` and its head sector -/

/-- An atom list is in the class of `L_k` when its command is `≅ L_k`. -/
def InClass (k : Nat) (l : List KAtom) : Prop := CmdEquiv (cmdOf l) (swapLeft k)

/-- The sector of the first atom, when it is an addition. -/
def headSector : List KAtom → Option Sector
  | KAtom.add σ _ :: _ => some σ
  | _ => none

theorem headSector_cons (a : KAtom) (l l' : List KAtom) :
    headSector (a :: l) = headSector (a :: l') := by
  cases a <;> rfl

section Class

variable {k : Nat} (hk : k + 4 ≤ totalIdentifiers)
include hk

theorem inClass_run {l : List KAtom} (h : InClass k l) :
    KRunOK (emptyState (k + 2)) l ∧
      (kRes (emptyState (k + 2)) l ≡ kRes (emptyState (k + 2)) (swapL k)) := by
  have ha := cmdEquiv_cmdOf_iff.mp h (emptyState (k + 2)) (emptyState_wf _)
  have hL := kRunOK_swapL_empty hk
  have hl := ha.1.mpr hL
  exact ⟨hl, ha.2 hl hL⟩

/-- A list of the class starts with an addition. -/
theorem inClass_head {l : List KAtom} (h : InClass k l) :
    ∃ σ B rest, l = KAtom.add σ B :: rest := by
  obtain ⟨hrun, heq⟩ := inClass_run hk h
  cases l with
  | nil =>
      obtain ⟨i, hi⟩ := swapL_empty_last_mem k
      exact absurd ((codeStateEquiv_rows_mem heq _).mpr hi) List.not_mem_nil
  | cons a rest =>
      cases a with
      | del r =>
          obtain ⟨row, hrow, _⟩ := hrun.1
          exact absurd hrow List.not_mem_nil
      | add σ B => exact ⟨σ, B, rest, rfl⟩

/-- **Step 2 of §4.91.2.** Every list of the class mints the pad rows. -/
theorem inClass_pads {l : List KAtom} (h : InClass k l) {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ k) :
    (⟨i, Sector.X, [i + 1]⟩ : Row) ∈ mintedFrom 0 (kAdds l) := by
  obtain ⟨hrun, heq⟩ := inClass_run hk h
  have hmem := (codeStateEquiv_rows_mem heq _).mpr (swapL_empty_pad_mem k h1 h2)
  have hs := (kRes_structure l (emptyState (k + 2)) 0 rfl
    (fun ρ hρ => absurd hρ List.not_mem_nil) hrun).2 ⟨i, Sector.X, [i + 1]⟩
  rcases (hs.mp hmem).1 with h' | h'
  · exact absurd h' List.not_mem_nil
  · exact h'

/-- In a list of the class, the additions of a window of at most `k` atoms at
    the front, other than the first atom, are in sector `X`. -/
theorem inClass_window {σ : Sector} {B : List Nat} {w s : List KAtom}
    (h : InClass k (KAtom.add σ B :: (w ++ s))) (hlen : w.length + 1 ≤ k) :
    ∀ x ∈ kAdds w, x.1 = Sector.X := by
  intro x hx
  obtain ⟨ρ, hρ, hs, hlo, hhi⟩ := exists_mintedFrom_of_mem 1 (kAdds w) x hx
  have hlen' := kAdds_length_le w
  have hmem : ρ ∈ mintedFrom 0 (kAdds (KAtom.add σ B :: (w ++ s))) := by
    show ρ ∈ (⟨0, σ, B⟩ : Row) :: mintedFrom (0 + 1) (kAdds (w ++ s))
    rw [kAdds_append, mintedFrom_append]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hρ)
  have hpad := inClass_pads hk h (i := ρ.id) hlo (by omega)
  have := mintedFrom_eq_of_id 0 _ ρ _ hmem hpad rfl
  rw [← hs, this]

/-- One window empty forces the other empty. -/
theorem window_empty {w s : List KAtom}
    (hag : ∀ v, EncodingWellFormed v → KAgree [] w v) (hc : InClass k (w ++ s)) : w = [] := by
  cases w with
  | nil => rfl
  | cons a w' =>
      exfalso
      obtain ⟨σ, B, rest, he⟩ := inClass_head hk hc
      have ha : a = KAtom.add σ B := (List.cons.inj he).1
      subst ha
      obtain ⟨hrun, _⟩ := inClass_run hk hc
      have hw : KRunOK (emptyState (k + 2)) (KAtom.add σ B :: w') :=
        ((kRunOK_append (KAtom.add σ B :: w') s _).mp hrun).1
      have he' := (hag _ (emptyState_wf (k + 2))).2 trivial hw
      have hu := kRes_used_mono w' (addState (emptyState (k + 2)) σ B)
        (List.mem_append_right _ (List.mem_singleton_self (canonicalMint [])))
      exact absurd ((codeStateEquiv_used_mem he' _).mpr hu) List.not_mem_nil

/-- **Step 4 of §4.91.2, the window case.** Replacing a front window of at most
    `k` atoms by an equivalent one inside the class keeps the head sector. -/
theorem head_window {w1 w2 s : List KAtom}
    (h12 : ∀ v, EncodingWellFormed v → KAgree w1 w2 v) (hl1 : w1.length ≤ k)
    (hl2 : w2.length ≤ k) (hc1 : InClass k (w1 ++ s)) (hc2 : InClass k (w2 ++ s)) :
    headSector (w1 ++ s) = headSector (w2 ++ s) := by
  cases w1 with
  | nil =>
      rw [window_empty hk h12 hc2]
  | cons a1 w1' =>
    cases w2 with
    | nil =>
        exact absurd (window_empty hk (fun v hv => kAgree_symm (h12 v hv)) hc1)
          (fun h => List.cons_ne_nil _ _ h)
    | cons a2 w2' =>
      obtain ⟨σ1, B1, r1, e1⟩ := inClass_head hk hc1
      obtain ⟨σ2, B2, r2, e2⟩ := inClass_head hk hc2
      have ha1 : a1 = KAtom.add σ1 B1 := (List.cons.inj e1).1
      have ha2 : a2 = KAtom.add σ2 B2 := (List.cons.inj e2).1
      subst ha1 ha2
      have hrun1 := ((kRunOK_append _ s _).mp (inClass_run hk hc1).1).1
      have hrun2 := ((kRunOK_append _ s _).mp (inClass_run hk hc2).1).1
      have hX1 : ∀ x ∈ kAdds w1', x.1 = Sector.X :=
        inClass_window hk hc1 (by have : w1'.length + 1 ≤ k := hl1; exact this)
      have hX2 : ∀ x ∈ kAdds w2', x.1 = Sector.X :=
        inClass_window hk hc2 (by have : w2'.length + 1 ≤ k := hl2; exact this)
      cases σ1 <;> cases σ2
      · rfl
      · exfalso
        refine probe_separates hrun1 (fun x hx => ?_) hrun2 h12
        rcases List.mem_cons.mp hx with e | e
        · rw [e]
        · exact hX1 x e
      · exfalso
        refine probe_separates hrun2 (fun x hx => ?_) hrun1
          (fun v hv => kAgree_symm (h12 v hv))
        rcases List.mem_cons.mp hx with e | e
        · rw [e]
        · exact hX2 x e
      · rfl

end Class

/-! ## Law sets and the derivation system -/

/-- A set of laws, given by its instances. -/
abbrev LawSet := Command → Command → Prop

/-- Every instance relates two kernel commands that are observationally
    equivalent. -/
def LawSet.Sound (Λ : LawSet) : Prop :=
  ∀ m1 m2, Λ m1 m2 → KernelCmd m1 ∧ KernelCmd m2 ∧ CmdEquiv m1 m2

/-- Every instance has at most `k` atoms on each side. -/
def LawSet.Bounded (k : Nat) (Λ : LawSet) : Prop :=
  ∀ m1 m2, Λ m1 m2 → (atoms m1).length ≤ k ∧ (atoms m2).length ≤ k

/-- The system of a law set on the kernel fragment: the least equivalence
    relation on kernel commands containing the structural laws (skip identity
    on both sides, associativity), the commutation of two deletions (§4.15),
    the failure law (§4.66), and the instances of `Λ`, closed under the
    congruences for `seq` (§4.69.2). -/
inductive SysDerivable (Λ : LawSet) : Command → Command → Prop where
  | refl {m : Command} : KernelCmd m → SysDerivable Λ m m
  | symm {m1 m2 : Command} : SysDerivable Λ m1 m2 → SysDerivable Λ m2 m1
  | trans {m1 m2 m3 : Command} :
      SysDerivable Λ m1 m2 → SysDerivable Λ m2 m3 → SysDerivable Λ m1 m3
  | seqLeft {a a' b : Command} :
      KernelCmd b → SysDerivable Λ a a' → SysDerivable Λ (Command.seq a b) (Command.seq a' b)
  | seqRight {a b b' : Command} :
      KernelCmd a → SysDerivable Λ b b' → SysDerivable Λ (Command.seq a b) (Command.seq a b')
  | skipSeq {m : Command} : KernelCmd m → SysDerivable Λ (Command.seq Command.skip m) m
  | seqSkip {m : Command} : KernelCmd m → SysDerivable Λ (Command.seq m Command.skip) m
  | assoc {m1 m2 m3 : Command} : KernelCmd m1 → KernelCmd m2 → KernelCmd m3 →
      SysDerivable Λ (Command.seq (Command.seq m1 m2) m3) (Command.seq m1 (Command.seq m2 m3))
  | deleteDelete (r1 r2 : Nat) :
      SysDerivable Λ (Command.seq (Command.delete r1) (Command.delete r2))
        (Command.seq (Command.delete r2) (Command.delete r1))
  | failure {m1 m2 : Command} : KernelCmd m1 → KernelCmd m2 →
      NeverDefined m1 → NeverDefined m2 → SysDerivable Λ m1 m2
  | law {m1 m2 : Command} : Λ m1 m2 → SysDerivable Λ m1 m2

/-- Soundness: a sound law set derives only equivalences between kernel
    commands. -/
theorem sound_of_sysDerivable {Λ : LawSet} (hs : Λ.Sound) {m1 m2 : Command}
    (h : SysDerivable Λ m1 m2) : KernelCmd m1 ∧ KernelCmd m2 ∧ CmdEquiv m1 m2 := by
  induction h with
  | refl hm => exact ⟨hm, hm, cmdEquiv_refl _⟩
  | symm _ ih => exact ⟨ih.2.1, ih.1, cmdEquiv_symm ih.2.2⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2.1, cmdEquiv_trans ih1.2.2 ih2.2.2⟩
  | seqLeft hb _ ih =>
      exact ⟨KernelCmd.seq ih.1 hb, KernelCmd.seq ih.2.1 hb,
        cmdEquiv_seq_left ih.1 ih.2.1 hb ih.2.2⟩
  | seqRight ha _ ih =>
      exact ⟨KernelCmd.seq ha ih.1, KernelCmd.seq ha ih.2.1, cmdEquiv_seq_right ha ih.2.2⟩
  | skipSeq hm =>
      exact ⟨KernelCmd.seq KernelCmd.skip hm, hm, cmdEquiv_of_cmdAgree (cmdAgree_skip_seq _)⟩
  | seqSkip hm =>
      exact ⟨KernelCmd.seq hm KernelCmd.skip, hm, cmdEquiv_of_cmdAgree (cmdAgree_seq_skip _)⟩
  | assoc h1 h2 h3 =>
      exact ⟨KernelCmd.seq (KernelCmd.seq h1 h2) h3, KernelCmd.seq h1 (KernelCmd.seq h2 h3),
        cmdEquiv_of_cmdAgree (cmdAgree_seq_assoc _ _ _)⟩
  | deleteDelete r1 r2 =>
      exact ⟨KernelCmd.seq (KernelCmd.delete r1) (KernelCmd.delete r2),
        KernelCmd.seq (KernelCmd.delete r2) (KernelCmd.delete r1),
        cmdEquiv_of_cmdAgree (cmdAgree_delete_delete r1 r2)⟩
  | failure h1 h2 hn1 hn2 => exact ⟨h1, h2, cmdEquiv_of_neverDefined hn1 hn2⟩
  | law h => exact hs _ _ h

/-! ## The invariant -/

/-- Congruence of `≅` for a context of kernel atoms around an atom list. -/
theorem cmdEquiv_ctx (p s : List KAtom) {A B : List KAtom}
    (h : CmdEquiv (cmdOf A) (cmdOf B)) :
    CmdEquiv (cmdOf (p ++ A ++ s)) (cmdOf (p ++ B ++ s)) := by
  have e : ∀ X : List KAtom, CmdAgree (cmdOf (p ++ X ++ s))
      (Command.seq (cmdOf p) (Command.seq (cmdOf X) (cmdOf s))) := by
    intro X v _ t
    unfold cmdOf
    rw [show (p ++ X ++ s).map KAtom.toCmd =
        p.map KAtom.toCmd ++ (X.map KAtom.toCmd ++ s.map KAtom.toCmd) by
      rw [List.map_append, List.map_append, List.append_assoc], eval_ofAtoms_append,
      eval_seq_iff]
    constructor
    · rintro ⟨u, h1, h2⟩
      exact ⟨u, h1, (eval_seq_iff _ _ u t).mpr ((eval_ofAtoms_append _ _ u t).mp h2)⟩
    · rintro ⟨u, h1, h2⟩
      exact ⟨u, h1, (eval_ofAtoms_append _ _ u t).mpr ((eval_seq_iff _ _ u t).mp h2)⟩
  exact cmdEquiv_trans (cmdEquiv_of_cmdAgree (e A))
    (cmdEquiv_trans (cmdEquiv_seq_right (kernelCmd_cmdOf p)
      (cmdEquiv_seq_left (kernelCmd_cmdOf A) (kernelCmd_cmdOf B) (kernelCmd_cmdOf s) h))
      (cmdEquiv_symm (cmdEquiv_of_cmdAgree (e B))))

/-- On kernel commands, `≅` is `≅` of their atom lists. -/
theorem cmdEquiv_cmdOf_kAtoms {m1 m2 : Command} (hk1 : KernelCmd m1) (hk2 : KernelCmd m2)
    (h : CmdEquiv m1 m2) : CmdEquiv (cmdOf (kAtoms m1)) (cmdOf (kAtoms m2)) :=
  cmdEquiv_cmdOf_iff.mpr ((cmdEquiv_iff_kAgree hk1 hk2).mp h)

/-- What every derivable pair satisfies: in every context of kernel atoms,
    the two lists are in the class of `L_k` together, and then have the same
    head sector. -/
def HeadInv (k : Nat) (m1 m2 : Command) : Prop :=
  ∀ p s : List KAtom,
    (InClass k (p ++ kAtoms m1 ++ s) ↔ InClass k (p ++ kAtoms m2 ++ s)) ∧
    (InClass k (p ++ kAtoms m1 ++ s) →
      headSector (p ++ kAtoms m1 ++ s) = headSector (p ++ kAtoms m2 ++ s))

theorem headInv_of_atoms_eq {k : Nat} {m1 m2 : Command} (h : kAtoms m1 = kAtoms m2) :
    HeadInv k m1 m2 := by
  intro p s
  rw [h]
  exact ⟨Iff.rfl, fun _ => rfl⟩

theorem not_inClass_of_neverDefined {k : Nat} (hk : k + 4 ≤ totalIdentifiers) {m : Command}
    (hm : KernelCmd m) (hn : NeverDefined m) (p s : List KAtom) :
    ¬ InClass k (p ++ kAtoms m ++ s) := by
  intro h
  have hrun := (inClass_run hk h).1
  obtain ⟨hp, hm'⟩ := (kRunOK_append p _ _).mp ((kRunOK_append (p ++ kAtoms m) s _).mp hrun).1
  have hwf := wf_kRes (emptyState_wf (k + 2)) hp
  exact hn _ hwf _ ((eval_kAtoms_iff hm hwf _).mpr ⟨hm', rfl⟩)

theorem atoms_length_eq_kAtoms {m : Command} (hm : KernelCmd m) :
    (kAtoms m).length = (atoms m).length := by
  rw [atoms_eq_kAtoms hm, List.length_map]

/-- **Step 4 of §4.91.2.** Every derivable pair of a sound `k`-bounded system
    satisfies the invariant. -/
theorem headInv_of_sysDerivable {k : Nat} (hk : k + 4 ≤ totalIdentifiers) {Λ : LawSet}
    (hs : Λ.Sound) (hb : Λ.Bounded k) {m1 m2 : Command} (h : SysDerivable Λ m1 m2) :
    HeadInv k m1 m2 := by
  induction h with
  | refl _ => exact headInv_of_atoms_eq rfl
  | symm _ ih =>
      intro p s
      obtain ⟨h1, h2⟩ := ih p s
      exact ⟨h1.symm, fun h => (h2 (h1.mpr h)).symm⟩
  | trans _ _ ih1 ih2 =>
      intro p s
      obtain ⟨h1, h2⟩ := ih1 p s
      obtain ⟨h3, h4⟩ := ih2 p s
      exact ⟨h1.trans h3, fun h => (h2 h).trans (h4 (h1.mp h))⟩
  | @seqLeft a a' b _ _ ih =>
      intro p s
      have e : ∀ x : Command, p ++ kAtoms (Command.seq x b) ++ s =
          p ++ kAtoms x ++ (kAtoms b ++ s) := by
        intro x
        show (p ++ (kAtoms x ++ kAtoms b)) ++ s = _
        simp only [List.append_assoc]
      rw [e a, e a']
      exact ih p _
  | @seqRight a b b' _ _ ih =>
      intro p s
      have e : ∀ x : Command, p ++ kAtoms (Command.seq a x) ++ s =
          (p ++ kAtoms a) ++ kAtoms x ++ s := by
        intro x
        show (p ++ (kAtoms a ++ kAtoms x)) ++ s = _
        simp only [List.append_assoc]
      rw [e b, e b']
      exact ih _ s
  | skipSeq _ => exact headInv_of_atoms_eq rfl
  | seqSkip _ => exact headInv_of_atoms_eq (List.append_nil _)
  | assoc _ _ _ => exact headInv_of_atoms_eq (List.append_assoc _ _ _)
  | deleteDelete r1 r2 =>
      intro p s
      have hd : CmdEquiv (cmdOf [KAtom.del r1, KAtom.del r2]) (cmdOf [KAtom.del r2, KAtom.del r1]) :=
        cmdEquiv_cmdOf_kAtoms (KernelCmd.seq (KernelCmd.delete r1) (KernelCmd.delete r2))
          (KernelCmd.seq (KernelCmd.delete r2) (KernelCmd.delete r1))
          (cmdEquiv_of_cmdAgree (cmdAgree_delete_delete r1 r2))
      have hc := cmdEquiv_ctx p s hd
      refine ⟨⟨fun h => cmdEquiv_trans (cmdEquiv_symm hc) h, fun h => cmdEquiv_trans hc h⟩,
        fun _ => ?_⟩
      cases p with
      | nil => rfl
      | cons a p' => exact headSector_cons a _ _
  | failure h1 h2 hn1 hn2 =>
      intro p s
      exact ⟨⟨fun h => absurd h (not_inClass_of_neverDefined hk h1 hn1 p s),
        fun h => absurd h (not_inClass_of_neverDefined hk h2 hn2 p s)⟩,
        fun h => absurd h (not_inClass_of_neverDefined hk h1 hn1 p s)⟩
  | @law m1 m2 hl =>
      intro p s
      obtain ⟨hk1, hk2, he⟩ := hs _ _ hl
      obtain ⟨hb1, hb2⟩ := hb _ _ hl
      have hc := cmdEquiv_ctx p s (cmdEquiv_cmdOf_kAtoms hk1 hk2 he)
      have hiff : InClass k (p ++ kAtoms m1 ++ s) ↔ InClass k (p ++ kAtoms m2 ++ s) :=
        ⟨fun h => cmdEquiv_trans (cmdEquiv_symm hc) h, fun h => cmdEquiv_trans hc h⟩
      refine ⟨hiff, fun hc1 => ?_⟩
      cases p with
      | nil =>
          exact head_window hk ((cmdEquiv_iff_kAgree hk1 hk2).mp he)
            (by rw [List.nil_append, atoms_length_eq_kAtoms hk1]; exact hb1)
            (by rw [List.nil_append, atoms_length_eq_kAtoms hk2]; exact hb2) hc1 (hiff.mp hc1)
      | cons a p' => exact headSector_cons a _ _

/-! ## Theorem 9, item 2, and Corollary 9.1′ -/

/-- **Theorem 9, item 2.** For every `k` with `k + 4` within the identifier
    capacity, no system made of the structural laws, the failure law and a
    sound `k`-bounded set of laws derives `L_k = R_k`. -/
theorem not_sysDerivable_swap {k : Nat} (hk : k + 4 ≤ totalIdentifiers) {Λ : LawSet}
    (hs : Λ.Sound) (hb : Λ.Bounded k) : ¬ SysDerivable Λ (swapLeft k) (swapRight k) := by
  intro h
  have hinv := (headInv_of_sysDerivable hk hs hb h) [] []
  have e : ∀ l : List KAtom, [] ++ kAtoms (cmdOf l) ++ [] = l := by
    intro l
    rw [kAtoms_cmdOf, List.nil_append, List.append_nil]
  have hc : InClass k ([] ++ kAtoms (swapLeft k) ++ []) := by
    show InClass k ([] ++ kAtoms (cmdOf (swapL k)) ++ [])
    rw [e]
    exact cmdEquiv_refl _
  have hh := hinv.2 hc
  change headSector ([] ++ kAtoms (cmdOf (swapL k)) ++ []) =
    headSector ([] ++ kAtoms (cmdOf (swapR k)) ++ []) at hh
  rw [e, e] at hh
  exact Sector.noConfusion (Option.some.inj hh)

/-- Hence no such system is complete for `≅` on the kernel fragment. -/
theorem sysDerivable_not_complete {k : Nat} (hk : k + 4 ≤ totalIdentifiers) {Λ : LawSet}
    (hs : Λ.Sound) (hb : Λ.Bounded k) :
    ¬ ∀ m1 m2 : Command, KernelCmd m1 → KernelCmd m2 → CmdEquiv m1 m2 → SysDerivable Λ m1 m2 :=
  fun h => not_sysDerivable_swap hk hs hb
    (h _ _ (kernelCmd_swapLeft k) (kernelCmd_swapRight k) (cmdEquiv_swap k))

/-- Reduction by a rewriting relation: its reflexive-transitive closure. -/
inductive Reduces (step : Command → Command → Prop) : Command → Command → Prop where
  | refl (m : Command) : Reduces step m m
  | tail {m m' n : Command} : step m m' → Reduces step m' n → Reduces step m n

theorem sysDerivable_of_reduces {Λ : LawSet} (hs : Λ.Sound) {step : Command → Command → Prop}
    (hstep : ∀ m m', step m m' → SysDerivable Λ m m') {m n : Command} (h : Reduces step m n)
    (hm : KernelCmd m) : SysDerivable Λ m n := by
  induction h with
  | refl m => exact SysDerivable.refl hm
  | tail hst _ ih =>
      have d := hstep _ _ hst
      exact SysDerivable.trans d (ih (sound_of_sysDerivable hs d).2.1)

/-- **Corollary 9.1′ (no normal form by bounded rewriting).** Let each step of
    a rewriting relation be derivable in the system of a sound `k`-bounded law
    set (a window replaced by an instance, modulo the structural laws, or a
    never-defined command sent to a fixed one). Then some two equivalent kernel
    commands have no common reduct; in particular the relation has no normal
    form shared by `≅`-equivalent commands. -/
theorem no_bounded_normal_form {k : Nat} (hk : k + 4 ≤ totalIdentifiers) {Λ : LawSet}
    (hs : Λ.Sound) (hb : Λ.Bounded k) (step : Command → Command → Prop)
    (hstep : ∀ m m', step m m' → SysDerivable Λ m m') :
    ¬ ∀ m1 m2 : Command, KernelCmd m1 → KernelCmd m2 → CmdEquiv m1 m2 →
      ∃ n, Reduces step m1 n ∧ Reduces step m2 n := by
  intro h
  obtain ⟨n, h1, h2⟩ :=
    h _ _ (kernelCmd_swapLeft k) (kernelCmd_swapRight k) (cmdEquiv_swap k)
  exact not_sysDerivable_swap hk hs hb (SysDerivable.trans
    (sysDerivable_of_reduces hs hstep h1 (kernelCmd_swapLeft k))
    (SysDerivable.symm (sysDerivable_of_reduces hs hstep h2 (kernelCmd_swapRight k))))

/-! ## The decided law is not bounded -/

/-- The decided law of §4.91.1 as a law set. -/
def decidedLaw : LawSet := fun m1 m2 => KernelCmd m1 ∧ KernelCmd m2 ∧ kernelEquivB m1 m2 = true

theorem decidedLaw_sound : decidedLaw.Sound :=
  fun _ _ ⟨h1, h2, hb⟩ => ⟨h1, h2, (cmdEquiv_kernel_iff h1 h2).mpr hb⟩

/-- The decided law has instances of every size: it is not `k`-bounded for any
    `k` with `k + 4` within the identifier capacity. -/
theorem decidedLaw_not_bounded {k : Nat} (hk : k + 4 ≤ totalIdentifiers) :
    ¬ decidedLaw.Bounded k :=
  fun hb => not_sysDerivable_swap hk decidedLaw_sound hb (SysDerivable.law
    ⟨kernelCmd_swapLeft k, kernelCmd_swapRight k,
      (cmdEquiv_kernel_iff (kernelCmd_swapLeft k) (kernelCmd_swapRight k)).mp (cmdEquiv_swap k)⟩)

/-! ## The system of §4.69.2 restricts to `SysDerivable`

`SysDerivable` asks every rule for kernel arguments. The system of §4.69.2
(`LawDerivable`) does not: its `seq` congruence on the left takes any right
factor, and its skip, associativity and failure laws apply to every command.
With the instances of `Λ` added, call it `LawDerivableWith Λ`. A derivation in
it whose one end is a kernel command defined on some well-formed state is a
derivation of `SysDerivable Λ` (`sysDerivable_of_lawDerivableWith`). The
reason is the one of §4.91 *Mechanization*: every term derivable from such a
command is `≅` to it, so it is defined somewhere, and a never-defined
subterm under `seq` would make the whole term never defined. `L_k` is such a
command (`kernelDefined_swapLeft`), so Theorem 9, item 2, holds for
`LawDerivableWith Λ` as well (`not_lawDerivableWith_swap`). -/

/-- The system of §4.69.2 (`LawDerivable`) with the instances of `Λ` added.
    Its rules are not restricted to kernel commands, except the right `seq`
    congruence, whose left factor is kernel, as in `LawDerivable`. -/
inductive LawDerivableWith (Λ : LawSet) : Command → Command → Prop where
  | refl (m : Command) : LawDerivableWith Λ m m
  | symm {m1 m2 : Command} : LawDerivableWith Λ m1 m2 → LawDerivableWith Λ m2 m1
  | trans {m1 m2 m3 : Command} :
      LawDerivableWith Λ m1 m2 → LawDerivableWith Λ m2 m3 → LawDerivableWith Λ m1 m3
  | seqLeft {a a' : Command} (b : Command) :
      LawDerivableWith Λ a a' → LawDerivableWith Λ (Command.seq a b) (Command.seq a' b)
  | seqRight {a b b' : Command} :
      KernelCmd a → LawDerivableWith Λ b b' →
        LawDerivableWith Λ (Command.seq a b) (Command.seq a b')
  | skipSeq (m : Command) : LawDerivableWith Λ (Command.seq Command.skip m) m
  | seqSkip (m : Command) : LawDerivableWith Λ (Command.seq m Command.skip) m
  | assoc (m1 m2 m3 : Command) :
      LawDerivableWith Λ (Command.seq (Command.seq m1 m2) m3)
        (Command.seq m1 (Command.seq m2 m3))
  | deleteDelete (r1 r2 : Nat) :
      LawDerivableWith Λ (Command.seq (Command.delete r1) (Command.delete r2))
        (Command.seq (Command.delete r2) (Command.delete r1))
  | failure {m1 m2 : Command} :
      NeverDefined m1 → NeverDefined m2 → LawDerivableWith Λ m1 m2
  | law {m1 m2 : Command} : Λ m1 m2 → LawDerivableWith Λ m1 m2

/-- Every `LawDerivable` derivation is one of `LawDerivableWith Λ`. -/
theorem lawDerivableWith_of_lawDerivable {Λ : LawSet} {m1 m2 : Command}
    (h : LawDerivable m1 m2) : LawDerivableWith Λ m1 m2 := by
  induction h with
  | refl m => exact LawDerivableWith.refl m
  | symm _ ih => exact LawDerivableWith.symm ih
  | trans _ _ ih1 ih2 => exact LawDerivableWith.trans ih1 ih2
  | seqLeft b _ ih => exact LawDerivableWith.seqLeft b ih
  | seqRight ha _ ih => exact LawDerivableWith.seqRight ha ih
  | skipSeq m => exact LawDerivableWith.skipSeq m
  | seqSkip m => exact LawDerivableWith.seqSkip m
  | assoc m1 m2 m3 => exact LawDerivableWith.assoc m1 m2 m3
  | deleteDelete r1 r2 => exact LawDerivableWith.deleteDelete r1 r2
  | failure h1 h2 => exact LawDerivableWith.failure h1 h2

/-- A kernel command that is defined on some well-formed state. -/
def KernelDefined (m : Command) : Prop := KernelCmd m ∧ ¬ NeverDefined m

theorem neverDefined_of_cmdEquiv {m1 m2 : Command} (h : CmdEquiv m1 m2)
    (h2 : NeverDefined m2) : NeverDefined m1 := by
  intro s hs t ht
  obtain ⟨t2, ht2⟩ := (h s hs).1.mp ⟨t, ht⟩
  exact h2 s hs t2 ht2

theorem kernelCmd_seq_inv {a b : Command} (h : KernelCmd (Command.seq a b)) :
    KernelCmd a ∧ KernelCmd b := by
  cases h with
  | seq ha hb => exact ⟨ha, hb⟩

/-- A pair derivable in `SysDerivable Λ` with one end defined somewhere has
    both ends defined somewhere. -/
theorem kernelDefined_of_sysDerivable {Λ : LawSet} (hs : Λ.Sound) {m1 m2 : Command}
    (h : SysDerivable Λ m1 m2) (hg : KernelDefined m1 ∨ KernelDefined m2) :
    KernelDefined m1 ∧ KernelDefined m2 := by
  obtain ⟨hk1, hk2, he⟩ := sound_of_sysDerivable hs h
  rcases hg with hg | hg
  · exact ⟨hg, hk2, fun hn => hg.2 (neverDefined_of_cmdEquiv he hn)⟩
  · exact ⟨⟨hk1, fun hn => hg.2 (neverDefined_of_cmdEquiv (cmdEquiv_symm he) hn)⟩, hg⟩

/-- **The restriction.** A derivation of `LawDerivableWith Λ` with a sound `Λ`,
    one end of which is a kernel command defined somewhere, is a derivation of
    `SysDerivable Λ`. -/
theorem sysDerivable_of_lawDerivableWith {Λ : LawSet} (hs : Λ.Sound) {m1 m2 : Command}
    (h : LawDerivableWith Λ m1 m2) (hg : KernelDefined m1 ∨ KernelDefined m2) :
    SysDerivable Λ m1 m2 := by
  induction h with
  | refl m =>
      rcases hg with hg | hg
      · exact SysDerivable.refl hg.1
      · exact SysDerivable.refl hg.1
  | symm _ ih => exact SysDerivable.symm (ih hg.symm)
  | trans _ _ ih1 ih2 =>
      rcases hg with hg | hg
      · have d1 := ih1 (Or.inl hg)
        have g2 := (kernelDefined_of_sysDerivable hs d1 (Or.inl hg)).2
        exact SysDerivable.trans d1 (ih2 (Or.inl g2))
      · have d2 := ih2 (Or.inr hg)
        have g2 := (kernelDefined_of_sysDerivable hs d2 (Or.inr hg)).1
        exact SysDerivable.trans (ih1 (Or.inr g2)) d2
  | seqLeft b _ ih =>
      rcases hg with hg | hg
      · obtain ⟨ha, hb⟩ := kernelCmd_seq_inv hg.1
        exact SysDerivable.seqLeft hb
          (ih (Or.inl ⟨ha, fun hn => hg.2 (neverDefined_seq_left b hn)⟩))
      · obtain ⟨ha, hb⟩ := kernelCmd_seq_inv hg.1
        exact SysDerivable.seqLeft hb
          (ih (Or.inr ⟨ha, fun hn => hg.2 (neverDefined_seq_left b hn)⟩))
  | seqRight ha _ ih =>
      rcases hg with hg | hg
      · obtain ⟨_, hb⟩ := kernelCmd_seq_inv hg.1
        exact SysDerivable.seqRight ha
          (ih (Or.inl ⟨hb, fun hn => hg.2 (neverDefined_seq_right ha hn)⟩))
      · obtain ⟨_, hb⟩ := kernelCmd_seq_inv hg.1
        exact SysDerivable.seqRight ha
          (ih (Or.inr ⟨hb, fun hn => hg.2 (neverDefined_seq_right ha hn)⟩))
  | skipSeq m =>
      rcases hg with hg | hg
      · exact SysDerivable.skipSeq (kernelCmd_seq_inv hg.1).2
      · exact SysDerivable.skipSeq hg.1
  | seqSkip m =>
      rcases hg with hg | hg
      · exact SysDerivable.seqSkip (kernelCmd_seq_inv hg.1).1
      · exact SysDerivable.seqSkip hg.1
  | assoc m1 m2 m3 =>
      rcases hg with hg | hg
      · obtain ⟨h12, h3⟩ := kernelCmd_seq_inv hg.1
        obtain ⟨h1, h2⟩ := kernelCmd_seq_inv h12
        exact SysDerivable.assoc h1 h2 h3
      · obtain ⟨h1, h23⟩ := kernelCmd_seq_inv hg.1
        obtain ⟨h2, h3⟩ := kernelCmd_seq_inv h23
        exact SysDerivable.assoc h1 h2 h3
  | deleteDelete r1 r2 => exact SysDerivable.deleteDelete r1 r2
  | failure hn1 hn2 =>
      rcases hg with hg | hg
      · exact absurd hn1 hg.2
      · exact absurd hn2 hg.2
  | law hl => exact SysDerivable.law hl

/-- `L_k` is a kernel command defined on some well-formed state (on
    `emptyState (k + 2)`). -/
theorem kernelDefined_swapLeft {k : Nat} (hk : k + 4 ≤ totalIdentifiers) :
    KernelDefined (swapLeft k) := by
  refine ⟨kernelCmd_swapLeft k, fun hn => ?_⟩
  have hc : InClass k ([] ++ kAtoms (swapLeft k) ++ []) := by
    show InClass k ([] ++ kAtoms (cmdOf (swapL k)) ++ [])
    rw [kAtoms_cmdOf, List.nil_append, List.append_nil]
    exact cmdEquiv_refl _
  exact not_inClass_of_neverDefined hk (kernelCmd_swapLeft k) hn [] [] hc

/-- **Theorem 9, item 2, for the system of §4.69.2.** For every `k` with
    `k + 4 ≤ totalIdentifiers` and every sound `k`-bounded `Λ`, the system
    `LawDerivableWith Λ`, whose rules are not restricted to kernel commands,
    does not derive `L_k = R_k`. -/
theorem not_lawDerivableWith_swap {k : Nat} (hk : k + 4 ≤ totalIdentifiers) {Λ : LawSet}
    (hs : Λ.Sound) (hb : Λ.Bounded k) : ¬ LawDerivableWith Λ (swapLeft k) (swapRight k) :=
  fun h => not_sysDerivable_swap hk hs hb
    (sysDerivable_of_lawDerivableWith hs h (Or.inl (kernelDefined_swapLeft hk)))

/-- Hence that system is not complete for `≅` on the kernel fragment either. -/
theorem lawDerivableWith_not_complete {k : Nat} (hk : k + 4 ≤ totalIdentifiers) {Λ : LawSet}
    (hs : Λ.Sound) (hb : Λ.Bounded k) :
    ¬ ∀ m1 m2 : Command, KernelCmd m1 → KernelCmd m2 → CmdEquiv m1 m2 →
      LawDerivableWith Λ m1 m2 :=
  fun h => not_lawDerivableWith_swap hk hs hb
    (h _ _ (kernelCmd_swapLeft k) (kernelCmd_swapRight k) (cmdEquiv_swap k))

end CodeCalculus
