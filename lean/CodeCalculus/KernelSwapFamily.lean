import CodeCalculus.KernelAxiomatization

namespace CodeCalculus

/-!
# The swap family `L_k`, `R_k`

`spec/OPERATIONAL_SEMANTICS.md` §4.91.2, Theorem 9, item 1.

For `k ≥ 0` let the *pads* be `addStab X {2}; …; addStab X {k+1}` and

* `L_k = addStab X {0}; pads; addStab Z {1}; delete 0; delete (k+1);
  addStab X {0}; addStab Z {1}`,
* `R_k` the same command with the first `addStab X {0}` and the first
  `addStab Z {1}` swapped.

What is here:

* **`L_k ≅ R_k` for every `k`** (`cmdEquiv_swap`). On a well-formed input the
  two runs make the same mints, since they add at the same positions. If
  either run is admitted, its final additions force the two deletions to
  retire exactly the two swapped rows (`tail_forces`), so the first mint is
  `0` and the `(k+2)`-th is `k+1` (`swapBind`). The two states after the
  deletions are then equal (`d2_eq`), and the premises of each run follow
  from those of the other: directly for `L_k → R_k`
  (`kRunOK_padsFrom_mono`), and by the exchange argument of §4.91.2 for
  `R_k → L_k` (`kRunOK_padsFrom_exchange`).
* **The run of `L_k` on the empty state** `emptyState (k+2)` is admitted when
  `k + 4` is within the identifier capacity (`kRunOK_swapL_empty`), and its
  result displays the pad rows `(i, X, {i+1})` for `1 ≤ i ≤ k`
  (`swapL_empty_pad_mem`) and a `Z` row (`swapL_empty_last_mem`).

Nothing here uses `sorry`, an axiom, or `Classical.choice`.
-/

/-! ## Atom lists as commands -/

/-- The command of a list of kernel atoms: the right-nested sequence of the
    atoms, closed by `skip`. -/
def cmdOf (l : List KAtom) : Command := ofAtoms (l.map KAtom.toCmd)

theorem kAtoms_cmdOf : ∀ l : List KAtom, kAtoms (cmdOf l) = l
  | [] => rfl
  | KAtom.del r :: l => by
      show [KAtom.del r] ++ kAtoms (cmdOf l) = KAtom.del r :: l
      rw [kAtoms_cmdOf l]
      rfl
  | KAtom.add σ S :: l => by
      show [KAtom.add σ S] ++ kAtoms (cmdOf l) = KAtom.add σ S :: l
      rw [kAtoms_cmdOf l]
      rfl

theorem kernelCmd_cmdOf (l : List KAtom) : KernelCmd (cmdOf l) := kernelCmd_kAtoms l

/-- `CmdEquiv` between two atom lists' commands is agreement on every
    well-formed input. -/
theorem cmdEquiv_cmdOf_iff {l1 l2 : List KAtom} :
    CmdEquiv (cmdOf l1) (cmdOf l2) ↔ ∀ s, EncodingWellFormed s → KAgree l1 l2 s := by
  rw [cmdEquiv_iff_kAgree (kernelCmd_cmdOf l1) (kernelCmd_cmdOf l2), kAtoms_cmdOf,
    kAtoms_cmdOf]

/-! ## Small facts -/

theorem contains_false_of_not_mem {l : List Nat} {x : Nat} (h : x ∉ l) :
    l.contains x = false := by
  cases hc : l.contains x with
  | false => rfl
  | true => exact absurd (List.contains_iff_mem.mp hc) h

theorem sIS_single_of_not_mem {x : Nat} {l : List Nat} (h : x ∉ l) :
    supportIntersectionSize [x] l = 0 := by
  show (if l.contains x = true then 0 + 1 else 0) = 0
  rw [contains_false_of_not_mem h]
  rfl

theorem mem_sectorRows_sw {u : CodeState} {σ : Sector} {ρ : Row} :
    ρ ∈ sectorRows u σ ↔ ρ ∈ u.rows ∧ ρ.sector = σ := by
  unfold sectorRows
  rw [List.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, of_decide_eq_true h2⟩, fun ⟨h1, h2⟩ => ⟨h1, decide_eq_true h2⟩⟩

theorem mem_deleteState_rows {u : CodeState} {r : Nat} {ρ : Row} :
    ρ ∈ (deleteState u r).rows ↔ ρ ∈ u.rows ∧ ρ.id ≠ r := by
  show ρ ∈ u.rows.filter _ ↔ _
  rw [List.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, of_decide_eq_true h2⟩, fun ⟨h1, h2⟩ => ⟨h1, decide_eq_true h2⟩⟩

/-- The span premise of an addition, as a predicate. -/
theorem span_of_addPremises {u : CodeState} {σ : Sector} {S : List Nat}
    (h : AddPremises u σ S) : ¬ InSpanF u.Q (sectorRows u σ) (fun q => S.contains q) :=
  fun hf => h.2.2.2.2.1 ((inSpanRows_iff_inSpanF _ _ _).mpr hf)

theorem addPremises_mk {u : CodeState} {σ : Sector} {S : List Nat}
    (h1 : ∀ q ∈ S, q ∈ u.Q) (h2 : S.Nodup) (h3 : S.Pairwise (· ≤ ·))
    (h4 : ∀ row ∈ u.rows, row.sector = oppositeSector σ →
      supportIntersectionSize S row.support % 2 = 0)
    (h5 : ¬ InSpanF u.Q (sectorRows u σ) (fun q => S.contains q))
    (h6 : canonicalMint u.used < totalIdentifiers) : AddPremises u σ S :=
  ⟨h1, h2, h3, h4, fun h => h5 ((inSpanRows_iff_inSpanF _ _ _).mp h), h6⟩

/-- An addition fails when a row of its sector with its support is present. -/
theorem addPremises_no_copy {u : CodeState} {σ : Sector} {S : List Nat}
    (h : AddPremises u σ S) {ρ : Row} (hρ : ρ ∈ u.rows) (hs : ρ.sector = σ)
    (hS : ρ.support = S) : False :=
  span_of_addPremises h (inSpanF_congr (fun q _ => by
      show ρ.support.contains q = S.contains q
      rw [hS])
    (inSpanF_of_mem u.Q (mem_sectorRows_sw.mpr ⟨hρ, hs⟩)))

/-- A predicate that holds at a qubit no row touches is outside the span. -/
theorem not_inSpanF_of_fresh {Q : List Nat} {R : List Row} {f : Nat → Bool} {q : Nat}
    (hq : q ∈ Q) (hf : f q = true) (hR : ∀ r ∈ R, q ∉ r.support) : ¬ InSpanF Q R f := by
  rintro ⟨c, hc⟩
  have h := hc q hq
  rw [comboAt_eq_false_of_fresh R c hR, hf] at h
  exact Bool.noConfusion h

theorem contains_single_self (a : Nat) : [a].contains a = true :=
  List.contains_iff_mem.mpr (List.mem_singleton_self a)

theorem single_nodup (a : Nat) : [a].Nodup :=
  List.nodup_cons.mpr ⟨(fun h => nomatch h), List.nodup_nil⟩

theorem single_sorted (a : Nat) : [a].Pairwise (· ≤ ·) := List.pairwise_singleton _ a

theorem mem_single_ne {a b : Nat} (h : a ≠ b) : a ∉ [b] :=
  fun hm => h (List.mem_singleton.mp hm)

theorem id_mem_used_of_wf {s : CodeState} (hwf : EncodingWellFormed s) {ρ : Row}
    (hρ : ρ ∈ s.rows) : ρ.id ∈ s.used :=
  List.contains_iff_mem.mp
    (List.all_eq_true.mp hwf.2.2.1 ρ.id (List.mem_map.mpr ⟨ρ, hρ, rfl⟩))

theorem mint_not_mem (V : List Nat) : canonicalMint V ∉ V :=
  fun h => canonicalMint_fresh V (List.contains_iff_mem.mpr h)

/-! ## The family -/

/-- `addStab X {a}; addStab X {a+1}; …`, `c` additions. -/
def padsFrom : Nat → Nat → List KAtom
  | _, 0 => []
  | a, c + 1 => KAtom.add Sector.X [a] :: padsFrom (a + 1) c

/-- `delete 0; delete (k+1); addStab X {0}; addStab Z {1}`. -/
def swapTail (k : Nat) : List KAtom :=
  [KAtom.del 0, KAtom.del (k + 1), KAtom.add Sector.X [0], KAtom.add Sector.Z [1]]

/-- The atoms of `L_k`. -/
def swapL (k : Nat) : List KAtom :=
  KAtom.add Sector.X [0] :: (padsFrom 2 k ++ KAtom.add Sector.Z [1] :: swapTail k)

/-- The atoms of `R_k`: the first `addStab X {0}` and `addStab Z {1}` swapped. -/
def swapR (k : Nat) : List KAtom :=
  KAtom.add Sector.Z [1] :: (padsFrom 2 k ++ KAtom.add Sector.X [0] :: swapTail k)

/-- `L_k` as a command. -/
def swapLeft (k : Nat) : Command := cmdOf (swapL k)

/-- `R_k` as a command. -/
def swapRight (k : Nat) : Command := cmdOf (swapR k)

theorem kernelCmd_swapLeft (k : Nat) : KernelCmd (swapLeft k) := kernelCmd_cmdOf _

theorem kernelCmd_swapRight (k : Nat) : KernelCmd (swapRight k) := kernelCmd_cmdOf _

theorem atoms_length_padsFrom : ∀ (c a : Nat), (padsFrom a c).length = c
  | 0, _ => rfl
  | c + 1, a => by
      show (padsFrom (a + 1) c).length + 1 = c + 1
      rw [atoms_length_padsFrom c (a + 1)]

/-! ## The run of the pads -/

/-- The rows the pads mint from the used list `V`. -/
def padRows : List Nat → Nat → Nat → List Row
  | _, _, 0 => []
  | V, a, c + 1 => ⟨canonicalMint V, Sector.X, [a]⟩ :: padRows (V ++ [canonicalMint V]) (a + 1) c

/-- The used list after the pads. -/
def padUsed : List Nat → Nat → List Nat
  | V, 0 => V
  | V, c + 1 => padUsed (V ++ [canonicalMint V]) c

theorem kRes_padsFrom : ∀ (c a : Nat) (u : CodeState),
    kRes u (padsFrom a c) = ⟨u.Q, u.rows ++ padRows u.used a c, padUsed u.used c⟩
  | 0, _, u => by
      show u = ⟨u.Q, u.rows ++ [], u.used⟩
      rw [List.append_nil]
  | c + 1, a, u => by
      show kRes (addState u Sector.X [a]) (padsFrom (a + 1) c) = _
      rw [kRes_padsFrom c (a + 1)]
      show CodeState.mk u.Q ((u.rows ++ [_]) ++ padRows (u.used ++ [canonicalMint u.used]) (a + 1) c)
        (padUsed (u.used ++ [canonicalMint u.used]) c) = _
      rw [List.append_assoc]
      rfl

theorem padUsed_eq_append : ∀ (c : Nat) (V : List Nat), ∃ E, padUsed V c = V ++ E
  | 0, V => ⟨[], (List.append_nil V).symm⟩
  | c + 1, V => by
      obtain ⟨E, hE⟩ := padUsed_eq_append c (V ++ [canonicalMint V])
      exact ⟨[canonicalMint V] ++ E, by
        show padUsed (V ++ [canonicalMint V]) c = _
        rw [hE, List.append_assoc]⟩

theorem mem_padUsed_of_mem (c : Nat) (V : List Nat) {x : Nat} (h : x ∈ V) : x ∈ padUsed V c := by
  obtain ⟨E, hE⟩ := padUsed_eq_append c V
  rw [hE]
  exact List.mem_append_left E h

theorem mem_padRows : ∀ (c a : Nat) (V : List Nat) (ρ : Row), ρ ∈ padRows V a c →
    ρ.sector = Sector.X ∧ (∃ b, ρ.support = [b] ∧ a ≤ b ∧ b < a + c) ∧
      ρ.id ∉ V ∧ ρ.id ∈ padUsed V c
  | 0, _, _, _, h => nomatch h
  | c + 1, a, V, ρ, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · refine ⟨rfl, ⟨a, rfl, Nat.le_refl a, by omega⟩, mint_not_mem V, ?_⟩
        exact mem_padUsed_of_mem c _ (List.mem_append_right V (List.mem_singleton_self _))
      · obtain ⟨hs, ⟨b, hb, hab, hbc⟩, hid, hu⟩ := mem_padRows c (a + 1) _ ρ h'
        exact ⟨hs, ⟨b, hb, by omega, by omega⟩,
          fun hv => hid (List.mem_append_left _ hv), hu⟩

theorem padRows_head_mem (c a : Nat) (V : List Nat) :
    (⟨canonicalMint V, Sector.X, [a]⟩ : Row) ∈ padRows V a (c + 1) :=
  List.mem_cons_self

/-- The pads transfer to a state whose `X` rows are among those of the
    original state and whose other `Z` rows miss the pad qubits. -/
theorem kRunOK_padsFrom_mono : ∀ (c a : Nat) (u u' : CodeState), u'.Q = u.Q →
    u'.used = u.used →
    (∀ ρ ∈ u'.rows, ρ.sector = Sector.X → ρ ∈ u.rows) →
    (∀ ρ ∈ u'.rows, ρ.sector = Sector.Z → ρ ∈ u.rows ∨ ∀ b, a ≤ b → b ∉ ρ.support) →
    KRunOK u (padsFrom a c) → KRunOK u' (padsFrom a c)
  | 0, _, _, _, _, _, _, _, _ => trivial
  | c + 1, a, u, u', hQ, hU, hX, hZ, ⟨hp, hrest⟩ => by
      refine ⟨addPremises_mk (fun q hq => hQ ▸ hp.1 q hq) hp.2.1 hp.2.2.1 ?_ ?_ ?_, ?_⟩
      · intro row hrow hsec
        rcases hZ row hrow hsec with h | h
        · exact hp.2.2.2.1 row h hsec
        · rw [sIS_single_of_not_mem (h a (Nat.le_refl a))]
      · intro hf
        rw [hQ] at hf
        exact span_of_addPremises hp (inSpanF_mono (fun ρ hρ => by
          obtain ⟨h1, h2⟩ := mem_sectorRows_sw.mp hρ
          exact mem_sectorRows_sw.mpr ⟨hX ρ h1 h2, h2⟩) hf)
      · rw [hU]
        exact hp.2.2.2.2.2
      · refine kRunOK_padsFrom_mono c (a + 1) (addState u Sector.X [a])
          (addState u' Sector.X [a]) hQ (by show u'.used ++ _ = u.used ++ _; rw [hU])
          ?_ ?_ hrest
        · intro ρ hρ hs
          rcases List.mem_append.mp hρ with h | h
          · exact List.mem_append_left _ (hX ρ h hs)
          · refine List.mem_append_right _ ?_
            rw [List.mem_singleton.mp h, hU]
            exact List.mem_singleton_self _
        · intro ρ hρ hs
          rcases List.mem_append.mp hρ with h | h
          · rcases hZ ρ h hs with h' | h'
            · exact Or.inl (List.mem_append_left _ h')
            · exact Or.inr (fun b hb => h' b (by omega))
          · rw [List.mem_singleton.mp h] at hs
            exact absurd hs (fun h => Sector.noConfusion h)

/-- The exchange version: the transferred state may have one more `X` row
    `ρ0`, provided `ρ0` lies outside the span of the original `X` rows and
    all the pad rows. -/
theorem kRunOK_padsFrom_exchange (ρ0 : Row) : ∀ (c a : Nat) (u u' : CodeState), u'.Q = u.Q →
    u'.used = u.used →
    (∀ ρ ∈ u'.rows, ρ.sector = Sector.X → ρ ∈ u.rows ∨ ρ = ρ0) →
    (∀ ρ ∈ u'.rows, ρ.sector = Sector.Z → ρ ∈ u.rows) →
    ¬ InSpanF u.Q (sectorRows u Sector.X ++ padRows u.used a c) (rowF ρ0) →
    KRunOK u (padsFrom a c) → KRunOK u' (padsFrom a c)
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | c + 1, a, u, u', hQ, hU, hX, hZ, hfin, ⟨hp, hrest⟩ => by
      refine ⟨addPremises_mk (fun q hq => hQ ▸ hp.1 q hq) hp.2.1 hp.2.2.1 ?_ ?_ ?_, ?_⟩
      · intro row hrow hsec
        exact hp.2.2.2.1 row (hZ row hrow hsec) hsec
      · intro hf
        rw [hQ] at hf
        have hf' : InSpanF u.Q (ρ0 :: sectorRows u Sector.X) (fun q => [a].contains q) :=
          inSpanF_mono (fun ρ hρ => by
            obtain ⟨h1, h2⟩ := mem_sectorRows_sw.mp hρ
            rcases hX ρ h1 h2 with h | h
            · exact List.mem_cons_of_mem _ (mem_sectorRows_sw.mpr ⟨h, h2⟩)
            · rw [h]
              exact List.mem_cons_self) hf
        rcases inSpanF_cons_cases hf' with h | h
        · exact span_of_addPremises hp h
        · apply hfin
          have h3 : InSpanF u.Q (sectorRows u Sector.X ++ padRows u.used a (c + 1))
              (fun q => [a].contains q) :=
            inSpanF_of_mem u.Q (List.mem_append_right _ (padRows_head_mem c a u.used))
          have h4 := inSpanF_xor
            (inSpanF_mono (fun ρ hρ => List.mem_append_left _ hρ) h) h3
          refine inSpanF_congr (fun q _ => ?_) h4
          cases [a].contains q <;> cases rowF ρ0 q <;> rfl
      · rw [hU]
        exact hp.2.2.2.2.2
      · refine kRunOK_padsFrom_exchange ρ0 c (a + 1) (addState u Sector.X [a])
          (addState u' Sector.X [a]) hQ (by show u'.used ++ _ = u.used ++ _; rw [hU])
          ?_ ?_ ?_ hrest
        · intro ρ hρ hs
          rcases List.mem_append.mp hρ with h | h
          · rcases hX ρ h hs with h' | h'
            · exact Or.inl (List.mem_append_left _ h')
            · exact Or.inr h'
          · refine Or.inl (List.mem_append_right _ ?_)
            rw [List.mem_singleton.mp h, hU]
            exact List.mem_singleton_self _
        · intro ρ hρ hs
          rcases List.mem_append.mp hρ with h | h
          · exact List.mem_append_left _ (hZ ρ h hs)
          · rw [List.mem_singleton.mp h] at hs
            exact absurd hs (fun h => Sector.noConfusion h)
        · intro h
          apply hfin
          refine inSpanF_mono (fun ρ hρ => ?_) h
          rcases List.mem_append.mp hρ with h1 | h1
          · obtain ⟨h2, h3⟩ := mem_sectorRows_sw.mp h1
            rcases List.mem_append.mp h2 with h4 | h4
            · exact List.mem_append_left _ (mem_sectorRows_sw.mpr ⟨h4, h3⟩)
            · refine List.mem_append_right _ ?_
              rw [List.mem_singleton.mp h4]
              exact padRows_head_mem c a u.used
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h1)

/-! ## Unfolding the two runs -/

/-- The state after the first addition and the pads. -/
def midSt (k : Nat) (s : CodeState) (σ : Sector) (S : List Nat) : CodeState :=
  ⟨s.Q, (s.rows ++ [⟨canonicalMint s.used, σ, S⟩]) ++
    padRows (s.used ++ [canonicalMint s.used]) 2 k, padUsed (s.used ++ [canonicalMint s.used]) k⟩

/-- The state after the two deletions of the tail. -/
def delSt (k : Nat) (x : CodeState) : CodeState := deleteState (deleteState x 0) (k + 1)

theorem kRunOK_swap_iff (k : Nat) (s : CodeState) (σ : Sector) (S : List Nat) (τ : Sector)
    (T : List Nat) :
    KRunOK s (KAtom.add σ S :: (padsFrom 2 k ++ KAtom.add τ T :: swapTail k)) ↔
      AddPremises s σ S ∧ KRunOK (addState s σ S) (padsFrom 2 k) ∧
        AddPremises (midSt k s σ S) τ T ∧
        KRunOK (addState (midSt k s σ S) τ T) (swapTail k) := by
  show AddPremises s σ S ∧ KRunOK (addState s σ S) (padsFrom 2 k ++ _) ↔ _
  rw [kRunOK_append, kRes_padsFrom]
  exact Iff.rfl

theorem kRes_swap (k : Nat) (s : CodeState) (σ : Sector) (S : List Nat) (τ : Sector)
    (T : List Nat) :
    kRes s (KAtom.add σ S :: (padsFrom 2 k ++ KAtom.add τ T :: swapTail k)) =
      addState (addState (delSt k (addState (midSt k s σ S) τ T)) Sector.X [0]) Sector.Z [1] := by
  show kRes (addState s σ S) (padsFrom 2 k ++ _) = _
  rw [kRes_append, kRes_padsFrom]
  rfl

theorem kRunOK_swapTail_iff (k : Nat) (x : CodeState) :
    KRunOK x (swapTail k) ↔ DisplayedGenerator 0 x ∧
      DisplayedGenerator (k + 1) (deleteState x 0) ∧
      AddPremises (delSt k x) Sector.X [0] ∧
      AddPremises (addState (delSt k x) Sector.X [0]) Sector.Z [1] :=
  ⟨fun ⟨h1, h2, h3, h4, _⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4, trivial⟩⟩

theorem mem_delSt {k : Nat} {x : CodeState} {ρ : Row} :
    ρ ∈ (delSt k x).rows ↔ ρ ∈ x.rows ∧ ρ.id ≠ 0 ∧ ρ.id ≠ k + 1 := by
  unfold delSt
  rw [mem_deleteState_rows, mem_deleteState_rows]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- The tail forces retirement: a row `(X, {0})` or `(Z, {1})` present before
    the tail carries identifier `0` or `k+1`. -/
theorem tail_forces {k : Nat} {x : CodeState} (h : KRunOK x (swapTail k)) {ρ : Row}
    (hρ : ρ ∈ x.rows)
    (hs : (ρ.sector = Sector.X ∧ ρ.support = [0]) ∨ (ρ.sector = Sector.Z ∧ ρ.support = [1])) :
    ρ.id = 0 ∨ ρ.id = k + 1 := by
  obtain ⟨_, _, h3, h4⟩ := (kRunOK_swapTail_iff k x).mp h
  cases Nat.decEq ρ.id 0 with
  | isTrue h0 => exact Or.inl h0
  | isFalse h0 =>
  cases Nat.decEq ρ.id (k + 1) with
  | isTrue h1 => exact Or.inr h1
  | isFalse h1 =>
  exfalso
  have hm : ρ ∈ (delSt k x).rows := mem_delSt.mpr ⟨hρ, h0, h1⟩
  rcases hs with ⟨hsec, hsup⟩ | ⟨hsec, hsup⟩
  · exact addPremises_no_copy h3 hm hsec hsup
  · exact addPremises_no_copy h4 (List.mem_append_left _ hm) hsec hsup

/-! ## The binding -/

/-- The `(k+2)`-th mint. -/
def lateMint (k : Nat) (s : CodeState) : Nat :=
  canonicalMint (padUsed (s.used ++ [canonicalMint s.used]) k)

theorem mint_lt_lateMint (k : Nat) (s : CodeState) : canonicalMint s.used < lateMint k s := by
  obtain ⟨E, hE⟩ := padUsed_eq_append k (s.used ++ [canonicalMint s.used])
  unfold lateMint
  rw [hE]
  have hle : canonicalMint s.used ≤ canonicalMint (s.used ++ ([canonicalMint s.used] ++ E)) :=
    canonicalMint_le_append_left _ _
  rw [← List.append_assoc] at hle
  refine Nat.lt_of_le_of_ne hle (fun heq => mint_not_mem
    ((s.used ++ [canonicalMint s.used]) ++ E) ?_)
  rw [← heq]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- The binding: the first mint is `0` and the `(k+2)`-th is `k+1`. -/
def SwapBind (k : Nat) (s : CodeState) : Prop :=
  canonicalMint s.used = 0 ∧ lateMint k s = k + 1

theorem swapBind_of {k : Nat} {s : CodeState}
    (h1 : canonicalMint s.used = 0 ∨ canonicalMint s.used = k + 1)
    (h2 : lateMint k s = 0 ∨ lateMint k s = k + 1) : SwapBind k s := by
  have hlt := mint_lt_lateMint k s
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [h1, h2] at hlt
    exact absurd hlt (Nat.lt_irrefl 0)
  · exact ⟨h1, h2⟩
  · rw [h2] at hlt
    exact absurd hlt (Nat.not_lt_zero _)
  · rw [h1, h2] at hlt
    exact absurd hlt (Nat.lt_irrefl _)

/-- An admitted run of either command binds the mints. -/
theorem swapBind_of_run {k : Nat} {s : CodeState} {σ τ : Sector} {S T : List Nat}
    (hsS : (σ = Sector.X ∧ S = [0]) ∨ (σ = Sector.Z ∧ S = [1]))
    (hsT : (τ = Sector.X ∧ T = [0]) ∨ (τ = Sector.Z ∧ T = [1]))
    (h : KRunOK (addState (midSt k s σ S) τ T) (swapTail k)) : SwapBind k s := by
  refine swapBind_of ?_ ?_
  · exact tail_forces h (ρ := ⟨canonicalMint s.used, σ, S⟩)
      (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_singleton_self _)))) hsS
  · exact tail_forces h (ρ := ⟨lateMint k s, τ, T⟩)
      (List.mem_append_right _ (List.mem_singleton_self _)) hsT

/-- Under the binding the two deletions remove exactly the two swapped rows:
    the state after them does not depend on the two swapped additions. -/
theorem d2_eq {k : Nat} {s : CodeState} (hwf : EncodingWellFormed s) (hb : SwapBind k s)
    (σ : Sector) (S : List Nat) (τ : Sector) (T : List Nat) :
    delSt k (addState (midSt k s σ S) τ T) =
      ⟨s.Q, s.rows ++ padRows (s.used ++ [canonicalMint s.used]) 2 k,
        padUsed (s.used ++ [canonicalMint s.used]) k ++ [lateMint k s]⟩ := by
  obtain ⟨E, hE⟩ := padUsed_eq_append k (s.used ++ [canonicalMint s.used])
  have hfreshW : lateMint k s ∉ padUsed (s.used ++ [canonicalMint s.used]) k :=
    mint_not_mem _
  have hA : ∀ ρ ∈ s.rows, decide (ρ.id ≠ 0) = true ∧ decide (ρ.id ≠ k + 1) = true := by
    intro ρ hρ
    have hu := id_mem_used_of_wf hwf hρ
    refine ⟨decide_eq_true (fun h => mint_not_mem s.used ?_),
      decide_eq_true (fun h => hfreshW ?_)⟩
    · rw [hb.1, ← h]
      exact hu
    · rw [hb.2, ← h, hE]
      exact List.mem_append_left _ (List.mem_append_left _ hu)
  have hB : ∀ ρ ∈ padRows (s.used ++ [canonicalMint s.used]) 2 k,
      decide (ρ.id ≠ 0) = true ∧ decide (ρ.id ≠ k + 1) = true := by
    intro ρ hρ
    obtain ⟨_, _, hid, hu⟩ := mem_padRows k 2 _ ρ hρ
    refine ⟨decide_eq_true (fun h => hid ?_), decide_eq_true (fun h => hfreshW ?_)⟩
    · rw [h, ← hb.1]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [hb.2, ← h]
      exact hu
  have hx : ¬ (fun row : Row => decide (row.id ≠ 0)) ⟨canonicalMint s.used, σ, S⟩ = true := by
    show ¬ decide (canonicalMint s.used ≠ 0) = true
    rw [hb.1]
    exact fun h => (of_decide_eq_true h) rfl
  have hy0 : (fun row : Row => decide (row.id ≠ 0)) ⟨lateMint k s, τ, T⟩ = true := by
    show decide (lateMint k s ≠ 0) = true
    rw [hb.2]
    exact decide_eq_true (Nat.succ_ne_zero k)
  have hy1 : ¬ (fun row : Row => decide (row.id ≠ k + 1)) ⟨lateMint k s, τ, T⟩ = true := by
    show ¬ decide (lateMint k s ≠ k + 1) = true
    rw [hb.2]
    exact fun h => (of_decide_eq_true h) rfl
  show CodeState.mk s.Q
    (((((s.rows ++ [(⟨canonicalMint s.used, σ, S⟩ : Row)]) ++
      padRows (s.used ++ [canonicalMint s.used]) 2 k) ++ [(⟨lateMint k s, τ, T⟩ : Row)]).filter
        (fun row : Row => decide (row.id ≠ 0))).filter (fun row : Row => decide (row.id ≠ k + 1)))
    (padUsed (s.used ++ [canonicalMint s.used]) k ++ [lateMint k s]) = _
  have hx' : [(⟨canonicalMint s.used, σ, S⟩ : Row)].filter
      (fun row : Row => decide (row.id ≠ 0)) = [] := by
    rw [List.filter_cons_of_neg (p := fun row : Row => decide (row.id ≠ 0)) (l := []) hx]
    rfl
  have hy0' : [(⟨lateMint k s, τ, T⟩ : Row)].filter
      (fun row : Row => decide (row.id ≠ 0)) = [⟨lateMint k s, τ, T⟩] := by
    rw [List.filter_cons_of_pos (p := fun row : Row => decide (row.id ≠ 0)) (l := []) hy0]
    rfl
  have hy1' : [(⟨lateMint k s, τ, T⟩ : Row)].filter
      (fun row : Row => decide (row.id ≠ k + 1)) = [] := by
    rw [List.filter_cons_of_neg (p := fun row : Row => decide (row.id ≠ k + 1)) (l := []) hy1]
    rfl
  simp only [List.filter_append]
  rw [hx', hy0', hy1',
    filter_eq_self_of_all' (p := fun row : Row => decide (row.id ≠ 0)) (fun ρ hρ => (hA ρ hρ).1),
    filter_eq_self_of_all' (p := fun row : Row => decide (row.id ≠ 0)) (fun ρ hρ => (hB ρ hρ).1),
    filter_eq_self_of_all' (p := fun row : Row => decide (row.id ≠ k + 1))
      (fun ρ hρ => (hA ρ hρ).2),
    filter_eq_self_of_all' (p := fun row : Row => decide (row.id ≠ k + 1))
      (fun ρ hρ => (hB ρ hρ).2)]
  simp only [List.filter_nil, List.append_nil]

theorem sectorRows_midSt_sub {k : Nat} {s : CodeState} {σ : Sector} {S : List Nat}
    {ρ : Row} (h : ρ ∈ (midSt k s σ S).rows) :
    ρ ∈ s.rows ∨ ρ = ⟨canonicalMint s.used, σ, S⟩ ∨
      ρ ∈ padRows (s.used ++ [canonicalMint s.used]) 2 k := by
  rcases List.mem_append.mp h with h1 | h1
  · rcases List.mem_append.mp h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (List.mem_singleton.mp h2))
  · exact Or.inr (Or.inr h1)

theorem s_rows_mem_midSt {k : Nat} {s : CodeState} {σ : Sector} {S : List Nat} {ρ : Row}
    (h : ρ ∈ s.rows) : ρ ∈ (midSt k s σ S).rows :=
  List.mem_append_left _ (List.mem_append_left _ h)

theorem pad_mem_midSt {k : Nat} {s : CodeState} {σ : Sector} {S : List Nat} {ρ : Row}
    (h : ρ ∈ padRows (s.used ++ [canonicalMint s.used]) 2 k) : ρ ∈ (midSt k s σ S).rows :=
  List.mem_append_right _ h

/-! ## `L_k → R_k` -/

theorem swap_L_to_R {k : Nat} {s : CodeState} (hwf : EncodingWellFormed s)
    (hL : KRunOK s (swapL k)) :
    KRunOK s (swapR k) ∧ kRes s (swapL k) = kRes s (swapR k) := by
  obtain ⟨p1, ppads, p2, ptail⟩ := (kRunOK_swap_iff k s _ _ _ _).mp hL
  have hb : SwapBind k s :=
    swapBind_of_run (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) ptail
  have hdL := d2_eq hwf hb Sector.X [0] Sector.Z [1]
  have hdR := d2_eq hwf hb Sector.Z [1] Sector.X [0]
  obtain ⟨_, _, t3, t4⟩ := (kRunOK_swapTail_iff k _).mp ptail
  have hcap : canonicalMint s.used < totalIdentifiers :=
    Nat.lt_trans (mint_lt_lateMint k s) p2.2.2.2.2.2
  refine ⟨(kRunOK_swap_iff k s _ _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- the first addition of `R_k`: `addStab Z {1}` on the input
    refine addPremises_mk p2.1 p2.2.1 p2.2.2.1
      (fun row hrow hsec => p2.2.2.2.1 row (s_rows_mem_midSt hrow) hsec) ?_ hcap
    intro hf
    exact span_of_addPremises p2 (inSpanF_mono (fun ρ hρ => by
      obtain ⟨h1, h2⟩ := mem_sectorRows_sw.mp hρ
      exact mem_sectorRows_sw.mpr ⟨s_rows_mem_midSt h1, h2⟩) hf)
  · -- the pads
    refine kRunOK_padsFrom_mono k 2 (addState s Sector.X [0]) (addState s Sector.Z [1])
      rfl rfl ?_ ?_ ppads
    · intro ρ hρ hs
      rcases List.mem_append.mp hρ with h | h
      · exact List.mem_append_left _ h
      · rw [List.mem_singleton.mp h] at hs
        exact absurd hs (fun h => Sector.noConfusion h)
    · intro ρ hρ _
      rcases List.mem_append.mp hρ with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · rw [List.mem_singleton.mp h]
        exact Or.inr (fun b hb hm => by
          rw [List.mem_singleton.mp hm] at hb
          exact absurd hb (by decide))
  · -- the `(k+2)`-th addition of `R_k`: `addStab X {0}`
    refine addPremises_mk p1.1 p1.2.1 p1.2.2.1 ?_ ?_ p2.2.2.2.2.2
    · intro row hrow hsec
      rcases sectorRows_midSt_sub hrow with h | h | h
      · exact p1.2.2.2.1 row h hsec
      · rw [h]
        rfl
      · rw [(mem_padRows k 2 _ row h).1] at hsec
        exact absurd hsec (fun h => Sector.noConfusion h)
    · intro hf
      apply span_of_addPremises t3
      rw [hdL]
      refine inSpanF_mono (fun ρ hρ => ?_) hf
      obtain ⟨h1, h2⟩ := mem_sectorRows_sw.mp hρ
      refine mem_sectorRows_sw.mpr ⟨?_, h2⟩
      rcases sectorRows_midSt_sub h1 with h | h | h
      · exact List.mem_append_left _ h
      · rw [h] at h2
        exact absurd h2 (fun h => Sector.noConfusion h)
      · exact List.mem_append_right _ h
  · -- the tail of `R_k`
    refine (kRunOK_swapTail_iff k _).mpr ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨⟨canonicalMint s.used, Sector.Z, [1]⟩, List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))), hb.1⟩
    · refine ⟨⟨lateMint k s, Sector.X, [0]⟩, mem_deleteState_rows.mpr
        ⟨List.mem_append_right _ (List.mem_singleton_self _), ?_⟩, hb.2⟩
      show lateMint k s ≠ 0
      rw [hb.2]
      exact Nat.succ_ne_zero k
    · rw [hdR, ← hdL]
      exact t3
    · rw [hdR, ← hdL]
      exact t4
  · show kRes s (KAtom.add _ _ :: _) = kRes s (KAtom.add _ _ :: _)
    rw [kRes_swap, kRes_swap, hdL, hdR]

/-! ## `R_k → L_k` -/

theorem swap_R_to_L {k : Nat} {s : CodeState} (hwf : EncodingWellFormed s)
    (hR : KRunOK s (swapR k)) : KRunOK s (swapL k) := by
  obtain ⟨r1, rpads, r2, rtail⟩ := (kRunOK_swap_iff k s _ _ _ _).mp hR
  have hb : SwapBind k s :=
    swapBind_of_run (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) rtail
  have hdL := d2_eq hwf hb Sector.X [0] Sector.Z [1]
  have hdR := d2_eq hwf hb Sector.Z [1] Sector.X [0]
  obtain ⟨_, _, t3, t4⟩ := (kRunOK_swapTail_iff k _).mp rtail
  have hcap : canonicalMint s.used < totalIdentifiers :=
    Nat.lt_trans (mint_lt_lateMint k s) r2.2.2.2.2.2
  refine (kRunOK_swap_iff k s _ _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩
  · -- the first addition of `L_k`: `addStab X {0}` on the input
    refine addPremises_mk r2.1 r2.2.1 r2.2.2.1
      (fun row hrow hsec => r2.2.2.2.1 row (s_rows_mem_midSt hrow) hsec) ?_ hcap
    intro hf
    exact span_of_addPremises r2 (inSpanF_mono (fun ρ hρ => by
      obtain ⟨h1, h2⟩ := mem_sectorRows_sw.mp hρ
      exact mem_sectorRows_sw.mpr ⟨s_rows_mem_midSt h1, h2⟩) hf)
  · -- the pads, by the exchange argument
    refine kRunOK_padsFrom_exchange ⟨canonicalMint s.used, Sector.X, [0]⟩ k 2
      (addState s Sector.Z [1]) (addState s Sector.X [0]) rfl rfl ?_ ?_ ?_ rpads
    · intro ρ hρ _
      rcases List.mem_append.mp hρ with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · exact Or.inr (List.mem_singleton.mp h)
    · intro ρ hρ hs
      rcases List.mem_append.mp hρ with h | h
      · exact List.mem_append_left _ h
      · rw [List.mem_singleton.mp h] at hs
        exact absurd hs (fun h => Sector.noConfusion h)
    · intro hf
      apply span_of_addPremises r2
      refine inSpanF_mono (fun ρ hρ => ?_) hf
      rcases List.mem_append.mp hρ with h | h
      · obtain ⟨h1, h2⟩ := mem_sectorRows_sw.mp h
        refine mem_sectorRows_sw.mpr ⟨?_, h2⟩
        rcases List.mem_append.mp h1 with h3 | h3
        · exact s_rows_mem_midSt h3
        · rw [List.mem_singleton.mp h3] at h2
          exact absurd h2 (fun h => Sector.noConfusion h)
      · exact mem_sectorRows_sw.mpr ⟨pad_mem_midSt h, (mem_padRows k 2 _ ρ h).1⟩
  · -- the `(k+2)`-th addition of `L_k`: `addStab Z {1}`
    refine addPremises_mk r1.1 r1.2.1 r1.2.2.1 ?_ ?_ r2.2.2.2.2.2
    · intro row hrow hsec
      rcases sectorRows_midSt_sub hrow with h | h | h
      · exact r1.2.2.2.1 row h hsec
      · rw [h]
        rfl
      · obtain ⟨_, ⟨b, hb', hb2, _⟩, _, _⟩ := mem_padRows k 2 _ row h
        rw [hb', sIS_single_of_not_mem (mem_single_ne (by omega))]
    · intro hf
      apply span_of_addPremises r1
      refine inSpanF_mono (fun ρ hρ => ?_) hf
      obtain ⟨h1, h2⟩ := mem_sectorRows_sw.mp hρ
      refine mem_sectorRows_sw.mpr ⟨?_, h2⟩
      rcases sectorRows_midSt_sub h1 with h | h | h
      · exact h
      · rw [h] at h2
        exact absurd h2 (fun h => Sector.noConfusion h)
      · rw [(mem_padRows k 2 _ ρ h).1] at h2
        exact absurd h2 (fun h => Sector.noConfusion h)
  · -- the tail of `L_k`
    refine (kRunOK_swapTail_iff k _).mpr ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨⟨canonicalMint s.used, Sector.X, [0]⟩, List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))), hb.1⟩
    · refine ⟨⟨lateMint k s, Sector.Z, [1]⟩, mem_deleteState_rows.mpr
        ⟨List.mem_append_right _ (List.mem_singleton_self _), ?_⟩, hb.2⟩
      show lateMint k s ≠ 0
      rw [hb.2]
      exact Nat.succ_ne_zero k
    · rw [hdL, ← hdR]
      exact t3
    · rw [hdL, ← hdR]
      exact t4

/-! ## Theorem 9, item 1: `L_k ≅ R_k` -/

theorem kAgree_swap (k : Nat) {s : CodeState} (hwf : EncodingWellFormed s) :
    KAgree (swapL k) (swapR k) s :=
  ⟨⟨fun h => (swap_L_to_R hwf h).1, swap_R_to_L hwf⟩,
   fun h _ => codeStateEquiv_of_eq (swap_L_to_R hwf h).2⟩

/-- **Theorem 9, item 1.** `L_k ≅ R_k` for every `k`. -/
theorem cmdEquiv_swap (k : Nat) : CmdEquiv (swapLeft k) (swapRight k) :=
  cmdEquiv_cmdOf_iff.mpr (fun _ hs => kAgree_swap k hs)

/-! ## The run of `L_k` on the empty state -/

/-- `emptyState n` (`Constructors.lean`): the namespace `[0, n)`, no rows,
    nothing used. -/
theorem emptyState_wf (n : Nat) : EncodingWellFormed (emptyState n) :=
  ⟨nodup_range_cf n, List.nodup_nil, rfl, rfl, rfl, rfl,
    fun _ _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

theorem padUsed_range : ∀ (c j : Nat), padUsed (List.range j) c = List.range (j + c)
  | 0, j => rfl
  | c + 1, j => by
      show padUsed (List.range j ++ [canonicalMint (List.range j)]) c = _
      rw [canonicalMint_range, ← List.range_succ, padUsed_range c (j + 1)]
      rw [Nat.add_right_comm, Nat.add_assoc]

theorem padRows_range_mem : ∀ (c a j t : Nat), t < c →
    (⟨j + t, Sector.X, [a + t]⟩ : Row) ∈ padRows (List.range j) a c
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | c + 1, a, j, 0, _ => by
      show (⟨j + 0, Sector.X, [a + 0]⟩ : Row) ∈
        ⟨canonicalMint (List.range j), Sector.X, [a]⟩ :: _
      rw [canonicalMint_range]
      exact List.mem_cons_self
  | c + 1, a, j, t + 1, h => by
      show _ ∈ ⟨canonicalMint (List.range j), Sector.X, [a]⟩ ::
        padRows (List.range j ++ [canonicalMint (List.range j)]) (a + 1) c
      rw [canonicalMint_range, ← List.range_succ]
      have := padRows_range_mem c (a + 1) (j + 1) t (by omega)
      rw [show j + 1 + t = j + (t + 1) by omega, show a + 1 + t = a + (t + 1) by omega] at this
      exact List.mem_cons_of_mem _ this

theorem range_one : List.range 1 = [0] := by decide

theorem mint_nil : canonicalMint [] = 0 := by decide

/-- The binding holds on the empty state. -/
theorem swapBind_empty (k n : Nat) : SwapBind k (emptyState n) := by
  refine ⟨mint_nil, ?_⟩
  show canonicalMint (padUsed ([] ++ [canonicalMint []]) k) = k + 1
  rw [mint_nil, show ([] : List Nat) ++ [0] = List.range 1 by decide, padUsed_range,
    canonicalMint_range, Nat.add_comm]

/-- The state of `L_k` after the deletions, on the empty state. -/
theorem delSt_empty (k : Nat) :
    delSt k (addState (midSt k (emptyState (k + 2)) Sector.X [0]) Sector.Z [1]) =
      ⟨List.range (k + 2), padRows (List.range 1) 2 k, List.range (k + 2)⟩ := by
  rw [d2_eq (emptyState_wf (k + 2)) (swapBind_empty k (k + 2))]
  show CodeState.mk (List.range (k + 2)) ([] ++ padRows ([] ++ [canonicalMint []]) 2 k)
    (padUsed ([] ++ [canonicalMint []]) k ++ [lateMint k (emptyState (k + 2))]) = _
  rw [(swapBind_empty k (k + 2)).2, mint_nil, show ([] : List Nat) ++ [0] = List.range 1 by decide, padUsed_range,
    List.nil_append, Nat.add_comm 1 k, ← List.range_succ]

/-- Pads from a range state are admitted when their qubits are present and
    untouched. -/
theorem kRunOK_padsFrom_fresh : ∀ (c a j : Nat) (u : CodeState), u.used = List.range j →
    (∀ t, t < c → a + t ∈ u.Q) → (∀ ρ ∈ u.rows, ∀ t, t < c → a + t ∉ ρ.support) →
    j + c ≤ totalIdentifiers → KRunOK u (padsFrom a c)
  | 0, _, _, _, _, _, _, _ => trivial
  | c + 1, a, j, u, hU, hQ, hR, hcap => by
      have hm : canonicalMint u.used = j := by rw [hU, canonicalMint_range]
      have ha : ∀ ρ ∈ u.rows, a ∉ ρ.support := fun ρ hρ => by
        have := hR ρ hρ 0 (Nat.succ_pos c)
        rw [Nat.add_zero] at this
        exact this
      refine ⟨addPremises_mk ?_ (single_nodup a) (single_sorted a) ?_ ?_ ?_, ?_⟩
      · intro q hq
        rw [List.mem_singleton.mp hq]
        have := hQ 0 (Nat.succ_pos c)
        rw [Nat.add_zero] at this
        exact this
      · intro row hrow _
        rw [sIS_single_of_not_mem (ha row hrow)]
      · have := hQ 0 (Nat.succ_pos c)
        rw [Nat.add_zero] at this
        exact not_inSpanF_of_fresh this (contains_single_self a)
          (fun r hr => ha r (mem_sectorRows_sw.mp hr).1)
      · rw [hm]
        omega
      · refine kRunOK_padsFrom_fresh c (a + 1) (j + 1) (addState u Sector.X [a]) ?_ ?_ ?_
          (by omega)
        · show u.used ++ [canonicalMint u.used] = _
          rw [hm, hU, List.range_succ]
        · intro t ht
          have := hQ (t + 1) (by omega)
          rw [show a + (t + 1) = a + 1 + t by omega] at this
          exact this
        · intro ρ hρ t ht
          rcases List.mem_append.mp hρ with h | h
          · have := hR ρ h (t + 1) (by omega)
            rw [show a + (t + 1) = a + 1 + t by omega] at this
            exact this
          · rw [List.mem_singleton.mp h]
            exact mem_single_ne (by omega)

/-- **`L_k` is defined on the empty state** `[0, k+2)`, when `k + 4` is within
    the identifier capacity. -/
theorem kRunOK_swapL_empty {k : Nat} (hk : k + 4 ≤ totalIdentifiers) :
    KRunOK (emptyState (k + 2)) (swapL k) := by
  have hpad : ∀ ρ ∈ padRows (List.range 1) 2 k, ρ.sector = Sector.X ∧
      ∃ b, ρ.support = [b] ∧ 2 ≤ b ∧ b < 2 + k := fun ρ hρ => by
    obtain ⟨h1, h2, _, _⟩ := mem_padRows k 2 _ ρ hρ
    exact ⟨h1, h2⟩
  have hmid : midSt k (emptyState (k + 2)) Sector.X [0] =
      ⟨List.range (k + 2), [⟨0, Sector.X, [0]⟩] ++ padRows (List.range 1) 2 k,
        List.range (k + 1)⟩ := by
    show CodeState.mk (List.range (k + 2)) (([] ++ [⟨canonicalMint [], Sector.X, [0]⟩]) ++
      padRows ([] ++ [canonicalMint []]) 2 k) (padUsed ([] ++ [canonicalMint []]) k) = _
    rw [mint_nil, show ([] : List Nat) ++ [0] = List.range 1 by decide, padUsed_range,
      List.nil_append, Nat.add_comm 1 k]
  have hd := delSt_empty k
  refine (kRunOK_swap_iff k _ _ _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩
  · refine addPremises_mk (fun q hq => ?_) (single_nodup 0) (single_sorted 0)
      (fun _ h => absurd h List.not_mem_nil) (fun hf => ?_)
      (by show canonicalMint [] < totalIdentifiers; rw [mint_nil]; omega)
    · rw [List.mem_singleton.mp hq]
      exact List.mem_range.mpr (by omega)
    · exact not_inSpanF_of_fresh (q := 0) (List.mem_range.mpr (by omega))
        (contains_single_self 0) (fun r hr => absurd (mem_sectorRows_sw.mp hr).1 List.not_mem_nil) hf
  · refine kRunOK_padsFrom_fresh k 2 1 _ (by show [] ++ [canonicalMint []] = _; rw [mint_nil]; rfl)
      (fun t ht => List.mem_range.mpr (by omega)) ?_ (by omega)
    intro ρ hρ t _
    rw [List.mem_singleton.mp (show ρ ∈ [_] from hρ)]
    exact mem_single_ne (by omega)
  · rw [hmid]
    refine addPremises_mk (fun q hq => ?_) (single_nodup 1) (single_sorted 1) ?_ ?_ ?_
    · rw [List.mem_singleton.mp hq]
      exact List.mem_range.mpr (by omega)
    · intro row hrow _
      rcases List.mem_append.mp hrow with h | h
      · rw [List.mem_singleton.mp h]
        rfl
      · obtain ⟨_, b, hb, hb2, _⟩ := hpad row h
        rw [hb, sIS_single_of_not_mem (mem_single_ne (by omega))]
    · refine not_inSpanF_of_fresh (q := 1) (List.mem_range.mpr (by omega))
        (contains_single_self 1) (fun r hr => ?_)
      obtain ⟨h1, h2⟩ := mem_sectorRows_sw.mp hr
      rcases List.mem_append.mp h1 with h | h
      · rw [List.mem_singleton.mp h] at h2
        exact absurd h2 (fun h => Sector.noConfusion h)
      · rw [(hpad r h).1] at h2
        exact absurd h2 (fun h => Sector.noConfusion h)
    · show canonicalMint (List.range (k + 1)) < totalIdentifiers
      rw [canonicalMint_range]
      omega
  · refine (kRunOK_swapTail_iff k _).mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hmid]
      exact ⟨⟨0, Sector.X, [0]⟩, List.mem_append_left _ (List.mem_append_left _
        (List.mem_singleton_self _)), rfl⟩
    · rw [hmid]
      refine ⟨⟨canonicalMint (List.range (k + 1)), Sector.Z, [1]⟩, mem_deleteState_rows.mpr
        ⟨List.mem_append_right _ (List.mem_singleton_self _), ?_⟩, ?_⟩
      · rw [canonicalMint_range]
        exact Nat.succ_ne_zero k
      · exact canonicalMint_range (k + 1)
    · rw [hd]
      refine addPremises_mk (fun q hq => ?_) (single_nodup 0) (single_sorted 0) ?_ ?_ ?_
      · rw [List.mem_singleton.mp hq]
        exact List.mem_range.mpr (by omega)
      · intro row hrow hsec
        rw [(hpad row hrow).1] at hsec
        exact absurd hsec (fun h => Sector.noConfusion h)
      · refine not_inSpanF_of_fresh (q := 0) (List.mem_range.mpr (by omega))
          (contains_single_self 0) (fun r hr => ?_)
        obtain ⟨_, b, hb, hb2, _⟩ := hpad r (mem_sectorRows_sw.mp hr).1
        rw [hb]
        exact mem_single_ne (by omega)
      · show canonicalMint (List.range (k + 2)) < totalIdentifiers
        rw [canonicalMint_range]
        omega
    · rw [hd]
      refine addPremises_mk (fun q hq => ?_) (single_nodup 1) (single_sorted 1) ?_ ?_ ?_
      · rw [List.mem_singleton.mp hq]
        exact List.mem_range.mpr (by omega)
      · intro row hrow _
        rcases List.mem_append.mp hrow with h | h
        · obtain ⟨_, b, hb, hb2, _⟩ := hpad row h
          rw [hb, sIS_single_of_not_mem (mem_single_ne (by omega))]
        · rw [List.mem_singleton.mp h]
          rfl
      · refine not_inSpanF_of_fresh (q := 1) (List.mem_range.mpr (by omega))
          (contains_single_self 1) (fun r hr => ?_)
        obtain ⟨h1, h2⟩ := mem_sectorRows_sw.mp hr
        rcases List.mem_append.mp h1 with h | h
        · rw [(hpad r h).1] at h2
          exact absurd h2 (fun h => Sector.noConfusion h)
        · rw [List.mem_singleton.mp h] at h2
          exact absurd h2 (fun h => Sector.noConfusion h)
      · show canonicalMint (List.range (k + 2) ++ [canonicalMint (List.range (k + 2))]) <
          totalIdentifiers
        rw [canonicalMint_range, ← List.range_succ, canonicalMint_range]
        omega

/-- The result of `L_k` on the empty state. -/
theorem kRes_swapL_empty (k : Nat) :
    kRes (emptyState (k + 2)) (swapL k) =
      addState (addState ⟨List.range (k + 2), padRows (List.range 1) 2 k, List.range (k + 2)⟩
        Sector.X [0]) Sector.Z [1] := by
  show kRes _ (KAtom.add _ _ :: _) = _
  rw [kRes_swap, delSt_empty]

/-- The result of `L_k` on the empty state displays the pad rows. -/
theorem swapL_empty_pad_mem (k : Nat) {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ k) :
    (⟨i, Sector.X, [i + 1]⟩ : Row) ∈ (kRes (emptyState (k + 2)) (swapL k)).rows := by
  rw [kRes_swapL_empty]
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  have := padRows_range_mem k 2 1 (i - 1) (by omega)
  rw [show 1 + (i - 1) = i by omega, show 2 + (i - 1) = i + 1 by omega] at this
  exact this

/-- The result of `L_k` on the empty state displays a `Z` row. -/
theorem swapL_empty_last_mem (k : Nat) :
    ∃ i, (⟨i, Sector.Z, [1]⟩ : Row) ∈ (kRes (emptyState (k + 2)) (swapL k)).rows := by
  rw [kRes_swapL_empty]
  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩

end CodeCalculus
