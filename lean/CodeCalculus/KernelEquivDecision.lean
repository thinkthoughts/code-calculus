import CodeCalculus.KernelEquivIds

namespace CodeCalculus

/-!
# Theorem 8: observational equivalence is decidable on the kernel fragment

`spec/OPERATIONAL_SEMANTICS.md` §4.73 (Theorem 8) and §4.78.

Two kernel commands are observationally equivalent exactly when they agree on
every well-formed state of a finite family of probes (`cmdEquiv_kernel_iff`),
so `CmdEquiv` is decidable on the kernel fragment (`cmdEquivKernelDecidable`).

Let `L` be the deleted literals of both commands, `M = bound L`, `P` the total
number of additions, `κ = M + P`, `QA` a bound on the qubits the additions
touch, and `N = QA + 2 · 2^(M+1)`. The family (`probeFamily`) holds every
state with

* namespace a subset of `[0, N)`, listed in increasing order;
* at most one row for each identifier of `[0, M) ∪ {κ}`, in that order, with
  any sector and any increasing support inside `[0, N)`;
* `used = U ∪ {κ}` for a subset `U` of `[0, M)`.

The completeness direction composes the three reductions: a disagreement on a
well-formed input survives Reduction 1 (`reduction1`), Reduction 2
(`reduction2`), and Reduction 3 (`reduction3`), and the state it reaches is
`≡`-equal to a member of the family (`canonical_mem_probeFamily`), on which
it still disagrees (`kAgree_of_equiv`).

The family is finite but doubly exponential in `M`: the test is a decision
procedure, not a practical one. It gives no normal form, and the shape the
issue proposes, deletions followed by additions, is not one: the add-then-delete
command of §4.9 is equivalent to no command of that shape
(`not_cmdEquiv_addDelete_delAdd`).
-/

/-! ## Sorted sublists -/

theorem mem_subl_of_sorted {α : Type} [DecidableEq α] {lt : α → α → Prop} (hirr : ∀ a, ¬ lt a a)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) :
    ∀ (L l : List α), L.Pairwise lt → l.Pairwise lt → (∀ x ∈ l, x ∈ L) → l ∈ subl L
  | [], [], _, _, _ => List.mem_singleton_self _
  | [], x :: _, _, _, h => nomatch h x List.mem_cons_self
  | a :: L, l, hL, hl, hsub => by
      have hL' := List.pairwise_cons.mp hL
      show l ∈ (subl L).flatMap (fun f => [f, a :: f])
      cases l with
      | nil =>
        exact List.mem_flatMap.mpr ⟨[], mem_subl_of_sorted hirr htrans L [] hL'.2 List.Pairwise.nil
          (fun _ h => nomatch h), List.mem_cons_self⟩
      | cons b l =>
        have hl' := List.pairwise_cons.mp hl
        by_cases hb : b = a
        · subst hb
          have hsub' : ∀ x ∈ l, x ∈ L := by
            intro x hx
            rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem _ hx)) with h | h
            · exact absurd (h ▸ hl'.1 x hx) (hirr x)
            · exact h
          exact List.mem_flatMap.mpr ⟨l, mem_subl_of_sorted hirr htrans L l hL'.2 hl'.2 hsub',
            List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
        · have hbL : b ∈ L := (List.mem_cons.mp (hsub b List.mem_cons_self)).resolve_left hb
          have hsub' : ∀ x ∈ b :: l, x ∈ L := by
            intro x hx
            rcases List.mem_cons.mp (hsub x hx) with h | h
            · rcases List.mem_cons.mp hx with h' | h'
              · exact absurd (h'.symm.trans h) hb
              · exact absurd (htrans _ _ _ (hL'.1 b hbL) (h ▸ hl'.1 x h')) (hirr a)
            · exact h
          exact List.mem_flatMap.mpr ⟨b :: l, mem_subl_of_sorted hirr htrans L (b :: l) hL'.2 hl hsub',
            List.mem_cons_self⟩

theorem pairwise_lt_of_sorted_nodup : ∀ {l : List Nat}, l.Pairwise (· ≤ ·) → l.Nodup →
    l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | a :: l, hs, hn => by
      have hs' := List.pairwise_cons.mp hs
      have hn' := List.nodup_cons.mp hn
      refine List.pairwise_cons.mpr ⟨fun x hx => Nat.lt_of_le_of_ne (hs'.1 x hx)
        (fun he => hn'.1 (he ▸ hx)), pairwise_lt_of_sorted_nodup hs'.2 hn'.2⟩

/-! ## The probe family -/

/-- The choices for the row with identifier `i`: none, or a row of either
    sector with an increasing support inside `[0, N)`. -/
def rowOpts (N i : Nat) : List (Option Row) :=
  none :: ([Sector.X, Sector.Z].flatMap fun σ =>
    (subl (List.range N)).map fun S => some (⟨i, σ, S⟩ : Row))

/-- Every choice of a row for each identifier of a list, in order. -/
def rowChoices (N : Nat) : List Nat → List (List Row)
  | [] => [[]]
  | i :: is => (rowOpts N i).flatMap fun o => (rowChoices N is).map fun R => o.toList ++ R

/-- The literal bound, the number of additions, the qubit bound, and the
    namespace bound of two atom lists. -/
def famM (l1 l2 : List KAtom) : Nat := bound (litsOf l1 l2)
def famP (l1 l2 : List KAtom) : Nat := nAdds l1 + nAdds l2
def famQA (l1 l2 : List KAtom) : Nat := bound (kQubits l1 ++ kQubits l2)
def famN (l1 l2 : List KAtom) : Nat := famQA l1 l2 + 2 * 2 ^ (famM l1 l2 + 1)

/-- The finite family of probes of Theorem 8. -/
def probeFamily (l1 l2 : List KAtom) : List CodeState :=
  let M := famM l1 l2
  let κ := famM l1 l2 + famP l1 l2
  let N := famN l1 l2
  (filtersOf (List.range N)).flatMap fun Q =>
    (rowChoices N (List.range M ++ [κ])).flatMap fun R =>
      (filtersOf (List.range M)).map fun U => ⟨Q, R, U ++ [κ]⟩

/-- The decision procedure: every well-formed probe is agreed on. -/
def kernelEquivB (m1 m2 : Command) : Bool :=
  (probeFamily (kAtoms m1) (kAtoms m2)).all fun S =>
    !wellFormedBool S || decide (KAgree (kAtoms m1) (kAtoms m2) S)

/-! ## The canonical member of a reduced state -/

theorem rowById_some {v : CodeState} {i : Nat} {row : Row} (h : rowById v i = some row) :
    row ∈ v.rows ∧ row.id = i := by
  have h' : v.rows.find? (fun row => decide (row.id = i)) = some row := h
  have h2 : decide (row.id = i) = true := List.find?_some (p := fun r : Row => decide (r.id = i)) h'
  exact ⟨List.mem_of_find?_eq_some h', of_decide_eq_true h2⟩

theorem filterMap_rowById_mem {v : CodeState} {N : Nat}
    (hrow : ∀ row ∈ v.rows, row.support ∈ subl (List.range N)) :
    ∀ ids : List Nat, ids.filterMap (rowById v) ∈ rowChoices N ids
  | [] => List.mem_singleton_self _
  | i :: is => by
      refine List.mem_flatMap.mpr ⟨rowById v i, ?_, List.mem_map.mpr
        ⟨is.filterMap (rowById v), filterMap_rowById_mem hrow is, ?_⟩⟩
      · cases h : rowById v i with
        | none => exact List.mem_cons_self
        | some row =>
          obtain ⟨hmem, hid⟩ := rowById_some h
          refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨row.sector, ?_, List.mem_map.mpr
            ⟨row.support, hrow row hmem, ?_⟩⟩)
          · cases row.sector
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
          · rw [← hid]
      · rw [List.filterMap_cons]
        cases rowById v i <;> rfl

theorem mem_filterMap_rowById {v : CodeState} (hnd : (v.rows.map Row.id).Nodup) {ids : List Nat}
    (hids : ∀ row ∈ v.rows, row.id ∈ ids) (row : Row) :
    row ∈ ids.filterMap (rowById v) ↔ row ∈ v.rows := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, _, h⟩
    exact (rowById_some h).1
  · intro h
    exact ⟨row.id, hids row h, rowById_of_mem v hnd row h⟩

theorem nodup_ids_filterMap_rowById (v : CodeState) :
    ∀ {ids : List Nat}, ids.Nodup → ((ids.filterMap (rowById v)).map Row.id).Nodup
  | [], _ => List.nodup_nil
  | i :: is, h => by
      have h' := List.nodup_cons.mp h
      rw [List.filterMap_cons]
      cases hr : rowById v i with
      | none => exact nodup_ids_filterMap_rowById v h'.2
      | some row =>
        rw [List.map_cons]
        refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_ids_filterMap_rowById v h'.2⟩
        obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
        obtain ⟨j, hj, hjx⟩ := List.mem_filterMap.mp hx
        have hji : j = i := (rowById_some hjx).2.symm.trans (he.trans (rowById_some hr).2)
        exact h'.1 (hji ▸ hj)

/-- Well-formedness transfers along `≡` to a state with a duplicate-free
    namespace and duplicate-free identifiers. -/
theorem wf_of_equiv_nodup {v S : CodeState} (hv : EncodingWellFormed v) (he : S ≡ v)
    (hQ : S.Q.Nodup) (hids : (S.rows.map Row.id).Nodup) : EncodingWellFormed S := by
  obtain ⟨_, _, hu, hsupp, hsnd, hsrt, hI1, hI2⟩ := hv
  have hv' : EncodingWellFormed v := ⟨‹_›, ‹_›, hu, hsupp, hsnd, hsrt, hI1, hI2⟩
  have hr : ∀ ρ, ρ ∈ S.rows → ρ ∈ v.rows := fun ρ h => (codeStateEquiv_rows_mem he ρ).mp h
  refine ⟨hQ, hids, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.all_eq_true.mpr (fun x hx => ?_)
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
    exact List.contains_iff_mem.mpr ((codeStateEquiv_used_mem he _).mpr
      (ids_subset_used_of_wf hv' ρ (hr ρ hρ)))
  · refine List.all_eq_true.mpr (fun ρ hρ => List.all_eq_true.mpr (fun q hq => ?_))
    exact List.contains_iff_mem.mpr ((codeStateEquiv_Q_mem he q).mpr (List.contains_iff_mem.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hsupp ρ (hr ρ hρ)) q hq)))
  · exact List.all_eq_true.mpr (fun ρ hρ => List.all_eq_true.mp hsnd ρ (hr ρ hρ))
  · exact List.all_eq_true.mpr (fun ρ hρ => List.all_eq_true.mp hsrt ρ (hr ρ hρ))
  · exact fun a b ha hb => hI1 a b (hr a ha) (hr b hb)
  · refine i2_of_inSpanF hids (fun ρ hρ R hR hspan => ?_)
    obtain ⟨c, hc⟩ := hspan
    refine indepF_of_wf hv' ρ.sector ρ (List.mem_filter.mpr ⟨hr ρ hρ, decide_eq_true rfl⟩) R
      (fun x hx => ?_) ⟨c, fun q hq => hc q ((codeStateEquiv_Q_mem he q).mpr hq)⟩
    obtain ⟨hxS, hxs, hxid⟩ := hR x hx
    exact ⟨List.mem_filter.mpr ⟨hr x hxS, decide_eq_true hxs⟩, hxid⟩

/-- A well-formed state with the shape the reductions produce is `≡`-equal to a
    well-formed member of the probe family. -/
theorem canonical_mem_probeFamily {l1 l2 : List KAtom} {v : CodeState}
    (hv : EncodingWellFormed v) (hQ : ∀ q ∈ v.Q, q < famN l1 l2)
    (hids : ∀ row ∈ v.rows, row.id ∈ List.range (famM l1 l2) ++ [famM l1 l2 + famP l1 l2])
    (U : List Nat) (hU : U ∈ filtersOf (List.range (famM l1 l2)))
    (hused : v.used = U ++ [famM l1 l2 + famP l1 l2]) :
    ∃ S ∈ probeFamily l1 l2, EncodingWellFormed S ∧ (S ≡ v) := by
  let M := famM l1 l2
  let κ := famM l1 l2 + famP l1 l2
  let N := famN l1 l2
  let slots := List.range M ++ [κ]
  have hslots : slots.Nodup := by
    refine nodup_append_of (nodup_range_cf M) (nodup_single κ) (fun x hx hx' => ?_)
    rw [List.mem_singleton.mp hx'] at hx
    exact Nat.not_lt_of_le (Nat.le_add_right M _) (List.mem_range.mp hx)
  let S : CodeState := ⟨(List.range N).filter (fun q => v.Q.contains q),
    slots.filterMap (rowById v), U ++ [κ]⟩
  have hsupp : ∀ row ∈ v.rows, row.support ∈ subl (List.range N) := by
    intro row hrow
    refine mem_subl_of_sorted (lt := (· < ·)) (fun a => Nat.lt_irrefl a)
      (fun _ _ _ h1 h2 => Nat.lt_trans h1 h2) _ _ (pairwise_lt_range_cf N)
      (pairwise_lt_of_sorted_nodup (of_decide_eq_true (List.all_eq_true.mp hv.2.2.2.2.2.1 row hrow))
        (of_decide_eq_true (List.all_eq_true.mp hv.2.2.2.2.1 row hrow))) (fun q hq => ?_)
    exact List.mem_range.mpr (hQ q (List.contains_iff_mem.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hv.2.2.2.1 row hrow) q hq)))
  have heq : S ≡ v := by
    refine codeStateEquiv_of_mem (fun q => ?_) (fun row => ?_) (fun x => ?_)
    · show q ∈ (List.range N).filter _ ↔ q ∈ v.Q
      rw [List.mem_filter, List.mem_range, List.contains_iff_mem]
      exact ⟨fun h => h.2, fun h => ⟨hQ q h, h⟩⟩
    · exact mem_filterMap_rowById hv.2.1 hids row
    · rw [hused]
  refine ⟨S, ?_, wf_of_equiv_nodup hv heq ((nodup_range_cf N).sublist List.filter_sublist)
    (nodup_ids_filterMap_rowById v hslots), heq⟩
  refine List.mem_flatMap.mpr ⟨S.Q, filter_mem_filtersOf _ _, List.mem_flatMap.mpr
    ⟨S.rows, filterMap_rowById_mem hsupp slots, List.mem_map.mpr ⟨U, hU, rfl⟩⟩⟩

/-! ## Theorem 8 -/

theorem pow_two_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · exact Nat.le_trans (ih (Nat.le_of_lt_succ h')) (by rw [Nat.pow_succ]; omega)
    · rw [Nat.le_antisymm h h']; exact Nat.le_refl _

theorem mem_of_head_map {W : List Row} {x : Nat} (h : W.head?.map Row.id = some x) :
    ∃ w ∈ W, w.id = x := by
  cases W with
  | nil => cases h
  | cons w _ =>
    cases h
    exact ⟨w, List.mem_cons_self, rfl⟩

theorem head_map_of_mem {W : List Row} {w : Row} (hW : W.length ≤ 1) (hw : w ∈ W) :
    some w.id = W.head?.map Row.id := by
  match W, hW, hw with
  | [w'], _, h => rw [List.mem_singleton.mp h]; rfl

/-- **Theorem 8, completeness half.** A disagreement on some well-formed input
    is a disagreement on some well-formed probe of the family. -/
theorem disagree_probe {l1 l2 : List KAtom} {s : CodeState} (hs : EncodingWellFormed s)
    (h : ¬ KAgree l1 l2 s) :
    ∃ S ∈ probeFamily l1 l2, EncodingWellFormed S ∧ ¬ KAgree l1 l2 S := by
  let L := litsOf l1 l2
  let M := famM l1 l2
  let P := famP l1 l2
  let QA := famQA l1 l2
  -- Reduction 1
  obtain ⟨W, hW1, hW2, hwf1, hn1⟩ := reduction1 hs h
  let v1 := withBG W (splitState L s)
  -- Reduction 2
  have hq : ∀ q ∈ kQubits l1 ++ kQubits l2, q < QA := fun q hq => mem_lt_bound _ q hq
  obtain ⟨hwf2, hn2, hQ2, hu2, hid2⟩ := reduction2 QA hq hwf1 hn1
  let v2 := compState QA v1
  -- the kept identifier
  let k : Option Nat := W.head?.map Row.id
  have hkW : ∀ x, k = some x → ∃ w ∈ W, w.id = x := fun x hx => mem_of_head_map hx
  have hkL : ∀ x, k = some x → x ∉ L := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := hkW x hx
    exact (hW2 w hw).2
  have hkU : ∀ x, k = some x → x ∈ v2.used := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := hkW x hx
    rw [hu2]
    exact (hW2 w hw).1
  have hrows2 : ∀ ρ ∈ v2.rows, ρ.id ∈ L ∨ k = some ρ.id := by
    intro ρ hρ
    have hm : ρ.id ∈ v1.rows.map Row.id := by
      rw [← hid2]; exact List.mem_map.mpr ⟨ρ, hρ, rfl⟩
    obtain ⟨ρ1, hρ1, he⟩ := List.mem_map.mp hm
    rw [← he]
    rcases List.mem_append.mp hρ1 with h' | h'
    · exact Or.inr (head_map_of_mem hW1 h').symm
    · exact Or.inl (List.contains_iff_mem.mp (List.mem_filter.mp h').2)
  -- Reduction 3
  obtain ⟨hwf3, hn3⟩ := reduction3 hwf2 hn2 hrows2 hkL hkU
  let v3 := redState M P k v2
  -- the shape of the reduced state
  have hlen : v1.rows.length ≤ M + 1 := by
    show (W ++ litRows L s).length ≤ M + 1
    rw [List.length_append, Nat.add_comm]
    refine Nat.add_le_add ?_ hW1
    rw [← List.length_map (f := Row.id), ← List.length_range (n := M)]
    refine length_le_of_nodup_subset' (nodup_range_cf M)
      (nodup_map_filter_id hs.2.1 _) (fun x hx => ?_)
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (mem_lt_bound _ _ (List.contains_iff_mem.mp (List.mem_filter.mp hρ).2))
  have hQ3 : ∀ q ∈ v3.Q, q < famN l1 l2 := fun q hq =>
    Nat.lt_of_lt_of_le (hQ2 q hq) (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (pow_two_le hlen)) _)
  have hids3 : ∀ row ∈ v3.rows, row.id ∈ List.range M ++ [M + P] := by
    intro row hrow
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hrow
    show phi M P v2.used k ρ.id ∈ _
    unfold phi
    rcases hrows2 ρ hρ with h' | h'
    · have hk : k ≠ some ρ.id := fun hk => hkL _ hk h'
      have hlt : ρ.id < M := mem_lt_bound _ _ h'
      rw [if_neg hk, if_pos hlt]
      exact List.mem_append_left _ (List.mem_range.mpr hlt)
    · rw [if_pos h']
      exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨S, hS, hwfS, heS⟩ := canonical_mem_probeFamily (l1 := l1) (l2 := l2) hwf3 hQ3 hids3
    (lowUsed M v2.used) (filter_mem_filtersOf _ _) rfl
  exact ⟨S, hS, hwfS, fun ha => hn3 (kAgree_of_equiv hwfS hwf3 heS ha)⟩

/-- **Theorem 8.** Two kernel commands are observationally equivalent exactly
    when they agree on every well-formed probe of the finite family. -/
theorem cmdEquiv_kernel_iff {m1 m2 : Command} (hk1 : KernelCmd m1) (hk2 : KernelCmd m2) :
    CmdEquiv m1 m2 ↔ kernelEquivB m1 m2 = true := by
  rw [cmdEquiv_iff_kAgree hk1 hk2]
  unfold kernelEquivB
  rw [List.all_eq_true]
  constructor
  · intro h S _
    cases hb : wellFormedBool S with
    | false => rfl
    | true => exact decide_eq_true (h S ((wellFormedBool_iff S).mp hb))
  · intro h s hs
    by_cases ha : KAgree (kAtoms m1) (kAtoms m2) s
    · exact ha
    · obtain ⟨S, hS, hwfS, hnS⟩ := disagree_probe hs ha
      have := h S hS
      rw [(wellFormedBool_iff S).mpr hwfS] at this
      exact absurd (of_decide_eq_true this) hnS

/-- Observational equivalence is decidable on the kernel fragment. -/
def cmdEquivKernelDecidable {m1 m2 : Command} (hk1 : KernelCmd m1) (hk2 : KernelCmd m2) :
    Decidable (CmdEquiv m1 m2) :=
  decidable_of_iff _ (cmdEquiv_kernel_iff hk1 hk2).symm

/-! ## No deletions-then-additions normal form -/

/-- The command that deletes the literals `dels`, then adds the rows `adds`. -/
def delAddCmd (dels : List Nat) (adds : List (Sector × List Nat)) : Command :=
  ofAtoms ((dels.map KAtom.del ++ adds.map (fun p => KAtom.add p.1 p.2)).map KAtom.toCmd)

theorem kRes_adds_length : ∀ (adds : List (Sector × List Nat)) (s : CodeState),
    (kRes s (adds.map (fun p => KAtom.add p.1 p.2))).rows.length = s.rows.length + adds.length ∧
    (kRes s (adds.map (fun p => KAtom.add p.1 p.2))).used.length = s.used.length + adds.length
  | [], _ => ⟨rfl, rfl⟩
  | p :: adds, s => by
      obtain ⟨h1, h2⟩ := kRes_adds_length adds (addState s p.1 p.2)
      refine ⟨?_, ?_⟩
      · show (kRes (addState s p.1 p.2) _).rows.length = _
        rw [h1]
        show (s.rows ++ _).length + adds.length = _
        rw [List.length_append, List.length_cons]
        show s.rows.length + 1 + adds.length = s.rows.length + (adds.length + 1)
        omega
      · show (kRes (addState s p.1 p.2) _).used.length = _
        rw [h2]
        show (s.used ++ _).length + adds.length = _
        rw [List.length_append, List.length_cons]
        show s.used.length + 1 + adds.length = s.used.length + (adds.length + 1)
        omega

/-- The add-then-delete command of §4.9 is observationally equivalent to no
    command that deletes first and adds afterwards: on the empty state over one
    qubit it retires an identifier and displays no row, while such a command
    either fails, changes nothing, or displays a row. -/
theorem not_cmdEquiv_addDelete_delAdd (dels : List Nat) (adds : List (Sector × List Nat)) :
    ¬ CmdEquiv (Command.seq (Command.addStab Sector.X [0]) (Command.delete 0))
      (delAddCmd dels adds) := by
  intro h
  let s0 : CodeState := ⟨[0], [], []⟩
  have hwf : EncodingWellFormed s0 := equivProbeOne_wf
  have hk : KernelCmd (Command.seq (Command.addStab Sector.X [0]) (Command.delete 0)) :=
    KernelCmd.seq (KernelCmd.addStab _ _) (KernelCmd.delete _)
  have hm : KRunOK s0 [KAtom.add Sector.X [0], KAtom.del 0] := by decide
  have e0 := (eval_kAtoms_iff hk hwf _).mpr ⟨hm, rfl⟩
  let l := dels.map KAtom.del ++ adds.map (fun p => KAtom.add p.1 p.2)
  obtain ⟨t, ht⟩ := (h s0 hwf).1.mp ⟨_, e0⟩
  obtain ⟨hrun, rfl⟩ := (eval_ofAtoms_kRes l s0 hwf t).mp ht
  have he := (h s0 hwf).2 _ _ e0 ht
  cases dels with
  | cons r _ =>
    obtain ⟨⟨row, hrow, _⟩, _⟩ := hrun
    exact nomatch hrow
  | nil =>
    obtain ⟨h1, h2⟩ := kRes_adds_length adds s0
    have hu : (0 : Nat) ∈ (kRes s0 l).used :=
      (codeStateEquiv_used_mem he 0).mp (List.mem_singleton_self 0)
    cases adds with
    | nil =>
      have : (kRes s0 l).used.length = 0 := h2
      rw [List.length_eq_zero_iff.mp this] at hu
      exact nomatch hu
    | cons p ps =>
      have hpos : 0 < (kRes s0 l).rows.length := by
        have h1' : (kRes s0 l).rows.length = 0 + (ps.length + 1) := h1
        rw [h1']
        exact Nat.succ_pos _
      obtain ⟨row, hrow⟩ : ∃ row, row ∈ (kRes s0 l).rows := by
        cases hr : (kRes s0 l).rows with
        | nil => rw [hr] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
        | cons row _ => exact ⟨row, List.mem_cons_self⟩
      have := (codeStateEquiv_rows_mem he row).mpr hrow
      exact nomatch this

end CodeCalculus
