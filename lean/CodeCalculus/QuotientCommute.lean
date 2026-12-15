import CodeCalculus.ConstructorAssembly

/-!
# `A-QUOTIENT`: the projected rows commute (§4.58 Lemma B)

`spec/OPERATIONAL_SEMANTICS.md` §4.58 Lemma B: for a
well-formed parent, a typed finite permutation group acting freely, and
`G`-invariant row spaces, every projected `X`-row meets every projected
`Z`-row evenly. `quotient_commute` derives this commutation from the other
premises of `EvalExpr.quotient`, and `wf_quotientState` is output
well-formedness with no commutation hypothesis. By the maintainer decision of
2026-12-11 (§4.86) the rule no longer carries the commutation as a premise,
so `evalExpr_quotient_wf`, the well-formedness of every evaluation, is
proved here through `wf_quotientState`.

## The count (all modulo 2)

Write `idx` for `quotientIndex`, `A_i` and `B_i` for the qubits of an
`X`-row `a` and a `Z`-row `b` in class `i`, and `O(p) = {g·p : g ∈ G}`.

1. The overlap of the projections is `#{i : |A_i|, |B_i| odd}`, which is
   `Σ_i |A_i|·[|B_i| odd] = Σ_{p ∈ a} [|B_{idx p}| odd] ≡ Σ_{p∈a} |B_{idx p}|`
   (`sum_group`).
2. `idx p = idx q` exactly when `q ∈ O(p)` (`index_eq_iff`): the orbit lists
   of a point and of its image have the same length by freeness and one
   contains the other by closure, so they have the same members
   (`subset_of_nodup_length`), hence the same least element.
3. `|B_{idx p}| = |O(p) ∩ b| = #{g : g·p ∈ b}` by freeness, and swapping the
   double count gives `Σ_g #{p ∈ a : g·p ∈ b} = Σ_g |g(a) ∩ b|`
   (`sum_swap`).
4. Each `g(a)` lies in the `X` span by invariance, so `|g(a) ∩ b|` is even
   by I1 extended to the span (`dotPar_even_of_inSpanRows`).

No `sorry`; the module adds no dependency on `Classical.choice`.
-/

namespace CodeCalculus

namespace QuotientCommute

theorem length_filter_beq_le_one' : ∀ (j : Nat) {l : List Nat}, l.Nodup →
    (l.filter (fun i => i == j)).length ≤ 1
  | _, [], _ => Nat.zero_le _
  | j, x :: xs, hnd => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    cases hxj : x == j with
    | true =>
      have hxj' : x = j := eq_of_beq hxj
      subst hxj'
      have h0 : xs.filter (fun i => i == x) = [] :=
        filter_eq_nil_of_forall_not (fun y hy hyx => hx (by rw [← eq_of_beq hyx]; exact hy))
      rw [List.filter_cons_of_pos (p := fun i => i == x) hxj, List.length_cons, h0,
        List.length_nil]
      exact Nat.le_refl _
    | false =>
      rw [List.filter_cons_of_neg (p := fun i => i == j) (by rw [hxj]; exact Bool.false_ne_true)]
      exact length_filter_beq_le_one' j hxs

/-! ## Sums over lists -/

theorem sum_cons' (x : Nat) (xs : List Nat) : (x :: xs).sum = x + xs.sum := rfl

theorem len_filter_eq_sum {α : Type} (p : α → Bool) :
    ∀ L : List α, (L.filter p).length = (L.map (fun x => if p x then 1 else 0)).sum
  | [] => rfl
  | x :: xs => by
    rw [List.map_cons, sum_cons', ← len_filter_eq_sum p xs]
    cases h : p x with
    | true => rw [List.filter_cons_of_pos h, List.length_cons]; simp only [ite_true]; omega
    | false =>
      rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true)]
      simp only [Bool.false_eq_true, ite_false]; omega

theorem sum_map_add {α : Type} (f g : α → Nat) :
    ∀ L : List α, (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum
  | [] => rfl
  | x :: xs => by
    rw [List.map_cons, List.map_cons, List.map_cons, sum_cons', sum_cons', sum_cons',
      sum_map_add f g xs]
    omega

theorem sum_map_mul_const {α : Type} (f : α → Nat) (c : Nat) :
    ∀ L : List α, (L.map f).sum * c = (L.map (fun x => f x * c)).sum
  | [] => by show 0 * c = 0; exact Nat.zero_mul c
  | x :: xs => by
    rw [List.map_cons, List.map_cons, sum_cons', sum_cons', Nat.add_mul, sum_map_mul_const f c xs]

theorem sum_congr {α : Type} {f g : α → Nat} :
    ∀ {L : List α}, (∀ x ∈ L, f x = g x) → (L.map f).sum = (L.map g).sum
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, List.map_cons, sum_cons', sum_cons', h x (List.mem_cons_self ..),
      sum_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sum_zero {α : Type} : ∀ (L : List α), (L.map (fun _ => 0)).sum = 0
  | [] => rfl
  | _ :: xs => by rw [List.map_cons, sum_cons', sum_zero xs]

/-- Swapping a double sum. -/
theorem sum_swap {α β : Type} (F : α → β → Nat) :
    ∀ (L : List α) (M : List β),
      (L.map (fun x => (M.map (F x)).sum)).sum = (M.map (fun y => (L.map (fun x => F x y)).sum)).sum
  | [], M => by
    show 0 = _
    rw [show (M.map (fun y => (([] : List α).map (fun x => F x y)).sum)) = M.map (fun _ => 0) from rfl,
      sum_zero]
  | x :: xs, M => by
    rw [List.map_cons, sum_cons', sum_swap F xs M]
    rw [show (M.map (fun y => ((x :: xs).map (fun x => F x y)).sum)) =
        M.map (fun y => F x y + (xs.map (fun x => F x y)).sum) from rfl, sum_map_add]

/-- Termwise congruence modulo 2 is congruence of the sums. -/
theorem sum_mod_two_congr {α : Type} {f g : α → Nat} :
    ∀ {L : List α}, (∀ x ∈ L, f x % 2 = g x % 2) → (L.map f).sum % 2 = (L.map g).sum % 2
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, List.map_cons, sum_cons', sum_cons', Nat.add_mod, h x (List.mem_cons_self ..),
      sum_mod_two_congr (fun y hy => h y (List.mem_cons_of_mem _ hy)), ← Nat.add_mod]

theorem sum_even {α : Type} {f : α → Nat} {L : List α} (h : ∀ x ∈ L, f x % 2 = 0) :
    (L.map f).sum % 2 = 0 := by
  rw [sum_mod_two_congr (g := fun _ => 0) (fun x hx => by rw [h x hx]), sum_zero]

/-- An indicator summed over a duplicate-free list that contains its point. -/
theorem sum_ite_beq (f : Nat → Nat) (k : Nat) :
    ∀ {M : List Nat}, M.Nodup → k ∈ M → (M.map (fun i => if k == i then f i else 0)).sum = f k
  | [], _, h => absurd h List.not_mem_nil
  | i :: M, hnd, hk => by
    obtain ⟨hi, hM⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, sum_cons']
    cases hki : k == i with
    | true =>
      have hki' : k = i := eq_of_beq hki
      subst hki'
      rw [sum_congr (g := fun _ => 0) (fun j hj => by
        have : (k == j) = false := by
          cases hkj : k == j with
          | false => rfl
          | true => exact absurd (eq_of_beq hkj ▸ hj) hi
        rw [this]; rfl), sum_zero]
      simp only [ite_true]; rfl
    | false =>
      have hkM : k ∈ M := by
        rcases List.mem_cons.mp hk with h | h
        · rw [h] at hki; exact Bool.noConfusion ((Nat.beq_refl i).symm.trans hki)
        · exact h
      rw [sum_ite_beq f k hM hkM]
      simp only [Bool.false_eq_true, ite_false]; omega

/-- **Grouping.** Summing `f ∘ key` over `L` is summing, over the keys, the
    size of each fibre times `f`. -/
theorem sum_group (key : Nat → Nat) (f : Nat → Nat) {M : List Nat} (hM : M.Nodup)
    (L : List Nat) (hL : ∀ p ∈ L, key p ∈ M) :
    (M.map (fun i => (L.filter (fun p => key p == i)).length * f i)).sum =
      (L.map (fun p => f (key p))).sum := by
  rw [sum_congr (g := fun i => (L.map (fun p => if key p == i then f i else 0)).sum)
    (fun i _ => by
      rw [len_filter_eq_sum, sum_map_mul_const]
      apply sum_congr
      intro p _
      cases key p == i <;> simp)]
  rw [← sum_swap (fun p i => if key p == i then f i else 0) L M]
  exact sum_congr (fun p hp => sum_ite_beq f (key p) hM (hL p hp))

/-! ## Duplicate-free lists -/

theorem mem_filter_ne {a x : Nat} {l : List Nat} :
    x ∈ l.filter (fun y => y ≠ a) ↔ x ∈ l ∧ x ≠ a := by
  rw [List.mem_filter, decide_eq_true_iff]

/-- **Pigeonhole.** A duplicate-free list contained in a list that is no
    longer contains all of it. -/
theorem subset_of_nodup_length :
    ∀ {L1 L2 : List Nat}, L1.Nodup → L2.Nodup → (∀ x ∈ L1, x ∈ L2) →
      L2.length ≤ L1.length → ∀ y ∈ L2, y ∈ L1
  | [], L2, _, _, _, hlen, y, hy => by
    cases L2 with
    | nil => exact absurd hy List.not_mem_nil
    | cons _ _ => simp at hlen
  | x :: xs, L2, hnd1, hnd2, hsub, hlen, y, hy => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd1
    have hxL2 : x ∈ L2 := hsub x (List.mem_cons_self ..)
    have hlen' := length_filter_ne_of_nodup_mem hnd2 hxL2
    cases hyx : decide (y = x) with
    | true => rw [of_decide_eq_true hyx]; exact List.mem_cons_self ..
    | false =>
      have hyx' : y ≠ x := of_decide_eq_false hyx
      apply List.mem_cons_of_mem
      refine subset_of_nodup_length (L1 := xs) (L2 := L2.filter (fun z => z ≠ x)) hxs
        (List.Nodup.sublist List.filter_sublist hnd2) (fun z hz => ?_) ?_ y
        (mem_filter_ne.mpr ⟨hy, hyx'⟩)
      · exact mem_filter_ne.mpr ⟨hsub z (List.mem_cons_of_mem _ hz),
          fun he => hx (he ▸ hz)⟩
      · rw [List.length_cons] at hlen
        omega

/-- The two ways of counting the common entries of duplicate-free lists
    agree. -/
theorem len_filter_contains_symm :
    ∀ {L M : List Nat}, L.Nodup → M.Nodup →
      (L.filter (fun x => M.contains x)).length = (M.filter (fun y => L.contains y)).length
  | [], M, _, _ => by
    rw [filter_eq_nil_of_forall_not (l := M) (fun y _ h => by simp at h)]
    rfl
  | x :: xs, M, hnd, hM => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    have ih := len_filter_contains_symm hxs hM
    -- split `M` along `x`
    have hsplit : (M.filter (fun y => (x :: xs).contains y)).length =
        (M.filter (fun y => y == x)).length + (M.filter (fun y => xs.contains y)).length := by
      rw [len_filter_eq_sum, len_filter_eq_sum, len_filter_eq_sum, ← sum_map_add]
      apply sum_congr
      intro y _
      cases hyx : y == x with
      | true =>
        have hxs' : xs.contains y = false := by
          rw [eq_of_beq hyx]
          cases h : xs.contains x with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp h) hx
        rw [List.contains_cons, hyx, hxs', Bool.true_or]
        rfl
      | false =>
        rw [List.contains_cons, hyx, Bool.false_or]
        simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
    rw [hsplit, ← ih]
    have hone : (M.filter (fun y => y == x)).length = if M.contains x then 1 else 0 := by
      cases hmx : M.contains x with
      | false =>
        rw [filter_eq_nil_of_forall_not (fun y hy hyx => by
          rw [eq_of_beq hyx] at hy; rw [List.contains_iff_mem.mpr hy] at hmx
          exact Bool.noConfusion hmx)]
        rfl
      | true =>
        have hle := QuotientCommute.length_filter_beq_le_one' x hM
        have hpos : 0 < (M.filter (fun y => y == x)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨List.contains_iff_mem.mp hmx, Nat.beq_refl x⟩)
        simp only [ite_true]; omega
    rw [hone]
    cases hmx : M.contains x with
    | true =>
      rw [List.filter_cons_of_pos (p := fun y => M.contains y) hmx, List.length_cons]
      simp only [ite_true]; omega
    | false =>
      rw [List.filter_cons_of_neg (p := fun y => M.contains y) (by rw [hmx]; exact Bool.false_ne_true)]
      simp only [Bool.false_eq_true, ite_false]; omega

/-! ## The group and its orbits -/

/-- The orbit list of `q`: its images under the listed group elements. -/
def orbit (perms : List (List (Nat × Nat))) (q : Nat) : List Nat :=
  perms.map (fun g => quotientApply g q)

/-- What the typing and freeness premises give, read as propositions. -/
structure QCtx (s : CodeState) (perms : List (List (Nat × Nat))) : Prop where
  perm : ∀ g ∈ perms, relabel_ok s g
  image : ∀ g ∈ perms, ∀ x ∈ s.Q, quotientApply g x ∈ s.Q
  ident : ∃ e ∈ perms, ∀ x ∈ s.Q, quotientApply e x = x
  comp : ∀ g ∈ perms, ∀ h ∈ perms, ∃ k ∈ perms, ∀ x ∈ s.Q,
    quotientApply k x = quotientApply g (quotientApply h x)
  free : ∀ x ∈ s.Q, (orbit perms x).Nodup

theorem qctx_of {s : CodeState} {perms : List (List (Nat × Nat))}
    (hty : quotientTyped s perms = true) (hfree : quotientFree s perms = true) :
    QCtx s perms := by
  unfold quotientTyped at hty
  simp only [Bool.and_eq_true] at hty
  obtain ⟨⟨⟨⟨_, hperm⟩, _⟩, hid⟩, hcl⟩ := hty
  have hok : ∀ g ∈ perms, relabel_ok s g ∧ ∀ x ∈ s.Q, quotientApply g x ∈ s.Q := by
    intro g hg
    have h := (List.all_eq_true.mp hperm) g hg
    unfold permOfQBool qubitMapTyped at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hall, hfst⟩, hdom⟩, hsnd⟩ := h
    have hfst' := of_decide_eq_true hfst
    refine ⟨⟨hfst', of_decide_eq_true hsnd, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩, ?_⟩
    · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hq
      have := (List.all_eq_true.mp hall) pr hpr
      simp only [Bool.and_eq_true] at this
      exact List.contains_iff_mem.mp this.1
    · exact List.contains_iff_mem.mp ((List.all_eq_true.mp hdom) q hq)
    · intro x hx
      have hxf := List.contains_iff_mem.mp ((List.all_eq_true.mp hdom) x hx)
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hxf
      have hval : quotientApply g pr.1 = pr.2 := relabelLabel_of_mem hfst' hpr
      rw [hval]
      have := (List.all_eq_true.mp hall) pr hpr
      simp only [Bool.and_eq_true] at this
      exact List.contains_iff_mem.mp this.2
  refine ⟨fun g hg => (hok g hg).1, fun g hg => (hok g hg).2, ?_, ?_, ?_⟩
  · obtain ⟨e, he, hall⟩ := List.any_eq_true.mp hid
    exact ⟨e, he, fun x hx => eq_of_beq ((List.all_eq_true.mp hall) x hx)⟩
  · intro g hg h hh
    have := (List.all_eq_true.mp ((List.all_eq_true.mp hcl) g hg)) h hh
    obtain ⟨k, hk, hall⟩ := List.any_eq_true.mp this
    exact ⟨k, hk, fun x hx => eq_of_beq ((List.all_eq_true.mp hall) x hx)⟩
  · intro x hx
    exact of_decide_eq_true ((List.all_eq_true.mp hfree) x hx)

namespace QCtx

variable {s : CodeState} {perms : List (List (Nat × Nat))}

theorem length_orbit (q : Nat) : (orbit perms q).length = perms.length := List.length_map ..

theorem mem_orbit_self (C : QCtx s perms) {x : Nat} (hx : x ∈ s.Q) : x ∈ orbit perms x := by
  obtain ⟨e, he, hid⟩ := C.ident
  exact List.mem_map.mpr ⟨e, he, hid x hx⟩

theorem orbit_sub_Q (C : QCtx s perms) {x : Nat} (hx : x ∈ s.Q) :
    ∀ y ∈ orbit perms x, y ∈ s.Q := by
  intro y hy
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
  exact C.image g hg x hx

theorem orbit_image_sub (C : QCtx s perms) {h : List (Nat × Nat)} (hh : h ∈ perms)
    {x : Nat} (hx : x ∈ s.Q) : ∀ y ∈ orbit perms (quotientApply h x), y ∈ orbit perms x := by
  intro y hy
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
  obtain ⟨k, hk, hkx⟩ := C.comp g hg h hh
  exact List.mem_map.mpr ⟨k, hk, hkx x hx⟩

/-- A point and its image under a group element have orbits with the same
    members. -/
theorem orbit_image_iff (C : QCtx s perms) {h : List (Nat × Nat)} (hh : h ∈ perms)
    {x : Nat} (hx : x ∈ s.Q) (y : Nat) :
    y ∈ orbit perms (quotientApply h x) ↔ y ∈ orbit perms x :=
  ⟨C.orbit_image_sub hh hx y, fun hy =>
    subset_of_nodup_length (C.free _ (C.image h hh x hx)) (C.free x hx) (C.orbit_image_sub hh hx)
      (by rw [length_orbit, length_orbit]; exact Nat.le_refl _) y hy⟩

/-- A point of an orbit has an orbit with the same members. -/
theorem orbit_mem_iff (C : QCtx s perms) {x y : Nat} (hx : x ∈ s.Q) (hy : y ∈ orbit perms x)
    (z : Nat) : z ∈ orbit perms y ↔ z ∈ orbit perms x := by
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hy
  exact C.orbit_image_iff hh hx z

end QCtx

/-! ### Least elements -/

theorem foldl_min_le_init : ∀ (L : List Nat) (a : Nat), L.foldl min a ≤ a
  | [], _ => Nat.le_refl _
  | x :: xs, a => Nat.le_trans (foldl_min_le_init xs (min a x)) (Nat.min_le_left a x)

theorem foldl_min_le : ∀ (L : List Nat) (a : Nat), ∀ y ∈ L, L.foldl min a ≤ y
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: xs, a, y, hy => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_trans (foldl_min_le_init xs (min a y)) (Nat.min_le_right a y)
    · exact foldl_min_le xs (min a x) y hy

theorem foldl_min_mem : ∀ (L : List Nat) (a : Nat), L.foldl min a = a ∨ L.foldl min a ∈ L
  | [], _ => Or.inl rfl
  | x :: xs, a => by
    rw [List.foldl_cons]
    rcases foldl_min_mem xs (min a x) with h | h
    · rw [h]
      cases Nat.le_total a x with
      | inl hax => left; exact Nat.min_eq_left hax
      | inr hxa => right; rw [Nat.min_eq_right hxa]; exact List.mem_cons_self ..
    · right; exact List.mem_cons_of_mem _ h

namespace QCtx

variable {s : CodeState} {perms : List (List (Nat × Nat))}

theorem orbitMin_eq (q : Nat) : quotientOrbitMin perms q = (orbit perms q).foldl min q := rfl

theorem orbitMin_mem (C : QCtx s perms) {x : Nat} (hx : x ∈ s.Q) :
    quotientOrbitMin perms x ∈ orbit perms x := by
  rw [orbitMin_eq]
  rcases foldl_min_mem (orbit perms x) x with h | h
  · rw [h]; exact C.mem_orbit_self hx
  · exact h

theorem orbitMin_le {x y : Nat} (hy : y ∈ orbit perms x) : quotientOrbitMin perms x ≤ y :=
  foldl_min_le _ _ y hy

theorem orbitMin_eq_of_mem (C : QCtx s perms) {x y : Nat} (hx : x ∈ s.Q)
    (hy : y ∈ orbit perms x) : quotientOrbitMin perms y = quotientOrbitMin perms x := by
  have hyQ := C.orbit_sub_Q hx y hy
  apply Nat.le_antisymm
  · exact orbitMin_le ((C.orbit_mem_iff hx hy _).mpr (C.orbitMin_mem hx))
  · exact orbitMin_le ((C.orbit_mem_iff hx hy _).mp (C.orbitMin_mem hyQ))

theorem mem_of_orbitMin_eq (C : QCtx s perms) {x y : Nat} (hx : x ∈ s.Q) (hy : y ∈ s.Q)
    (h : quotientOrbitMin perms x = quotientOrbitMin perms y) : y ∈ orbit perms x := by
  have hm1 := C.orbitMin_mem hx
  have hm2 := C.orbitMin_mem hy
  rw [h] at hm1
  -- `m` lies in both orbits, so both orbits have the members of the orbit of `m`
  have e1 := C.orbit_mem_iff hx hm1
  have e2 := C.orbit_mem_iff hy hm2
  exact (e1 y).mp ((e2 y).mpr (C.mem_orbit_self hy))

end QCtx

/-! ### Classes and indices -/

theorem le_foldl_max_init : ∀ (L : List Nat) (a : Nat), a ≤ L.foldl max a
  | [], _ => Nat.le_refl _
  | x :: xs, a => Nat.le_trans (Nat.le_max_left a x) (le_foldl_max_init xs (max a x))

theorem le_foldl_max : ∀ (L : List Nat) (a : Nat), ∀ y ∈ L, y ≤ L.foldl max a
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: xs, a, y, hy => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_trans (Nat.le_max_right a y) (le_foldl_max_init xs (max a y))
    · exact le_foldl_max xs (max a x) y hy

theorem findIdx?_beq_of_mem : ∀ {C : List Nat} {v : Nat}, v ∈ C →
    ∃ i, C.findIdx? (· == v) = some i ∧ C[i]? = some v
  | [], _, h => absurd h List.not_mem_nil
  | c :: C, v, h => by
    rw [List.findIdx?_cons]
    cases hcv : c == v with
    | true =>
      refine ⟨0, rfl, ?_⟩
      rw [eq_of_beq hcv]; rfl
    | false =>
      have hvC : v ∈ C := by
        rcases List.mem_cons.mp h with h | h
        · rw [h] at hcv; exact absurd ((Nat.beq_refl _).symm.trans hcv) Bool.noConfusion
        · exact h
      obtain ⟨i, hi, hCi⟩ := findIdx?_beq_of_mem hvC
      refine ⟨i + 1, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ite_false, hi, Option.map_some]
      · exact hCi

namespace QCtx

variable {s : CodeState} {perms : List (List (Nat × Nat))}

theorem classes_nodup : (quotientClasses s perms).Nodup :=
  List.Nodup.sublist List.filter_sublist (nodup_range_cf _)

theorem orbitMin_mem_classes (C : QCtx s perms) {x : Nat} (hx : x ∈ s.Q) :
    quotientOrbitMin perms x ∈ quotientClasses s perms := by
  have hm := C.orbitMin_mem hx
  have hmQ := C.orbit_sub_Q hx _ hm
  unfold quotientClasses
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.lt_succ_of_le (le_foldl_max _ _ _ hmQ)), ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨List.contains_iff_mem.mpr hmQ, ?_⟩
  rw [C.orbitMin_eq_of_mem hx hm]
  exact Nat.beq_refl _

/-- The index of a qubit names the position of its orbit's least element. -/
theorem index_spec (C : QCtx s perms) {x : Nat} (hx : x ∈ s.Q) :
    (quotientClasses s perms)[quotientIndex s perms x]? = some (quotientOrbitMin perms x) := by
  obtain ⟨i, hi, hCi⟩ := findIdx?_beq_of_mem (C.orbitMin_mem_classes hx)
  unfold quotientIndex
  rw [hi]
  exact hCi

theorem index_lt (C : QCtx s perms) {x : Nat} (hx : x ∈ s.Q) :
    quotientIndex s perms x < (quotientClasses s perms).length := by
  have h := C.index_spec hx
  rw [List.getElem?_eq_some_iff] at h
  exact h.1

/-- **Same index, same orbit.** -/
theorem index_eq_iff (C : QCtx s perms) {x y : Nat} (hx : x ∈ s.Q) (hy : y ∈ s.Q) :
    quotientIndex s perms y = quotientIndex s perms x ↔ y ∈ orbit perms x := by
  constructor
  · intro h
    have h1 := C.index_spec hx
    have h2 := C.index_spec hy
    rw [h, h1] at h2
    exact C.mem_of_orbitMin_eq hx hy (Option.some.inj h2)
  · intro h
    unfold quotientIndex
    rw [C.orbitMin_eq_of_mem hx h]

end QCtx

/-! ## Invariance and I1 -/

theorem nodup_map_inj {f : Nat → Nat} : ∀ {l : List Nat}, l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_map_inj hxs
      (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp h
    exact hx (hinj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) hyx ▸ hy)

theorem sector_eq_of_beq {a b : Sector} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **Invariance with I1.** The image of a row under a group element lies in
    the span of that row's sector, so it meets every opposite-sector row
    evenly. -/
theorem image_overlap_even {s : CodeState} {perms : List (List (Nat × Nat))}
    (hwf : EncodingWellFormed s) (C : QCtx s perms) (hinv : quotientInvariant s perms = true)
    {a b : Row} (ha : a ∈ s.rows) (hb : b ∈ s.rows) (hab : b.sector = oppositeSector a.sector)
    {g : List (Nat × Nat)} (hg : g ∈ perms) :
    (a.support.filter (fun p => b.support.contains (quotientApply g p))).length % 2 = 0 := by
  have hsub : ∀ x ∈ a.support, x ∈ s.Q := supports_subset_of_wf hwf a ha
  have hnd : (a.support.map (quotientApply g)).Nodup :=
    nodup_map_inj (support_nodup_of_wf hwf ha) (fun x hx y hy hxy =>
      relabelLabel_inj (C.perm g hg) (hsub x hx) (hsub y hy) hxy)
  have hsub' : ∀ x ∈ (permRow g a).support, x ∈ s.Q := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact C.image g hg y (hsub y hy)
  have hlen : (a.support.filter (fun p => b.support.contains (quotientApply g p))).length =
      supportIntersectionSize (permRow g a).support b.support := by
    rw [supportIntersectionSize_eq_length_filter]
    show _ = ((a.support.map (quotientApply g)).filter (fun q => b.support.contains q)).length
    rw [List.filter_map, List.length_map]
    rfl
  rw [hlen, supportIntersectionSize_eq_dotPar_rowVector s.Q (permRow g a) b hwf.1 hnd hsub',
    dotPar_comm]
  have hspan := (exact_inSpanRowsBool_iff _ _ _).mp
    ((List.all_eq_true.mp ((List.all_eq_true.mp hinv) g hg)) a ha)
  apply dotPar_even_of_inSpanRows s.Q _ _ _ hspan
  intro r hr
  obtain ⟨hr_rows, hrs⟩ := List.mem_filter.mp hr
  apply dotPar_rowVector_even_of_wf hwf hb hr_rows
  rw [sector_eq_of_beq hrs, hab, oppositeSector_involutive]

/-! ## Lemma B -/

theorem ind_mod_two (n : Nat) : (if n % 2 == 1 then 1 else 0) = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> rfl

/-- The projections of an `X`-row and a `Z`-row meet evenly. -/
theorem projected_overlap_even {s : CodeState} {perms : List (List (Nat × Nat))}
    (hwf : EncodingWellFormed s) (C : QCtx s perms) (hinv : quotientInvariant s perms = true)
    {a b : Row} (ha : a ∈ s.rows) (hb : b ∈ s.rows) (hab : b.sector = oppositeSector a.sector) :
    let m := (quotientClasses s perms).length
    let idx := quotientIndex s perms
    supportIntersectionSize
      (supportOfVector m ((List.range m).map
        (fun i => (a.support.filter (fun q => idx q == i)).length % 2 == 1)))
      (supportOfVector m ((List.range m).map
        (fun i => (b.support.filter (fun q => idx q == i)).length % 2 == 1))) % 2 = 0 := by
  intro m idx
  let A : Nat → Nat := fun i => (a.support.filter (fun q => idx q == i)).length
  let B : Nat → Nat := fun i => (b.support.filter (fun q => idx q == i)).length
  have hsubA : ∀ x ∈ a.support, x ∈ s.Q := supports_subset_of_wf hwf a ha
  have hsubB : ∀ x ∈ b.support, x ∈ s.Q := supports_subset_of_wf hwf b hb
  rw [overlap_supportOfVector m _ _ (by rw [List.length_map, List.length_range])
      (by rw [List.length_map, List.length_range]),
    dotPar_map_map, len_filter_eq_sum]
  -- `[odd A_i ∧ odd B_i] ≡ A_i [odd B_i]`
  rw [sum_mod_two_congr (L := List.range m)
    (g := fun i => A i * (if B i % 2 == 1 then 1 else 0)) (fun i _ => by
      show (if (A i % 2 == 1 && B i % 2 == 1) then 1 else 0) % 2 = _
      cases hB : B i % 2 == 1
      · simp only [Bool.and_false, Bool.false_eq_true, ite_false, Nat.mul_zero]
      · rw [Bool.and_true, ind_mod_two, ite_eq_left rfl, Nat.mul_one, Nat.mod_mod])]
  -- group the qubits of `a` by class
  rw [sum_group idx (fun i => if B i % 2 == 1 then 1 else 0) (nodup_range_cf m) a.support
    (fun p hp => List.mem_range.mpr (C.index_lt (hsubA p hp)))]
  rw [sum_mod_two_congr (g := fun p => B (idx p)) (fun p _ => by
    show (if B (idx p) % 2 == 1 then 1 else 0) % 2 = _
    rw [ind_mod_two, Nat.mod_mod])]
  -- `B_{idx p} = #{g : g p ∈ b}`
  rw [sum_congr (g := fun p => (perms.filter
      (fun g => b.support.contains (quotientApply g p))).length) (fun p hp => by
    have hpQ := hsubA p hp
    show (b.support.filter (fun q => idx q == idx p)).length = _
    rw [List.filter_congr (q := fun q => (orbit perms p).contains q) (fun q hq => by
        apply Bool.eq_iff_iff.mpr
        rw [List.contains_iff_mem, ← C.index_eq_iff hpQ (hsubB q hq)]
        exact ⟨eq_of_beq, fun h => by
          show (quotientIndex s perms q == quotientIndex s perms p) = true
          rw [h]; exact Nat.beq_refl _⟩),
      len_filter_contains_symm (support_nodup_of_wf hwf hb) (C.free p hpQ)]
    unfold orbit
    rw [List.filter_map, List.length_map]
    rfl)]
  -- swap the double count
  rw [sum_congr (g := fun p => (perms.map (fun g =>
      if b.support.contains (quotientApply g p) then 1 else 0)).sum)
    (fun p _ => len_filter_eq_sum _ _)]
  rw [sum_swap (fun p g => if b.support.contains (quotientApply g p) then 1 else 0)]
  apply sum_even
  intro g hg
  rw [← len_filter_eq_sum]
  exact image_overlap_even hwf C hinv ha hb hab hg

end QuotientCommute

open QuotientCommute in
/-- **§4.58 Lemma B.** On a well-formed parent, a typed group acting freely
    with invariant row spaces has commuting projected rows: the commutation
    premise of `EvalExpr.quotient` follows from the other premises. -/
theorem quotient_commute {s : CodeState} {perms : List (List (Nat × Nat))}
    (hwf : EncodingWellFormed s) (hty : quotientTyped s perms = true)
    (hfree : quotientFree s perms = true) (hinv : quotientInvariant s perms = true) :
    naturalCommuteBool (naturalRows (quotientClasses s perms).length
      (quotientVectors s perms)) = true := by
  have C := qctx_of hty hfree
  unfold naturalCommuteBool
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  unfold naturalRows quotientVectors at hx hy
  rw [List.map_map] at hx hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  show (decide (a.sector = b.sector) || _) = true
  cases hsec : decide (a.sector = b.sector) with
  | true => rfl
  | false =>
    have hne : a.sector ≠ b.sector := of_decide_eq_false hsec
    have hab : b.sector = oppositeSector a.sector := by
      cases ha' : a.sector <;> cases hb' : b.sector <;> rw [ha', hb'] at hne <;>
        first | exact absurd rfl hne | rfl
    rw [Bool.false_or]
    have h := projected_overlap_even hwf C hinv ha hb hab
    exact beq_iff_eq.mpr h

/-- `A-QUOTIENT` output well-formedness from typing, freeness and invariance
    alone, with no commutation hypothesis. -/
theorem wf_quotientState {s : CodeState} {perms : List (List (Nat × Nat))}
    (hwf : EncodingWellFormed s) (hty : quotientTyped s perms = true)
    (hfree : quotientFree s perms = true) (hinv : quotientInvariant s perms = true) :
    EncodingWellFormed (quotientState s perms) :=
  wf_constructedState _ _ (naturalOrthogonal_of_commuteBool (quotient_commute hwf hty hfree hinv))

/-- An evaluation exists from the rule's premises, none of which is a
    commutation condition (the rule's own constructor, stated for the
    pointer of §4.86). -/
theorem evalExpr_quotient_of_premises {e0 : StateExpr} {s0 : CodeState}
    {perms : List (List (Nat × Nat))} (h0 : EncodingWellFormed s0)
    (hty : quotientTyped s0 perms = true) (hfree : quotientFree s0 perms = true)
    (hinv : quotientInvariant s0 perms = true)
    (hcap : MintsWithinCapacity [] (quotientState s0 perms).rows.length)
    (he0 : EvalExpr e0 s0) :
    EvalExpr (StateExpr.quotient e0 perms) (quotientState s0 perms) :=
  EvalExpr.quotient h0 hty hfree hinv hcap he0

/-- `A-QUOTIENT` (CSS-preserving instance): every evaluation yields a
    well-formed state, through `wf_quotientState`. -/
theorem evalExpr_quotient_wf {e0 : StateExpr} {perms : List (List (Nat × Nat))}
    {s : CodeState} (h : EvalExpr (StateExpr.quotient e0 perms) s) :
    EncodingWellFormed s := by
  cases h with
  | quotient h0 hty hfree hinv _ _ =>
      exact wf_quotientState h0 hty hfree hinv


end CodeCalculus
