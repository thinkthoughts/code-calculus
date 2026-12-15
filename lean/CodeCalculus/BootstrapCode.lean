import CodeCalculus.MonomialCode

/-!
# `L-BOOTSTRAP`: commutation from the bootstrap equation

The Lean counterpart of `spec/OPERATIONAL_SEMANTICS.md` §4.52 for
`bootstrap(H₁, …, H_p; q, w; sols)` (`OBL-BRUHAT-MONOMIAL-BOOTSTRAP`).

The natural rows of `bootVectors` have pairwise even overlap across the
sectors whenever every solution satisfies the bootstrap equation
(`bootstrap_naturalOrthogonal`). So the commutation premise of
`EvalExpr.bootstrap` is derived from the equation premise
(`evalExpr_bootstrap_of_equation`), and the constructed state is
well-formed (`wf_bootState`). No typing premise is needed.

The proof follows §4.52. Fix the `X`-row of a basis vector `y` of degree `w`
and the `Z`-row of a basis vector `z` of the component `I` of a solution
`(I, P)`. A qubit `x = (S, d)` is in both supports only if `y ⊆ S ⊆ I`,
`|S \ y| = q - w` and `I \ S ∈ P`. For each such component `S`, the sum over
the digit tuples `d` of the product of the two coefficients factorizes over the
factors and equals the coefficient `κ` of `δ^{I \ y}` from `z` to `y`, the
same for every `S` (`bootOverlap_component`). So the overlap is `κ` times the
number of such components (`bootOverlap_eq`). The map `S ↦ S \ y` turns that
number into the number of pairs `(T, U)` with `T ⊆ I`, `|T| = q - w`, `U ∈ P`,
`T ∩ U = ∅` and `T ∪ U = I \ y`, which is the multiplicity of `I \ y` in the
product `R_I[∂₁] · ∑_{U ∈ P} δ^U`, and the bootstrap equation says it is even
(`bootComponents_even`).
-/

namespace CodeCalculus

/-! ## Counting helpers -/

/-- A flat map whose blocks have length `K` or `0` by a test has length `K`
    times the number of elements passing the test. -/
theorem length_flatMap_of_ite {α β : Type} (F : α → List β) (c : α → Bool) (K : Nat) :
    ∀ L : List α, (∀ a ∈ L, (F a).length = if c a then K else 0) →
      (L.flatMap F).length = (L.filter c).length * K
  | [], _ => (Nat.zero_mul K).symm
  | a :: L, h => by
      rw [List.flatMap_cons, List.length_append, h a (List.mem_cons_self ..),
        length_flatMap_of_ite F c K L (fun b hb => h b (List.mem_cons_of_mem _ hb))]
      cases hc : c a with
      | true =>
          rw [List.filter_cons_of_pos hc, List.length_cons, Nat.succ_mul]
          show K + _ = _
          omega
      | false =>
          rw [List.filter_cons_of_neg (by rw [hc]; decide)]
          show 0 + _ = _
          omega

/-- The same for the multiplicity of one value in a flat map. -/
theorem count_flatMap_of_ite {α : Type} (F : α → List Nat) (c : α → Bool) (v : Nat) :
    ∀ L : List α, (∀ a ∈ L, (F a).count v = if c a then 1 else 0) →
      (L.flatMap F).count v = (L.filter c).length
  | [], _ => by rw [List.flatMap_nil, List.filter_nil]; rfl
  | a :: L, h => by
      rw [List.flatMap_cons, List.count_append, h a (List.mem_cons_self ..),
        count_flatMap_of_ite F c v L (fun b hb => h b (List.mem_cons_of_mem _ hb))]
      cases hc : c a with
      | true =>
          rw [List.filter_cons_of_pos hc, List.length_cons]
          show 1 + _ = _
          omega
      | false =>
          rw [List.filter_cons_of_neg (by rw [hc]; decide)]
          show 0 + _ = _
          omega

theorem all_and_all {α : Type} (l : List α) (f g : α → Bool) :
    (l.all f && l.all g) = l.all (fun i => f i && g i) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, List.all_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    rw [h1 i hi, h2 i hi]
    rfl
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i hi
      rw [Bool.and_eq_true] at this
      exact this.1
    · have := h i hi
      rw [Bool.and_eq_true] at this
      exact this.2

theorem nat_beq_symm (a b : Nat) : (a == b) = (b == a) := by
  rw [Bool.eq_iff_iff]
  exact ⟨fun h => beq_iff_eq.mpr (beq_iff_eq.mp h).symm,
    fun h => beq_iff_eq.mpr (beq_iff_eq.mp h).symm⟩

/-- One value `c` below `N` passes `a == c`. -/
theorem length_filter_range_beq (N c : Nat) (P : Nat → Bool) :
    ((List.range N).filter (fun a => P a && (a == c))).length =
      if (decide (c < N) && P c) then 1 else 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      rcases Nat.lt_trichotomy c N with hlt | heq | hgt
      · rw [List.filter_cons_of_neg (by
            rw [Bool.and_eq_true, beq_iff_eq]; exact fun h => absurd h.2 (Nat.ne_of_gt hlt)),
          List.filter_nil, decide_eq_true hlt, decide_eq_true (Nat.lt_succ_of_lt hlt)]
        rfl
      · subst heq
        rw [decide_eq_false (Nat.lt_irrefl c), decide_eq_true (Nat.lt_succ_self c),
          Bool.false_and, Bool.true_and]
        cases hP : P c with
        | true =>
            rw [List.filter_cons_of_pos (by rw [hP, Bool.true_and]; exact Nat.beq_refl c)]
            rfl
        | false =>
            rw [List.filter_cons_of_neg (by rw [hP, Bool.false_and]; decide)]
            rfl
      · rw [List.filter_cons_of_neg (by
            rw [Bool.and_eq_true, beq_iff_eq]; exact fun h => absurd h.2 (Nat.ne_of_lt hgt)),
          List.filter_nil, decide_eq_false (Nat.lt_asymm hgt),
          decide_eq_false (by omega : ¬ c < N + 1)]
        rfl

/-! ## Digit tuples -/

theorem mem_digitTuples : ∀ (ns : List Nat) (d : List Nat), d ∈ digitTuples ns →
    d.length = ns.length ∧ ∀ i, i < ns.length → d.getD i 0 < ns.getD i 0
  | [], d, h => by
      have : d = [] := List.mem_singleton.mp h
      subst this
      exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n :: ns, d, h => by
      obtain ⟨a, ha, hd⟩ := List.mem_flatMap.mp h
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
      obtain ⟨hlen, hlt⟩ := mem_digitTuples ns d' hd'
      refine ⟨by rw [List.length_cons, List.length_cons, hlen], ?_⟩
      intro i hi
      cases i with
      | zero => exact List.mem_range.mp ha
      | succ i => exact hlt i (Nat.lt_of_succ_lt_succ hi)

theorem all_range_succ (n : Nat) (f : Nat → Bool) :
    (List.range (n + 1)).all f = (f 0 && (List.range n).all (fun i => f (i + 1))) := by
  rw [List.range_succ_eq_map, List.all_cons, List.all_map]
  rfl

/-- The digit tuples passing a per-position test, when each position passes
    at most one digit, number one if every position passes one, and zero
    otherwise. -/
theorem count_digitTuples : ∀ (ns : List Nat) (g : Nat → Nat → Bool) (e : Nat → Bool),
    (∀ i, i < ns.length → ((List.range (ns.getD i 0)).filter (g i)).length =
      if e i then 1 else 0) →
    ((digitTuples ns).filter
        (fun d => (List.range ns.length).all (fun i => g i (d.getD i 0)))).length =
      if (List.range ns.length).all e then 1 else 0
  | [], _, _, _ => rfl
  | n :: ns, g, e, h => by
      have ih := count_digitTuples ns (fun i a => g (i + 1) a) (fun i => e (i + 1))
        (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
      have h0 : ((List.range n).filter (g 0)).length = if e 0 then 1 else 0 :=
        h 0 (Nat.zero_lt_succ _)
      show (((List.range n).flatMap (fun a => (digitTuples ns).map (a :: ·))).filter _).length = _
      rw [List.filter_flatMap, List.length_cons, all_range_succ]
      rw [length_flatMap_of_ite _ (g 0)
        (if (List.range ns.length).all (fun i => e (i + 1)) then 1 else 0) (List.range n)]
      · show ((List.range n).filter (g 0)).length * _ = _
        rw [h0]
        cases he : e 0 with
        | true =>
            rw [Bool.true_and]
            exact Nat.one_mul _
        | false =>
            rw [Bool.false_and]
            exact Nat.zero_mul _
      · intro a _
        rw [List.filter_map, List.length_map]
        have hp : ((fun d => (List.range (ns.length + 1)).all (fun i => g i (d.getD i 0))) ∘
            (fun d => a :: d)) = fun d => (g 0 a &&
              (List.range ns.length).all (fun i => g (i + 1) (d.getD i 0))) := by
          funext d
          show (List.range (ns.length + 1)).all (fun i => g i ((a :: d).getD i 0)) = _
          rw [all_range_succ]
          rfl
        rw [hp]
        cases hg : g 0 a with
        | true =>
            show ((digitTuples ns).filter (fun d => true &&
              (List.range ns.length).all (fun i => g (i + 1) (d.getD i 0)))).length = _
            rw [List.filter_congr (fun d _ => Bool.true_and _)]
            exact ih
        | false =>
            show ((digitTuples ns).filter (fun d => false &&
              (List.range ns.length).all (fun i => g (i + 1) (d.getD i 0)))).length = 0
            rw [List.filter_congr (fun d _ => Bool.false_and _), filter_const_false]
            rfl

/-! ## Bit counts -/

theorem bitCount_succ (x p : Nat) :
    bitCount x (p + 1) = bitCount x p + (if x.testBit p then 1 else 0) := by
  unfold bitCount
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : x.testBit p with
  | true => rw [List.filter_cons_of_pos h, List.filter_nil]; rfl
  | false => rw [List.filter_cons_of_neg (by rw [h]; decide), List.filter_nil]; rfl

/-- Disjoint bit sets add their counts. -/
theorem bitCount_xor_of_disjoint (a b : Nat)
    (h : ∀ j, a.testBit j = true → b.testBit j = false) :
    ∀ p, bitCount (a ^^^ b) p = bitCount a p + bitCount b p
  | 0 => rfl
  | p + 1 => by
      rw [bitCount_succ, bitCount_succ, bitCount_succ, bitCount_xor_of_disjoint a b h p,
        Nat.testBit_xor]
      cases ha : a.testBit p with
      | true =>
          rw [h p ha]
          show _ + 1 = _ + 1 + (_ + 0)
          omega
      | false =>
          cases b.testBit p
          · rfl
          · show _ + 1 = _ + 0 + (_ + 1)
            omega

/-! ## Translation by `x ↦ x ^^^ y` on `𝔽₂^p` -/

theorem testBit_two_pow_add_of_lt {a p : Nat} (ha : a < 2 ^ p) (j : Nat) :
    (2 ^ p + a).testBit j = (decide (j = p) || a.testBit j) := by
  rcases Nat.lt_trichotomy j p with hlt | heq | hgt
  · rw [Nat.testBit_two_pow_add_gt hlt, decide_eq_false (Nat.ne_of_lt hlt), Bool.false_or]
  · subst heq
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ha, decide_eq_true rfl]
    rfl
  · have h1 : 2 ^ p + a < 2 ^ (p + 1) := by rw [Nat.pow_succ]; omega
    rw [testBit_eq_false_of_lt_two_pow h1 hgt, testBit_eq_false_of_lt_two_pow ha
      (Nat.le_of_lt hgt), decide_eq_false (Nat.ne_of_gt hgt)]
    rfl

theorem two_pow_add_xor {a b p : Nat} (ha : a < 2 ^ p) (hb : b < 2 ^ p) :
    (2 ^ p + a) ^^^ b = 2 ^ p + (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, testBit_two_pow_add_of_lt ha, testBit_two_pow_add_of_lt
    (Nat.xor_lt_two_pow ha hb), Nat.testBit_xor]
  by_cases hj : j = p
  · subst hj
    rw [Nat.testBit_lt_two_pow hb, Nat.testBit_lt_two_pow ha, decide_eq_true rfl]
    rfl
  · rw [decide_eq_false hj, Bool.false_or, Bool.false_or]

theorem xor_two_pow_add {a b p : Nat} (ha : a < 2 ^ p) (hb : b < 2 ^ p) :
    a ^^^ (2 ^ p + b) = 2 ^ p + (a ^^^ b) := by
  rw [Nat.xor_comm, two_pow_add_xor hb ha, Nat.xor_comm]

theorem two_pow_add_xor_two_pow_add {a b p : Nat} (ha : a < 2 ^ p) (hb : b < 2 ^ p) :
    (2 ^ p + a) ^^^ (2 ^ p + b) = a ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, testBit_two_pow_add_of_lt ha, testBit_two_pow_add_of_lt hb,
    Nat.testBit_xor]
  by_cases hj : j = p
  · subst hj
    rw [Nat.testBit_lt_two_pow hb, Nat.testBit_lt_two_pow ha, decide_eq_true rfl]
    rfl
  · rw [decide_eq_false hj, Bool.false_or, Bool.false_or]

/-- Translation by `y` permutes `𝔽₂^p`, so it preserves a count. -/
theorem length_filter_xor : ∀ (p : Nat) (P : Nat → Bool) (y : Nat), y < 2 ^ p →
    ((List.range (2 ^ p)).filter (fun x => P (x ^^^ y))).length =
      ((List.range (2 ^ p)).filter P).length
  | 0, P, y, hy => by
      have : y = 0 := by rw [Nat.pow_zero] at hy; omega
      subst this
      apply congrArg
      apply List.filter_congr
      intro x _
      rw [Nat.xor_zero]
  | p + 1, P, y, hy => by
      have hsplit : List.range (2 ^ (p + 1)) =
          List.range (2 ^ p) ++ (List.range (2 ^ p)).map (fun x => 2 ^ p + x) := by
        rw [Nat.pow_succ, Nat.mul_two]
        exact List.range_add
      rw [hsplit, List.filter_append, List.length_append, List.filter_map, List.length_map,
        List.filter_append, List.length_append, List.filter_map, List.length_map]
      rcases Nat.lt_or_ge y (2 ^ p) with hlt | hge
      · have h1 : (List.range (2 ^ p)).filter ((fun x => P (x ^^^ y)) ∘ (fun x => 2 ^ p + x)) =
            (List.range (2 ^ p)).filter (fun x => (P ∘ (fun x => 2 ^ p + x)) (x ^^^ y)) := by
          apply List.filter_congr
          intro x hx
          show P ((2 ^ p + x) ^^^ y) = P (2 ^ p + (x ^^^ y))
          rw [two_pow_add_xor (List.mem_range.mp hx) hlt]
        rw [h1, length_filter_xor p P y hlt, length_filter_xor p _ y hlt]
      · obtain ⟨y', rfl⟩ : ∃ y', y = 2 ^ p + y' := ⟨y - 2 ^ p, by omega⟩
        have hy' : y' < 2 ^ p := by rw [Nat.pow_succ] at hy; omega
        have h1 : (List.range (2 ^ p)).filter (fun x => P (x ^^^ (2 ^ p + y'))) =
            (List.range (2 ^ p)).filter (fun x => (P ∘ (fun x => 2 ^ p + x)) (x ^^^ y')) := by
          apply List.filter_congr
          intro x hx
          show P (x ^^^ (2 ^ p + y')) = P (2 ^ p + (x ^^^ y'))
          rw [xor_two_pow_add (List.mem_range.mp hx) hy']
        have h2 : (List.range (2 ^ p)).filter
            ((fun x => P (x ^^^ (2 ^ p + y'))) ∘ (fun x => 2 ^ p + x)) =
            (List.range (2 ^ p)).filter (fun x => P (x ^^^ y')) := by
          apply List.filter_congr
          intro x hx
          show P ((2 ^ p + x) ^^^ (2 ^ p + y')) = P (x ^^^ y')
          rw [two_pow_add_xor_two_pow_add (List.mem_range.mp hx) hy']
        rw [h1, h2, length_filter_xor p _ y' hy', length_filter_xor p P y' hy']
        omega

/-! ## Joining two disjoint sets -/

/-- `T ∩ U = ∅` and `T ∪ U = V` iff `T ⊆ V` and `U = V \ T`. -/
theorem join_iff (T U V : Nat) :
    ((T &&& U == 0) = true ∧ T ||| U = V) ↔ (SubBits T V ∧ U = V ^^^ T) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : T &&& U = 0 := beq_iff_eq.mp h1
    have hb : ∀ j, (T.testBit j && U.testBit j) = false := by
      intro j
      rw [← Nat.testBit_and, h1', Nat.zero_testBit]
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [← h2, Nat.testBit_or, hj]
      rfl
    · apply Nat.eq_of_testBit_eq
      intro j
      have := hb j
      rw [← h2, Nat.testBit_xor, Nat.testBit_or]
      cases hT : T.testBit j <;> cases hU : U.testBit j <;> rw [hT, hU] at this <;>
        first | rfl | exact absurd this (by decide)
  · rintro ⟨h1, h2⟩
    subst h2
    refine ⟨?_, ?_⟩
    · apply beq_iff_eq.mpr
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases hT : T.testBit j
      · rfl
      · rw [h1 j hT]
        rfl
    · apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_or, Nat.testBit_xor]
      cases hT : T.testBit j
      · cases V.testBit j <;> rfl
      · rw [h1 j hT]
        rfl

/-- In a duplicate-free list of sets `P`, the pairs `(T, U)` with `U ∈ P`,
    `T ∩ U = ∅` and `T ∪ U = V` number one if `T ⊆ V` and `V \ T ∈ P`, and zero
    otherwise. -/
theorem count_filterMap_join (T V : Nat) : ∀ L : List Nat, L.Nodup →
    (L.filterMap (fun U => if T &&& U == 0 then some (T ||| U) else none)).count V =
      if ((V &&& T == T) && L.contains (V ^^^ T)) then 1 else 0
  | [], _ => by
      show 0 = if ((V &&& T == T) && false) then 1 else 0
      rw [Bool.and_false]
      rfl
  | U :: L, hnd => by
      obtain ⟨hU, hL⟩ := List.nodup_cons.mp hnd
      have ih := count_filterMap_join T V L hL
      rw [List.contains_cons]
      rcases Decidable.em ((T &&& U == 0) = true ∧ T ||| U = V) with hj | hj
      · obtain ⟨hsub, hUV⟩ := (join_iff T U V).mp hj
        rw [List.filterMap_cons_some (b := T ||| U) (by
            show (if T &&& U == 0 then some (T ||| U) else none) = _
            rw [hj.1]
            rfl), List.count_cons, ih, hj.2]
        have hnot : L.contains (V ^^^ T) = false := by
          rw [← hUV]
          exact contains_eq_false_of_not_mem hU
        rw [hnot, Bool.and_false, (beq_and_iff_subBits V T).mpr hsub, Bool.true_and]
        have e1 : (V == V) = true := beq_iff_eq.mpr rfl
        have e2 : (V ^^^ T == U) = true := beq_iff_eq.mpr hUV.symm
        rw [e1, e2]
        rfl
      · have hrhs : ((V &&& T == T) && ((V ^^^ T == U) || L.contains (V ^^^ T))) =
            ((V &&& T == T) && L.contains (V ^^^ T)) := by
          cases hs : (V &&& T == T) with
          | false => rfl
          | true =>
              cases he : (V ^^^ T == U) with
              | false => rfl
              | true =>
                  exfalso
                  apply hj
                  exact (join_iff T U V).mpr ⟨(beq_and_iff_subBits V T).mp hs,
                    (beq_iff_eq.mp he).symm⟩
        rw [hrhs]
        cases h0 : (T &&& U == 0) with
        | false =>
            rw [List.filterMap_cons_none
              (f := fun U => if T &&& U == 0 then some (T ||| U) else none) (by
                show (if T &&& U == 0 then some (T ||| U) else none) = none
                rw [h0]
                rfl), ih]
        | true =>
            have h1 : (T ||| U == V) = false := by
              cases h1 : (T ||| U == V) with
              | false => rfl
              | true => exact absurd ⟨h0, beq_iff_eq.mp h1⟩ hj
            rw [List.filterMap_cons_some
              (f := fun U => if T &&& U == 0 then some (T ||| U) else none) (b := T ||| U) (by
                show (if T &&& U == 0 then some (T ||| U) else none) = _
                rw [h0]
                rfl), List.count_cons, ih, h1]
            exact Nat.add_zero _

/-! ## The bootstrap rows -/

section BootstrapOverlap

variable (H : List (List (List Bool))) (q w : Nat)

/-- The entry of the `X`-row of `y` at the qubit `x`: the coefficient of `y` in
    `∂₁ x`. -/
def bootXe (y x : Nat × List Nat) : Bool :=
  x.1 &&& y.1 == y.1 && bitCount (x.1 ^^^ y.1) H.length == q - w &&
    bootCoeff H (x.1 ^^^ y.1) x.2 y.2

/-- The entry of the `Z`-row of `z` of a solution `(I, P)` at the qubit `x`:
    the coefficient of `x` in `∂₂ z`. -/
def bootZe (I : Nat) (Pm : List Nat) (z : List Nat) (x : Nat × List Nat) : Bool :=
  x.1 &&& I == x.1 && Pm.contains (I ^^^ x.1) && bootCoeff H (I ^^^ x.1) z x.2

theorem bootVectors_eq (sols : List (List Nat × List (List Nat))) :
    bootVectors H q w sols =
      ((bootBasis H w).map (fun y => (bootBasis H q).map (bootXe H q w y))).map
          (fun v => (Sector.X, v)) ++
        (sols.flatMap (fun sol => (digitTuples (bootSizes H (indexMask sol.1))).map
          (fun z => (bootBasis H q).map
            (bootZe H (indexMask sol.1) (sol.2.map indexMask) z)))).map
          (fun v => (Sector.Z, v)) := by
  unfold bootVectors
  rw [List.map_map, List.map_flatMap]
  refine congr rfl (congrArg (fun f => List.flatMap f sols) (funext fun sol => ?_))
  rw [List.map_map]
  rfl

end BootstrapOverlap

theorem mem_bootBasis {H : List (List (List Bool))} {k : Nat} {x : Nat × List Nat}
    (hx : x ∈ bootBasis H k) :
    x.1 < 2 ^ H.length ∧ bitCount x.1 H.length = k ∧
      x.2 ∈ digitTuples (bootSizes H x.1) := by
  unfold bootBasis at hx
  obtain ⟨S, hS, hxS⟩ := List.mem_flatMap.mp hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hxS
  rw [List.mem_filter, List.mem_range] at hS
  exact ⟨hS.1, beq_iff_eq.mp hS.2, hd⟩

theorem length_bootSizes (H : List (List (List Bool))) (S : Nat) :
    (bootSizes H S).length = H.length := by
  unfold bootSizes
  rw [List.length_map, List.length_range]

theorem getD_bootSizes (H : List (List (List Bool))) (S i : Nat) (hi : i < H.length) :
    (bootSizes H S).getD i 0 =
      if S.testBit i then matCols (H.getD i []) else (H.getD i []).length := by
  unfold bootSizes
  rw [getD_map_of_lt _ _ _ _ (by rw [List.length_range]; exact hi), List.getElem_range]

/-- One factor of the digit sum: `δ^T` then `δ^U` summed over the middle
    digit is `δ^{T ∪ U}` (§4.52), for `y ⊆ S ⊆ I`, `T = S \ y`, `U = I \ S`. -/
theorem boot_factor_count (R C : Nat) (Mi : Nat → Nat → Bool) (sS sy sI : Bool) (yi zi : Nat)
    (hyS : sy = true → sS = true) (hSI : sS = true → sI = true)
    (hy : yi < (if sy then C else R)) (hz : zi < (if sI then C else R)) :
    ((List.range (if sS then C else R)).filter (fun a =>
        (if (sS ^^ sy) then Mi yi a else yi == a) &&
          (if (sI ^^ sS) then Mi a zi else a == zi))).length =
      if (if (sI ^^ sy) then Mi yi zi else yi == zi) then 1 else 0 := by
  cases sy <;> cases sS <;> cases sI
  · -- `i ∉ I`: the identity on both sides
    show ((List.range R).filter (fun a => (yi == a) && (a == zi))).length =
      if (yi == zi) then 1 else 0
    rw [List.filter_congr (fun a _ => by
        show ((yi == a) && (a == zi)) = ((a == yi) && (a == zi))
        rw [nat_beq_symm yi a]),
      length_filter_range_beq, decide_eq_true (show zi < R from hz), Bool.true_and, nat_beq_symm]
  · -- `i ∈ I \ S`: `δ^U` only
    show ((List.range R).filter (fun a => (yi == a) && Mi a zi)).length =
      if Mi yi zi then 1 else 0
    rw [List.filter_congr (fun a _ => by
        show ((yi == a) && Mi a zi) = (Mi a zi && (a == yi))
        rw [nat_beq_symm yi a, Bool.and_comm]),
      length_filter_range_beq, decide_eq_true (show yi < R from hy), Bool.true_and]
  · exact absurd (hSI rfl) (by decide)
  · -- `i ∈ S \ y`: `δ^T` only
    show ((List.range C).filter (fun a => Mi yi a && (a == zi))).length =
      if Mi yi zi then 1 else 0
    rw [length_filter_range_beq, decide_eq_true (show zi < C from hz), Bool.true_and]
  · exact absurd (hyS rfl) (by decide)
  · exact absurd (hyS rfl) (by decide)
  · exact absurd (hSI rfl) (by decide)
  · -- `i ∈ y`: the identity on both sides
    show ((List.range C).filter (fun a => (yi == a) && (a == zi))).length =
      if (yi == zi) then 1 else 0
    rw [List.filter_congr (fun a _ => by
        show ((yi == a) && (a == zi)) = ((a == yi) && (a == zi))
        rw [nat_beq_symm yi a]),
      length_filter_range_beq, decide_eq_true (show zi < C from hz), Bool.true_and, nat_beq_symm]

theorem bool_rearrange (a b c d e f : Bool) :
    ((a && b && c) && (d && e && f)) = (((a && b) && (d && e)) && (c && f)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem bootSizes_digit_lt {H : List (List (List Bool))} {S : Nat} {d : List Nat}
    (hd : d ∈ digitTuples (bootSizes H S)) (i : Nat) (hi : i < H.length) :
    d.getD i 0 < if S.testBit i then matCols (H.getD i []) else (H.getD i []).length := by
  rw [← getD_bootSizes H S i hi]
  exact (mem_digitTuples _ d hd).2 i (by rw [length_bootSizes]; exact hi)

section BootstrapCount

variable (H : List (List (List Bool))) (q w : Nat)

/-- The components `S` that carry a common qubit of the `X`-row of `y` and the
    `Z`-row of a solution `(I, P)`: `y ⊆ S`, `|S \ y| = q - w`, `S ⊆ I` and
    `I \ S ∈ P`. -/
def bootCS (y1 I : Nat) (Pm : List Nat) (S : Nat) : Bool :=
  ((S &&& y1 == y1) && (bitCount (S ^^^ y1) H.length == q - w)) &&
    ((S &&& I == S) && Pm.contains (I ^^^ S))

/-- The overlap of the `X`-row of `y` and the `Z`-row of `z` is the number of
    common components times the coefficient of `δ^{I \ y}` from `z` to `y`. -/
theorem bootOverlap_eq {y : Nat × List Nat} {I : Nat} {Pm : List Nat} {z : List Nat}
    (hy : y ∈ bootBasis H w) (hz : z ∈ digitTuples (bootSizes H I)) :
    dotPar ((bootBasis H q).map (bootXe H q w y)) ((bootBasis H q).map (bootZe H I Pm z)) =
      (((List.range (2 ^ H.length)).filter (fun S => bitCount S H.length == q)).filter
          (bootCS H q w y.1 I Pm)).length *
        (if bootCoeff H (I ^^^ y.1) z y.2 then 1 else 0) := by
  obtain ⟨_, _, hy2⟩ := mem_bootBasis hy
  rw [dotPar_map_map_gen]
  show ((((List.range (2 ^ H.length)).filter (fun S => bitCount S H.length == q)).flatMap
    (fun S => (digitTuples (bootSizes H S)).map (fun d => (S, d)))).filter _).length = _
  rw [List.filter_flatMap]
  apply length_flatMap_of_ite
  intro S _
  rw [List.filter_map, List.length_map]
  have hpt : ∀ d, ((fun x => bootXe H q w y x && bootZe H I Pm z x) ∘ (fun d => (S, d))) d =
      (bootCS H q w y.1 I Pm S &&
        (bootCoeff H (S ^^^ y.1) d y.2 && bootCoeff H (I ^^^ S) z d)) := by
    intro d
    show (bootXe H q w y (S, d) && bootZe H I Pm z (S, d)) = _
    unfold bootXe bootZe bootCS
    exact bool_rearrange _ _ _ _ _ _
  rw [List.filter_congr (fun d _ => hpt d)]
  cases hc : bootCS H q w y.1 I Pm S with
  | false =>
      rw [List.filter_congr (fun d _ => Bool.false_and _), filter_const_false]
      rfl
  | true =>
      rw [List.filter_congr (fun d _ => Bool.true_and _)]
      have hc' := hc
      unfold bootCS at hc'
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc'
      have hyS : SubBits y.1 S := (beq_and_iff_subBits S y.1).mp hc'.1.1
      have hSI : SubBits S I := (beq_and_iff_subBits' S I).mp hc'.2.1
      have hcoef : ∀ d : List Nat, (bootCoeff H (S ^^^ y.1) d y.2 && bootCoeff H (I ^^^ S) z d) =
          (List.range (bootSizes H S).length).all (fun i =>
            ((if (S ^^^ y.1).testBit i then matEntry (H.getD i []) (y.2.getD i 0) (d.getD i 0)
              else y.2.getD i 0 == d.getD i 0) &&
            (if (I ^^^ S).testBit i then matEntry (H.getD i []) (d.getD i 0) (z.getD i 0)
              else d.getD i 0 == z.getD i 0))) := by
        intro d
        rw [length_bootSizes]
        unfold bootCoeff
        exact all_and_all _ _ _
      rw [List.filter_congr (fun d _ => hcoef d)]
      rw [count_digitTuples (bootSizes H S)
        (fun i a => (if (S ^^^ y.1).testBit i then matEntry (H.getD i []) (y.2.getD i 0) a
              else y.2.getD i 0 == a) &&
            (if (I ^^^ S).testBit i then matEntry (H.getD i []) a (z.getD i 0)
              else a == z.getD i 0))
        (fun i => if (I ^^^ y.1).testBit i then matEntry (H.getD i []) (y.2.getD i 0) (z.getD i 0)
              else y.2.getD i 0 == z.getD i 0)]
      · rw [length_bootSizes]
        rfl
      · intro i hi
        rw [length_bootSizes] at hi
        rw [getD_bootSizes H S i hi, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor]
        exact boot_factor_count _ _ (matEntry (H.getD i [])) _ _ _ _ _
          (hyS i) (hSI i) (bootSizes_digit_lt hy2 i hi) (bootSizes_digit_lt hz i hi)

end BootstrapCount

theorem xor_xor_cancel_right (I y S : Nat) : (I ^^^ y) ^^^ (S ^^^ y) = I ^^^ S := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor]
  cases I.testBit j <;> cases y.testBit j <;> cases S.testBit j <;> rfl

theorem xor_xor_self_right (S y : Nat) : (S ^^^ y) ^^^ y = S := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- The translation `S ↦ S \ y` between the common components and the
    supports `T` of the terms of the bootstrap equation at `I \ y`. -/
theorem bootCS_translate (H : List (List (List Bool))) (q w : Nat) (y I : Nat) (Pm : List Nat)
    (hwq : w ≤ q) (hyw : bitCount y H.length = w) (hyI : SubBits y I) (S : Nat) :
    (bootCS H q w y I Pm S && (bitCount S H.length == q)) =
      ((((S ^^^ y) &&& I == (S ^^^ y)) && (bitCount (S ^^^ y) H.length == q - w)) &&
        (((I ^^^ y) &&& (S ^^^ y) == (S ^^^ y)) && Pm.contains ((I ^^^ y) ^^^ (S ^^^ y)))) := by
  rw [xor_xor_cancel_right]
  unfold bootCS
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true]
  rw [beq_and_iff_subBits, beq_and_iff_subBits', beq_and_iff_subBits', beq_and_iff_subBits]
  constructor
  · rintro ⟨⟨⟨hS1, hS2⟩, hS3, hS4⟩, _⟩
    refine ⟨⟨?_, hS2⟩, ?_, hS4⟩
    · intro j hj
      rw [Nat.testBit_xor] at hj
      cases hSj : S.testBit j
      · cases hyj : y.testBit j
        · rw [hSj, hyj] at hj; exact absurd hj (by decide)
        · rw [hS1 j hyj] at hSj; exact absurd hSj (by decide)
      · exact hS3 j hSj
    · intro j hj
      rw [Nat.testBit_xor] at hj
      rw [Nat.testBit_xor]
      cases hSj : S.testBit j
      · cases hyj : y.testBit j
        · rw [hSj, hyj] at hj; exact absurd hj (by decide)
        · rw [hS1 j hyj] at hSj; exact absurd hSj (by decide)
      · cases hyj : y.testBit j
        · rw [hS3 j hSj]; rfl
        · rw [hSj, hyj] at hj; exact absurd hj (by decide)
  · rintro ⟨⟨hT1, hT2⟩, hT3, hT4⟩
    have hyS : SubBits y S := by
      intro j hyj
      cases hSj : S.testBit j
      · have h1 := hT3 j (by rw [Nat.testBit_xor, hSj, hyj]; rfl)
        rw [Nat.testBit_xor, hyI j hyj, hyj] at h1
        exact absurd h1 (by decide)
      · rfl
    have hSI : SubBits S I := by
      intro j hSj
      cases hyj : y.testBit j
      · exact hT1 j (by rw [Nat.testBit_xor, hSj, hyj]; rfl)
      · exact hyI j hyj
    have hdisj : ∀ j, (S ^^^ y).testBit j = true → y.testBit j = false := by
      intro j hTj
      cases hyj : y.testBit j
      · rfl
      · have h1 := hT3 j hTj
        rw [Nat.testBit_xor, hyI j hyj, hyj] at h1
        exact absurd h1 (by decide)
    have hcount : bitCount S H.length = q := by
      have h := bitCount_xor_of_disjoint (S ^^^ y) y hdisj H.length
      rw [xor_xor_self_right] at h
      have h2 : bitCount (S ^^^ y) H.length = q - w := Nat.eq_of_beq_eq_true hT2
      omega
    exact ⟨⟨⟨hyS, hT2⟩, hSI, hT4⟩, beq_iff_eq.mpr hcount⟩

/-- The bootstrap equation makes the number of common components even
    (§4.52). -/
theorem bootComponents_even (H : List (List (List Bool))) (q w : Nat)
    (sol : List Nat × List (List Nat)) {y : Nat × List Nat}
    (hwq : w ≤ q) (hnd : (sol.2.map indexMask).Nodup) (hy : y ∈ bootBasis H w)
    (heq : bootEquation H.length q w sol = true) :
    (((List.range (2 ^ H.length)).filter (fun S => bitCount S H.length == q)).filter
        (bootCS H q w y.1 (indexMask sol.1) (sol.2.map indexMask))).length % 2 = 0 := by
  obtain ⟨hylt, hyw, _⟩ := mem_bootBasis hy
  rw [List.filter_filter]
  cases hyI : (indexMask sol.1 &&& y.1 == y.1) with
  | false =>
      rw [filter_eq_nil_of_forall_not]
      · rfl
      · intro S _ hS
        rw [Bool.and_eq_true] at hS
        have hc := hS.1
        unfold bootCS at hc
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
        have hyS := (beq_and_iff_subBits S y.1).mp hc.1.1
        have hSI := (beq_and_iff_subBits' S _).mp hc.2.1
        have : (indexMask sol.1 &&& y.1 == y.1) = true :=
          (beq_and_iff_subBits _ y.1).mpr (fun j hj => hSI j (hyS j hj))
        rw [hyI] at this
        exact absurd this (by decide)
  | true =>
      have hyI' : SubBits y.1 (indexMask sol.1) := (beq_and_iff_subBits _ y.1).mp hyI
      let I := indexMask sol.1
      let Pm := sol.2.map indexMask
      let V := I ^^^ y.1
      let PT : Nat → Bool := fun T =>
        ((T &&& I == T) && (bitCount T H.length == q - w)) &&
          ((V &&& T == T) && Pm.contains (V ^^^ T))
      have h1 : (List.range (2 ^ H.length)).filter
          (fun S => bootCS H q w y.1 I Pm S && (bitCount S H.length == q)) =
          (List.range (2 ^ H.length)).filter (fun S => PT (S ^^^ y.1)) :=
        List.filter_congr (fun S _ => bootCS_translate H q w y.1 I Pm hwq hyw hyI' S)
      rw [h1, length_filter_xor H.length PT y.1 hylt]
      let Tl := (List.range (2 ^ H.length)).filter
        (fun T => T &&& I == T && bitCount T H.length == q - w)
      let terms := Tl.flatMap (fun T =>
        Pm.filterMap (fun U => if T &&& U == 0 then some (T ||| U) else none))
      have hcnt : terms.count V = ((List.range (2 ^ H.length)).filter PT).length := by
        rw [count_flatMap_of_ite _ (fun T => (V &&& T == T) && Pm.contains (V ^^^ T)) V Tl
          (fun T _ => count_filterMap_join T V Pm hnd)]
        show (((List.range (2 ^ H.length)).filter
          (fun T => T &&& I == T && bitCount T H.length == q - w)).filter _).length = _
        rw [List.filter_filter]
        apply congrArg
        apply List.filter_congr
        intro T _
        exact Bool.and_comm _ _
      rw [← hcnt]
      have hall : ∀ v ∈ terms, (terms.count v % 2 == 0) = true := by
        unfold bootEquation at heq
        exact List.all_eq_true.mp heq
      by_cases hV : V ∈ terms
      · exact Nat.eq_of_beq_eq_true (hall V hV)
      · rw [List.count_eq_zero_of_not_mem hV]

/-- `L-BOOTSTRAP`: when every solution satisfies the bootstrap equation, the
    natural rows have pairwise even overlap across the sectors (§4.52). -/
theorem bootstrap_naturalOrthogonal {H : List (List (List Bool))} {q w : Nat}
    {sols : List (List Nat × List (List Nat))} (hty : bootTyped H q w sols = true)
    (hboot : sols.all (bootEquation H.length q w) = true) :
    NaturalOrthogonal (naturalRows (bootBasis H q).length (bootVectors H q w sols)) := by
  unfold bootTyped at hty
  simp only [Bool.and_eq_true] at hty
  obtain ⟨⟨⟨⟨⟨_, _⟩, hwq⟩, _⟩, _⟩, hsols⟩ := hty
  have hwq' : w ≤ q := Nat.le_of_lt (of_decide_eq_true hwq)
  rw [bootVectors_eq]
  apply naturalOrthogonal_of_cross
  · intro v hv
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv
    exact List.length_map ..
  · intro v hv
    obtain ⟨sol, _, hz⟩ := List.mem_flatMap.mp hv
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hz
    exact List.length_map ..
  · intro vx hvx vz hvz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hvx
    obtain ⟨sol, hsol, hz⟩ := List.mem_flatMap.mp hvz
    obtain ⟨z, hzmem, rfl⟩ := List.mem_map.mp hz
    have hsolty := List.all_eq_true.mp hsols sol hsol
    unfold bootSolutionTyped at hsolty
    simp only [Bool.and_eq_true] at hsolty
    have hnd : (sol.2.map indexMask).Nodup := of_decide_eq_true hsolty.2
    have heq := List.all_eq_true.mp hboot sol hsol
    rw [bootOverlap_eq H q w hy hzmem, Nat.mul_mod,
      bootComponents_even H q w sol hwq' hnd hy heq, Nat.zero_mul]

/-- The commutation premise of `EvalExpr.bootstrap` follows from the typing
    and the bootstrap equation. -/
theorem bootstrap_naturalCommute {H : List (List (List Bool))} {q w : Nat}
    {sols : List (List Nat × List (List Nat))} (hty : bootTyped H q w sols = true)
    (hboot : sols.all (bootEquation H.length q w) = true) :
    naturalCommuteBool (naturalRows (bootBasis H q).length (bootVectors H q w sols)) = true :=
  naturalCommuteBool_of_orthogonal (bootstrap_naturalOrthogonal hty hboot)

/-- The constructed state of a typed bootstrap whose solutions satisfy the
    equation is well-formed. -/
theorem wf_bootState {H : List (List (List Bool))} {q w : Nat}
    {sols : List (List Nat × List (List Nat))} (hty : bootTyped H q w sols = true)
    (hboot : sols.all (bootEquation H.length q w) = true) :
    EncodingWellFormed (bootState H q w sols) :=
  wf_constructedState _ _ (bootstrap_naturalOrthogonal hty hboot)

/-- Introduction of `L-BOOTSTRAP` from the typing, equation and capacity
    premises: the commutation premise is derived
    (`bootstrap_naturalCommute`). -/
theorem evalExpr_bootstrap_of_equation {H : List (List (List Bool))} {q w : Nat}
    {sols : List (List Nat × List (List Nat))} (hty : bootTyped H q w sols = true)
    (hboot : sols.all (bootEquation H.length q w) = true)
    (hcap : MintsWithinCapacity [] (bootState H q w sols).rows.length) :
    EvalExpr (StateExpr.bootstrap H q w sols) (bootState H q w sols) :=
  EvalExpr.bootstrap hty hboot (bootstrap_naturalCommute hty hboot) hcap

end CodeCalculus
