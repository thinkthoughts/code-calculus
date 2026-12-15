import CodeCalculus.GateRealization
import CodeCalculus.WitnessFields
import CodeCalculus.GraftWellFormedness
import CodeCalculus.SplitHadamard

/-!
# Gate-realization rows C to F: the frame group, the tests, and their cells

`spec/JUDGMENT_LAYER.md` §2h, Rows C–F, read the logical-witness field as a
*frame*: a parameter supplied with the state, like the gate
(`spec/OPERATIONAL_SEMANTICS.md` §4.37, Lemmas 8–11; §4.53). This module
extends `GateRealization.lean`, which defines the gate, the rational-angle
representation, and Row A's test.

Representation (the decisions this module adds):

* A frame is `Frame := List LogRep`, the logical-witness field of
  `WitnessFields.lean`, unchanged. The state stays `CodeState`: no per-row
  sign field is added; the only signs are the entries' eigenvalues.
* The frame group `S_F(C)` is read through its sign function `frameSign`.
  Every generator is a pure `X` or pure `Z` operator, so membership is span
  membership of the vector with one appended sign bit (`SignedIn`, decided
  by `signedInBool`): the elimination of Lemma 8 with one sign bit per
  generator.
* Angles are those of `GateRealization.lean`: a common denominator and
  natural numerators, so every test is exact integer arithmetic. Angles are
  taken modulo `2π`: each test reads the phase numerator only modulo `den`
  or `2 den`, so it is invariant under `num ↦ num + 2 den`
  (`preservesTest_shift`, `preservesFrameTest_shift`,
  `phaseFrameTest_shift`, `imageSignTest_shift`, `addressesTest_shift`, and
  in general the `_cong` lemmas for numerators congruent modulo `2 den`).
  A negative rational angle is represented by its residue
  `num + 2 t den ≥ 0`, so the natural numerators cover every rational
  angle.

What is proved, about the tests:

* Lemma 8, on the sign function: (F2) in elimination form is (F2) as stated
  (`sectorConsistent_iff`); under it the sign is well defined
  (`signedIn_unique`, `sectorSign_complete`); the empty frame gives the
  stabilizer group (`frameSign_nil`, Lemma 1 as its case `F = ∅`); and
  `S(C) ⊆ S_F(C)` (`stabSign_refines_frameSign`).
* The tests of Rows C–F: `preservesFrameTest` (Lemma 9), `phaseFrameTest`
  (Lemma 10), `imageSignTest` and `imageQuarterTest` (Lemma 11, cases 2 and
  1), and `addressesTest` (*Addressability*). With the empty frame Row C's
  test is Row A's (`preservesFrameTest_nil`).
* Invariance (§4.53 item 5): under `≡` on one qubit list
  (`frameSign_equiv` and the `_equiv` lemmas of the tests), under the set
  of frame entries, hence the order of the list (`frameSign_eq_of_entries`,
  `frameSign_perm`), and under simultaneous relabeling (`frameSign_relabel`
  and the `_relabel` lemmas).
* Positive carry cells across `C-SKIP` (`*_skip`), `C-ADD-CHECK`
  (`preservesFrame_addCheck`, `phaseFrame_addCheck`, `imageSign_addCheck`,
  `imageQuarter_addCheck`, `addresses_addCheck`), with the inclusion
  `S_F(C) ⊆ S_{F'}(C')` derived when the transport keeps every entry
  (`frameSign_refines_addCheck`), and `C-SEQUENCE` by composition
  (`FrameRun.carry`; `preserves_run`, `preservesFrame_run`,
  `phaseFrame_run`, `imageSign_run`, `addresses_run`).
* The counterexamples of §4.37: `C-DELETE-CHECK` for Rows C–F
  (`frameRows_deletion_counterexample`) and `C-ADD-CHECK` cases 2 and 1
  (`frameRows_addCheck_case2_counterexample`,
  `frame_addCheck_case1_inconsistent`).

Restriction. `FrameRun` has constructors for `skip`, additions, and
sequencing only: no claim of Rows A or C–F is carried across
`C-DELETE-CHECK`, `E-GRAFT`, a unary Gate 6 command, or `C-COLUMN-CNOT`.

Boundary. As in `GateRealization.lean`, there is no Hilbert space here. The
equivalence of each predicate of §2h with its test (Lemmas 5–11) has its
group half in `GateFrameGroup.lean`, and its predicate half in the finite
operator model of `PauliModel.lean` and `PauliModelConverse.lean` (§4.93),
in both directions. What is mechanized here is the tests, the frame group's
sign function, and the cells of the tests.
-/

namespace CodeCalculus.GateRows

/-! ## Span over a list of vectors -/

/-- `t` is an `F₂` combination of the vectors `vs`, each of length `n`. -/
def InSpanV (n : Nat) (vs : List (List Bool)) (t : List Bool) : Prop :=
  ∃ cs : List Bool, cs.length = vs.length ∧ combineRows n vs cs = t

/-- The decision of `InSpanV` by enumeration of the coefficients. -/
def inSpanVBool (n : Nat) (vs : List (List Bool)) (t : List Bool) : Bool :=
  (allBoolLists vs.length).any (fun cs => combineRows n vs cs == t)

theorem inSpanVBool_iff (n : Nat) (vs : List (List Bool)) (t : List Bool) :
    inSpanVBool n vs t = true ↔ InSpanV n vs t := by
  simp only [inSpanVBool, InSpanV, List.any_eq_true, beq_iff_eq, mem_allBoolLists]

theorem InSpanV.zero (n : Nat) (vs : List (List Bool)) :
    InSpanV n vs (List.replicate n false) :=
  ⟨List.replicate vs.length false, List.length_replicate, combineRows_zero_coeffs n vs⟩

theorem InSpanV.xor {n : Nat} {vs : List (List Bool)} (hv : ∀ v ∈ vs, v.length = n)
    {a b : List Bool} (ha : InSpanV n vs a) (hb : InSpanV n vs b) :
    InSpanV n vs (xorVec a b) := by
  obtain ⟨ca, hca, heqa⟩ := ha
  obtain ⟨cb, hcb, heqb⟩ := hb
  refine ⟨List.zipWith (· != ·) ca cb, ?_, ?_⟩
  · rw [List.length_zipWith, hca, hcb, Nat.min_self]
  · rw [combineRows_zipWith_bne n vs hv ca cb hca hcb, heqa, heqb]

theorem InSpanV.gen {n : Nat} : ∀ {vs : List (List Bool)} {v : List Bool},
    v ∈ vs → v.length = n → InSpanV n vs v
  | w :: ws, v, hm, hl => by
      rcases List.mem_cons.mp hm with h | h
      · subst h
        refine ⟨true :: List.replicate ws.length false, by simp, ?_⟩
        show xorVec v (combineRows n ws (List.replicate ws.length false)) = v
        rw [combineRows_zero_coeffs, xorVec_replicate_false_right n v hl]
      · obtain ⟨cs, hcs, he⟩ := InSpanV.gen h hl
        exact ⟨false :: cs, by simp [hcs], he⟩

theorem InSpanV.trans {n : Nat} {B : List (List Bool)} (hB : ∀ v ∈ B, v.length = n) :
    ∀ {A : List (List Bool)} {t : List Bool}, InSpanV n A t →
      (∀ v ∈ A, InSpanV n B v) → InSpanV n B t
  | [], t, ⟨cs, _, ht⟩, _ => by
      rw [← ht]
      cases cs <;> exact InSpanV.zero n B
  | _ :: _, _, ⟨[], hl, _⟩, _ => nomatch hl
  | a :: as, t, ⟨c :: cs, hl, ht⟩, h => by
      have hrest : InSpanV n B (combineRows n as cs) :=
        InSpanV.trans hB ⟨cs, Nat.add_right_cancel hl, rfl⟩
          (fun v hv => h v (List.mem_cons_of_mem a hv))
      rw [← ht]
      cases c
      · exact hrest
      · exact InSpanV.xor hB (h a List.mem_cons_self) hrest

/-- The span grows with the set of vectors. -/
theorem InSpanV.mono {n : Nat} {A B : List (List Bool)} (hB : ∀ v ∈ B, v.length = n)
    (hsub : ∀ v ∈ A, v ∈ B) {t : List Bool} (h : InSpanV n A t) : InSpanV n B t :=
  InSpanV.trans hB h (fun v hv => InSpanV.gen (hsub v hv) (hB v (hsub v hv)))

/-! ## Signed generators -/

/-- A signed generator `(v, b)` as one vector: `v` followed by the sign bit. -/
def aug (g : List Bool × Bool) : List Bool := g.1 ++ [g.2]

theorem combineRows_aug (n : Nat) : ∀ (gs : List (List Bool × Bool)) (cs : List Bool),
    (∀ g ∈ gs, g.1.length = n) →
    combineRows (n + 1) (gs.map aug) cs =
      combineRows n (gs.map Prod.fst) cs ++ [parityOn (gs.map Prod.snd) cs]
  | [], cs, _ => by cases cs <;> simp [combineRows, parityOn, List.replicate_succ']
  | g :: gs, [], _ => by simp [combineRows, parityOn, List.replicate_succ']
  | g :: gs, true :: cs, h => by
      have ih := combineRows_aug n gs cs (fun g' hg => h g' (List.mem_cons_of_mem _ hg))
      have hlen : g.1.length = (combineRows n (gs.map Prod.fst) cs).length := by
        rw [h g List.mem_cons_self, combineRows_length]
        intro v hv
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hv
        exact h g' (List.mem_cons_of_mem _ hg')
      show xorVec (aug g) (combineRows (n + 1) (gs.map aug) cs) =
        xorVec g.1 (combineRows n (gs.map Prod.fst) cs) ++
          [Bool.xor g.2 (parityOn (gs.map Prod.snd) cs)]
      rw [ih, aug, xorVec_append _ _ _ _ hlen]
      rfl
  | g :: gs, false :: cs, h =>
      combineRows_aug n gs cs (fun g' hg => h g' (List.mem_cons_of_mem _ hg))

theorem parityOn_of_all_false : ∀ (l T : List Bool), (∀ x ∈ l, x = false) → parityOn l T = false
  | [], T, _ => by cases T <;> rfl
  | _ :: _, [], _ => rfl
  | x :: l, true :: T, h => by
      show Bool.xor x (parityOn l T) = false
      rw [h x List.mem_cons_self,
        parityOn_of_all_false l T (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      rfl
  | _ :: l, false :: T, h =>
      parityOn_of_all_false l T (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-! ## The frame group (Lemma 8)

A frame is a logical-witness field (`LogRep` list) read through its
eigenvalues. Its group `S_F(C)` is generated by the displayed rows (sign
`+1`) and the signed entry operators `ε_e f_e`. Because every generator is a
pure `X` or a pure `Z` operator, an element is `χ X(a) Z(b)`, where `a` with
the sign bit of its `X` factors lies in the span of the signed `X`
generators, and likewise for `b`. `SignedIn s F σ v b` is that span
membership, decided by `signedInBool`: elimination over `F₂` with one sign
bit per generator. -/

/-- A frame: a logical-witness field supplied with the state as a parameter. -/
abbrev Frame := List LogRep

/-- The signed generators of the `σ`-part of the frame group: the displayed
    `σ`-rows with sign `+1`, then the `σ`-entries with their eigenvalues. -/
def sectorGens (s : CodeState) (F : Frame) (σ : Sector) : List (List Bool × Bool) :=
  (sectorRows s σ).map (fun r => (rowVector s.Q r, false)) ++
    (F.filter (fun e => decide (e.sector = σ))).map (fun e => (e.vec, e.sign))

/-- `v`, with sign bit `b`, is a signed combination of the `σ`-generators. -/
def SignedIn (s : CodeState) (F : Frame) (σ : Sector) (v : List Bool) (b : Bool) : Prop :=
  InSpanV (s.Q.length + 1) ((sectorGens s F σ).map aug) (v ++ [b])

/-- The decision of `SignedIn`. -/
def signedInBool (s : CodeState) (F : Frame) (σ : Sector) (v : List Bool) (b : Bool) : Bool :=
  inSpanVBool (s.Q.length + 1) ((sectorGens s F σ).map aug) (v ++ [b])

theorem signedInBool_iff (s : CodeState) (F : Frame) (σ : Sector) (v : List Bool) (b : Bool) :
    signedInBool s F σ v b = true ↔ SignedIn s F σ v b :=
  inSpanVBool_iff _ _ _

theorem sectorGens_len {s : CodeState} {F : Frame} (hF : LogField.LenOK s F) (σ : Sector) :
    ∀ g ∈ sectorGens s F σ, g.1.length = s.Q.length := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    exact rowVector_length s.Q r
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact hF e (List.mem_filter.mp he).1

theorem augGens_len {s : CodeState} {F : Frame} (hF : LogField.LenOK s F) (σ : Sector) :
    ∀ v ∈ (sectorGens s F σ).map aug, v.length = s.Q.length + 1 := by
  intro v hv
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hv
  simp [aug, sectorGens_len hF σ g hg]

/-- `SignedIn` as a combination with its parity of signs. -/
theorem signedIn_iff {s : CodeState} {F : Frame} (hF : LogField.LenOK s F) (σ : Sector)
    (v : List Bool) (b : Bool) :
    SignedIn s F σ v b ↔ ∃ cs : List Bool, cs.length = (sectorGens s F σ).length ∧
      combineRows s.Q.length ((sectorGens s F σ).map Prod.fst) cs = v ∧
      parityOn ((sectorGens s F σ).map Prod.snd) cs = b := by
  unfold SignedIn InSpanV
  rw [List.length_map]
  constructor
  · rintro ⟨cs, hl, he⟩
    rw [combineRows_aug _ _ _ (sectorGens_len hF σ)] at he
    obtain ⟨h1, h2⟩ := List.append_inj' he rfl
    exact ⟨cs, hl, h1, List.head_eq_of_cons_eq h2⟩
  · rintro ⟨cs, hl, h1, h2⟩
    exact ⟨cs, hl, by rw [combineRows_aug _ _ _ (sectorGens_len hF σ), h1, h2]⟩

theorem signedIn_length {s : CodeState} {F : Frame} (hF : LogField.LenOK s F) {σ : Sector}
    {v : List Bool} {b : Bool} (h : SignedIn s F σ v b) : v.length = s.Q.length := by
  obtain ⟨cs, _, h1, _⟩ := (signedIn_iff hF σ v b).mp h
  rw [← h1]
  apply combineRows_length
  intro w hw
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
  exact sectorGens_len hF σ g hg

/-- (F2) for the sector `σ`, in elimination form: `-I` is not a signed
    combination of the `σ`-generators, that is, no set of `σ`-entries whose
    vectors sum into the span of the displayed `σ`-rows has eigenvalue
    product `-1`. -/
def SectorConsistent (s : CodeState) (F : Frame) (σ : Sector) : Prop :=
  ¬ SignedIn s F σ (List.replicate s.Q.length false) true

/-- Lemma 8, the sign is well defined: under (F2) a vector has at most one
    sign in the frame group. -/
theorem signedIn_unique {s : CodeState} {F : Frame} (hF : LogField.LenOK s F) {σ : Sector}
    (hc : SectorConsistent s F σ) {v : List Bool} {a b : Bool}
    (ha : SignedIn s F σ v a) (hb : SignedIn s F σ v b) : a = b := by
  have hx := InSpanV.xor (augGens_len hF σ) ha hb
  have hv : v.length = s.Q.length := signedIn_length hF ha
  rw [xorVec_append v v [a] [b] rfl, xorVec_self_eq, hv] at hx
  cases a <;> cases b
  · rfl
  · exact absurd hx hc
  · exact absurd hx hc
  · rfl

/-- The sign of `v` in the `σ`-part of the frame group, if it has one. -/
def sectorSign (s : CodeState) (F : Frame) (σ : Sector) (v : List Bool) : Option Bool :=
  if signedInBool s F σ v false then some false
  else if signedInBool s F σ v true then some true else none

theorem sectorSign_sound {s : CodeState} {F : Frame} {σ : Sector} {v : List Bool} {a : Bool}
    (h : sectorSign s F σ v = some a) : SignedIn s F σ v a := by
  unfold sectorSign at h
  cases h0 : signedInBool s F σ v false
  · cases h1 : signedInBool s F σ v true
    · rw [h0, h1] at h
      cases h
    · rw [h0, h1] at h
      cases h
      exact (signedInBool_iff _ _ _ _ _).mp h1
  · rw [h0] at h
    cases h
    exact (signedInBool_iff _ _ _ _ _).mp h0

theorem sectorSign_complete {s : CodeState} {F : Frame} (hF : LogField.LenOK s F) {σ : Sector}
    (hc : SectorConsistent s F σ) {v : List Bool} {a : Bool} (h : SignedIn s F σ v a) :
    sectorSign s F σ v = some a := by
  have ht := (signedInBool_iff _ _ _ _ _).mpr h
  unfold sectorSign
  cases a
  · rw [ht]
    rfl
  · have hf : signedInBool s F σ v false = false := by
      cases hb : signedInBool s F σ v false
      · rfl
      · exact absurd (signedIn_unique hF hc ((signedInBool_iff _ _ _ _ _).mp hb) h) (by decide)
    rw [hf, ht]
    rfl

theorem sectorSign_congr {s s' : CodeState} {F F' : Frame} {σ σ' : Sector} {v : List Bool}
    (h : ∀ b, SignedIn s F σ v b ↔ SignedIn s' F' σ' v b) :
    sectorSign s F σ v = sectorSign s' F' σ' v := by
  have e : ∀ b, signedInBool s F σ v b = signedInBool s' F' σ' v b := fun b =>
    Bool.eq_iff_iff.mpr ((signedInBool_iff _ _ _ _ _).trans
      ((h b).trans (signedInBool_iff _ _ _ _ _).symm))
  unfold sectorSign
  rw [e false, e true]

/-- The sign of `i^k X(a) Z(b)` from the signs of its two parts. -/
def joinSign (k : Nat) : Option Bool → Option Bool → Option Bool
  | some a, some b => some (Bool.xor (k % 4 == 2) (Bool.xor a b))
  | _, _ => none

/-- The sign function of the frame group `S_F(C)` (Lemma 8): `c (i^k X(a) Z(b))`
    is in the group when `k` is even and `a`, `b` have signs in their
    sector parts. -/
def frameSign (s : CodeState) (F : Frame) : SignFn := fun p =>
  if p.k % 2 == 0 then joinSign p.k (sectorSign s F Sector.X p.x) (sectorSign s F Sector.Z p.z)
  else none

/-- The frame group grows when every signed combination of the parent's
    generators is one of the child's, and the child's frame is consistent. -/
theorem frameSign_refines {s t : CodeState} {F F' : Frame} (hF' : LogField.LenOK t F')
    (hc : ∀ σ, SectorConsistent t F' σ)
    (h : ∀ σ v b, SignedIn s F σ v b → SignedIn t F' σ v b) :
    Refines (frameSign s F) (frameSign t F') := by
  intro p c hp
  unfold frameSign at hp ⊢
  cases hk : (p.k % 2 == 0)
  · rw [if_neg (by rw [hk]; decide)] at hp
    cases hp
  · rw [if_pos hk] at hp
    rw [if_pos rfl]
    cases ha : sectorSign s F Sector.X p.x with
    | none =>
        rw [ha] at hp
        cases hp
    | some a =>
        cases hb : sectorSign s F Sector.Z p.z with
        | none =>
            rw [ha, hb] at hp
            cases hp
        | some b =>
            rw [ha, hb] at hp
            rw [sectorSign_complete hF' (hc _) (h _ _ _ (sectorSign_sound ha)),
              sectorSign_complete hF' (hc _) (h _ _ _ (sectorSign_sound hb))]
            exact hp

/-- Signed membership transfers to a state with more rows and a frame with
    more entries. -/
theorem signedIn_mono {s t : CodeState} {F F' : Frame} {σ : Sector} (hQ : s.Q = t.Q)
    (hF' : LogField.LenOK t F') (hrows : ∀ r ∈ sectorRows s σ, r ∈ sectorRows t σ)
    (hent : ∀ e ∈ F, e.sector = σ → e ∈ F') {v : List Bool} {b : Bool}
    (h : SignedIn s F σ v b) : SignedIn t F' σ v b := by
  unfold SignedIn at h ⊢
  rw [hQ] at h
  refine InSpanV.mono (augGens_len hF' σ) ?_ h
  intro w hw
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
  apply List.mem_map_of_mem
  rcases List.mem_append.mp hg with h1 | h1
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h1
    rw [hQ]
    exact List.mem_append_left _ (List.mem_map_of_mem (hrows r hr))
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
    have he' := List.mem_filter.mp he
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨hent e he'.1 (of_decide_eq_true he'.2), he'.2⟩))

theorem sectorGens_nil (s : CodeState) (σ : Sector) :
    sectorGens s [] σ = (sectorRows s σ).map (fun r => (rowVector s.Q r, false)) := by
  simp [sectorGens]

theorem lenOK_nil (s : CodeState) : LogField.LenOK s [] := fun _ he => absurd he List.not_mem_nil

/-- With no entries, signed membership is span membership with sign `+1`. -/
theorem signedIn_nil (s : CodeState) (σ : Sector) (v : List Bool) (b : Bool) :
    SignedIn s [] σ v b ↔ inSpanRows s.Q (sectorRows s σ) v ∧ b = false := by
  rw [signedIn_iff (lenOK_nil s), sectorGens_nil, List.length_map]
  have hz : ∀ cs, parityOn (((sectorRows s σ).map (fun r => (rowVector s.Q r, false))).map
      Prod.snd) cs = false :=
    fun cs => parityOn_of_all_false _ cs (fun x hx => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hg
      rfl)
  have hf : ((sectorRows s σ).map (fun r => (rowVector s.Q r, false))).map Prod.fst =
      (sectorRows s σ).map (rowVector s.Q) := by
    rw [List.map_map]
    rfl
  rw [hf]
  constructor
  · rintro ⟨cs, hl, h1, h2⟩
    exact ⟨⟨cs, hl, h1⟩, by rw [← h2, hz]⟩
  · rintro ⟨⟨cs, hl, h1⟩, rfl⟩
    exact ⟨cs, hl, h1, hz cs⟩

theorem sectorSign_nil (s : CodeState) (σ : Sector) (v : List Bool) :
    sectorSign s [] σ v =
      if inSpanRowsBool s.Q (sectorRows s σ) v then some false else none := by
  have h0 : signedInBool s [] σ v false = inSpanRowsBool s.Q (sectorRows s σ) v :=
    Bool.eq_iff_iff.mpr ((signedInBool_iff _ _ _ _ _).trans ((signedIn_nil _ _ _ _).trans
      (by rw [inSpanRowsBool_iff]; exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩)))
  have h1 : signedInBool s [] σ v true = false := by
    cases h : signedInBool s [] σ v true
    · rfl
    · exact absurd ((signedIn_nil _ _ _ _).mp ((signedInBool_iff _ _ _ _ _).mp h)).2 (by decide)
  unfold sectorSign
  rw [h0, h1]
  cases inSpanRowsBool s.Q (sectorRows s σ) v <;> rfl

/-- Lemma 1 is the case `F = ∅` of Lemma 8: the frame group of the empty
    frame is the stabilizer group. -/
theorem frameSign_nil (s : CodeState) : frameSign s [] = stabSign s := by
  funext p
  unfold frameSign stabSign
  rw [sectorSign_nil, sectorSign_nil]
  cases p.k % 2 == 0 <;> cases inSpanRowsBool s.Q (sectorRows s Sector.X) p.x <;>
    cases inSpanRowsBool s.Q (sectorRows s Sector.Z) p.z <;> simp [joinSign]

/-- `S(C) ⊆ S_F(C)` for a frame satisfying (F2). -/
theorem stabSign_refines_frameSign {s : CodeState} {F : Frame} (hF : LogField.LenOK s F)
    (hc : ∀ σ, SectorConsistent s F σ) : Refines (stabSign s) (frameSign s F) := by
  rw [← frameSign_nil]
  exact frameSign_refines hF hc (fun _ _ _ h =>
    signedIn_mono rfl hF (fun r hr => hr) (fun e he => absurd he List.not_mem_nil) h)

theorem eq_of_xorVec_zero' (n : Nat) (a b : List Bool) (ha : a.length = n) (hb : b.length = n)
    (h : xorVec a b = List.replicate n false) : a = b := by
  have h1 := xorVec_cancel_right a b (by rw [ha, hb])
  rw [h, xorVec_replicate_false_left n b hb] at h1
  exact h1.symm

theorem parityOn_append : ∀ (l1 c1 l2 c2 : List Bool), c1.length = l1.length →
    parityOn (l1 ++ l2) (c1 ++ c2) = Bool.xor (parityOn l1 c1) (parityOn l2 c2)
  | [], [], l2, c2, _ => (Bool.false_xor (parityOn l2 c2)).symm
  | _ :: _, [], _, _, h => nomatch h
  | [], _ :: _, _, _, h => nomatch h
  | x :: l1, true :: c1, l2, c2, h => by
      show Bool.xor x (parityOn (l1 ++ l2) (c1 ++ c2)) =
        Bool.xor (Bool.xor x (parityOn l1 c1)) (parityOn l2 c2)
      rw [parityOn_append l1 c1 l2 c2 (Nat.add_right_cancel h), Bool.xor_assoc]
  | _ :: l1, false :: c1, l2, c2, h => parityOn_append l1 c1 l2 c2 (Nat.add_right_cancel h)

/-- The `σ`-entries of a frame. -/
def sectorEntries (F : Frame) (σ : Sector) : Frame := F.filter (fun e => decide (e.sector = σ))

/-- (F2) for the sector `σ` as `spec/STATE_MODEL.md` §1a states it: every set
    `E` of `σ`-entries whose vectors sum into the span of the displayed
    `σ`-rows has eigenvalue product `+1`. -/
def F2Literal (s : CodeState) (F : Frame) (σ : Sector) : Prop :=
  ∀ E : List Bool, E.length = (sectorEntries F σ).length →
    inSpanRows s.Q (sectorRows s σ)
      (combineRows s.Q.length ((sectorEntries F σ).map LogRep.vec) E) →
    parityOn ((sectorEntries F σ).map LogRep.sign) E = false

theorem sectorGens_fst (s : CodeState) (F : Frame) (σ : Sector) :
    (sectorGens s F σ).map Prod.fst =
      (sectorRows s σ).map (rowVector s.Q) ++ (sectorEntries F σ).map LogRep.vec := by
  unfold sectorGens sectorEntries
  rw [List.map_append, List.map_map, List.map_map]
  rfl

theorem sectorGens_snd (s : CodeState) (F : Frame) (σ : Sector) :
    (sectorGens s F σ).map Prod.snd =
      (sectorRows s σ).map (fun _ => false) ++ (sectorEntries F σ).map LogRep.sign := by
  unfold sectorGens sectorEntries
  rw [List.map_append, List.map_map, List.map_map]
  rfl

/-- The elimination form of (F2) is (F2) as stated. -/
theorem sectorConsistent_iff {s : CodeState} {F : Frame} (hF : LogField.LenOK s F)
    (σ : Sector) : SectorConsistent s F σ ↔ F2Literal s F σ := by
  have hR : ∀ v ∈ (sectorRows s σ).map (rowVector s.Q), v.length = s.Q.length := by
    intro v hv
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
    exact rowVector_length s.Q r
  have hE : ∀ v ∈ (sectorEntries F σ).map LogRep.vec, v.length = s.Q.length := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    exact hF e (List.mem_filter.mp he).1
  have hfalse : ∀ c, parityOn ((sectorRows s σ).map (fun _ => false)) c = false :=
    fun c => parityOn_of_all_false _ c (fun x hx => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      rfl)
  have hglen : (sectorGens s F σ).length = (sectorRows s σ).length + (sectorEntries F σ).length := by
    unfold sectorGens sectorEntries
    rw [List.length_append, List.length_map, List.length_map]
  unfold SectorConsistent
  rw [signedIn_iff hF, sectorGens_fst, sectorGens_snd, hglen]
  constructor
  · intro hc E hEl hspan
    obtain ⟨cr, hcr, heq⟩ := hspan
    cases hp : parityOn ((sectorEntries F σ).map LogRep.sign) E
    · rfl
    · refine absurd ⟨cr ++ E, by rw [List.length_append, hcr, hEl], ?_, ?_⟩ hc
      · rw [combineRows_append _ _ _ _ _ hR hE (by rw [hcr, List.length_map])
          (by rw [hEl, List.length_map]), heq, xorVec_self_eq,
          combineRows_length _ _ _ hE]
      · rw [parityOn_append _ _ _ _ (by rw [hcr, List.length_map]), hfalse, hp]
        rfl
  · rintro hL ⟨cs, hl, hcomb, hpar⟩
    have h1 : (cs.take (sectorRows s σ).length).length = ((sectorRows s σ).map (rowVector s.Q)).length := by
      rw [List.length_take, List.length_map]
      omega
    have h2 : (cs.drop (sectorRows s σ).length).length = (sectorEntries F σ).length := by
      rw [List.length_drop]
      omega
    rw [← List.take_append_drop (sectorRows s σ).length cs] at hcomb hpar
    rw [combineRows_append _ _ _ _ _ hR hE h1 (by rw [h2, List.length_map])] at hcomb
    have heq := eq_of_xorVec_zero' s.Q.length _ _ (combineRows_length _ _ _ hR)
      (combineRows_length _ _ _ hE) hcomb
    have hz := hL _ h2 ⟨_, by rw [h1, List.length_map], heq⟩
    rw [parityOn_append _ _ _ _ (by rw [h1, List.length_map, List.length_map]), hfalse, hz] at hpar
    cases hpar

/-- (F2) for both sectors, decided. -/
def consistentF2Bool (s : CodeState) (F : Frame) : Bool :=
  !signedInBool s F Sector.X (List.replicate s.Q.length false) true &&
    !signedInBool s F Sector.Z (List.replicate s.Q.length false) true

theorem consistentF2Bool_iff (s : CodeState) (F : Frame) :
    consistentF2Bool s F = true ↔ ∀ σ, SectorConsistent s F σ := by
  unfold consistentF2Bool SectorConsistent
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
  constructor
  · rintro ⟨hx, hz⟩ σ hs
    cases σ
    · rw [(signedInBool_iff _ _ _ _ _).mpr hs] at hx
      cases hx
    · rw [(signedInBool_iff _ _ _ _ _).mpr hs] at hz
      cases hz
  · intro h
    refine ⟨?_, ?_⟩
    · cases hb : signedInBool s F Sector.X (List.replicate s.Q.length false) true
      · rfl
      · exact absurd ((signedInBool_iff _ _ _ _ _).mp hb) (h Sector.X)
    · cases hb : signedInBool s F Sector.Z (List.replicate s.Q.length false) true
      · rfl
      · exact absurd ((signedInBool_iff _ _ _ _ _).mp hb) (h Sector.Z)

/-- (F1): every `X`-entry and every `Z`-entry have even overlap, so the entry
    operators commute pairwise. -/
def F1Bool (F : Frame) : Bool :=
  F.all (fun e => F.all (fun e' =>
    !(decide (e.sector = Sector.X) && decide (e'.sector = Sector.Z)) ||
      dotPar e.vec e'.vec % 2 == 0))

/-- The frame is consistent on the state: (F1) and (F2). -/
def consistentBool (s : CodeState) (F : Frame) : Bool := F1Bool F && consistentF2Bool s F

/-! ## Adding a check: the inclusion of frame groups -/

/-- `S_F(C) ⊆ S_{F'}(C')` across `C-ADD-CHECK` when the transported frame
    keeps every entry and is consistent on the child (the sufficient
    condition stated after the §2h transition table). -/
theorem frameSign_refines_addCheck {σ : Sector} {S : List Nat} {s t : CodeState}
    {F F' : Frame} (h : Eval (Command.addStab σ S) s t) (hkeep : ∀ e ∈ F, e ∈ F')
    (hF' : LogField.LenOK t F') (hc : ∀ τ, SectorConsistent t F' τ) :
    Refines (frameSign s F) (frameSign t F') := by
  have ht := eval_add_eq h
  subst ht
  exact frameSign_refines hF' hc (fun τ _ _ hs =>
    signedIn_mono (s := s) (t := addState s σ S) (F := F) rfl hF'
    (fun r hr => (sectorRows_sublist_add s σ S τ).subset hr) (fun e he _ => hkeep e he) hs)

/-! ## Invariance (§4.53, item 5) -/

/-- The frame group reads the frame only through the set of its entries:
    the order of the list and repetitions are not read. -/
theorem frameSign_eq_of_entries {s : CodeState} {F F' : Frame} (hF : LogField.LenOK s F)
    (hF' : LogField.LenOK s F') (h : ∀ e, e ∈ F ↔ e ∈ F') :
    frameSign s F = frameSign s F' := by
  have hs : ∀ σ v b, SignedIn s F σ v b ↔ SignedIn s F' σ v b := fun _ _ _ =>
    ⟨signedIn_mono rfl hF' (fun r hr => hr) (fun e he _ => (h e).mp he),
     signedIn_mono rfl hF (fun r hr => hr) (fun e he _ => (h e).mpr he)⟩
  funext p
  unfold frameSign
  rw [sectorSign_congr (hs Sector.X p.x), sectorSign_congr (hs Sector.Z p.z)]

/-- In particular the order of the frame list is not read. -/
theorem frameSign_perm {s : CodeState} {F F' : Frame} (hF : LogField.LenOK s F)
    (hp : F.Perm F') : frameSign s F = frameSign s F' :=
  frameSign_eq_of_entries hF (fun e he => hF e (hp.mem_iff.mpr he)) (fun _ => hp.mem_iff)

theorem sectorRows_mem_of_equiv {a b : CodeState} (h : a ≡ b) {σ : Sector} {r : Row}
    (hr : r ∈ sectorRows a σ) : r ∈ sectorRows b σ := by
  have hm := List.mem_filter.mp hr
  exact List.mem_filter.mpr
    ⟨(row_contains_iff_mem _ _).mp ((h.2.1 r).mp ((row_contains_iff_mem _ _).mpr hm.1)), hm.2⟩

/-- `≡`-equal states on one qubit list have one frame group. The qubit list
    is compared as a list because gate and frame vectors are indexed by the
    positions of `Q`. -/
theorem frameSign_equiv {a b : CodeState} {F : Frame} (hQ : a.Q = b.Q) (h : a ≡ b)
    (hF : LogField.LenOK a F) : frameSign a F = frameSign b F := by
  have hFb : LogField.LenOK b F := fun e he => by rw [hF e he, hQ]
  have hs : ∀ σ v c, SignedIn a F σ v c ↔ SignedIn b F σ v c := fun _ _ _ =>
    ⟨signedIn_mono hQ hFb (fun _ hr => sectorRows_mem_of_equiv h hr) (fun _ he _ => he),
     signedIn_mono hQ.symm hF (fun _ hr => sectorRows_mem_of_equiv (codeStateEquiv_symm h) hr)
      (fun _ he _ => he)⟩
  funext p
  unfold frameSign
  rw [sectorSign_congr (hs Sector.X p.x), sectorSign_congr (hs Sector.Z p.z)]

theorem stabSign_equiv {a b : CodeState} (hQ : a.Q = b.Q) (h : a ≡ b) :
    stabSign a = stabSign b := by
  rw [← frameSign_nil, ← frameSign_nil]
  exact frameSign_equiv hQ h (lenOK_nil a)

theorem preservesIn_equiv (G : SignFn) (gate : Gate) {a b : CodeState} (hQ : a.Q = b.Q)
    (h : a ≡ b) : preservesIn G a gate = preservesIn G b gate := by
  unfold preservesIn
  rw [hQ]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  exact ⟨fun H r hr => H r ((row_contains_iff_mem _ _).mp
      ((h.2.1 r).mpr ((row_contains_iff_mem _ _).mpr hr))),
    fun H r hr => H r ((row_contains_iff_mem _ _).mp
      ((h.2.1 r).mp ((row_contains_iff_mem _ _).mpr hr)))⟩

theorem sectorRows_relabel (s : CodeState) (π : List (Nat × Nat)) (σ : Sector) :
    sectorRows (relabelState s π) σ = (sectorRows s σ).map (relabelRow π) := by
  unfold sectorRows relabelState
  rw [List.filter_map]
  rfl

theorem sectorGens_relabel {s : CodeState} {π : List (Nat × Nat)} (hok : relabel_ok s π)
    (hsub : ∀ r ∈ s.rows, ∀ q ∈ r.support, q ∈ s.Q) (F : Frame) (σ : Sector) :
    sectorGens (relabelState s π) F σ = sectorGens s F σ := by
  unfold sectorGens
  rw [sectorRows_relabel, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  show (rowVector (s.Q.map (relabelLabel π)) (relabelRow π r), false) = (rowVector s.Q r, false)
  rw [rowVector_relabel hok (hsub r (List.mem_filter.mp hr).1)]

/-- Simultaneous relabeling (`P-RELABEL`). Gate, frame, and target vectors are
    indexed by the positions of `Q`, and `relabelState` maps `Q` in place, so
    the relabeled gate `σ U`, frame `σ F`, and target `σ P` have the same
    vectors: the frame group of the relabeled state is the parent's. -/
theorem frameSign_relabel {s : CodeState} {π : List (Nat × Nat)} (hok : relabel_ok s π)
    (hsub : ∀ r ∈ s.rows, ∀ q ∈ r.support, q ∈ s.Q) (F : Frame) :
    frameSign (relabelState s π) F = frameSign s F := by
  have hl : (relabelState s π).Q.length = s.Q.length := List.length_map _
  funext p
  unfold frameSign sectorSign signedInBool
  rw [sectorGens_relabel hok hsub, sectorGens_relabel hok hsub, hl]

theorem stabSign_relabel {s : CodeState} {π : List (Nat × Nat)} (hok : relabel_ok s π)
    (hsub : ∀ r ∈ s.rows, ∀ q ∈ r.support, q ∈ s.Q) :
    stabSign (relabelState s π) = stabSign s := by
  rw [← frameSign_nil, ← frameSign_nil]
  exact frameSign_relabel hok hsub []

theorem preservesIn_relabel (G : SignFn) (gate : Gate) {s : CodeState} {π : List (Nat × Nat)}
    (hok : relabel_ok s π) (hsub : ∀ r ∈ s.rows, ∀ q ∈ r.support, q ∈ s.Q) :
    preservesIn G (relabelState s π) gate = preservesIn G s gate := by
  have hl : (relabelState s π).Q.length = s.Q.length := List.length_map _
  unfold preservesIn
  rw [hl]
  show (s.rows.map (relabelRow π)).all _ = _
  rw [List.all_map]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  have he : ∀ r ∈ s.rows, rowPauli (relabelState s π).Q (relabelRow π r) = rowPauli s.Q r := by
    intro r hr
    unfold rowPauli
    rw [hl]
    show sectorPauli s.Q.length r.sector (rowVector (s.Q.map (relabelLabel π)) (relabelRow π r)) = _
    rw [rowVector_relabel hok (hsub r hr)]
  constructor
  · intro H r hr
    have := H r hr
    simp only [Function.comp] at this
    rw [he r hr] at this
    exact this
  · intro H r hr
    simp only [Function.comp]
    rw [he r hr]
    exact H r hr

/-! ## The tests of Rows C to F -/

/-- The operator `f_e` of a frame entry. -/
def entryPauli (n : Nat) (e : LogRep) : Pauli := sectorPauli n e.sector e.vec

/-- Row C's test for `preserves_U(C | F)` (Lemma 9): Row A's test against the
    frame group. -/
def preservesFrameTest (s : CodeState) (F : Frame) (gate : Gate) : Bool :=
  preservesIn (frameSign s F) s gate

/-- Row D's test for `phase_U(C | F) = exp(i π r / den)` (Lemma 10). -/
def phaseFrameTest (s : CodeState) (F : Frame) (gate : Gate) (r : Int) : Bool :=
  phaseTest (frameSign s F) s.Q.length gate r

/-- Row E's test, case 2 of Lemma 11: `image_U(C; e) ≡ η f_e` with `neg` for
    `η = -1`, at every rational angle. -/
def imageSignTest (s : CodeState) (gate : Gate) (e : LogRep) (neg : Bool) : Bool :=
  imageScalarTest (stabSign s) s.Q.length gate (entryPauli s.Q.length e) neg

/-- Every angle of the gate is `π/4`. -/
def quarterAngles (gate : Gate) : Bool := gate.gens.all (fun g => 4 * g.num == gate.den)

/-- `i ε G` for one generator: `exp(i ε (π/2) G)`. -/
def Gen.quarter (g : Gen) : Pauli := { g.op with k := g.op.k + (if g.neg then 3 else 1) }

/-- `V_P = ∏_{j ∈ J(P)} i ε_j G_j`. -/
def vOp (n : Nat) (gate : Gate) (p : Pauli) : Pauli :=
  (anticommutingGens gate p).foldr (fun g acc => Pauli.mul g.quarter acc) (Pauli.one n)

/-- The inverse of `i^k X(a) Z(b)`: `i^{-k} (-1)^{|a ∩ b|} X(a) Z(b)`. -/
def Pauli.inv (p : Pauli) : Pauli := ⟨(4 - p.k % 4) + 2 * dotPar p.z p.x, p.x, p.z⟩

/-- Row E's test, case 1 of Lemma 11, for a gate whose angles are all `π/4`:
    `P⁻¹ f_e V_{f_e} ∈ S(C)`. -/
def imageQuarterTest (s : CodeState) (gate : Gate) (e : LogRep) (P : Pauli) : Bool :=
  stabSign s (Pauli.mul (Pauli.inv P)
    (Pauli.mul (entryPauli s.Q.length e) (vOp s.Q.length gate (entryPauli s.Q.length e))))
    == some false

/-- Row F's test (*Addressability*): Row A's test, and case 2 of Lemma 11
    with `η = +1` for every entry of `F` outside `A`. -/
def addressesTest (s : CodeState) (gate : Gate) (F A : Frame) : Bool :=
  preservesTest s gate && F.all (fun e => A.contains e || imageSignTest s gate e false)

/-- With the empty frame, Lemma 9 is Lemma 7. -/
theorem preservesFrameTest_nil (s : CodeState) (gate : Gate) :
    preservesFrameTest s [] gate = preservesTest s gate := by
  unfold preservesFrameTest
  rw [frameSign_nil]
  rfl

/-- Row F reads `A` only on the entries of `F`. -/
theorem addressesTest_restrict (s : CodeState) (gate : Gate) (F A : Frame) :
    addressesTest s gate F (A.filter (fun e => F.contains e)) = addressesTest s gate F A := by
  unfold addressesTest
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  have hc : ∀ e ∈ F, (A.filter (fun e => F.contains e)).contains e = A.contains e := by
    intro e he
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem, List.contains_iff_mem, List.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, List.contains_iff_mem.mpr he⟩⟩
  exact ⟨fun H e he => by rw [← hc e he]; exact H e he,
    fun H e he => by rw [hc e he]; exact H e he⟩

/-! ### Invariance of the tests -/

theorem preservesFrameTest_equiv {a b : CodeState} (F : Frame) (gate : Gate) (hQ : a.Q = b.Q)
    (h : a ≡ b) (hF : LogField.LenOK a F) :
    preservesFrameTest a F gate = preservesFrameTest b F gate := by
  unfold preservesFrameTest
  rw [frameSign_equiv hQ h hF]
  exact preservesIn_equiv _ gate hQ h

theorem phaseFrameTest_equiv {a b : CodeState} (F : Frame) (gate : Gate) (r : Int)
    (hQ : a.Q = b.Q) (h : a ≡ b) (hF : LogField.LenOK a F) :
    phaseFrameTest a F gate r = phaseFrameTest b F gate r := by
  unfold phaseFrameTest
  rw [frameSign_equiv hQ h hF, hQ]

theorem imageSignTest_equiv {a b : CodeState} (gate : Gate) (e : LogRep) (neg : Bool)
    (hQ : a.Q = b.Q) (h : a ≡ b) : imageSignTest a gate e neg = imageSignTest b gate e neg := by
  unfold imageSignTest
  rw [stabSign_equiv hQ h, hQ]

theorem imageQuarterTest_equiv {a b : CodeState} (gate : Gate) (e : LogRep) (P : Pauli)
    (hQ : a.Q = b.Q) (h : a ≡ b) : imageQuarterTest a gate e P = imageQuarterTest b gate e P := by
  unfold imageQuarterTest
  rw [stabSign_equiv hQ h, hQ]

theorem addressesTest_equiv {a b : CodeState} (gate : Gate) (F A : Frame) (hQ : a.Q = b.Q)
    (h : a ≡ b) : addressesTest a gate F A = addressesTest b gate F A := by
  unfold addressesTest preservesTest
  have hp := preservesIn_equiv (stabSign a) gate hQ h
  unfold preservesIn at hp
  rw [hp, stabSign_equiv hQ h]
  have hi : ∀ e, imageSignTest a gate e false = imageSignTest b gate e false :=
    fun e => imageSignTest_equiv gate e false hQ h
  simp only [hi]

theorem preservesFrameTest_relabel {s : CodeState} {π : List (Nat × Nat)} (hok : relabel_ok s π)
    (hsub : ∀ r ∈ s.rows, ∀ q ∈ r.support, q ∈ s.Q) (F : Frame) (gate : Gate) :
    preservesFrameTest (relabelState s π) F gate = preservesFrameTest s F gate := by
  unfold preservesFrameTest
  rw [frameSign_relabel hok hsub]
  exact preservesIn_relabel _ gate hok hsub

theorem preservesTest_relabel {s : CodeState} {π : List (Nat × Nat)} (hok : relabel_ok s π)
    (hsub : ∀ r ∈ s.rows, ∀ q ∈ r.support, q ∈ s.Q) (gate : Gate) :
    preservesTest (relabelState s π) gate = preservesTest s gate := by
  rw [← preservesFrameTest_nil, ← preservesFrameTest_nil]
  exact preservesFrameTest_relabel hok hsub [] gate

theorem phaseFrameTest_relabel {s : CodeState} {π : List (Nat × Nat)} (hok : relabel_ok s π)
    (hsub : ∀ r ∈ s.rows, ∀ q ∈ r.support, q ∈ s.Q) (F : Frame) (gate : Gate) (r : Int) :
    phaseFrameTest (relabelState s π) F gate r = phaseFrameTest s F gate r := by
  have hl : (relabelState s π).Q.length = s.Q.length := List.length_map _
  unfold phaseFrameTest
  rw [frameSign_relabel hok hsub, hl]

theorem imageSignTest_relabel {s : CodeState} {π : List (Nat × Nat)} (hok : relabel_ok s π)
    (hsub : ∀ r ∈ s.rows, ∀ q ∈ r.support, q ∈ s.Q) (gate : Gate) (e : LogRep) (neg : Bool) :
    imageSignTest (relabelState s π) gate e neg = imageSignTest s gate e neg := by
  have hl : (relabelState s π).Q.length = s.Q.length := List.length_map _
  unfold imageSignTest
  rw [stabSign_relabel hok hsub, hl]

theorem imageQuarterTest_relabel {s : CodeState} {π : List (Nat × Nat)} (hok : relabel_ok s π)
    (hsub : ∀ r ∈ s.rows, ∀ q ∈ r.support, q ∈ s.Q) (gate : Gate) (e : LogRep) (P : Pauli) :
    imageQuarterTest (relabelState s π) gate e P = imageQuarterTest s gate e P := by
  have hl : (relabelState s π).Q.length = s.Q.length := List.length_map _
  unfold imageQuarterTest
  rw [stabSign_relabel hok hsub, hl]

theorem addressesTest_relabel {s : CodeState} {π : List (Nat × Nat)} (hok : relabel_ok s π)
    (hsub : ∀ r ∈ s.rows, ∀ q ∈ r.support, q ∈ s.Q) (gate : Gate) (F A : Frame) :
    addressesTest (relabelState s π) gate F A = addressesTest s gate F A := by
  unfold addressesTest
  rw [preservesTest_relabel hok hsub]
  have hi : ∀ e, imageSignTest (relabelState s π) gate e false = imageSignTest s gate e false :=
    fun e => imageSignTest_relabel hok hsub gate e false
  simp only [hi]

/-! ## Carry cells of Rows C to F -/

theorem preservesFrame_skip {s t : CodeState} (h : Eval Command.skip s t) (F : Frame)
    (gate : Gate) : preservesFrameTest t F gate = preservesFrameTest s F gate := by
  rw [eval_skip_eq h]

theorem phaseFrame_skip {s t : CodeState} (h : Eval Command.skip s t) (F : Frame)
    (gate : Gate) (r : Int) : phaseFrameTest t F gate r = phaseFrameTest s F gate r := by
  rw [eval_skip_eq h]

theorem imageSign_skip {s t : CodeState} (h : Eval Command.skip s t) (gate : Gate)
    (e : LogRep) (neg : Bool) : imageSignTest t gate e neg = imageSignTest s gate e neg := by
  rw [eval_skip_eq h]

theorem imageQuarter_skip {s t : CodeState} (h : Eval Command.skip s t) (gate : Gate)
    (e : LogRep) (P : Pauli) : imageQuarterTest t gate e P = imageQuarterTest s gate e P := by
  rw [eval_skip_eq h]

theorem addresses_skip {s t : CodeState} (h : Eval Command.skip s t) (gate : Gate)
    (F A : Frame) : addressesTest t gate F A = addressesTest s gate F A := by
  rw [eval_skip_eq h]

/-- Row C across `C-ADD-CHECK` in case 3 (Corollary 9.1): with
    `S_F(C) ⊆ S_{F'}(C')`, a gate that passes at the parent passes at the
    child exactly when the added row passes against the child's frame
    group. -/
theorem preservesFrame_addCheck {σ : Sector} {S : List Nat} {s t : CodeState} {F F' : Frame}
    (h : Eval (Command.addStab σ S) s t) (gate : Gate)
    (hincl : Refines (frameSign s F) (frameSign t F'))
    (hp : preservesFrameTest s F gate = true) :
    preservesFrameTest t F' gate = true ↔
      rowTest (frameSign t F') t.Q.length gate (rowPauli t.Q ⟨canonicalMint s.used, σ, S⟩)
        = true := by
  have ht := eval_add_eq h
  subst ht
  exact preservesIn_add hincl s σ S gate hp

/-- Row C across `C-ADD-CHECK` when the transported frame keeps every entry
    and is consistent on the child. -/
theorem preservesFrame_addCheck_kept {σ : Sector} {S : List Nat} {s t : CodeState}
    {F F' : Frame} (h : Eval (Command.addStab σ S) s t) (gate : Gate)
    (hkeep : ∀ e ∈ F, e ∈ F') (hF' : LogField.LenOK t F') (hc : ∀ τ, SectorConsistent t F' τ)
    (hp : preservesFrameTest s F gate = true) :
    preservesFrameTest t F' gate = true ↔
      rowTest (frameSign t F') t.Q.length gate (rowPauli t.Q ⟨canonicalMint s.used, σ, S⟩)
        = true :=
  preservesFrame_addCheck h gate (frameSign_refines_addCheck h hkeep hF' hc) hp

/-- Row D across `C-ADD-CHECK` in case 3: the phase carries, same `z`. -/
theorem phaseFrame_addCheck {σ : Sector} {S : List Nat} {s t : CodeState} {F F' : Frame}
    (h : Eval (Command.addStab σ S) s t) (gate : Gate) (r : Int)
    (hincl : Refines (frameSign s F) (frameSign t F'))
    (hp : phaseFrameTest s F gate r = true) : phaseFrameTest t F' gate r = true := by
  have ht := eval_add_eq h
  subst ht
  exact phaseTest_of_refines hincl _ gate r hp

/-- Row E across `C-ADD-CHECK` (case 2 of Lemma 11): carries for every entry,
    hence for every entry the transport keeps. -/
theorem imageSign_addCheck {σ : Sector} {S : List Nat} {s t : CodeState}
    (h : Eval (Command.addStab σ S) s t) (gate : Gate) (e : LogRep) (neg : Bool)
    (hp : imageSignTest s gate e neg = true) : imageSignTest t gate e neg = true := by
  have ht := eval_add_eq h
  subst ht
  exact imageScalarTest_of_refines (stabSign_refines_add s σ S) _ gate _ neg hp

/-- Row E across `C-ADD-CHECK`, case 1 of Lemma 11. -/
theorem imageQuarter_addCheck {σ : Sector} {S : List Nat} {s t : CodeState}
    (h : Eval (Command.addStab σ S) s t) (gate : Gate) (e : LogRep) (P : Pauli)
    (hp : imageQuarterTest s gate e P = true) : imageQuarterTest t gate e P = true := by
  have ht := eval_add_eq h
  subst ht
  unfold imageQuarterTest at hp ⊢
  rw [beq_iff_eq] at hp ⊢
  exact stabSign_refines_add s σ S _ _ hp

/-- Row F across `C-ADD-CHECK`: for a transported frame whose entries come
    from the parent's, `addresses_U(C'; F', A ∩ F')` holds iff Row A's test
    at the added row (Corollary 7.1). -/
theorem addresses_addCheck {σ : Sector} {S : List Nat} {s t : CodeState} {F F' A : Frame}
    (h : Eval (Command.addStab σ S) s t) (gate : Gate) (hsub : ∀ e ∈ F', e ∈ F)
    (ha : addressesTest s gate F A = true) :
    addressesTest t gate F' (A.filter (fun e => F'.contains e)) = true ↔
      rowTest (stabSign t) t.Q.length gate (rowPauli t.Q ⟨canonicalMint s.used, σ, S⟩)
        = true := by
  rw [addressesTest_restrict]
  unfold addressesTest at ha ⊢
  rw [Bool.and_eq_true] at ha
  obtain ⟨hp, hall⟩ := ha
  rw [List.all_eq_true] at hall
  have hall' : F'.all (fun e => A.contains e || imageSignTest t gate e false) = true := by
    rw [List.all_eq_true]
    intro e he
    have he' := hall e (hsub e he)
    rw [Bool.or_eq_true] at he' ⊢
    exact he'.imp id (imageSign_addCheck h gate e false)
  rw [hall', Bool.and_true]
  exact preserves_addCheck h gate hp

/-- Row F across `C-ADD-CHECK` with the frame transported by `transportLog`
    from the parent's entries (`spec/STATE_MODEL.md` §1a). -/
theorem addresses_addCheck_transport {σ : Sector} {S : List Nat} {s t : CodeState}
    {F A : Frame} (h : Eval (Command.addStab σ S) s t) (gate : Gate)
    (ha : addressesTest s gate F A = true) :
    addressesTest t gate (transportLog t F)
        (A.filter (fun e => (transportLog t F).contains e)) = true ↔
      rowTest (stabSign t) t.Q.length gate (rowPauli t.Q ⟨canonicalMint s.used, σ, S⟩)
        = true :=
  addresses_addCheck h gate (fun _ he => (mem_transportLog he).1) ha

/-! ## `C-SEQUENCE`: composition of the step cells

A run is a command built from `skip`, additions, and sequencing, evaluated
from `s` to `t`, with the frame transported step by step and a premise `P`
at every addition. `FrameRun.carry` composes the step cells. Commands
outside this fragment (deletion, graft, the unary Gate 6 commands,
`C-COLUMN-CNOT`) have no constructor: no claim of Rows A or C–F is carried
across them, and at their outputs only the tests at the state apply. -/

/-- A run of `skip`, `C-ADD-CHECK`, and `C-SEQUENCE` steps with a frame
    transported along it. -/
inductive FrameRun (P : CodeState → Frame → Sector → List Nat → CodeState → Frame → Prop) :
    Command → CodeState → Frame → CodeState → Frame → Prop where
  | skip (s : CodeState) (F : Frame) : FrameRun P Command.skip s F s F
  | add {σ : Sector} {S : List Nat} {s t : CodeState} {F F' : Frame} :
      Eval (Command.addStab σ S) s t → P s F σ S t F' →
      FrameRun P (Command.addStab σ S) s F t F'
  | seq {m1 m2 : Command} {s u t : CodeState} {F G F' : Frame} :
      FrameRun P m1 s F u G → FrameRun P m2 u G t F' →
      FrameRun P (Command.seq m1 m2) s F t F'

theorem FrameRun.eval {P : CodeState → Frame → Sector → List Nat → CodeState → Frame → Prop}
    {m : Command} {s t : CodeState} {F F' : Frame} (h : FrameRun P m s F t F') :
    Eval m s t := by
  induction h with
  | skip s _ => exact Eval.skip s
  | add he _ => exact he
  | seq _ _ ih1 ih2 => exact Eval.seq ih1 ih2

/-- Composition: an invariant that every addition step carries is carried
    along the run. -/
theorem FrameRun.carry {P : CodeState → Frame → Sector → List Nat → CodeState → Frame → Prop}
    {I : CodeState → Frame → Prop}
    (hstep : ∀ {σ : Sector} {S : List Nat} {s t : CodeState} {F F' : Frame},
      Eval (Command.addStab σ S) s t → P s F σ S t F' → I s F → I t F')
    {m : Command} {s t : CodeState} {F F' : Frame} (h : FrameRun P m s F t F')
    (hI : I s F) : I t F' := by
  induction h with
  | skip => exact hI
  | add he hp => exact hstep he hp hI
  | seq _ _ ih1 ih2 => exact ih2 (ih1 hI)

/-- Row A's step premise: the added row passes Corollary 7.1's test. -/
def RowAStep (gate : Gate) (s : CodeState) (_F : Frame) (σ : Sector) (S : List Nat)
    (t : CodeState) (_F' : Frame) : Prop :=
  rowTest (stabSign t) t.Q.length gate (rowPauli t.Q ⟨canonicalMint s.used, σ, S⟩) = true

/-- Row C's step premise: case 3 and Corollary 9.1's test at the added row. -/
def RowCStep (gate : Gate) (s : CodeState) (F : Frame) (σ : Sector) (S : List Nat)
    (t : CodeState) (F' : Frame) : Prop :=
  Refines (frameSign s F) (frameSign t F') ∧
    rowTest (frameSign t F') t.Q.length gate (rowPauli t.Q ⟨canonicalMint s.used, σ, S⟩) = true

/-- Row D's step premise: case 3, the inclusion of the frame groups. -/
def InclStep (s : CodeState) (F : Frame) (_σ : Sector) (_S : List Nat) (t : CodeState)
    (F' : Frame) : Prop :=
  Refines (frameSign s F) (frameSign t F')

/-- Row E's step premise: the transported entries are parent entries. -/
def KeepStep (_s : CodeState) (F : Frame) (_σ : Sector) (_S : List Nat) (_t : CodeState)
    (F' : Frame) : Prop :=
  ∀ e ∈ F', e ∈ F

/-- Row F's step premise: Row E's and Row A's. -/
def RowFStep (gate : Gate) (s : CodeState) (F : Frame) (σ : Sector) (S : List Nat)
    (t : CodeState) (F' : Frame) : Prop :=
  KeepStep s F σ S t F' ∧ RowAStep gate s F σ S t F'

/-- Row A across `C-SEQUENCE` by composition of the step cells. -/
theorem preserves_run {gate : Gate} {m : Command} {s t : CodeState} {F F' : Frame}
    (h : FrameRun (RowAStep gate) m s F t F') (hp : preservesTest s gate = true) :
    preservesTest t gate = true :=
  h.carry (I := fun s _ => preservesTest s gate = true)
    (fun he hs hI => (preserves_addCheck he gate hI).mpr hs) hp

/-- Row C across `C-SEQUENCE` by composition of the step cells. -/
theorem preservesFrame_run {gate : Gate} {m : Command} {s t : CodeState} {F F' : Frame}
    (h : FrameRun (RowCStep gate) m s F t F') (hp : preservesFrameTest s F gate = true) :
    preservesFrameTest t F' gate = true :=
  h.carry (I := fun s F => preservesFrameTest s F gate = true)
    (fun he hs hI => (preservesFrame_addCheck he gate hs.1 hI).mpr hs.2) hp

/-- Row D across `C-SEQUENCE`: the phase carries, same `z`. -/
theorem phaseFrame_run {gate : Gate} {r : Int} {m : Command} {s t : CodeState} {F F' : Frame}
    (h : FrameRun InclStep m s F t F') (hp : phaseFrameTest s F gate r = true) :
    phaseFrameTest t F' gate r = true :=
  h.carry (I := fun s F => phaseFrameTest s F gate r = true)
    (fun he hs hI => phaseFrame_addCheck he gate r hs hI) hp

/-- Row E across `C-SEQUENCE`, for every entry the transport keeps. -/
theorem imageSign_run {gate : Gate} {neg : Bool} {m : Command} {s t : CodeState}
    {F F' : Frame} (h : FrameRun KeepStep m s F t F')
    (hp : ∀ e ∈ F, imageSignTest s gate e neg = true) :
    ∀ e ∈ F', imageSignTest t gate e neg = true :=
  h.carry (I := fun s F => ∀ e ∈ F, imageSignTest s gate e neg = true)
    (fun he hs hI e he' => imageSign_addCheck he gate e neg (hI e (hs e he'))) hp

/-- Row F across `C-SEQUENCE`. -/
theorem addresses_run {gate : Gate} {A : Frame} {m : Command} {s t : CodeState}
    {F F' : Frame} (h : FrameRun (RowFStep gate) m s F t F')
    (hp : addressesTest s gate F A = true) :
    addressesTest t gate F' (A.filter (fun e => F'.contains e)) = true := by
  rw [addressesTest_restrict]
  refine h.carry (I := fun s F => addressesTest s gate F A = true) ?_ hp
  intro σ S s t F F' he hs hI
  have hc := (addresses_addCheck he gate hs.1 hI).mpr hs.2
  rw [addressesTest_restrict] at hc
  exact hc

/-! ## Angles modulo `2π`

Numerators are natural numbers, so a rotation angle `num * π / den` is
nonnegative as written. Each test reads an angle only through a congruence
modulo `den` or `2 den` of the phase numerator, so it reads the angle
modulo `2π`: numerators congruent modulo `2 den` give the same verdict
(`GateCong`). A negative rational angle is therefore represented by its
residue `num + 2 t den ≥ 0`, and the natural numerators lose nothing. The
`_shift` lemmas state the one-step case `num ↦ num + 2 den` for each test. -/

/-- Generator lists that agree up to angles modulo `2π`: the same signs and
    operators, and numerators congruent modulo `2 d`. -/
inductive GensCong (d : Nat) : List Gen → List Gen → Prop where
  | nil : GensCong d [] []
  | cons {g g' : Gen} {gs gs' : List Gen} : g'.neg = g.neg → g'.op = g.op →
      (2 * (d : Int)) ∣ ((g'.num : Int) - g.num) → GensCong d gs gs' →
      GensCong d (g :: gs) (g' :: gs')

/-- Two gates that agree up to angles modulo `2π`. -/
def GateCong (gate gate' : Gate) : Prop :=
  gate'.den = gate.den ∧ GensCong gate.den gate.gens gate'.gens

theorem GensCong.refl (d : Nat) : ∀ gs : List Gen, GensCong d gs gs
  | [] => .nil
  | _ :: gs => .cons rfl rfl ⟨0, by omega⟩ (GensCong.refl d gs)

theorem GensCong.length_eq {d : Nat} {gs gs' : List Gen} (h : GensCong d gs gs') :
    gs'.length = gs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => rw [List.length_cons, List.length_cons, ih]

theorem GensCong.filter_op {d : Nat} {gs gs' : List Gen} (h : GensCong d gs gs')
    (f : Pauli → Bool) :
    GensCong d (gs.filter (fun g => f g.op)) (gs'.filter (fun g => f g.op)) := by
  induction h with
  | nil => exact .nil
  | @cons g g' _ _ hneg hop hnum _ ih =>
      rw [List.filter_cons, List.filter_cons, hop]
      cases hf : f g.op
      · rw [if_neg (by decide), if_neg (by decide)]
        exact ih
      · rw [if_pos rfl, if_pos rfl]
        exact .cons hneg hop hnum ih

theorem selProd_cong {d n : Nat} {gs gs' : List Gen} (h : GensCong d gs gs') :
    ∀ T, selProd n gs' T = selProd n gs T := by
  induction h with
  | nil => intro T; cases T <;> rfl
  | cons _ hop _ _ ih =>
      intro T
      cases T with
      | nil => rfl
      | cons b T =>
          cases b
          · exact ih T
          · show Pauli.mul _ (selProd n _ T) = Pauli.mul _ (selProd n _ T)
            rw [hop, ih T]

theorem realized_cong (G : SignFn) (n : Nat) {d : Nat} {gs gs' : List Gen}
    (h : GensCong d gs gs') (l : List Bool) : realized G n gs' l = realized G n gs l := by
  unfold realized
  rw [h.length_eq]
  congr 1
  funext T
  rw [selProd_cong h T]

theorem phaseNum_cong {d : Nat} {gs gs' : List Gen} (h : GensCong d gs gs') :
    ∀ l, (2 * (d : Int)) ∣ phaseNum gs' l - phaseNum gs l := by
  induction h with
  | nil => intro l; cases l <;> exact ⟨0, by rw [Int.mul_zero]; rfl⟩
  | @cons g g' gs gs' hneg _ hnum _ ih =>
      intro l
      cases l with
      | nil => exact ⟨0, by rw [Int.mul_zero]; rfl⟩
      | cons b l =>
          show _ ∣ ((if g'.neg != b then -(g'.num : Int) else (g'.num : Int)) + phaseNum gs' l) -
            ((if g.neg != b then -(g.num : Int) else (g.num : Int)) + phaseNum gs l)
          rw [hneg]
          have e : ∀ x' x p' p : Int, x' + p' - (x + p) = (x' - x) + (p' - p) := by
            intros
            omega
          rw [e]
          refine Int.dvd_add ?_ (ih l)
          cases g.neg != b
          · rw [if_neg (by decide), if_neg (by decide)]
            exact hnum
          · rw [if_pos rfl, if_pos rfl]
            have e' : -(g'.num : Int) - -(g.num : Int) = -((g'.num : Int) - g.num) := by omega
            rw [e']
            exact Int.dvd_neg.mpr hnum

theorem dvd_iff_of_dvd_sub {m a b : Int} (h : m ∣ a - b) : m ∣ a ↔ m ∣ b :=
  ⟨fun ha => by
    have hx := Int.dvd_sub ha h
    rwa [Int.sub_sub_self] at hx,
   fun hb => by
    have hx := Int.dvd_add h hb
    rwa [Int.sub_add_cancel] at hx⟩

theorem fixes_cong (G : SignFn) (n den : Nat) {gs gs' : List Gen} (h : GensCong den gs gs') :
    fixes G n den gs' = fixes G n den gs := by
  unfold fixes
  rw [h.length_eq]
  congr 1
  funext l
  rw [realized_cong G n h l]
  congr 1
  apply decide_eq_decide.mpr
  rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  exact dvd_iff_of_dvd_sub (Int.dvd_trans (Int.dvd_mul_left 2 _) (phaseNum_cong h l))

theorem rowTest_cong (G : SignFn) (n : Nat) {gate gate' : Gate} (hg : GateCong gate gate')
    (p : Pauli) : rowTest G n gate' p = rowTest G n gate p := by
  unfold rowTest anticommutingGens
  rw [hg.1]
  exact fixes_cong G n _ (hg.2.filter_op (fun q => anticommutes q p))

theorem preservesIn_cong (G : SignFn) (s : CodeState) {gate gate' : Gate}
    (hg : GateCong gate gate') : preservesIn G s gate' = preservesIn G s gate := by
  unfold preservesIn
  congr 1
  funext g
  exact rowTest_cong G _ hg _

theorem phaseTest_cong (G : SignFn) (n : Nat) {gate gate' : Gate} (hg : GateCong gate gate')
    (r : Int) : phaseTest G n gate' r = phaseTest G n gate r := by
  unfold phaseTest
  rw [hg.1, hg.2.length_eq]
  congr 1
  funext l
  rw [realized_cong G n hg.2 l]
  congr 1
  apply decide_eq_decide.mpr
  rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  apply dvd_iff_of_dvd_sub
  have e : ∀ a b : Int, a - r - (b - r) = a - b := by
    intros
    omega
  rw [e]
  exact phaseNum_cong hg.2 l

theorem imageScalarTest_cong (G : SignFn) (n : Nat) {gate gate' : Gate}
    (hg : GateCong gate gate') (p : Pauli) (neg : Bool) :
    imageScalarTest G n gate' p neg = imageScalarTest G n gate p neg := by
  have hf := hg.2.filter_op (fun q => anticommutes q p)
  unfold imageScalarTest anticommutingGens
  rw [hg.1, hf.length_eq]
  congr 1
  funext l
  rw [realized_cong G n hf l]
  congr 1
  apply decide_eq_decide.mpr
  rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  apply dvd_iff_of_dvd_sub
  have e : ∀ a b c : Int, 2 * a - c - (2 * b - c) = 2 * (a - b) := by
    intros
    omega
  rw [e]
  exact Int.dvd_trans (phaseNum_cong hf l) (Int.dvd_mul_left 2 _)

theorem vOp_cong (n : Nat) {gate gate' : Gate} (hg : GateCong gate gate') (p : Pauli) :
    vOp n gate' p = vOp n gate p := by
  unfold vOp anticommutingGens
  generalize hA : gate.gens.filter (fun g => anticommutes g.op p) = A
  generalize hB : gate'.gens.filter (fun g => anticommutes g.op p) = B
  have h : GensCong gate.den A B := by
    rw [← hA, ← hB]
    exact hg.2.filter_op (fun q => anticommutes q p)
  clear hA hB
  induction h with
  | nil => rfl
  | @cons g g' _ _ hneg hop _ _ ih =>
      show Pauli.mul g'.quarter _ = Pauli.mul g.quarter _
      rw [ih]
      unfold Gen.quarter
      rw [hneg, hop]

/-- Row A's test reads angles modulo `2π`. -/
theorem preservesTest_cong (s : CodeState) {gate gate' : Gate} (hg : GateCong gate gate') :
    preservesTest s gate' = preservesTest s gate :=
  preservesIn_cong _ s hg

/-- Row C's test reads angles modulo `2π`. -/
theorem preservesFrameTest_cong (s : CodeState) (F : Frame) {gate gate' : Gate}
    (hg : GateCong gate gate') : preservesFrameTest s F gate' = preservesFrameTest s F gate :=
  preservesIn_cong _ s hg

/-- Row D's test reads angles modulo `2π`. -/
theorem phaseFrameTest_cong (s : CodeState) (F : Frame) {gate gate' : Gate}
    (hg : GateCong gate gate') (r : Int) :
    phaseFrameTest s F gate' r = phaseFrameTest s F gate r :=
  phaseTest_cong _ _ hg r

/-- Row E's test (case 2) reads angles modulo `2π`. -/
theorem imageSignTest_cong (s : CodeState) {gate gate' : Gate} (hg : GateCong gate gate')
    (e : LogRep) (neg : Bool) : imageSignTest s gate' e neg = imageSignTest s gate e neg :=
  imageScalarTest_cong _ _ hg _ neg

/-- Row E's test (case 1) reads no angle beyond the signs and operators. -/
theorem imageQuarterTest_cong (s : CodeState) {gate gate' : Gate} (hg : GateCong gate gate')
    (e : LogRep) (P : Pauli) : imageQuarterTest s gate' e P = imageQuarterTest s gate e P := by
  unfold imageQuarterTest
  rw [vOp_cong _ hg]

/-- Row F's test reads angles modulo `2π`. -/
theorem addressesTest_cong (s : CodeState) {gate gate' : Gate} (hg : GateCong gate gate')
    (F A : Frame) : addressesTest s gate' F A = addressesTest s gate F A := by
  unfold addressesTest
  rw [preservesTest_cong s hg]
  have hi : ∀ e, imageSignTest s gate' e false = imageSignTest s gate e false :=
    fun e => imageSignTest_cong s hg e false
  simp only [hi]

/-- The generators with the numerator of generator `i` increased by `2 d`. -/
def shiftAt (d : Nat) : Nat → List Gen → List Gen
  | _, [] => []
  | 0, g :: gs => { g with num := g.num + 2 * d } :: gs
  | i + 1, g :: gs => g :: shiftAt d i gs

/-- The gate with the angle of generator `i` increased by `2π`. -/
def Gate.shift (gate : Gate) (i : Nat) : Gate :=
  { gate with gens := shiftAt gate.den i gate.gens }

theorem gensCong_shiftAt (d : Nat) : ∀ (i : Nat) (gs : List Gen), GensCong d gs (shiftAt d i gs)
  | i, [] => by cases i <;> exact .nil
  | 0, g :: gs => .cons rfl rfl
      ⟨1, by show ((g.num + 2 * d : Nat) : Int) - g.num = 2 * (d : Int) * 1; omega⟩
      (GensCong.refl d gs)
  | i + 1, _ :: gs => .cons rfl rfl ⟨0, by omega⟩ (gensCong_shiftAt d i gs)

theorem gateCong_shift (gate : Gate) (i : Nat) : GateCong gate (gate.shift i) :=
  ⟨rfl, gensCong_shiftAt _ _ _⟩

theorem preservesTest_shift (s : CodeState) (gate : Gate) (i : Nat) :
    preservesTest s (gate.shift i) = preservesTest s gate :=
  preservesTest_cong s (gateCong_shift gate i)

theorem preservesFrameTest_shift (s : CodeState) (F : Frame) (gate : Gate) (i : Nat) :
    preservesFrameTest s F (gate.shift i) = preservesFrameTest s F gate :=
  preservesFrameTest_cong s F (gateCong_shift gate i)

theorem phaseFrameTest_shift (s : CodeState) (F : Frame) (gate : Gate) (i : Nat) (r : Int) :
    phaseFrameTest s F (gate.shift i) r = phaseFrameTest s F gate r :=
  phaseFrameTest_cong s F (gateCong_shift gate i) r

theorem imageSignTest_shift (s : CodeState) (gate : Gate) (i : Nat) (e : LogRep) (neg : Bool) :
    imageSignTest s (gate.shift i) e neg = imageSignTest s gate e neg :=
  imageSignTest_cong s (gateCong_shift gate i) e neg

theorem addressesTest_shift (s : CodeState) (gate : Gate) (i : Nat) (F A : Frame) :
    addressesTest s (gate.shift i) F A = addressesTest s gate F A :=
  addressesTest_cong s (gateCong_shift gate i) F A

/-! ## The counterexamples of §4.37 for Rows C to F -/

/-- Rows `X₀X₁` and `Z₀Z₁` on three qubits. -/
def frameDelParent : CodeState :=
  { Q := [0, 1, 2], rows := [⟨0, Sector.X, [0, 1]⟩, ⟨1, Sector.Z, [0, 1]⟩], used := [0, 1] }

/-- The entry `Z₂` with eigenvalue `+1`. -/
def frameDelEntry : LogRep := ⟨[false, false, true], Sector.Z, false⟩

/-- `exp(i (π/4) X₀X₂) exp(-i (π/4) X₁X₂)`. -/
def frameDelGate : Gate :=
  { den := 4
  , gens := [⟨false, 1, ⟨0, [true, false, true], [false, false, false]⟩⟩,
             ⟨true, 1, ⟨0, [false, true, true], [false, false, false]⟩⟩] }

/-- `C-DELETE-CHECK` (§4.37): Rows C, D, E (case 1, target `Z₂`), and F hold
    at the parent and fail after `X₀X₁` is deleted, with the frame consistent
    at both states. None of Rows C–F carries across the deletion. -/
theorem frameRows_deletion_counterexample :
    (consistentBool frameDelParent [frameDelEntry] = true ∧
      preservesFrameTest frameDelParent [frameDelEntry] frameDelGate = true ∧
      phaseFrameTest frameDelParent [frameDelEntry] frameDelGate 0 = true ∧
      imageQuarterTest frameDelParent frameDelGate frameDelEntry
        (entryPauli 3 frameDelEntry) = true ∧
      addressesTest frameDelParent frameDelGate [frameDelEntry] [] = true) ∧
    (consistentBool (deleteState frameDelParent 0) [frameDelEntry] = true ∧
      preservesFrameTest (deleteState frameDelParent 0) [frameDelEntry] frameDelGate = false ∧
      phaseFrameTest (deleteState frameDelParent 0) [frameDelEntry] frameDelGate 0 = false ∧
      imageQuarterTest (deleteState frameDelParent 0) frameDelGate frameDelEntry
        (entryPauli 3 frameDelEntry) = false ∧
      addressesTest (deleteState frameDelParent 0) frameDelGate [frameDelEntry] [] = false) := by
  decide

/-- One qubit, no rows. -/
def oneQubit : CodeState := { Q := [0], rows := [], used := [] }

/-- The entry `Z₀` with eigenvalue `+1`. -/
def oneQubitEntry : LogRep := ⟨[true], Sector.Z, false⟩

/-- `exp(i (π/4) Z₀)`. -/
def oneQubitGate : Gate := { den := 4, gens := [⟨false, 1, ⟨0, [false], [true]⟩⟩] }

/-- `C-ADD-CHECK`, case 2 (§4.37): adding `X₀` drops the entry, the inclusion
    of frame groups fails (`Z₀` is in the parent's frame group with sign `+1`
    and in no sign in the child's), and Rows C and D, which hold at the
    parent with the phase `exp(i π/4)`, fail at the child. -/
theorem frameRows_addCheck_case2_counterexample :
    preservesFrameTest oneQubit [oneQubitEntry] oneQubitGate = true ∧
      phaseFrameTest oneQubit [oneQubitEntry] oneQubitGate 1 = true ∧
      transportLog (addState oneQubit Sector.X [0]) [oneQubitEntry] = [] ∧
      frameSign oneQubit [oneQubitEntry] (entryPauli 1 oneQubitEntry) = some false ∧
      frameSign (addState oneQubit Sector.X [0]) [] (entryPauli 1 oneQubitEntry) = none ∧
      preservesFrameTest (addState oneQubit Sector.X [0]) [] oneQubitGate = false ∧
      phaseFrameTest (addState oneQubit Sector.X [0]) [] oneQubitGate 1 = false := by
  decide

/-- Three qubits, no rows. -/
def threeQubit : CodeState := { Q := [0, 1, 2], rows := [], used := [] }

/-- The entries `Z₀`, `Z₁` with eigenvalue `+1` and `Z₂` with `-1`. -/
def threeFrame : Frame :=
  [⟨[true, false, false], Sector.Z, false⟩, ⟨[false, true, false], Sector.Z, false⟩,
   ⟨[false, false, true], Sector.Z, true⟩]

/-- `C-ADD-CHECK`, case 1 (§4.37): adding `Z₀Z₁Z₂` keeps all three entries,
    and the transported frame violates (F2), so Rows C and D are not stated
    at the child. -/
theorem frame_addCheck_case1_inconsistent :
    consistentBool threeQubit threeFrame = true ∧
      (∀ e ∈ threeFrame, e ∈ transportLog (addState threeQubit Sector.Z [0, 1, 2]) threeFrame) ∧
      consistentBool (addState threeQubit Sector.Z [0, 1, 2])
        (transportLog (addState threeQubit Sector.Z [0, 1, 2]) threeFrame) = false := by
  decide

end CodeCalculus.GateRows
