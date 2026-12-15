import CodeCalculus.GateDirectSum
import CodeCalculus.ExpandedSoundness
import CodeCalculus.ConstrainedReachability
import CodeCalculus.PricedExact

/-!
# Gate-realization Row B: the equal-syndrome weight floor `ω`

`spec/JUDGMENT_LAYER.md` §2h, Row B, defines `ω(C)` as the least
`w_max = max_j wt(G_j)` over the nontrivial equal-syndrome families on `C`
(`+∞` when there is none), proves `ω(C) ≥ ⌈d(C)/2⌉` at every well-formed
CSS state (`spec/OPERATIONAL_SEMANTICS.md` §4.37, Lemma 4), and carries the
floor `ω ≥ ⌈L_d/2⌉` by *weakening*: it is re-read at each state from that
state's sound lower endpoint `L_d` of the full distance, and never
substituted from the parent. The maintainer decision of 2026-12-11 reads
Row B as an instance of `OBL-JUDGMENT-SOUNDNESS`; this module is its Lean
statement (§4.87).

Representation. Operators are the `Pauli` of `GateRealization.lean`
(`i^k X(x) Z(z)`). A family is a list of operators.

* `syndrome s p`: the anticommutation bits of `p` against the displayed
  rows, in display order.
* `Pauli.Herm p`: `p` is Hermitian, `k ≡ |x ∩ z| (mod 2)`.
* `Pauli.wt p`: the Pauli weight `|x ∪ z|`.
* `EqualSyndrome s fam`: at least two pairwise commuting Hermitian operators
  on `|Q|` qubits with one common nonempty syndrome.
* `Nontrivial s fam`: for the first member `G₁`, some product `G₁ G_j` lies
  outside the generated stabilizer group `S(C)` up to sign (`InStabGroup`,
  `GateFrameGroup.lean`).
* `omegaOf s : Option Nat` (`none` is `+∞`): the least `max(wt G, wt H)` over
  the pairs `(G, H)` of Hermitian operators, with phase normalized, that form a
  nontrivial equal-syndrome family. It is computable (by enumeration) and
  is the least `w_max` over *all* nontrivial equal-syndrome families:
  `omegaOf_le_family` (a lower bound), `omegaOf_attained` (attained), and
  `omegaOf_eq_none_iff` (`+∞` iff there is none).

  `omegaOf` is a specification, not a procedure to run. It enumerates the
  pairs of `hermPaulis n`, about `16^n` candidates, so it is not meant to be
  evaluated (by `decide` or otherwise) beyond tiny `n`. The Shor-code
  refutation below goes through an explicit family (`omegaOf_le_family`) and
  does not evaluate `omegaOf` on nine qubits.

What is proved:

* Lemma 4, for one family: `dist_le_two_wmax`, `d(C) ≤ 2 w_max`; at the
  state: `omegaOf_ge_ceilHalf`, `⌈d(C)/2⌉ ≤ ω(C)`, with `ω(C) = +∞` when
  `d(C) = +∞` (`omegaOf_eq_none_of_dist_none`).
* Transport by weakening: `omegaFloor_sound`, the floor `⌈L_d/2⌉` read off
  any ledger sound for the exact distance bounds `ω`; it is monotone in the
  lower endpoint (`omegaFloor_mono`). The cells: `C-SKIP`
  (`omegaFloor_skip`, unchanged), `C-ADD-CHECK` (`omegaFloor_addCheck`, the
  parent's floor still bounds the child), every kernel command and the graft
  through the consumer transport (`omegaFloor_step`, which covers the
  recomputed floor of `C-DELETE-CHECK`, priced or not), `C-DIRECT-SUM`
  (`omegaFloor_directSum`, from `min(L_d^A, L_d^B)`), and `C-SEQUENCE` by
  re-reading at each state (`omegaFloor_sound` at every state of the chain).
* The refutation of parent-value substitution across `C-DELETE-CHECK`, on
  the nine-qubit Shor code (`shor_omega_not_carried`): the parent has
  `d = 3`, so floor `2`, and the child has the family `{Z₃, Z₆}` with
  `w_max = 1`.

Boundary. As for Rows A and C–F, the families are operators in the phase
model of the tests, and no Hilbert space is built. Lemma 4 needs none: it
uses Lemma 1 at the state (`inStabGroup_iff`), the commutation of the
members, and the weights. Row B modifies no distance interval endpoint.
-/

namespace CodeCalculus.GateRows

/-! ## Syndromes, Hermiticity, and weight -/

/-- The syndrome of `p` on the displayed rows of `s`. -/
def syndrome (s : CodeState) (p : Pauli) : List Bool :=
  s.rows.map (fun r => anticommutes (rowPauli s.Q r) p)

/-- `p = i^k X(x) Z(z)` is Hermitian: `k ≡ |x ∩ z| (mod 2)`. -/
def Pauli.Herm (p : Pauli) : Prop := p.k % 2 = dotPar p.x p.z % 2

instance (p : Pauli) : Decidable p.Herm := inferInstanceAs (Decidable (_ = _))

/-- Entrywise OR of two vectors. -/
def orVec : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a || b) :: orVec as bs
  | _, _ => []

/-- The Pauli weight `|x ∪ z|`. -/
def Pauli.wt (p : Pauli) : Nat := weight (orVec p.x p.z)

/-- The largest weight in a family (`w_max`). -/
def wmax : List Pauli → Nat
  | [] => 0
  | g :: gs => max g.wt (wmax gs)

theorem wt_le_wmax {g : Pauli} : ∀ {fam : List Pauli}, g ∈ fam → g.wt ≤ wmax fam
  | [], h => absurd h List.not_mem_nil
  | g' :: gs, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (wt_le_wmax h) (Nat.le_max_right _ _)

/-- An equal-syndrome family on `s` (§2h Row B): at least two pairwise
    commuting Hermitian operators on `|Q|` qubits, all with one common
    nonempty syndrome on the displayed rows. -/
structure EqualSyndrome (s : CodeState) (fam : List Pauli) : Prop where
  two : 2 ≤ fam.length
  onLen : ∀ g ∈ fam, g.OnLen s.Q.length
  herm : ∀ g ∈ fam, g.Herm
  comm : ∀ g ∈ fam, ∀ h ∈ fam, anticommutes g h = false
  synd : ∀ g ∈ fam, ∀ h ∈ fam, syndrome s g = syndrome s h
  nonempty : ∀ g ∈ fam, true ∈ syndrome s g

/-- A family is nontrivial on `s` when, for its first member `G₁`, some
    product `G₁ G_j` lies outside `S(C)` up to sign. -/
def Nontrivial (s : CodeState) : List Pauli → Prop
  | [] => False
  | g1 :: rest => ∃ g ∈ rest, ∀ c, ¬ InStabGroup s (signP c (Pauli.mul g1 g))

/-! ## Vector lemmas -/

theorem weight_xorVec_le : ∀ a b : List Bool, weight (xorVec a b) ≤ weight a + weight b
  | [], [] => Nat.zero_le _
  | [], _ :: _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | x :: xs, y :: ys => by
      have ih := weight_xorVec_le xs ys
      unfold weight at ih ⊢
      show ((x != y) :: xorVec xs ys).count true ≤ (x :: xs).count true + (y :: ys).count true
      simp only [List.count_cons]
      cases x <;> cases y <;> simp <;> omega

theorem weight_le_orVec_left : ∀ a b : List Bool, a.length = b.length →
    weight a ≤ weight (orVec a b)
  | [], _, _ => Nat.zero_le _
  | _ :: _, [], h => absurd h (by simp)
  | x :: xs, y :: ys, h => by
      have ih := weight_le_orVec_left xs ys (by simpa using h)
      unfold weight at ih ⊢
      show (x :: xs).count true ≤ ((x || y) :: orVec xs ys).count true
      simp only [List.count_cons]
      cases x <;> cases y <;> simp <;> omega

theorem orVec_comm : ∀ a b : List Bool, orVec a b = orVec b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
      show (x || y) :: orVec xs ys = (y || x) :: orVec ys xs
      rw [Bool.or_comm, orVec_comm xs ys]

theorem weight_le_orVec_right (a b : List Bool) (h : a.length = b.length) :
    weight b ≤ weight (orVec a b) := by
  rw [orVec_comm]
  exact weight_le_orVec_left b a h.symm

theorem weight_x_le_wt {n : Nat} {p : Pauli} (hp : p.OnLen n) : weight p.x ≤ p.wt :=
  weight_le_orVec_left _ _ (by rw [hp.1, hp.2])

theorem weight_z_le_wt {n : Nat} {p : Pauli} (hp : p.OnLen n) : weight p.z ≤ p.wt :=
  weight_le_orVec_right _ _ (by rw [hp.1, hp.2])

/-- Two parity bits that agree make the parity of the sum even. -/
theorem dotPar_xorVec_even_of_eq {v a b : List Bool} (hab : a.length = b.length)
    (h : (dotPar v a % 2 == 1) = (dotPar v b % 2 == 1)) :
    dotPar v (xorVec a b) % 2 = 0 := by
  rw [dotPar_xorVec v a b hab]
  have h1 := Nat.mod_two_eq_zero_or_one (dotPar v a)
  have h2 := Nat.mod_two_eq_zero_or_one (dotPar v b)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at h
  · omega
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · omega

/-- A displayed `X`-row anticommutes with `p` by the parity of its overlap
    with `p.z`. -/
theorem anticommutes_rowPauli_X (Q : List Nat) {r : Row} (hr : r.sector = Sector.X)
    (p : Pauli) :
    anticommutes (rowPauli Q r) p = (dotPar (rowVector Q r) p.z % 2 == 1) := by
  unfold rowPauli
  rw [hr]
  show ((dotPar (rowVector Q r) p.z + dotPar (List.replicate Q.length false) p.x) % 2 == 1) = _
  rw [dotPar_comm (List.replicate Q.length false), dotPar_replicate_false, Nat.add_zero]

/-- A displayed `Z`-row anticommutes with `p` by the parity of its overlap
    with `p.x`. -/
theorem anticommutes_rowPauli_Z (Q : List Nat) {r : Row} (hr : r.sector = Sector.Z)
    (p : Pauli) :
    anticommutes (rowPauli Q r) p = (dotPar (rowVector Q r) p.x % 2 == 1) := by
  unfold rowPauli
  rw [hr]
  show ((dotPar (List.replicate Q.length false) p.z + dotPar (rowVector Q r) p.x) % 2 == 1) = _
  rw [dotPar_comm (List.replicate Q.length false), dotPar_replicate_false, Nat.zero_add]

/-- The product of two commuting Hermitian operators is Hermitian. -/
theorem herm_mul {n : Nat} {p q : Pauli} (hp : p.OnLen n) (hq : q.OnLen n) (hpH : p.Herm)
    (hqH : q.Herm) (hc : anticommutes p q = false) : (Pauli.mul p q).Herm := by
  unfold Pauli.Herm at hpH hqH ⊢
  show (p.k + q.k + 2 * dotPar p.z q.x) % 2 = dotPar (xorVec p.x q.x) (xorVec p.z q.z) % 2
  have hx : p.x.length = q.x.length := by rw [hp.1, hq.1]
  have hz : p.z.length = q.z.length := by rw [hp.2, hq.2]
  have e1 := dotPar_xorVec (xorVec p.x q.x) p.z q.z hz
  have e2 : dotPar (xorVec p.x q.x) p.z % 2 = (dotPar p.x p.z + dotPar q.x p.z) % 2 := by
    rw [dotPar_comm, dotPar_xorVec p.z p.x q.x hx, dotPar_comm p.z p.x, dotPar_comm p.z q.x]
  have e3 : dotPar (xorVec p.x q.x) q.z % 2 = (dotPar p.x q.z + dotPar q.x q.z) % 2 := by
    rw [dotPar_comm, dotPar_xorVec q.z p.x q.x hx, dotPar_comm q.z p.x, dotPar_comm q.z q.x]
  have hc' : (dotPar p.x q.z + dotPar p.z q.x) % 2 = 0 := by
    unfold anticommutes at hc
    have h01 := Nat.mod_two_eq_zero_or_one (dotPar p.x q.z + dotPar p.z q.x)
    rcases h01 with h0 | h1
    · exact h0
    · rw [h1] at hc
      exact absurd hc (by decide)
  have e4 := dotPar_comm q.x p.z
  omega

/-! ## Lemma 1 up to sign -/

/-- Outside `S(C)` up to sign is `stabSign = none`, on a well-formed state. -/
theorem notInStab_iff {s : CodeState} (hwf : EncodingWellFormed s) (p : Pauli) :
    (∀ c, ¬ InStabGroup s (signP c p)) ↔ stabSign s p = none := by
  constructor
  · intro h
    cases hp : stabSign s p with
    | none => rfl
    | some c =>
        refine absurd ((inStabGroup_iff hwf _).mpr ?_) (h c)
        rw [← frameSign_nil, frameSign_signP, frameSign_nil]
        exact hp
  · intro h c hin
    have h1 := (inStabGroup_iff hwf _).mp hin
    rw [← frameSign_nil, frameSign_signP, frameSign_nil, h] at h1
    cases h1

/-- Two vectors in the spans of opposite sectors have even overlap. -/
theorem dotPar_even_of_spans {s : CodeState} (hwf : EncodingWellFormed s) {a b : List Bool}
    (ha : inSpanRows s.Q (sectorRows s Sector.X) a)
    (hb : inSpanRows s.Q (sectorRows s Sector.Z) b) : dotPar a b % 2 = 0 := by
  apply dotPar_even_of_inSpanRows s.Q (sectorRows s Sector.Z) a b hb
  intro r hr
  exact dotPar_even_of_span_opposite hwf ha (List.mem_filter.mp hr).1
    (of_decide_eq_true (List.mem_filter.mp hr).2)

theorem leOpt_minOpt_of_left {a b : Option Nat} {w : Nat} (h : leOpt a (some w)) :
    leOpt (minOpt a b) (some w) := by
  cases a <;> cases b <;> simp_all [minOpt, leOpt] <;> omega

theorem leOpt_minOpt_of_right {a b : Option Nat} {w : Nat} (h : leOpt b (some w)) :
    leOpt (minOpt a b) (some w) := by
  cases a <;> cases b <;> simp_all [minOpt, leOpt] <;> omega

theorem leOpt_some_trans {a : Option Nat} {v w : Nat} (h : leOpt a (some v)) (hvw : v ≤ w) :
    leOpt a (some w) := by
  cases a <;> simp_all [leOpt] <;> omega

/-! ## Lemma 4 -/

/-- Lemma 4 for one pair (§4.37): if `G` and `H` commute, are Hermitian, have
    the same syndrome, and `G H` lies outside `S(C)` up to sign, then
    `d(C) ≤ wt(G) + wt(H)`. -/
theorem dist_le_wt_add {s : CodeState} (hwf : EncodingWellFormed s) {g h : Pauli}
    (hg : g.OnLen s.Q.length) (hh : h.OnLen s.Q.length) (hgH : g.Herm) (hhH : h.Herm)
    (hc : anticommutes g h = false) (hsyn : syndrome s g = syndrome s h)
    (hnt : ∀ c, ¬ InStabGroup s (signP c (Pauli.mul g h))) :
    leOpt (exactDist s).full (some (g.wt + h.wt)) := by
  have hnone := (notInStab_iff hwf _).mp hnt
  have hxl : g.x.length = h.x.length := by rw [hg.1, hh.1]
  have hzl : g.z.length = h.z.length := by rw [hg.2, hh.2]
  have hLx : (Pauli.mul g h).x = xorVec g.x h.x := rfl
  have hLz : (Pauli.mul g h).z = xorVec g.z h.z := rfl
  have hlenx : (xorVec g.x h.x).length = s.Q.length := by
    rw [xorVec_length _ _ hxl, hg.1]
  have hlenz : (xorVec g.z h.z).length = s.Q.length := by
    rw [xorVec_length _ _ hzl, hg.2]
  -- the product commutes with every displayed row
  have hrow : ∀ r ∈ s.rows,
      anticommutes (rowPauli s.Q r) g = anticommutes (rowPauli s.Q r) h := by
    intro r hr
    have := hsyn
    unfold syndrome at this
    exact (List.map_inj_left.mp this) r hr
  have horthZ : ∀ r ∈ sectorRows s Sector.Z,
      dotPar (xorVec g.x h.x) (rowVector s.Q r) % 2 = 0 := by
    intro r hr
    have hs : r.sector = Sector.Z := of_decide_eq_true (List.mem_filter.mp hr).2
    have e := hrow r (List.mem_filter.mp hr).1
    rw [anticommutes_rowPauli_Z s.Q hs, anticommutes_rowPauli_Z s.Q hs] at e
    rw [dotPar_comm]
    exact dotPar_xorVec_even_of_eq hxl e
  have horthX : ∀ r ∈ sectorRows s Sector.X,
      dotPar (xorVec g.z h.z) (rowVector s.Q r) % 2 = 0 := by
    intro r hr
    have hs : r.sector = Sector.X := of_decide_eq_true (List.mem_filter.mp hr).2
    have e := hrow r (List.mem_filter.mp hr).1
    rw [anticommutes_rowPauli_X s.Q hs, anticommutes_rowPauli_X s.Q hs] at e
    rw [dotPar_comm]
    exact dotPar_xorVec_even_of_eq hzl e
  have hwx : weight (xorVec g.x h.x) ≤ g.wt + h.wt :=
    Nat.le_trans (weight_xorVec_le _ _) (Nat.add_le_add (weight_x_le_wt hg) (weight_x_le_wt hh))
  have hwz : weight (xorVec g.z h.z) ≤ g.wt + h.wt :=
    Nat.le_trans (weight_xorVec_le _ _) (Nat.add_le_add (weight_z_le_wt hg) (weight_z_le_wt hh))
  cases hA : inSpanRowsBool s.Q (sectorRows s Sector.X) (xorVec g.x h.x) with
  | false =>
    -- the X part is an X-logical
    have hlog : isLogicalBool s Sector.X (xorVec g.x h.x) = true := by
      unfold isLogicalBool
      rw [Bool.and_eq_true, hA]
      exact ⟨List.all_eq_true.mpr (fun r hr => beq_iff_eq.mpr (horthZ r hr)), rfl⟩
    have hd := exactDistOpt_le_weight hlenx hlog
    exact leOpt_minOpt_of_left (leOpt_some_trans hd hwx)
  | true =>
    cases hB : inSpanRowsBool s.Q (sectorRows s Sector.Z) (xorVec g.z h.z) with
    | false =>
      -- the Z part is a Z-logical
      have hlog : isLogicalBool s Sector.Z (xorVec g.z h.z) = true := by
        unfold isLogicalBool
        rw [Bool.and_eq_true, hB]
        exact ⟨List.all_eq_true.mpr (fun r hr => beq_iff_eq.mpr (horthX r hr)), rfl⟩
      have hd := exactDistOpt_le_weight hlenz hlog
      exact leOpt_minOpt_of_right (leOpt_some_trans hd hwz)
    | true =>
      -- both parts in the row spans: the phase is odd, against Hermiticity
      exfalso
      have hH := herm_mul hg hh hgH hhH hc
      unfold Pauli.Herm at hH
      rw [hLx, hLz] at hH
      have hev := dotPar_even_of_spans hwf ((exact_inSpanRowsBool_iff _ _ _).mp hA)
        ((exact_inSpanRowsBool_iff _ _ _).mp hB)
      unfold stabSign at hnone
      rw [hLx, hLz, hA, hB] at hnone
      have hk : (Pauli.mul g h).k % 2 = 0 := by omega
      have hcond : ((Pauli.mul g h).k % 2 == 0 && true && true) = true := by
        rw [hk]
        rfl
      rw [ite_eq_left hcond] at hnone
      cases hnone

/-- Lemma 4 for a family: `d(C) ≤ 2 w_max`. -/
theorem dist_le_two_wmax {s : CodeState} (hwf : EncodingWellFormed s) {fam : List Pauli}
    (hF : EqualSyndrome s fam) (hN : Nontrivial s fam) :
    leOpt (exactDist s).full (some (2 * wmax fam)) := by
  cases fam with
  | nil => exact absurd hN id
  | cons g1 rest =>
      obtain ⟨g, hg, hnt⟩ := hN
      have h1 : g1 ∈ g1 :: rest := List.mem_cons_self
      have h2 : g ∈ g1 :: rest := List.mem_cons_of_mem _ hg
      have hd := dist_le_wt_add hwf (hF.onLen _ h1) (hF.onLen _ h2) (hF.herm _ h1)
        (hF.herm _ h2) (hF.comm _ h1 _ h2) (hF.synd _ h1 _ h2) hnt
      exact leOpt_some_trans hd (by
        have := wt_le_wmax h1
        have := wt_le_wmax h2
        omega)

/-! ## `ω` at a state -/

/-- `⌈d/2⌉` in `Option Nat` (`none` is `+∞`). -/
def ceilHalf : Option Nat → Option Nat
  | some d => some ((d + 1) / 2)
  | none => none

theorem ceilHalf_mono {a b : Option Nat} (h : leOpt a b) : leOpt (ceilHalf a) (ceilHalf b) := by
  cases a <;> cases b <;> simp_all [ceilHalf, leOpt] <;> omega

/-- Lemma 4 in the ceiling form, for one family: `⌈d(C)/2⌉ ≤ w_max`. -/
theorem ceilHalf_dist_le_wmax {s : CodeState} (hwf : EncodingWellFormed s) {fam : List Pauli}
    (hF : EqualSyndrome s fam) (hN : Nontrivial s fam) :
    leOpt (ceilHalf (exactDist s).full) (some (wmax fam)) := by
  have h := dist_le_two_wmax hwf hF hN
  cases hd : (exactDist s).full with
  | none => rw [hd] at h; exact h
  | some d =>
      rw [hd] at h
      show (d + 1) / 2 ≤ wmax fam
      have : d ≤ 2 * wmax fam := h
      omega

/-- The Hermitian operators on `n` qubits, one per pair of vectors, with the
    phase `i^{|x ∩ z| mod 2}`. -/
def hermPaulis (n : Nat) : List Pauli :=
  (allBoolLists n).flatMap (fun x => (allBoolLists n).map (fun z => (⟨dotPar x z % 2, x, z⟩ : Pauli)))

/-- The pair `(G, H)` is a nontrivial equal-syndrome family (given that both
    are Hermitian on `|Q|` qubits). -/
def pairOkB (s : CodeState) (g h : Pauli) : Bool :=
  !anticommutes g h && syndrome s g == syndrome s h && (syndrome s g).contains true &&
    (stabSign s (Pauli.mul g h)).isNone

/-- The candidate values of `ω`: `max(wt G, wt H)` over the admissible pairs. -/
def omegaCands (s : CodeState) : List Nat :=
  (hermPaulis s.Q.length).flatMap (fun g =>
    ((hermPaulis s.Q.length).filter (pairOkB s g)).map (fun h => max g.wt h.wt))

/-- The least element of a list of naturals, `none` for the empty list. -/
def minNat? : List Nat → Option Nat
  | [] => none
  | a :: as =>
      match minNat? as with
      | none => some a
      | some b => some (min a b)

theorem minNat?_le_of_mem : ∀ {l : List Nat} {a : Nat}, a ∈ l → leOpt (minNat? l) (some a)
  | [], _, h => absurd h List.not_mem_nil
  | b :: bs, a, h => by
      unfold minNat?
      rcases List.mem_cons.mp h with rfl | h
      · cases minNat? bs <;> simp [leOpt] <;> omega
      · have ih := minNat?_le_of_mem h
        cases hm : minNat? bs with
        | none => rw [hm] at ih; exact absurd ih id
        | some m =>
            rw [hm] at ih
            show min b m ≤ a
            have : m ≤ a := ih
            omega

theorem minNat?_mem : ∀ {l : List Nat} {m : Nat}, minNat? l = some m → m ∈ l
  | [], _, h => by cases h
  | b :: bs, m, h => by
      unfold minNat? at h
      cases hm : minNat? bs with
      | none =>
          rw [hm] at h
          cases h
          exact List.mem_cons_self
      | some m' =>
          rw [hm] at h
          cases h
          rcases Nat.le_total b m' with hle | hle
          · rw [Nat.min_eq_left hle]
            exact List.mem_cons_self
          · rw [Nat.min_eq_right hle]
            exact List.mem_cons_of_mem _ (minNat?_mem hm)

/-- `ω(C)`: the least `w_max` over nontrivial equal-syndrome families on `C`,
    `none` (`+∞`) when there is none (§2h Row B). It is computed over pairs;
    `omegaOf_le_family` and `omegaOf_attained` show it is the least `w_max`
    over all families. -/
def omegaOf (s : CodeState) : Option Nat := minNat? (omegaCands s)

/-- The phase-normalized copy of an operator. -/
def Pauli.norm (p : Pauli) : Pauli := ⟨dotPar p.x p.z % 2, p.x, p.z⟩

theorem norm_mem_hermPaulis {n : Nat} {p : Pauli} (hp : p.OnLen n) : p.norm ∈ hermPaulis n := by
  unfold hermPaulis
  exact List.mem_flatMap.mpr ⟨p.x, (exact_mem_allBoolLists n p.x).mpr hp.1,
    List.mem_map.mpr ⟨p.z, (exact_mem_allBoolLists n p.z).mpr hp.2, rfl⟩⟩

theorem onLen_of_mem_hermPaulis {n : Nat} {p : Pauli} (hp : p ∈ hermPaulis n) : p.OnLen n := by
  unfold hermPaulis at hp
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
  exact ⟨(exact_mem_allBoolLists n x).mp hx, (exact_mem_allBoolLists n z).mp hz⟩

theorem herm_of_mem_hermPaulis {n : Nat} {p : Pauli} (hp : p ∈ hermPaulis n) : p.Herm := by
  unfold hermPaulis at hp
  obtain ⟨x, _, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp
  show dotPar x z % 2 % 2 = dotPar x z % 2
  exact Nat.mod_mod _ _

/-- `stabSign` is `none` or not according to the parity of the phase and the
    vectors only. -/
theorem stabSign_none_congr {s : CodeState} {p q : Pauli} (hk : p.k % 2 = q.k % 2)
    (hx : p.x = q.x) (hz : p.z = q.z) : stabSign s p = none ↔ stabSign s q = none := by
  unfold stabSign
  rw [hk, hx, hz]
  by_cases hc : (q.k % 2 == 0 && inSpanRowsBool s.Q (sectorRows s Sector.X) q.x &&
      inSpanRowsBool s.Q (sectorRows s Sector.Z) q.z) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    constructor <;> intro h <;> cases h
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem anticommutes_self (p : Pauli) : anticommutes p p = false := by
  unfold anticommutes
  rw [dotPar_comm p.z p.x]
  have : (dotPar p.x p.z + dotPar p.x p.z) % 2 = 0 := by omega
  rw [this]
  rfl

theorem anticommutes_symm (p q : Pauli) : anticommutes q p = anticommutes p q := by
  unfold anticommutes
  rw [dotPar_comm q.x p.z, dotPar_comm q.z p.x, Nat.add_comm]

/-- `ω(C)` is at most the `w_max` of every nontrivial equal-syndrome family. -/
theorem omegaOf_le_family {s : CodeState} (hwf : EncodingWellFormed s) {fam : List Pauli}
    (hF : EqualSyndrome s fam) (hN : Nontrivial s fam) : leOpt (omegaOf s) (some (wmax fam)) := by
  cases fam with
  | nil => exact absurd hN id
  | cons g1 rest =>
      obtain ⟨g, hg, hnt⟩ := hN
      have h1 : g1 ∈ g1 :: rest := List.mem_cons_self
      have h2 : g ∈ g1 :: rest := List.mem_cons_of_mem _ hg
      have hl1 := hF.onLen _ h1
      have hl2 := hF.onLen _ h2
      have hok : pairOkB s g1.norm g.norm = true := by
        have hnone := (notInStab_iff hwf _).mp hnt
        have hH := herm_mul hl1 hl2 (hF.herm _ h1) (hF.herm _ h2) (hF.comm _ h1 _ h2)
        have hH' := herm_mul (p := g1.norm) (q := g.norm) hl1 hl2
          (herm_of_mem_hermPaulis (norm_mem_hermPaulis hl1))
          (herm_of_mem_hermPaulis (norm_mem_hermPaulis hl2)) (hF.comm g1 h1 g h2)
        have hnone' : stabSign s (Pauli.mul g1.norm g.norm) = none := by
          refine (stabSign_none_congr (p := Pauli.mul g1 g) (q := Pauli.mul g1.norm g.norm)
            ?_ rfl rfl).mp hnone
          unfold Pauli.Herm at hH hH'
          exact hH.trans hH'.symm
        unfold pairOkB
        have hc : anticommutes g1.norm g.norm = false := hF.comm g1 h1 g h2
        have hs : syndrome s g1.norm = syndrome s g.norm := hF.synd g1 h1 g h2
        have hne : (syndrome s g1.norm).contains true = true :=
          List.contains_iff_mem.mpr (hF.nonempty g1 h1)
        rw [hc, hs, hnone']
        simp only [Bool.not_false, beq_self_eq_true, Bool.and_true, Bool.true_and,
          Option.isNone_none]
        rw [← hs]
        exact hne
      have hmem : max g1.wt g.wt ∈ omegaCands s := by
        unfold omegaCands
        exact List.mem_flatMap.mpr ⟨g1.norm, norm_mem_hermPaulis hl1,
          List.mem_map.mpr ⟨g.norm, List.mem_filter.mpr ⟨norm_mem_hermPaulis hl2, hok⟩, rfl⟩⟩
      exact leOpt_some_trans (minNat?_le_of_mem hmem) (Nat.max_le.mpr
        ⟨wt_le_wmax h1, wt_le_wmax h2⟩)

/-- `ω(C)`, when finite, is the `w_max` of a nontrivial equal-syndrome
    family. -/
theorem omegaOf_attained {s : CodeState} (hwf : EncodingWellFormed s) {m : Nat}
    (h : omegaOf s = some m) :
    ∃ fam, EqualSyndrome s fam ∧ Nontrivial s fam ∧ wmax fam = m := by
  have hm := minNat?_mem h
  unfold omegaCands at hm
  obtain ⟨g, hg, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hm
  obtain ⟨hg'm, hok⟩ := List.mem_filter.mp hg'
  unfold pairOkB at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none] at hok
  obtain ⟨⟨⟨hc, hs⟩, hne⟩, hnone⟩ := hok
  have hne' : true ∈ syndrome s g := List.contains_iff_mem.mp hne
  refine ⟨[g, g'], ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact onLen_of_mem_hermPaulis hg
    · exact onLen_of_mem_hermPaulis hg'm
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact herm_of_mem_hermPaulis hg
    · exact herm_of_mem_hermPaulis hg'm
  · intro p hp q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact anticommutes_self _
    · exact hc
    · rw [anticommutes_symm]; exact hc
    · exact anticommutes_self _
  · intro p hp q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · rfl
    · exact hs
    · exact hs.symm
    · rfl
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact hne'
    · rw [← hs]; exact hne'
  · exact ⟨g', List.mem_singleton_self _, (notInStab_iff hwf _).mpr hnone⟩
  · show max g.wt (max g'.wt 0) = max g.wt g'.wt
    rw [Nat.max_zero]

/-- `ω(C) = +∞` exactly when no nontrivial equal-syndrome family exists. -/
theorem omegaOf_eq_none_iff {s : CodeState} (hwf : EncodingWellFormed s) :
    omegaOf s = none ↔ ¬ ∃ fam, EqualSyndrome s fam ∧ Nontrivial s fam := by
  constructor
  · rintro h ⟨fam, hF, hN⟩
    have := omegaOf_le_family hwf hF hN
    rw [h] at this
    exact this
  · intro h
    cases hm : omegaOf s with
    | none => rfl
    | some m =>
        obtain ⟨fam, hF, hN, _⟩ := omegaOf_attained hwf hm
        exact absurd ⟨fam, hF, hN⟩ h

/-- Lemma 4 at the state (§2h Row B): `⌈d(C)/2⌉ ≤ ω(C)` on every
    well-formed state. -/
theorem omegaOf_ge_ceilHalf {s : CodeState} (hwf : EncodingWellFormed s) :
    leOpt (ceilHalf (exactDist s).full) (omegaOf s) := by
  cases hm : omegaOf s with
  | none => cases ceilHalf (exactDist s).full <;> exact trivial
  | some m =>
      obtain ⟨fam, hF, hN, rfl⟩ := omegaOf_attained hwf hm
      exact ceilHalf_dist_le_wmax hwf hF hN

/-- With no logical (`d(C) = +∞`, at `k = 0`) there is no nontrivial
    equal-syndrome family, and `ω(C) = +∞`. -/
theorem omegaOf_eq_none_of_dist_none {s : CodeState} (hwf : EncodingWellFormed s)
    (h : (exactDist s).full = none) : omegaOf s = none := by
  have := omegaOf_ge_ceilHalf hwf
  rw [h] at this
  cases hm : omegaOf s with
  | none => rfl
  | some m => rw [hm] at this; exact absurd this id

/-! ## Transport by weakening -/

/-- The carried floor `⌈L_d/2⌉`, read off a ledger's lower endpoint of `d`. -/
def omegaFloor (L : DistanceLedger) : Option Nat := ceilHalf L.full.lower

/-- The floor is monotone in the lower endpoint (`⊑^low`, §9.1). -/
theorem omegaFloor_mono {L L' : DistanceLedger} (h : leOpt L.full.lower L'.full.lower) :
    leOpt (omegaFloor L) (omegaFloor L') :=
  ceilHalf_mono h

/-- Weakening transport (§2h Row B): at a well-formed state, the floor read
    off any ledger sound for the exact distance bounds `ω`. -/
theorem omegaFloor_sound {s : CodeState} (hwf : EncodingWellFormed s) {L : DistanceLedger}
    (hL : LedgerSound (exactDist s) L) : leOpt (omegaFloor L) (omegaOf s) :=
  leOpt_trans (ceilHalf_mono hL.1.1) (omegaOf_ge_ceilHalf hwf)

/-- `C-SKIP`: the floor is unchanged and still bounds `ω` at the child. -/
theorem omegaFloor_skip {s t : CodeState} (hwf : EncodingWellFormed s)
    (h : Eval Command.skip s t) {L : DistanceLedger} (hL : LedgerSound (exactDist s) L) :
    leOpt (omegaFloor (skipLedger L)) (omegaOf t) := by
  rw [eval_skip_eq h]
  exact omegaFloor_sound hwf hL

/-- `C-ADD-CHECK`: the floor does not decrease; the parent's floor bounds
    `ω` at the child. -/
theorem omegaFloor_addCheck {σ : Sector} {S : List Nat} {s t : CodeState}
    (hwf : EncodingWellFormed s) (h : Eval (Command.addStab σ S) s t) {L : DistanceLedger}
    (hL : LedgerSound (exactDist s) L) : leOpt (omegaFloor L) (omegaOf t) :=
  leOpt_trans (ceilHalf_mono (leOpt_trans hL.1.1 (exactDist_add h).1))
    (omegaOf_ge_ceilHalf (wf_of_eval_all h hwf))

/-- Every kernel command and the graft, through the consumer transport: the
    child's floor is recomputed from the child's ledger (for
    `C-DELETE-CHECK`, `0` unpriced or `min(L_d, w_del, w_exp)` priced) and
    bounds `ω` at the child. -/
theorem omegaFloor_step (H : Hyp) {m : Command} {s t : CodeState}
    (hwf : EncodingWellFormed s) (h : Eval m s t) (hH : HypTrue exactDist H m s t)
    {L : DistanceLedger} (hL : LedgerSound (exactDist s) L) :
    leOpt (omegaFloor (propagateCmdK m s t L H)) (omegaOf t) :=
  omegaFloor_sound (wf_of_eval_all h hwf)
    (priced_interval_soundness_exact H L s t m hwf h hH hL)

/-- `C-DIRECT-SUM`: the floor recomputed from `min(L_d^A, L_d^B)` bounds `ω`
    at the sum. -/
theorem omegaFloor_directSum {a b : CodeState} (hwfA : EncodingWellFormed a)
    (hwfB : EncodingWellFormed b) (hQ : DisjointList a.Q b.Q) (hU : DisjointList a.used b.used)
    {A B : DistanceLedger} (hA : LedgerSound (exactDist a) A)
    (hB : LedgerSound (exactDist b) B) :
    leOpt (omegaFloor (directSumLedger A B)) (omegaOf (directSumState a b)) := by
  have hd := exactDist_directSumState (DirectSumCtx.ofWellFormed hQ hwfA hwfB)
  have hlow : leOpt (directSumLedger A B).full.lower (exactDist (directSumState a b)).full := by
    rw [hd]
    exact minOpt_monotone hA.1.1 hB.1.1
  exact leOpt_trans (ceilHalf_mono hlow)
    (omegaOf_ge_ceilHalf (directSum_wellFormed a b hwfA hwfB hQ hU))

/-! ## Parent-value substitution is refuted across `C-DELETE-CHECK` -/

/-- The nine-qubit Shor code (§4.37). -/
def shorParent : CodeState :=
  { Q := [0, 1, 2, 3, 4, 5, 6, 7, 8]
  , rows := [⟨0, Sector.Z, [0, 1]⟩, ⟨1, Sector.Z, [1, 2]⟩, ⟨2, Sector.Z, [3, 4]⟩,
             ⟨3, Sector.Z, [4, 5]⟩, ⟨4, Sector.Z, [6, 7]⟩, ⟨5, Sector.Z, [7, 8]⟩,
             ⟨6, Sector.X, [0, 1, 2, 3, 4, 5]⟩, ⟨7, Sector.X, [3, 4, 5, 6, 7, 8]⟩]
  , used := [0, 1, 2, 3, 4, 5, 6, 7] }

/-- `Z_q` on nine qubits. -/
def shorZ (q : Nat) : Pauli :=
  ⟨0, List.replicate 9 false, (List.range 9).map (fun i => i == q)⟩

theorem shorParent_wf : EncodingWellFormed shorParent := by
  exact encodingWellFormed_of_bool (by decide)

set_option maxRecDepth 100000 in
theorem shorParent_distX : exactDistance Sector.X shorParent = 3 := by decide

set_option maxRecDepth 100000 in
theorem shorParent_distZ : exactDistance Sector.Z shorParent = 3 := by decide

set_option maxRecDepth 100000 in
theorem shorParent_dist : (exactDist shorParent).full = some 3 := by
  show minOpt (exactDistOpt Sector.X shorParent) (exactDistOpt Sector.Z shorParent) = some 3
  unfold exactDistOpt
  rw [shorParent_distX, shorParent_distZ]
  rfl

theorem shorChild_wf : EncodingWellFormed (deleteState shorParent 6) := by
  exact encodingWellFormed_of_bool (by decide)

theorem shorChild_family :
    EqualSyndrome (deleteState shorParent 6) [shorZ 3, shorZ 6] ∧
      Nontrivial (deleteState shorParent 6) [shorZ 3, shorZ 6] ∧
      wmax [shorZ 3, shorZ 6] = 1 := by
  refine ⟨⟨by decide, ?_, ?_, ?_, ?_, ?_⟩, ?_, by decide⟩
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  · intro p hp q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide
  · intro p hp q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  · exact ⟨shorZ 6, List.mem_singleton_self _, (notInStab_iff shorChild_wf _).mpr (by decide)⟩

section ShorCounterexample

-- `omegaOf` enumerates `16^n` pairs; keep the elaborator from unfolding it on
-- the nine-qubit instance.
attribute [local irreducible] omegaOf

theorem not_leOpt_two_of_le_one {a o : Option Nat} (ha : a = some 2) (ho : leOpt o (some 1)) :
    ¬ leOpt a o := by
  subst ha
  intro h
  cases o with
  | none => exact ho
  | some m =>
      have h1 : m ≤ 1 := ho
      have h2 : 2 ≤ m := h
      omega

/-- §4.37: the parent's floor `⌈3/2⌉ = 2` does not bound `ω` after deleting
    the first `X`-row of the Shor code, where the child has a nontrivial
    equal-syndrome family of weight `1`. So the floor weakens across
    `C-DELETE-CHECK`, and the parent's value does not substitute. -/
theorem shor_omega_not_carried :
    ceilHalf (exactDist shorParent).full = some 2 ∧
      leOpt (omegaOf (deleteState shorParent 6)) (some 1) ∧
      ¬ leOpt (ceilHalf (exactDist shorParent).full) (omegaOf (deleteState shorParent 6)) := by
  obtain ⟨hF, hN, hw⟩ := shorChild_family
  have hle : leOpt (omegaOf (deleteState shorParent 6)) (some 1) :=
    leOpt_some_trans (omegaOf_le_family shorChild_wf hF hN) (Nat.le_of_eq hw)
  have hc : ceilHalf (exactDist shorParent).full = some 2 :=
    (congrArg ceilHalf shorParent_dist).trans rfl
  exact ⟨hc, hle, not_leOpt_two_of_le_one hc hle⟩

end ShorCounterexample

end CodeCalculus.GateRows
