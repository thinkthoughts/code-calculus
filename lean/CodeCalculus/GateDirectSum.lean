import CodeCalculus.GateFrameGroup

/-!
# Gate-realization rows across `C-DIRECT-SUM`

`spec/JUDGMENT_LAYER.md` §2h states one `C-DIRECT-SUM` cell for Row A (a
gate supported on one summand carries) and one for each of Rows C–F (gate
supported on `Q₁`, frame `F₁ ⊕ F₂` extended by zero, `A ⊆ F₁`)
(`spec/OPERATIONAL_SEMANTICS.md` §4.37; §4.53 for the invariance reading).
This module proves the cells for the tests of `GateRealization.lean` and
`GateFrames.lean`.

Representation. The sum `directSumState a b` has the qubit list
`a.Q ++ b.Q`, so a vector on the sum is a vector on `a` followed by one on
`b`. A gate on `a` is extended by zero (`Gate.padR`), an entry of `F₁` is
extended by zero on the right (`LogRep.padR`), and an entry of `F₂` on the
left (`LogRep.padL`); `sumFrame` is the frame `F₁ ⊕ F₂`.

What is proved. With the summands' displays disjoint (`DirectSumCtx`), the
gate's generators on `a`'s qubits, and the frame `F₂` consistent on `b`:

* the frame group of the sum restricted to `a`'s qubits is `a`'s frame
  group (`frameSign_directSum`), and so is the stabilizer group
  (`stabSign_directSum`);
* Row A: `preservesTest_directSum`, the sum's test equals the summand's;
* Row C: `preservesFrameTest_directSum`, likewise;
* Row D: `phaseFrameTest_directSum`, likewise, so the phase carries with the
  same `z`;
* Row E: `imageSignTest_directSum_left` (an entry of `F₁` keeps its
  verdict) and `imageSignTest_directSum_right` (an entry of `F₂` has image
  `f_e`);
* Row F: `addressesTest_directSum` (carries for `A ⊆ F₁`).

The Row A, C, D, and E-left statements are equalities of verdicts, so the
cells carry in both directions. No claim of these rows is stated for a gate
with support on both summands.
-/

namespace CodeCalculus.GateRows

/-! ## Extension by zero -/

/-- `p` on the first `n` of `n + m` qubits. -/
def Pauli.padR (m : Nat) (p : Pauli) : Pauli :=
  ⟨p.k, p.x ++ List.replicate m false, p.z ++ List.replicate m false⟩

/-- `p` on the last `m` of `n + m` qubits. -/
def Pauli.padL (n : Nat) (p : Pauli) : Pauli :=
  ⟨p.k, List.replicate n false ++ p.x, List.replicate n false ++ p.z⟩

def Gen.padR (m : Nat) (g : Gen) : Gen := { g with op := g.op.padR m }

/-- The gate extended by zero to the second summand. -/
def Gate.padR (m : Nat) (gate : Gate) : Gate := { gate with gens := gate.gens.map (Gen.padR m) }

def LogRep.padR (m : Nat) (e : LogRep) : LogRep := { e with vec := e.vec ++ List.replicate m false }

def LogRep.padL (n : Nat) (e : LogRep) : LogRep := { e with vec := List.replicate n false ++ e.vec }

/-- The frame `F₁ ⊕ F₂` on the sum, each entry extended by zero. -/
def sumFrame (nA nB : Nat) (F1 F2 : Frame) : Frame :=
  F1.map (LogRep.padR nB) ++ F2.map (LogRep.padL nA)

/-- An operator on `n` qubits. -/
def Pauli.OnLen (n : Nat) (p : Pauli) : Prop := p.x.length = n ∧ p.z.length = n

/-- A gate whose generators act on `n` qubits. -/
def GateOn (n : Nat) (gate : Gate) : Prop := ∀ g ∈ gate.gens, g.op.OnLen n

theorem xorVec_rep (m : Nat) :
    xorVec (List.replicate m false) (List.replicate m false) = List.replicate m false :=
  xorVec_replicate_false_left m _ List.length_replicate

theorem mul_padR {n m : Nat} {p q : Pauli} (hp : p.OnLen n) (hq : q.OnLen n) :
    Pauli.mul (p.padR m) (q.padR m) = (Pauli.mul p q).padR m := by
  show (⟨p.k + q.k + 2 * dotPar (p.z ++ _) (q.x ++ _), xorVec (p.x ++ _) (q.x ++ _),
    xorVec (p.z ++ _) (q.z ++ _)⟩ : Pauli) = _
  rw [dotPar_append_eq _ _ _ _ (by rw [hp.2, hq.1]), dotPar_replicate_false, Nat.add_zero,
    xorVec_append _ _ _ _ (by rw [hp.1, hq.1]), xorVec_append _ _ _ _ (by rw [hp.2, hq.2]),
    xorVec_rep]
  rfl

theorem one_padR (n m : Nat) : Pauli.one (n + m) = (Pauli.one n).padR m := by
  show (⟨0, List.replicate (n + m) false, List.replicate (n + m) false⟩ : Pauli) = _
  rw [← List.replicate_append_replicate]
  rfl

theorem mul_onLen {n : Nat} {p q : Pauli} (hp : p.OnLen n) (hq : q.OnLen n) :
    (Pauli.mul p q).OnLen n :=
  ⟨by show (xorVec p.x q.x).length = n; rw [xorVec_length _ _ (by rw [hp.1, hq.1]), hp.1],
   by show (xorVec p.z q.z).length = n; rw [xorVec_length _ _ (by rw [hp.2, hq.2]), hp.2]⟩

theorem one_onLen (n : Nat) : (Pauli.one n).OnLen n :=
  ⟨List.length_replicate, List.length_replicate⟩

theorem selProd_onLen {n : Nat} : ∀ (gs : List Gen) (T : List Bool),
    (∀ g ∈ gs, g.op.OnLen n) → (selProd n gs T).OnLen n
  | [], T, _ => by cases T <;> exact one_onLen n
  | _ :: _, [], _ => one_onLen n
  | g :: gs, true :: T, h =>
      mul_onLen (h g List.mem_cons_self)
        (selProd_onLen gs T (fun g' hg => h g' (List.mem_cons_of_mem _ hg)))
  | _ :: gs, false :: T, h => selProd_onLen gs T (fun g' hg => h g' (List.mem_cons_of_mem _ hg))

theorem selProd_padR {n m : Nat} : ∀ (gs : List Gen) (T : List Bool),
    (∀ g ∈ gs, g.op.OnLen n) →
    selProd (n + m) (gs.map (Gen.padR m)) T = (selProd n gs T).padR m
  | [], T, _ => by cases T <;> exact one_padR n m
  | _ :: _, [], _ => one_padR n m
  | g :: gs, true :: T, h => by
      have h' : ∀ g' ∈ gs, g'.op.OnLen n := fun g' hg => h g' (List.mem_cons_of_mem _ hg)
      show Pauli.mul (g.op.padR m) (selProd (n + m) (gs.map (Gen.padR m)) T) = _
      rw [selProd_padR gs T h', mul_padR (h g List.mem_cons_self) (selProd_onLen gs T h')]
      rfl
  | _ :: gs, false :: T, h => selProd_padR gs T (fun g' hg => h g' (List.mem_cons_of_mem _ hg))

theorem anticommutes_padR {n m : Nat} {p q : Pauli} (hp : p.OnLen n) (hq : q.OnLen n) :
    anticommutes (p.padR m) (q.padR m) = anticommutes p q := by
  unfold anticommutes Pauli.padR
  dsimp only
  rw [dotPar_append_eq _ _ _ _ (by rw [hp.1, hq.2]), dotPar_append_eq _ _ _ _ (by rw [hp.2, hq.1]),
    dotPar_replicate_false, Nat.add_zero, Nat.add_zero]

theorem anticommutes_padR_padL {n m : Nat} {p q : Pauli} (hp : p.OnLen n) :
    anticommutes (p.padR m) (q.padL n) = false := by
  unfold anticommutes Pauli.padR Pauli.padL
  dsimp only
  rw [dotPar_append_eq _ _ _ _ (by rw [hp.1, List.length_replicate]),
    dotPar_append_eq _ _ _ _ (by rw [hp.2, List.length_replicate]),
    dotPar_replicate_false, dotPar_replicate_false, dotPar_comm (List.replicate m false),
    dotPar_comm (List.replicate m false), dotPar_replicate_false, dotPar_replicate_false]
  rfl

theorem anticommutingGens_padR {n m : Nat} {gate : Gate} (hg : GateOn n gate) {p : Pauli}
    (hp : p.OnLen n) :
    anticommutingGens (gate.padR m) (p.padR m) =
      (anticommutingGens gate p).map (Gen.padR m) := by
  unfold anticommutingGens Gate.padR
  dsimp only
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro g hgm
  exact anticommutes_padR (hg g hgm) hp

theorem anticommutingGens_padR_padL {n m : Nat} {gate : Gate} (hg : GateOn n gate)
    (q : Pauli) : anticommutingGens (gate.padR m) (q.padL n) = [] := by
  unfold anticommutingGens Gate.padR
  dsimp only
  apply CodeCalculus.filter_eq_nil_of_forall_not
  intro g hgm
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hgm
  show ¬ anticommutes (g0.op.padR m) (q.padL n) = true
  rw [anticommutes_padR_padL (hg g0 hg0)]
  exact Bool.false_ne_true

theorem phaseNum_padR (m : Nat) : ∀ (gs : List Gen) (l : List Bool),
    phaseNum (gs.map (Gen.padR m)) l = phaseNum gs l
  | [], l => by cases l <;> rfl
  | _ :: _, [] => rfl
  | g :: gs, b :: l => by
      show (if g.neg != b then -(g.num : Int) else (g.num : Int)) +
          phaseNum (gs.map (Gen.padR m)) l = _
      rw [phaseNum_padR m gs l]
      rfl

theorem gens_onLen_of_sub {n : Nat} {gate : Gate} (hg : GateOn n gate) {gs : List Gen}
    (hsub : ∀ g ∈ gs, g ∈ gate.gens) : ∀ g ∈ gs, g.op.OnLen n :=
  fun g h => hg g (hsub g h)

/-! ## The tests read a sign function through the extension -/

/-- A sign function on the sum that agrees with `G` on operators extended by
    zero. -/
def PadAgree (n m : Nat) (G G' : SignFn) : Prop := ∀ q : Pauli, q.OnLen n → G' (q.padR m) = G q

theorem realized_padR {n m : Nat} {G G' : SignFn} (hG : PadAgree n m G G') {gs : List Gen}
    (hgs : ∀ g ∈ gs, g.op.OnLen n) (l : List Bool) :
    realized G' (n + m) (gs.map (Gen.padR m)) l = realized G n gs l := by
  unfold realized
  rw [List.length_map]
  congr 1
  funext T
  rw [selProd_padR gs T hgs, hG _ (selProd_onLen gs T hgs)]

theorem fixes_padR {n m : Nat} {G G' : SignFn} (hG : PadAgree n m G G') (den : Nat)
    {gs : List Gen} (hgs : ∀ g ∈ gs, g.op.OnLen n) :
    fixes G' (n + m) den (gs.map (Gen.padR m)) = fixes G n den gs := by
  unfold fixes
  rw [List.length_map]
  congr 1
  funext l
  rw [realized_padR hG hgs l, phaseNum_padR]

theorem rowTest_padR {n m : Nat} {G G' : SignFn} (hG : PadAgree n m G G') {gate : Gate}
    (hg : GateOn n gate) {p : Pauli} (hp : p.OnLen n) :
    rowTest G' (n + m) (gate.padR m) (p.padR m) = rowTest G n gate p := by
  unfold rowTest
  rw [anticommutingGens_padR hg hp]
  exact fixes_padR hG gate.den (gens_onLen_of_sub hg (fun g h => (List.mem_filter.mp h).1))

theorem phaseTest_padR {n m : Nat} {G G' : SignFn} (hG : PadAgree n m G G') {gate : Gate}
    (hg : GateOn n gate) (r : Int) :
    phaseTest G' (n + m) (gate.padR m) r = phaseTest G n gate r := by
  unfold phaseTest Gate.padR
  dsimp only
  rw [List.length_map]
  congr 1
  funext l
  rw [realized_padR hG hg l, phaseNum_padR]

theorem imageScalarTest_padR {n m : Nat} {G G' : SignFn} (hG : PadAgree n m G G')
    {gate : Gate} (hg : GateOn n gate) {p : Pauli} (hp : p.OnLen n) (neg : Bool) :
    imageScalarTest G' (n + m) (gate.padR m) (p.padR m) neg =
      imageScalarTest G n gate p neg := by
  unfold imageScalarTest
  rw [anticommutingGens_padR hg hp, List.length_map]
  have hgs := gens_onLen_of_sub hg (gs := anticommutingGens gate p)
    (fun g h => (List.mem_filter.mp h).1)
  show (allBoolLists (anticommutingGens gate p).length).all _ =
    (allBoolLists (anticommutingGens gate p).length).all _
  congr 1
  funext l
  rw [realized_padR hG hgs l, phaseNum_padR]
  rfl

/-! ## The frame group of the sum -/

theorem parityOn_replicate_false : ∀ (l : List Bool) (n : Nat),
    parityOn l (List.replicate n false) = false
  | [], n => by cases n <;> rfl
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => parityOn_replicate_false l n

/-- `SignedIn` as a row part and an entry part. -/
theorem signedIn_parts {s : CodeState} {F : Frame} (hF : LogField.LenOK s F) (σ : Sector)
    (v : List Bool) (c : Bool) :
    SignedIn s F σ v c ↔ ∃ cr ce : List Bool, cr.length = (sectorRows s σ).length ∧
      ce.length = (sectorEntries F σ).length ∧
      xorVec (combineRows s.Q.length ((sectorRows s σ).map (rowVector s.Q)) cr)
        (combineRows s.Q.length ((sectorEntries F σ).map LogRep.vec) ce) = v ∧
      parityOn ((sectorEntries F σ).map LogRep.sign) ce = c := by
  have hR : ∀ w ∈ (sectorRows s σ).map (rowVector s.Q), w.length = s.Q.length := by
    intro w hw
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
    exact rowVector_length s.Q r
  have hE : ∀ w ∈ (sectorEntries F σ).map LogRep.vec, w.length = s.Q.length := by
    intro w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    exact hF e (List.mem_filter.mp he).1
  have hfalse : ∀ c, parityOn ((sectorRows s σ).map (fun _ => false)) c = false :=
    fun c => parityOn_of_all_false _ c (fun x hx => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      rfl)
  have hglen : (sectorGens s F σ).length =
      (sectorRows s σ).length + (sectorEntries F σ).length := by
    unfold sectorGens sectorEntries
    rw [List.length_append, List.length_map, List.length_map]
  rw [signedIn_iff hF, sectorGens_fst, sectorGens_snd, hglen]
  constructor
  · rintro ⟨cs, hl, hcomb, hpar⟩
    have h1 : (cs.take (sectorRows s σ).length).length = (sectorRows s σ).length := by
      rw [List.length_take]
      omega
    have h2 : (cs.drop (sectorRows s σ).length).length = (sectorEntries F σ).length := by
      rw [List.length_drop]
      omega
    rw [← List.take_append_drop (sectorRows s σ).length cs] at hcomb hpar
    rw [combineRows_append _ _ _ _ _ hR hE (by rw [h1, List.length_map])
      (by rw [h2, List.length_map])] at hcomb
    rw [parityOn_append _ _ _ _ (by rw [h1, List.length_map]), hfalse] at hpar
    exact ⟨_, _, h1, h2, hcomb, by rw [← hpar, Bool.false_xor]⟩
  · rintro ⟨cr, ce, h1, h2, hcomb, hpar⟩
    refine ⟨cr ++ ce, by rw [List.length_append, h1, h2], ?_, ?_⟩
    · rw [combineRows_append _ _ _ _ _ hR hE (by rw [h1, List.length_map])
        (by rw [h2, List.length_map]), hcomb]
    · rw [parityOn_append _ _ _ _ (by rw [h1, List.length_map]), hfalse, hpar, Bool.false_xor]

theorem rowVector_sum_left {a b : CodeState} (C : DirectSumCtx a b) {r : Row} (hr : r ∈ a.rows) :
    rowVector (a.Q ++ b.Q) r = rowVector a.Q r ++ List.replicate b.Q.length false := by
  rw [rowVector_append, rowVector_eq_replicate_of_disjoint b.Q r
    (fun q hq hm => C.hQ q (C.hsupA r hr q hm) hq)]

theorem rowVector_sum_right {a b : CodeState} (C : DirectSumCtx a b) {r : Row} (hr : r ∈ b.rows) :
    rowVector (a.Q ++ b.Q) r = List.replicate a.Q.length false ++ rowVector b.Q r := by
  rw [rowVector_append, rowVector_eq_replicate_of_disjoint a.Q r
    (fun q hq hm => C.hQ q hq (C.hsupB r hr q hm))]

theorem sectorEntries_sumFrame (nA nB : Nat) (F1 F2 : Frame) (σ : Sector) :
    sectorEntries (sumFrame nA nB F1 F2) σ =
      (sectorEntries F1 σ).map (LogRep.padR nB) ++ (sectorEntries F2 σ).map (LogRep.padL nA) := by
  unfold sectorEntries sumFrame
  rw [List.filter_append, List.filter_map, List.filter_map]
  rfl

/-- Signed membership on the sum, on a vector extended by zero, is signed
    membership on the first summand, when `F₂` is consistent on `b`. -/
theorem signedIn_directSum {a b : CodeState} (C : DirectSumCtx a b) {F1 F2 : Frame}
    (hF1 : LogField.LenOK a F1) (hF2 : LogField.LenOK b F2)
    (hc2 : ∀ σ, SectorConsistent b F2 σ) (σ : Sector) {v : List Bool}
    (hv : v.length = a.Q.length) (c : Bool) :
    SignedIn (directSumState a b) (sumFrame a.Q.length b.Q.length F1 F2) σ
        (v ++ List.replicate b.Q.length false) c ↔ SignedIn a F1 σ v c := by
  have hFs : LogField.LenOK (directSumState a b) (sumFrame a.Q.length b.Q.length F1 F2) := by
    intro e he
    show e.vec.length = (a.Q ++ b.Q).length
    rw [List.length_append]
    rcases List.mem_append.mp he with h | h
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp h
      show (e0.vec ++ _).length = _
      rw [List.length_append, hF1 e0 he0, List.length_replicate]
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp h
      show (_ ++ e0.vec).length = _
      rw [List.length_append, hF2 e0 he0, List.length_replicate]
  have hRA : ∀ w ∈ (sectorRows a σ).map (rowVector a.Q), w.length = a.Q.length := by
    intro w hw
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
    exact rowVector_length a.Q r
  have hRB : ∀ w ∈ (sectorRows b σ).map (rowVector b.Q), w.length = b.Q.length := by
    intro w hw
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
    exact rowVector_length b.Q r
  have hEA : ∀ w ∈ (sectorEntries F1 σ).map LogRep.vec, w.length = a.Q.length := by
    intro w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    exact hF1 e (List.mem_filter.mp he).1
  have hEB : ∀ w ∈ (sectorEntries F2 σ).map LogRep.vec, w.length = b.Q.length := by
    intro w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    exact hF2 e (List.mem_filter.mp he).1
  have hrows : (sectorRows (directSumState a b) σ).map (rowVector (directSumState a b).Q) =
      ((sectorRows a σ).map (rowVector a.Q)).map (fun w => w ++ List.replicate b.Q.length false) ++
        ((sectorRows b σ).map (rowVector b.Q)).map
          (fun w => List.replicate a.Q.length false ++ w) := by
    rw [sectorRows_directSum, List.map_append, List.map_map, List.map_map]
    show List.map (rowVector (a.Q ++ b.Q)) _ ++ List.map (rowVector (a.Q ++ b.Q)) _ = _
    congr 1
    · apply List.map_congr_left
      intro r hr
      exact rowVector_sum_left C (List.mem_filter.mp hr).1
    · apply List.map_congr_left
      intro r hr
      exact rowVector_sum_right C (List.mem_filter.mp hr).1
  have hents : (sectorEntries (sumFrame a.Q.length b.Q.length F1 F2) σ).map LogRep.vec =
      ((sectorEntries F1 σ).map LogRep.vec).map (fun w => w ++ List.replicate b.Q.length false) ++
        ((sectorEntries F2 σ).map LogRep.vec).map
          (fun w => List.replicate a.Q.length false ++ w) := by
    rw [sectorEntries_sumFrame, List.map_append, List.map_map, List.map_map, List.map_map,
      List.map_map]
    rfl
  have hsigns : (sectorEntries (sumFrame a.Q.length b.Q.length F1 F2) σ).map LogRep.sign =
      (sectorEntries F1 σ).map LogRep.sign ++ (sectorEntries F2 σ).map LogRep.sign := by
    rw [sectorEntries_sumFrame, List.map_append, List.map_map, List.map_map]
    rfl
  have hlenR : (sectorRows (directSumState a b) σ).length =
      (sectorRows a σ).length + (sectorRows b σ).length := by
    rw [sectorRows_directSum, List.length_append]
  have hlenE : (sectorEntries (sumFrame a.Q.length b.Q.length F1 F2) σ).length =
      (sectorEntries F1 σ).length + (sectorEntries F2 σ).length := by
    rw [sectorEntries_sumFrame, List.length_append, List.length_map, List.length_map]
  have hn : (directSumState a b).Q.length = a.Q.length + b.Q.length := List.length_append
  rw [signedIn_parts hFs, signedIn_parts hF1, hrows, hents, hsigns, hlenR, hlenE, hn]
  constructor
  · rintro ⟨cr, ce, h1, h2, hcomb, hpar⟩
    have hr1 : (cr.take (sectorRows a σ).length).length =
        ((sectorRows a σ).map (rowVector a.Q)).length := by
      rw [List.length_take, List.length_map]
      omega
    have hr2 : (cr.drop (sectorRows a σ).length).length =
        ((sectorRows b σ).map (rowVector b.Q)).length := by
      rw [List.length_drop, List.length_map]
      omega
    have he1 : (ce.take (sectorEntries F1 σ).length).length =
        ((sectorEntries F1 σ).map LogRep.vec).length := by
      rw [List.length_take, List.length_map]
      omega
    have he2 : (ce.drop (sectorEntries F1 σ).length).length =
        ((sectorEntries F2 σ).map LogRep.vec).length := by
      rw [List.length_drop, List.length_map]
      omega
    rw [← List.take_append_drop (sectorRows a σ).length cr,
      ← List.take_append_drop (sectorEntries F1 σ).length ce,
      combineRows_split _ _ _ _ _ _ hRA hRB hr1 hr2,
      combineRows_split _ _ _ _ _ _ hEA hEB he1 he2,
      xorVec_append _ _ _ _ (by rw [combineRows_length _ _ _ hRA, combineRows_length _ _ _ hEA])]
      at hcomb
    rw [← List.take_append_drop (sectorEntries F1 σ).length ce,
      parityOn_append _ _ _ _ (by rw [he1, List.length_map, List.length_map])] at hpar
    have hlA : (xorVec (combineRows a.Q.length ((sectorRows a σ).map (rowVector a.Q))
        (cr.take (sectorRows a σ).length))
        (combineRows a.Q.length ((sectorEntries F1 σ).map LogRep.vec)
          (ce.take (sectorEntries F1 σ).length))).length = v.length := by
      rw [xorVec_length _ _ (by rw [combineRows_length _ _ _ hRA, combineRows_length _ _ _ hEA]),
        combineRows_length _ _ _ hRA, hv]
    obtain ⟨hA, hB⟩ := List.append_inj hcomb hlA
    have hBsigned : SignedIn b F2 σ (List.replicate b.Q.length false)
        (parityOn ((sectorEntries F2 σ).map LogRep.sign) (ce.drop (sectorEntries F1 σ).length)) :=
      (signedIn_parts hF2 σ _ _).mpr ⟨_, _, by rw [hr2, List.length_map],
        by rw [he2, List.length_map], hB, rfl⟩
    have hBf : parityOn ((sectorEntries F2 σ).map LogRep.sign)
        (ce.drop (sectorEntries F1 σ).length) = false := by
      cases hpb : parityOn ((sectorEntries F2 σ).map LogRep.sign)
          (ce.drop (sectorEntries F1 σ).length)
      · rfl
      · rw [hpb] at hBsigned
        exact absurd hBsigned (hc2 σ)
    rw [hBf, Bool.xor_false] at hpar
    exact ⟨_, _, by rw [hr1, List.length_map], by rw [he1, List.length_map], hA, hpar⟩
  · rintro ⟨cr, ce, h1, h2, hcomb, hpar⟩
    refine ⟨cr ++ List.replicate (sectorRows b σ).length false,
      ce ++ List.replicate (sectorEntries F2 σ).length false, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, h1, List.length_replicate]
    · rw [List.length_append, h2, List.length_replicate]
    · have z1 := combineRows_zero_coeffs b.Q.length ((sectorRows b σ).map (rowVector b.Q))
      have z2 := combineRows_zero_coeffs b.Q.length ((sectorEntries F2 σ).map LogRep.vec)
      rw [List.length_map] at z1 z2
      rw [combineRows_split _ _ _ _ _ _ hRA hRB (by rw [h1, List.length_map])
          (by rw [List.length_replicate, List.length_map]),
        combineRows_split _ _ _ _ _ _ hEA hEB (by rw [h2, List.length_map])
          (by rw [List.length_replicate, List.length_map]),
        xorVec_append _ _ _ _ (by rw [combineRows_length _ _ _ hRA, combineRows_length _ _ _ hEA]),
        hcomb, z1, z2, xorVec_rep]
    · rw [parityOn_append _ _ _ _ (by rw [h2, List.length_map]), parityOn_replicate_false, hpar,
        Bool.xor_false]

theorem sectorSign_directSum {a b : CodeState} (C : DirectSumCtx a b) {F1 F2 : Frame}
    (hF1 : LogField.LenOK a F1) (hF2 : LogField.LenOK b F2)
    (hc2 : ∀ σ, SectorConsistent b F2 σ) (σ : Sector) {v : List Bool}
    (hv : v.length = a.Q.length) :
    sectorSign (directSumState a b) (sumFrame a.Q.length b.Q.length F1 F2) σ
        (v ++ List.replicate b.Q.length false) = sectorSign a F1 σ v := by
  have e : ∀ c, signedInBool (directSumState a b) (sumFrame a.Q.length b.Q.length F1 F2) σ
      (v ++ List.replicate b.Q.length false) c = signedInBool a F1 σ v c := fun c =>
    Bool.eq_iff_iff.mpr ((signedInBool_iff _ _ _ _ _).trans
      ((signedIn_directSum C hF1 hF2 hc2 σ hv c).trans (signedInBool_iff _ _ _ _ _).symm))
  unfold sectorSign
  rw [e false, e true]

/-- The frame group of `C₁ ⊕ C₂` with the frame `F₁ ⊕ F₂`, on operators
    supported on `Q₁`, is the frame group of `C₁` with `F₁`
    (§4.37, the `C-DIRECT-SUM` cell: the group of the sum is the product of
    the factors' groups on disjoint qubits). -/
theorem frameSign_directSum {a b : CodeState} (C : DirectSumCtx a b) {F1 F2 : Frame}
    (hF1 : LogField.LenOK a F1) (hF2 : LogField.LenOK b F2)
    (hc2 : ∀ σ, SectorConsistent b F2 σ) :
    PadAgree a.Q.length b.Q.length (frameSign a F1)
      (frameSign (directSumState a b) (sumFrame a.Q.length b.Q.length F1 F2)) := by
  intro q hq
  unfold frameSign
  show (if q.k % 2 == 0 then joinSign q.k
      (sectorSign (directSumState a b) (sumFrame a.Q.length b.Q.length F1 F2) Sector.X
        (q.x ++ List.replicate b.Q.length false))
      (sectorSign (directSumState a b) (sumFrame a.Q.length b.Q.length F1 F2) Sector.Z
        (q.z ++ List.replicate b.Q.length false)) else none) = _
  rw [sectorSign_directSum C hF1 hF2 hc2 _ hq.1, sectorSign_directSum C hF1 hF2 hc2 _ hq.2]

theorem sumFrame_nil (nA nB : Nat) : sumFrame nA nB [] [] = [] := rfl

/-- The stabilizer group of the sum, on operators supported on `Q₁`, is the
    first summand's. -/
theorem stabSign_directSum {a b : CodeState} (C : DirectSumCtx a b) :
    PadAgree a.Q.length b.Q.length (stabSign a) (stabSign (directSumState a b)) := by
  have h := frameSign_directSum C (lenOK_nil a) (lenOK_nil b) (consistent_nil b)
  rw [sumFrame_nil, frameSign_nil, frameSign_nil] at h
  exact h

/-! ## Row operators of the sum -/

theorem sectorPauli_padR (n m : Nat) (σ : Sector) (v : List Bool) :
    sectorPauli (n + m) σ (v ++ List.replicate m false) = (sectorPauli n σ v).padR m := by
  cases σ <;> simp [sectorPauli, Pauli.padR, ← List.replicate_append_replicate]

theorem sectorPauli_padL (n m : Nat) (σ : Sector) (v : List Bool) :
    sectorPauli (n + m) σ (List.replicate n false ++ v) = (sectorPauli m σ v).padL n := by
  cases σ <;> simp [sectorPauli, Pauli.padL, ← List.replicate_append_replicate]

theorem sectorPauli_onLen (n : Nat) (σ : Sector) {v : List Bool} (hv : v.length = n) :
    (sectorPauli n σ v).OnLen n := by
  cases σ
  · exact ⟨hv, List.length_replicate⟩
  · exact ⟨List.length_replicate, hv⟩

theorem rowPauli_sum_left {a b : CodeState} (C : DirectSumCtx a b) {r : Row} (hr : r ∈ a.rows) :
    rowPauli (directSumState a b).Q r = (rowPauli a.Q r).padR b.Q.length := by
  unfold rowPauli
  show sectorPauli (a.Q ++ b.Q).length r.sector (rowVector (a.Q ++ b.Q) r) = _
  rw [List.length_append, rowVector_sum_left C hr, sectorPauli_padR]

theorem rowPauli_sum_right {a b : CodeState} (C : DirectSumCtx a b) {r : Row} (hr : r ∈ b.rows) :
    rowPauli (directSumState a b).Q r = (rowPauli b.Q r).padL a.Q.length := by
  unfold rowPauli
  show sectorPauli (a.Q ++ b.Q).length r.sector (rowVector (a.Q ++ b.Q) r) = _
  rw [List.length_append, rowVector_sum_right C hr, sectorPauli_padL]

theorem rowPauli_onLen (Q : List Nat) (r : Row) : (rowPauli Q r).OnLen Q.length :=
  sectorPauli_onLen _ _ (rowVector_length Q r)

/-! ## The cells -/

/-- Row C (and Row A with empty frames) across `C-DIRECT-SUM`, for any sign
    function on the sum that agrees with the summand's on `Q₁`. -/
theorem preservesIn_directSum {a b : CodeState} (C : DirectSumCtx a b) {G G' : SignFn}
    (hG : PadAgree a.Q.length b.Q.length G G') {gate : Gate} (hg : GateOn a.Q.length gate) :
    preservesIn G' (directSumState a b) (gate.padR b.Q.length) = preservesIn G a gate := by
  unfold preservesIn
  have hn : (directSumState a b).Q.length = a.Q.length + b.Q.length := List.length_append
  show (a.rows ++ b.rows).all _ = _
  rw [List.all_append, hn]
  have hB : b.rows.all (fun r => rowTest G' (a.Q.length + b.Q.length) (gate.padR b.Q.length)
      (rowPauli (directSumState a b).Q r)) = true := by
    rw [List.all_eq_true]
    intro r hr
    rw [rowPauli_sum_right C hr]
    unfold rowTest
    rw [anticommutingGens_padR_padL hg]
    exact fixes_nil _ _ _
  rw [hB, Bool.and_true]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  have he : ∀ r ∈ a.rows, rowTest G' (a.Q.length + b.Q.length) (gate.padR b.Q.length)
      (rowPauli (directSumState a b).Q r) = rowTest G a.Q.length gate (rowPauli a.Q r) := by
    intro r hr
    rw [rowPauli_sum_left C hr]
    exact rowTest_padR hG hg (rowPauli_onLen a.Q r)
  exact ⟨fun H r hr => by rw [← he r hr]; exact H r hr,
    fun H r hr => by rw [he r hr]; exact H r hr⟩

/-- Row C across `C-DIRECT-SUM`: with the gate on `Q₁` and the frame
    `F₁ ⊕ F₂`, the sum passes Row C's test exactly when the first summand
    does, so the cell carries. -/
theorem preservesFrameTest_directSum {a b : CodeState} (C : DirectSumCtx a b) {F1 F2 : Frame}
    (hF1 : LogField.LenOK a F1) (hF2 : LogField.LenOK b F2)
    (hc2 : ∀ σ, SectorConsistent b F2 σ) {gate : Gate} (hg : GateOn a.Q.length gate) :
    preservesFrameTest (directSumState a b) (sumFrame a.Q.length b.Q.length F1 F2)
        (gate.padR b.Q.length) = preservesFrameTest a F1 gate :=
  preservesIn_directSum C (frameSign_directSum C hF1 hF2 hc2) hg

/-- Row A across `C-DIRECT-SUM`: a gate supported on the first summand
    passes at the sum exactly when it passes at the summand. -/
theorem preservesTest_directSum {a b : CodeState} (C : DirectSumCtx a b) {gate : Gate}
    (hg : GateOn a.Q.length gate) :
    preservesTest (directSumState a b) (gate.padR b.Q.length) = preservesTest a gate :=
  preservesIn_directSum C (stabSign_directSum C) hg

/-- Row D across `C-DIRECT-SUM`: the phase on the sum's frame sector is the
    first summand's, same `z`. -/
theorem phaseFrameTest_directSum {a b : CodeState} (C : DirectSumCtx a b) {F1 F2 : Frame}
    (hF1 : LogField.LenOK a F1) (hF2 : LogField.LenOK b F2)
    (hc2 : ∀ σ, SectorConsistent b F2 σ) {gate : Gate} (hg : GateOn a.Q.length gate) (r : Int) :
    phaseFrameTest (directSumState a b) (sumFrame a.Q.length b.Q.length F1 F2)
        (gate.padR b.Q.length) r = phaseFrameTest a F1 gate r := by
  unfold phaseFrameTest
  have hn : (directSumState a b).Q.length = a.Q.length + b.Q.length := List.length_append
  rw [hn]
  exact phaseTest_padR (frameSign_directSum C hF1 hF2 hc2) hg r

theorem entryPauli_padR (n m : Nat) (e : LogRep) :
    entryPauli (n + m) (LogRep.padR m e) = (entryPauli n e).padR m :=
  sectorPauli_padR n m e.sector e.vec

theorem entryPauli_padL (n m : Nat) (e : LogRep) :
    entryPauli (n + m) (LogRep.padL n e) = (entryPauli m e).padL n :=
  sectorPauli_padL n m e.sector e.vec

/-- Row E across `C-DIRECT-SUM`, an entry of `F₁`: its verdict is
    unchanged. -/
theorem imageSignTest_directSum_left {a b : CodeState} (C : DirectSumCtx a b) {gate : Gate}
    (hg : GateOn a.Q.length gate) {e : LogRep} (he : e.vec.length = a.Q.length) (neg : Bool) :
    imageSignTest (directSumState a b) (gate.padR b.Q.length) (LogRep.padR b.Q.length e) neg =
      imageSignTest a gate e neg := by
  unfold imageSignTest
  have hn : (directSumState a b).Q.length = a.Q.length + b.Q.length := List.length_append
  rw [hn, entryPauli_padR]
  exact imageScalarTest_padR (stabSign_directSum C) hg (sectorPauli_onLen _ _ he) neg

/-- Row E across `C-DIRECT-SUM`, an entry of `F₂`: the gate commutes with
    it, so its image is `f_e`. -/
theorem imageSignTest_directSum_right {a b : CodeState} {gate : Gate}
    (hg : GateOn a.Q.length gate) (e : LogRep) :
    imageSignTest (directSumState a b) (gate.padR b.Q.length) (LogRep.padL a.Q.length e) false =
      true := by
  unfold imageSignTest imageScalarTest
  have hn : (directSumState a b).Q.length = a.Q.length + b.Q.length := List.length_append
  rw [hn, entryPauli_padL, anticommutingGens_padR_padL hg]
  show (impB _ (decide ((2 * (0 : Int) - 0) % (2 * (gate.padR b.Q.length).den) = 0)) &&
    true) = true
  rw [show (2 * (0 : Int) - 0) % (2 * ((gate.padR b.Q.length).den : Int)) = 0 by
    rw [Int.mul_zero, Int.sub_zero, Int.zero_emod]]
  cases realized _ _ _ _ <;> rfl

/-- Row F across `C-DIRECT-SUM`: `addresses_U(C₁; F₁, A)` carries to
    `addresses_U(C₁ ⊕ C₂; F₁ ⊕ F₂, A)` for `A ⊆ F₁`. -/
theorem addressesTest_directSum {a b : CodeState} (C : DirectSumCtx a b) {F1 F2 A : Frame}
    (hF1 : LogField.LenOK a F1) {gate : Gate} (hg : GateOn a.Q.length gate)
    (ha : addressesTest a gate F1 A = true) :
    addressesTest (directSumState a b) (gate.padR b.Q.length)
      (sumFrame a.Q.length b.Q.length F1 F2) (A.map (LogRep.padR b.Q.length)) = true := by
  unfold addressesTest at ha ⊢
  rw [Bool.and_eq_true] at ha ⊢
  refine ⟨by rw [preservesTest_directSum C hg]; exact ha.1, ?_⟩
  rw [List.all_eq_true]
  intro e he
  rcases List.mem_append.mp he with h | h
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp h
    have h0 := List.all_eq_true.mp ha.2 e0 he0
    rw [Bool.or_eq_true] at h0 ⊢
    rcases h0 with hc | hi
    · exact Or.inl (List.contains_iff_mem.mpr
        (List.mem_map_of_mem (List.contains_iff_mem.mp hc)))
    · refine Or.inr ?_
      rw [imageSignTest_directSum_left C hg (hF1 e0 he0)]
      exact hi
  · obtain ⟨e0, _, rfl⟩ := List.mem_map.mp h
    rw [imageSignTest_directSum_right hg e0, Bool.or_true]

/-! ## Row A with the gate on the second summand

§2h states Row A's `C-DIRECT-SUM` cell for a gate supported on `Q_A` or on
`Q_B`; Rows C–F are stated for `Q₁` only. The cell for `Q_B` reads only
the stabilizer group, so it needs no frame. -/

def Gen.padL (n : Nat) (g : Gen) : Gen := { g with op := g.op.padL n }

/-- The gate extended by zero to the first summand. -/
def Gate.padL (n : Nat) (gate : Gate) : Gate := { gate with gens := gate.gens.map (Gen.padL n) }

theorem dotPar_replicate_false_left' (n : Nat) (v : List Bool) :
    dotPar (List.replicate n false) v = 0 := by
  rw [dotPar_comm]
  exact dotPar_replicate_false v n

theorem mul_padL (n : Nat) (p q : Pauli) :
    Pauli.mul (p.padL n) (q.padL n) = (Pauli.mul p q).padL n := by
  show (⟨p.k + q.k + 2 * dotPar (List.replicate n false ++ p.z) (List.replicate n false ++ q.x),
    xorVec (List.replicate n false ++ p.x) (List.replicate n false ++ q.x),
    xorVec (List.replicate n false ++ p.z) (List.replicate n false ++ q.z)⟩ : Pauli) = _
  rw [dotPar_append_eq _ _ _ _ rfl, dotPar_replicate_false, Nat.zero_add,
    xorVec_append _ _ _ _ rfl, xorVec_append _ _ _ _ rfl, xorVec_rep]
  rfl

theorem one_padL (n m : Nat) : Pauli.one (n + m) = (Pauli.one m).padL n := by
  show (⟨0, List.replicate (n + m) false, List.replicate (n + m) false⟩ : Pauli) = _
  rw [← List.replicate_append_replicate]
  rfl

theorem selProd_padL (n m : Nat) : ∀ (gs : List Gen) (T : List Bool),
    selProd (n + m) (gs.map (Gen.padL n)) T = (selProd m gs T).padL n
  | [], T => by cases T <;> exact one_padL n m
  | _ :: _, [] => one_padL n m
  | g :: gs, true :: T => by
      show Pauli.mul (g.op.padL n) (selProd (n + m) (gs.map (Gen.padL n)) T) = _
      rw [selProd_padL n m gs T, mul_padL]
      rfl
  | _ :: gs, false :: T => selProd_padL n m gs T

theorem anticommutes_padL (n : Nat) (p q : Pauli) :
    anticommutes (p.padL n) (q.padL n) = anticommutes p q := by
  unfold anticommutes Pauli.padL
  dsimp only
  rw [dotPar_append_eq _ _ _ _ rfl, dotPar_append_eq _ _ _ _ rfl, dotPar_replicate_false,
    Nat.zero_add, Nat.zero_add]

theorem anticommutes_padL_padR {n m : Nat} {p q : Pauli} (hq : q.OnLen n) :
    anticommutes (p.padL n) (q.padR m) = false := by
  unfold anticommutes Pauli.padR Pauli.padL
  dsimp only
  rw [dotPar_append_eq _ _ _ _ (by rw [hq.2, List.length_replicate]),
    dotPar_append_eq _ _ _ _ (by rw [hq.1, List.length_replicate]),
    dotPar_replicate_false_left', dotPar_replicate_false_left', dotPar_replicate_false,
    dotPar_replicate_false]
  rfl

theorem anticommutingGens_padL (n : Nat) (gate : Gate) (p : Pauli) :
    anticommutingGens (gate.padL n) (p.padL n) =
      (anticommutingGens gate p).map (Gen.padL n) := by
  unfold anticommutingGens Gate.padL
  dsimp only
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro g _
  exact anticommutes_padL n g.op p

theorem anticommutingGens_padL_padR {n m : Nat} (gate : Gate) {q : Pauli} (hq : q.OnLen n) :
    anticommutingGens (gate.padL n) (q.padR m) = [] := by
  unfold anticommutingGens Gate.padL
  dsimp only
  apply CodeCalculus.filter_eq_nil_of_forall_not
  intro g hgm
  obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hgm
  show ¬ anticommutes (g0.op.padL n) (q.padR m) = true
  rw [anticommutes_padL_padR hq]
  exact Bool.false_ne_true

theorem phaseNum_padL (n : Nat) : ∀ (gs : List Gen) (l : List Bool),
    phaseNum (gs.map (Gen.padL n)) l = phaseNum gs l
  | [], l => by cases l <;> rfl
  | _ :: _, [] => rfl
  | g :: gs, b :: l => by
      show (if g.neg != b then -(g.num : Int) else (g.num : Int)) +
          phaseNum (gs.map (Gen.padL n)) l = _
      rw [phaseNum_padL n gs l]
      rfl

/-- A sign function on the sum that agrees with `G` on operators extended by
    zero on the left. -/
def PadAgreeL (n m : Nat) (G G' : SignFn) : Prop :=
  ∀ q : Pauli, q.OnLen m → G' (q.padL n) = G q

theorem realized_padL {n m : Nat} {G G' : SignFn} (hG : PadAgreeL n m G G') {gs : List Gen}
    (hgs : ∀ g ∈ gs, g.op.OnLen m) (l : List Bool) :
    realized G' (n + m) (gs.map (Gen.padL n)) l = realized G m gs l := by
  unfold realized
  rw [List.length_map]
  congr 1
  funext T
  rw [selProd_padL n m gs T, hG _ (selProd_onLen gs T hgs)]

theorem rowTest_padL {n m : Nat} {G G' : SignFn} (hG : PadAgreeL n m G G') {gate : Gate}
    (hg : GateOn m gate) (p : Pauli) :
    rowTest G' (n + m) (gate.padL n) (p.padL n) = rowTest G m gate p := by
  unfold rowTest fixes
  rw [anticommutingGens_padL, List.length_map]
  congr 1
  funext l
  have hgs : ∀ g ∈ anticommutingGens gate p, g.op.OnLen m :=
    gens_onLen_of_sub hg (fun g h => (List.mem_filter.mp h).1)
  rw [realized_padL hG hgs l, phaseNum_padL]
  rfl

/-- The stabilizer group of the sum, on operators supported on `Q₂`, is the
    second summand's. -/
theorem stabSign_directSum_right {a b : CodeState} (C : DirectSumCtx a b) :
    PadAgreeL a.Q.length b.Q.length (stabSign b) (stabSign (directSumState a b)) := by
  intro q _
  have hspan : ∀ (σ : Sector) (v : List Bool),
      inSpanRowsBool (directSumState a b).Q (sectorRows (directSumState a b) σ)
        (List.replicate a.Q.length false ++ v) = inSpanRowsBool b.Q (sectorRows b σ) v := by
    intro σ v
    apply Bool.eq_iff_iff.mpr
    rw [exact_inSpanRowsBool_iff, exact_inSpanRowsBool_iff, sectorRows_directSum]
    show inSpanRows (a.Q ++ b.Q) _ _ ↔ _
    rw [inSpanRows_directSum_split a.Q b.Q _ _ _ v (C.missA σ) (C.missB σ)
      List.length_replicate]
    exact ⟨fun h => h.2, fun h => ⟨inSpanRows_zero _ _, h⟩⟩
  unfold stabSign
  show (if (q.k % 2 == 0 &&
      inSpanRowsBool (directSumState a b).Q (sectorRows (directSumState a b) Sector.X)
        (List.replicate a.Q.length false ++ q.x) &&
      inSpanRowsBool (directSumState a b).Q (sectorRows (directSumState a b) Sector.Z)
        (List.replicate a.Q.length false ++ q.z)) = true then some (q.k % 4 == 2) else none) = _
  rw [hspan, hspan]

/-- Row A across `C-DIRECT-SUM`, gate on the second summand: the sum passes
    exactly when the summand does. -/
theorem preservesTest_directSum_right {a b : CodeState} (C : DirectSumCtx a b) {gate : Gate}
    (hg : GateOn b.Q.length gate) :
    preservesTest (directSumState a b) (gate.padL a.Q.length) = preservesTest b gate := by
  unfold preservesTest
  have hn : (directSumState a b).Q.length = a.Q.length + b.Q.length := List.length_append
  show (a.rows ++ b.rows).all _ = _
  rw [List.all_append, hn]
  have hA : a.rows.all (fun r => rowTest (stabSign (directSumState a b))
      (a.Q.length + b.Q.length) (gate.padL a.Q.length)
      (rowPauli (directSumState a b).Q r)) = true := by
    rw [List.all_eq_true]
    intro r hr
    rw [rowPauli_sum_left C hr]
    unfold rowTest
    rw [anticommutingGens_padL_padR gate (rowPauli_onLen a.Q r)]
    exact fixes_nil _ _ _
  rw [hA, Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  have he : ∀ r ∈ b.rows, rowTest (stabSign (directSumState a b)) (a.Q.length + b.Q.length)
      (gate.padL a.Q.length) (rowPauli (directSumState a b).Q r) =
        rowTest (stabSign b) b.Q.length gate (rowPauli b.Q r) := by
    intro r hr
    rw [rowPauli_sum_right C hr]
    exact rowTest_padL (stabSign_directSum_right C) hg _
  exact ⟨fun H r hr => by rw [← he r hr]; exact H r hr,
    fun H r hr => by rw [he r hr]; exact H r hr⟩

end CodeCalculus.GateRows
