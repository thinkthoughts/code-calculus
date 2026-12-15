import CodeCalculus.CayleyTables

/-!
# The coset lift: definitions

The definitions of the optional subgroup argument of `L-LIFTED`,
`lift_{G;H}(A, B)` (`spec/OPERATIONAL_SEMANTICS.md` §2 card, *Coset inputs*,
and §4.49; `OBL-COSET-LIFT-INPUTS`). They live here, ahead of `Eval.lean`,
so that the evaluation relation can name them. The theorems are in
`CosetLift.lean`.

**Over a finite group.** A subgroup `H ≤ G` is given by its membership test
`inH`. Two elements are in one left coset when `u⁻¹ v ∈ H` (`cosetRel`). A
coset is represented by its least member (`cosetRep`), and the cosets
`Ω = G/H` are listed by their representatives in increasing order
(`cosetReps`), which is the enumeration of §4.49 by least enumeration index.

Row `η` of `L_H(x)` has at the coset `κ` the parity of the number of terms
`g` of `x` with `g κ = η`, that is `κ = g⁻¹ η` (`cosetLeftRow`). Row `η` of
`R_H(y)` has at `κ` the parity of the number of terms `n` of `y` with
`κ n = η`, that is `κ = η n⁻¹` (`cosetRightRow`). Each is computed from the
representative of `η`, as in §4.49 *Single-valuedness* and in
`machine/constructors.py` (`_left_coset_rows`, `_right_coset_rows`). The
natural rows and the qubit layout are those of the regular lift
(`cayleyLiftVectors`) with `Ω` in place of `G` as the block index.

**Over a table.** The term language carries the group as its multiplication
table and `H` as a list of generators. `H` is the closure of `{e}` under right
multiplication by the generators (`subgroupMembers`), `|G|` rounds being
enough. The typing check `tableSubgroupTyped` asks that the generators lie in
`G` and that the closure contain `e` and be closed under the product and the
inverse: in a finite group the closure always is, so the check rejects no
well-formed input. `tableNormalizerTyped` is the normalizer premise of
§4.49: every term `n` of `B` satisfies `n⁻¹ h n ∈ H` and `n h n⁻¹ ∈ H` for
every `h ∈ H`, which is `n ∈ N_G(H)`. The Python transcription checks
`n s n⁻¹ ∈ H` on the generators `s` only, which for a finite group accepts the
same terms.
-/

namespace CodeCalculus

/-! ## Over a finite group -/

/-- `u` and `v` lie in one left coset of `H`: `u⁻¹ v ∈ H`. -/
def cosetRel (G : FiniteGroup) (inH : Nat → Bool) (u v : Nat) : Bool :=
  inH (G.mul (G.inv u) v)

/-- The representative of the coset `uH`: its least member. -/
def cosetRep (G : FiniteGroup) (inH : Nat → Bool) (u : Nat) : Nat :=
  firstWhere (fun c => cosetRel G inH c u) (List.range G.order)

/-- The cosets `G/H`, listed by their representatives in increasing order. -/
def cosetReps (G : FiniteGroup) (inH : Nat → Bool) : List Nat :=
  (List.range G.order).filter (fun c => cosetRep G inH c == c)

/-- Row `r` of `L_H(x)` (`r` a representative): at the coset `κ`, the parity
    of the number of terms `g` of `x` with `g⁻¹ r ∈ κ`. -/
def cosetLeftRow (G : FiniteGroup) (inH : Nat → Bool) (x : List Nat) (r : Nat) :
    List Bool :=
  (cosetReps G inH).map (fun c =>
    (x.filter (fun g => cosetRep G inH (G.mul (G.inv (g % G.order)) r) == c)).length % 2 == 1)

/-- Row `r` of `R_H(y)` (`r` a representative): at the coset `κ`, the parity
    of the number of terms `n` of `y` with `r n⁻¹ ∈ κ`. -/
def cosetRightRow (G : FiniteGroup) (inH : Nat → Bool) (y : List Nat) (r : Nat) :
    List Bool :=
  (cosetReps G inH).map (fun c =>
    (y.filter (fun n => cosetRep G inH (G.mul r (G.inv (n % G.order))) == c)).length % 2 == 1)

/-- Qubit count `[G:H] (n_A n_B + m_A m_B)` of the coset lift. -/
def cosetLiftQubits (G : FiniteGroup) (inH : Nat → Bool) (A B : List (List (List Nat))) :
    Nat :=
  (cosetReps G inH).length * (cayleyMatCols A * cayleyMatCols B + A.length * B.length)

/-- Natural `X`-row `(a, j, η)` of the coset lift. -/
def cosetLiftXVector (G : FiniteGroup) (inH : Nat → Bool) (A B : List (List (List Nat)))
    (aj : Nat × Nat) (r : Nat) : List Bool :=
  (indexPairs (cayleyMatCols A) (cayleyMatCols B)).flatMap (fun ij =>
    if ij.2 = aj.2 then cosetLeftRow G inH (cayleyEntry A aj.1 ij.1) r
    else List.replicate (cosetReps G inH).length false) ++
  (indexPairs A.length B.length).flatMap (fun ab =>
    if ab.1 = aj.1 then cosetRightRow G inH (cayleyInv G (cayleyEntry B ab.2 aj.2)) r
    else List.replicate (cosetReps G inH).length false)

/-- Natural `Z`-row `(i, b, η)` of the coset lift. -/
def cosetLiftZVector (G : FiniteGroup) (inH : Nat → Bool) (A B : List (List (List Nat)))
    (ib : Nat × Nat) (r : Nat) : List Bool :=
  (indexPairs (cayleyMatCols A) (cayleyMatCols B)).flatMap (fun ij =>
    if ij.1 = ib.1 then cosetRightRow G inH (cayleyEntry B ib.2 ij.2) r
    else List.replicate (cosetReps G inH).length false) ++
  (indexPairs A.length B.length).flatMap (fun ab =>
    if ab.2 = ib.2 then cosetLeftRow G inH (cayleyInv G (cayleyEntry A ab.1 ib.1)) r
    else List.replicate (cosetReps G inH).length false)

/-- Natural vectors of the coset lift, in the order of §2. -/
def cosetLiftVectors (G : FiniteGroup) (inH : Nat → Bool) (A B : List (List (List Nat))) :
    List (Sector × List Bool) :=
  ((indexPairs A.length (cayleyMatCols B)).flatMap (fun aj =>
    (cosetReps G inH).map (cosetLiftXVector G inH A B aj))).map (fun v => (Sector.X, v)) ++
  ((indexPairs (cayleyMatCols A) B.length).flatMap (fun ib =>
    (cosetReps G inH).map (cosetLiftZVector G inH A B ib))).map (fun v => (Sector.Z, v))

/-- Constructed state of the coset lift: the retained display of the natural
    rows on the fresh namespace (§4.34). -/
def cosetLiftState (G : FiniteGroup) (inH : Nat → Bool) (A B : List (List (List Nat))) :
    CodeState :=
  constructedState (cosetLiftQubits G inH A B) (cosetLiftVectors G inH A B)

/-! ## Over a table -/

/-- One round of the closure: the elements already listed and every `h s`
    with `h` listed and `s` a generator, in increasing order. -/
def subgroupStep (t : List (List Nat)) (gens mem : List Nat) : List Nat :=
  (List.range t.length).filter (fun g =>
    mem.contains g || mem.any (fun h => gens.any (fun s => tableMul t h s == g)))

/-- `fuel` rounds of the closure. -/
def subgroupClosure (t : List (List Nat)) (gens : List Nat) : Nat → List Nat → List Nat
  | 0, mem => mem
  | fuel + 1, mem => subgroupClosure t gens fuel (subgroupStep t gens mem)

/-- The members of `H`: `|G|` rounds of the closure from `{e}`. -/
def subgroupMembers (t : List (List Nat)) (gens : List Nat) : List Nat :=
  subgroupClosure t gens t.length [tableE t]

/-- The membership test of `H`. -/
def subgroupTest (t : List (List Nat)) (gens : List Nat) (g : Nat) : Bool :=
  (subgroupMembers t gens).contains g

/-- The subgroup typing check: generators in `G`, and the closure contains
    `e` and is closed under the product and the inverse. -/
def tableSubgroupTyped (t : List (List Nat)) (gens : List Nat) : Bool :=
  gens.all (fun s => decide (s < t.length)) &&
    subgroupTest t gens (tableE t) &&
    (subgroupMembers t gens).all (fun a => (subgroupMembers t gens).all (fun b =>
      subgroupTest t gens (tableMul t a b))) &&
    (subgroupMembers t gens).all (fun a => subgroupTest t gens (tableInv t a))

/-- `n ∈ N_G(H)`: `n⁻¹ h n ∈ H` and `n h n⁻¹ ∈ H` for every `h ∈ H`. -/
def tableNormalizes (t : List (List Nat)) (gens : List Nat) (n : Nat) : Bool :=
  (subgroupMembers t gens).all (fun h =>
    subgroupTest t gens (tableMul t (tableMul t (tableInv t n) h) n) &&
      subgroupTest t gens (tableMul t (tableMul t n h) (tableInv t n)))

/-- The normalizer premise of §4.49: every term of `B` lies in `N_G(H)`. -/
def tableNormalizerTyped (t : List (List Nat)) (gens : List Nat)
    (B : List (List (List Nat))) : Bool :=
  B.all (fun row => row.all (fun y => y.all (tableNormalizes t gens)))

/-- The state of `lift_{G;H}(A, B)` for `G` given by its table and `H` by
    its generators. -/
def tableCosetLiftState (t : List (List Nat)) (gens : List Nat)
    (A B : List (List (List Nat))) : CodeState :=
  cosetLiftState (tableGroup t) (subgroupTest t gens) A B

end CodeCalculus
