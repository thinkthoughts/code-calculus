import CodeCalculus.Gate6Soundness
import CodeCalculus.FixtureEvalReplay

/-! # Witness pairs for the `unavailable` exact-distance cells

`spec/OPERATIONAL_SEMANTICS.md` §4.63 and §4.68 give, for each
exact-distance cell that reads `unavailable` (and for the `open` exact value of
`C-ADD-CHECK`), a pair of instances whose inputs are equal and whose children
have different exact distances. This module states the smallest member of each
hand family over the exact distance `exactDist` (`Gate6Soundness.lean`):

* `C-DELETE-CHECK` and `E-SPLIT`: the parents `S(2,1) ⊕ F_Z` and
  `S(2,1) ⊕ K_Z(1,2)` have the same exact distances, and deleting the gadget's
  extra `Z`-row (as a deletion, or as a split at the namespace of `S(2,1)`)
  gives children with `d_X = 1` and `d_X = 2`.
* `E-PUNCTURE`: the parents `S(2,1) ⊕ F_Z` and `S(2,1) ⊕ H(1,1)` have the same
  exact distances, and puncturing the gadget's qubit gives children with
  `d_X = 2` and `d_X = 1`.
* `C-ADD-CHECK`: one parent `S(1,2) ⊕ S(2,2)` with exact `d = 1`, and two added
  `X`-rows giving children with `d = 2` and `d = 1`. This is the pair for the
  strict-improvement cell without its enumeration, and for the `open` exact
  value.

Each transition is replayed under `Eval`, so it satisfies every applicability
premise, and every distance is decided by the kernel (`decide`). The statements
are instances, not the families: that the families of §4.63 and §4.68 are pairs
at every parameter is hand-derived only. -/

namespace CodeCalculus

/-! ## The states -/

/-- `S(2,1) ⊕ F_Z`: the Shor code with one block of two qubits, and a qubit
    with a single `Z`-row. -/
def wpDeleteFree : CodeState :=
  { Q := [0, 1, 2]
  , rows := [⟨0, Sector.Z, [0, 1]⟩, ⟨1, Sector.Z, [2]⟩]
  , used := [0, 1] }

/-- `S(2,1) ⊕ K_Z(1,2)`: the gadget is `S(2,1)` on `{2,3}` with the extra
    `Z`-row `{2}`, a least-weight `Z`-logical of it. -/
def wpDeleteGadget : CodeState :=
  { Q := [0, 1, 2, 3]
  , rows := [⟨0, Sector.Z, [0, 1]⟩, ⟨1, Sector.Z, [2, 3]⟩, ⟨2, Sector.Z, [2]⟩]
  , used := [0, 1, 2] }

/-- `S(2,1) ⊕ H(1,1)`: the gadget is a qubit `2` and the qubit `3` with the
    `X`-row and the `Z`-row `{2,3}`. -/
def wpPunctureGadget : CodeState :=
  { Q := [0, 1, 2, 3]
  , rows := [⟨0, Sector.Z, [0, 1]⟩, ⟨1, Sector.X, [2, 3]⟩, ⟨2, Sector.Z, [2, 3]⟩]
  , used := [0, 1, 2] }

/-- `S(1,2) ⊕ S(2,2)`: two blocks of one qubit with the `X`-row `{0,1}`, and
    two blocks of two qubits with the `Z`-rows `{2,3}`, `{4,5}` and the `X`-row
    `{2,3,4,5}`. -/
def wpAddParent : CodeState :=
  { Q := [0, 1, 2, 3, 4, 5]
  , rows := [⟨0, Sector.X, [0, 1]⟩, ⟨1, Sector.Z, [2, 3]⟩, ⟨2, Sector.Z, [4, 5]⟩,
      ⟨3, Sector.X, [2, 3, 4, 5]⟩]
  , used := [0, 1, 2, 3] }

theorem wpDeleteFree_wf : EncodingWellFormed wpDeleteFree :=
  encodingWellFormed_of_bool (by decide)
theorem wpDeleteGadget_wf : EncodingWellFormed wpDeleteGadget :=
  encodingWellFormed_of_bool (by decide)
theorem wpPunctureGadget_wf : EncodingWellFormed wpPunctureGadget :=
  encodingWellFormed_of_bool (by decide)
theorem wpAddParent_wf : EncodingWellFormed wpAddParent :=
  encodingWellFormed_of_bool (by decide)

/-! ## `C-DELETE-CHECK` -/

/-- The two deletions evaluate. -/
theorem wpDelete_eval :
    Eval (Command.delete 1) wpDeleteFree (deleteState wpDeleteFree 1) ∧
      Eval (Command.delete 2) wpDeleteGadget (deleteState wpDeleteGadget 2) :=
  ⟨Eval.delete (by decide) (independentGenerator_of_bool (by decide)) rfl,
    Eval.delete (by decide) (independentGenerator_of_bool (by decide)) rfl⟩

/-- Witness pair for the unpriced `C-DELETE-CHECK` exact value: the parents
    have equal exact distances (`d_X = 2`, `d_Z = 1`), and the children have
    `d_X = 1` and `d_X = 2`. -/
theorem wpDelete_pair :
    exactDist wpDeleteFree = exactDist wpDeleteGadget ∧
      (exactDist wpDeleteFree).x = some 2 ∧ (exactDist wpDeleteFree).z = some 1 ∧
      (exactDist (deleteState wpDeleteFree 1)).x = some 1 ∧
      (exactDist (deleteState wpDeleteGadget 2)).x = some 2 := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  have hx : exactDistOpt Sector.X wpDeleteFree = exactDistOpt Sector.X wpDeleteGadget := by decide
  have hz : exactDistOpt Sector.Z wpDeleteFree = exactDistOpt Sector.Z wpDeleteGadget := by decide
  unfold exactDist
  rw [hx, hz]

/-! ## `E-SPLIT` -/

/-- The two splits at the namespace `{0,1}` of `S(2,1)` evaluate; each deletes
    the gadget's extra row, and no row crosses the cut. -/
theorem wpSplit_eval :
    Eval (Command.split [0, 1] [1]) wpDeleteFree (deleteAll wpDeleteFree [1]) ∧
      Eval (Command.split [0, 1] [2]) wpDeleteGadget (deleteAll wpDeleteGadget [2]) :=
  ⟨Eval.split (by decide) (by decide) (by decide) (by decide) (by decide) rfl,
    Eval.split (by decide) (by decide) (by decide) (by decide) (by decide) rfl⟩

/-- Witness pair for the unpriced `E-SPLIT` exact value: the children of the
    two splits are those of the deletions, with `d_X = 1` and `d_X = 2`. -/
theorem wpSplit_pair :
    exactDist wpDeleteFree = exactDist wpDeleteGadget ∧
      (exactDist (deleteAll wpDeleteFree [1])).x = some 1 ∧
      (exactDist (deleteAll wpDeleteGadget [2])).x = some 2 :=
  ⟨wpDelete_pair.1, wpDelete_pair.2.2.2.1, wpDelete_pair.2.2.2.2⟩

/-! ## `E-PUNCTURE` -/

theorem wpPunctureFree_child_wf : EncodingWellFormed (punctureState wpDeleteFree 2) :=
  encodingWellFormed_of_bool (by decide)
theorem wpPunctureGadget_child_wf : EncodingWellFormed (punctureState wpPunctureGadget 3) :=
  encodingWellFormed_of_bool (by decide)

/-- The two punctures evaluate. -/
theorem wpPuncture_eval :
    Eval (Command.puncture 2) wpDeleteFree (punctureState wpDeleteFree 2) ∧
      Eval (Command.puncture 3) wpPunctureGadget (punctureState wpPunctureGadget 3) :=
  ⟨Eval.puncture (by decide) rfl,
    Eval.puncture (by decide) rfl⟩

/-- Witness pair for the unpriced `E-PUNCTURE` exact value: the parents have
    equal exact distances, and the children have `d_X = 2` and `d_X = 1`. -/
theorem wpPuncture_pair :
    exactDist wpDeleteFree = exactDist wpPunctureGadget ∧
      (exactDist (punctureState wpDeleteFree 2)).x = some 2 ∧
      (exactDist (punctureState wpPunctureGadget 3)).x = some 1 := by
  refine ⟨?_, by decide, by decide⟩
  have hx : exactDistOpt Sector.X wpDeleteFree = exactDistOpt Sector.X wpPunctureGadget := by decide
  have hz : exactDistOpt Sector.Z wpDeleteFree = exactDistOpt Sector.Z wpPunctureGadget := by decide
  unfold exactDist
  rw [hx, hz]

/-! ## `C-ADD-CHECK` -/

/-- The two additions evaluate: the `X`-row `{0}` (a least-weight `X`-logical
    of the first summand) and the `X`-row `{2,3}` (one of the second). -/
theorem wpAdd_eval :
    Eval (Command.addStab Sector.X [0]) wpAddParent (addState wpAddParent Sector.X [0]) ∧
      Eval (Command.addStab Sector.X [2, 3]) wpAddParent
        (addState wpAddParent Sector.X [2, 3]) :=
  ⟨Eval.add (by decide) (by decide) (by decide) (by decide)
      (not_inSpanRows_of_bool (by decide)) rfl (by decide),
    Eval.add (by decide) (by decide) (by decide) (by decide)
      (not_inSpanRows_of_bool (by decide)) rfl (by decide)⟩

/-- Witness pair for `C-ADD-CHECK` read with the exact parent distance alone
    (the strict-improvement cell without its enumeration, and the `open` exact
    value): one parent with exact `d = 1`, and children with `d = 2` and
    `d = 1`. -/
theorem wpAdd_pair :
    (exactDist wpAddParent).full = some 1 ∧
      (exactDist (addState wpAddParent Sector.X [0])).full = some 2 ∧
      (exactDist (addState wpAddParent Sector.X [2, 3])).full = some 1 := by
  refine ⟨by decide, by decide, by decide⟩

end CodeCalculus
