import CodeCalculus.GenDecision
import CodeCalculus.StepRecognition
import CodeCalculus.MixSupport
import CodeCalculus.RebaseRankSector

/-!
# Step recognition for the `gen` fragment

`CodeCalculus/GenDecision.lean` decides the `gen` sentences of `Derives` under
the hypothesis that the source premises `GSrc` and the transport premises `GTr`
are decidable. Each premise asks whether some command, with some parameters,
relates two consecutive states. `CodeCalculus/StepRecognition.lean` answers that
for the four kernel commands. This module answers it for every other command
that a `gen` rule reads, except `decouple`.

* `Eval` is inverted on `extend`, `peel`, `puncture`, `hadamard` (both rules),
  `rebase`, `cnotSwap`, `split`, and `relabel`, and each rule's premises are
  decidable for fixed parameters.
* Each command's parameters lie in a finite candidate list read off the two
  states: a qubit of the namespace, a sector, a displayed identifier, a
  repeat-free word over the namespace or the displayed identifiers, a square
  0/1 or Boolean matrix of the right size, or a list of label pairs. The
  candidate lists are exponential; this is a proof of decidability, not an
  efficient procedure.
* `gsrc_iff` and `gtr_iff` characterize the source and transport premises by
  chain position, so `GSrc cs` and `GTr cs` are decidable, given a decision for
  the `decouple` source premise.
* `decGenChain`: on an evaluation chain with a well-formed head, `Derives dM cs
  (Ann.gen j r σ S)` is decidable, with the `decouple` source as the only
  hypothesis (`DecoupleSrc`).

**Not covered: `decouple`.** Its step quantifies over arbitrary gate lists,
arbitrary torus periods (any number of trailing `1`s gives the same torus), and
certificate polynomial matrices `TX` and `TZ`, so `DecoupleSrc` is a
hypothesis here. `CodeCalculus/DecoupleStep.lean` reduces it to the step
predicate `DecoupleStep`, and `CodeCalculus/DecoupleDecision.lean` decides that
predicate.

No `sorry`; the module depends only on `propext` and `Quot.sound`.
-/

namespace CodeCalculus.GenStepRecognition

open CodeCalculus.GenDecision CodeCalculus.StepRecognition

/-! ### Finite candidate lists -/

/-- All words of length `n` over `A`. -/
def wordsG {β : Type} (A : List β) : Nat → List (List β)
  | 0 => [[]]
  | n + 1 => A.flatMap (fun a => (wordsG A n).map (a :: ·))

theorem mem_wordsG {β : Type} {A : List β} :
    ∀ {l : List β}, (∀ x ∈ l, x ∈ A) → l ∈ wordsG A l.length
  | [], _ => List.Mem.head _
  | a :: l, h => List.mem_flatMap.mpr ⟨a, h a (List.Mem.head _), List.mem_map.mpr
      ⟨l, mem_wordsG (fun x hx => h x (List.Mem.tail _ hx)), rfl⟩⟩

/-- All words of length at most `n` over `A`. -/
def upTo {β : Type} (A : List β) (n : Nat) : List (List β) :=
  (List.range (n + 1)).flatMap (wordsG A)

theorem mem_upTo {β : Type} {A : List β} {n : Nat} {l : List β} (hl : l.length ≤ n)
    (h : ∀ x ∈ l, x ∈ A) : l ∈ upTo A n :=
  List.mem_flatMap.mpr ⟨l.length, List.mem_range.mpr (by omega), mem_wordsG h⟩

/-- Removing an element present in `A` shortens it (filter form, choice-free). -/
theorem filter_ne_len_lt : ∀ {A : List Nat} {a : Nat}, a ∈ A →
    (A.filter (fun x => decide (x ≠ a))).length < A.length
  | b :: A, a, h => by
    rw [List.filter_cons]
    cases hb : decide (b ≠ a) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    | true =>
      simp only [↓reduceIte, List.length_cons]
      have hba : b ≠ a := of_decide_eq_true hb
      rcases List.mem_cons.mp h with e | h'
      · exact absurd e.symm hba
      · exact Nat.succ_lt_succ (filter_ne_len_lt h')

/-- A repeat-free list inside `A` is no longer than `A`. -/
theorem nodup_len_le : ∀ {l A : List Nat}, l.Nodup → (∀ x ∈ l, x ∈ A) → l.length ≤ A.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, A, hn, h => by
    have ha : a ∈ A := h a (List.Mem.head _)
    have hn' := List.nodup_cons.mp hn
    have ih := nodup_len_le (A := A.filter (fun x => decide (x ≠ a))) hn'.2 (fun x hx =>
      List.mem_filter.mpr ⟨h x (List.Mem.tail _ hx),
        decide_eq_true (fun e => hn'.1 (by subst e; exact hx))⟩)
    have hlt := filter_ne_len_lt ha
    simp only [List.length_cons]
    omega

/-- The two sectors. -/
def sectors : List Sector := [Sector.X, Sector.Z]

theorem mem_sectors (σ : Sector) : σ ∈ sectors := by
  cases σ
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)

/-! ### Decidable premises -/

instance decWF (s : CodeState) : Decidable (EncodingWellFormed s) :=
  decidable_of_iff _ (wellFormedBool_iff s)

instance decExtendOk (s : CodeState) (delta : List Nat) (adds : List (Sector × List Nat)) :
    Decidable (extend_ok s delta adds) := by
  unfold extend_ok
  split <;> infer_instance

instance decRebaseOk (matrix : List (List Nat)) (m : Nat) :
    Decidable (rebaseMatrix_ok matrix m) := by
  unfold rebaseMatrix_ok; infer_instance

instance decCnotOk (U : List (List Bool)) (n : Nat) : Decidable (cnotMatrix_ok U n) := by
  unfold cnotMatrix_ok; infer_instance

instance decRelabelOk (s : CodeState) (σ : List (Nat × Nat)) : Decidable (relabel_ok s σ) :=
  decidable_of_iff ((σ.map Prod.fst).Nodup ∧ (σ.map Prod.snd).Nodup ∧
      (∀ q ∈ σ.map Prod.fst, q ∈ s.Q) ∧ (∀ q ∈ s.Q, q ∈ σ.map Prod.fst)) (by
    unfold relabel_ok
    constructor
    · rintro ⟨a, b, c, d⟩
      exact ⟨a, b, fun q => ⟨c q, d q⟩⟩
    · rintro ⟨a, b, c⟩
      exact ⟨a, b, fun q h => (c q).1 h, fun q h => (c q).2 h⟩)

/-! ### Inverting `Eval` on the other commands -/

section
variable {s t : CodeState}

theorem eval_extend_iff {delta : List Nat} {adds : List (Sector × List Nat)} :
    Eval (Command.extend delta adds) s t ↔
      extend_ok s delta adds ∧ t = extendState s delta adds ∧
      MintsWithinCapacity s.used adds.length :=
  ⟨fun h => by cases h with | extend h1 h2 h4 => exact ⟨h1, h2, h4⟩,
   fun ⟨h1, h2, h4⟩ => Eval.extend h1 h2 h4⟩

theorem eval_peel_iff {q : Nat} {tau : Sector} {r_id : Nat} :
    Eval (Command.peel q tau r_id) s t ↔
      q ∈ s.Q ∧
      (∃ row, row ∈ s.rows ∧ row.id = r_id ∧ row.sector = tau ∧ row.support.contains q) ∧
      (touchingRows s tau q).length = 1 ∧
      (¬ ∃ row ∈ s.rows, row.sector = oppositeSector tau ∧ row.support = [q]) ∧
      t = peelState s q r_id :=
  ⟨fun h => by cases h with | peel h1 h2 h3 h4 h5 => exact ⟨h1, h2, h3, h4, h5⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ => Eval.peel h1 h2 h3 h4 h5⟩

theorem eval_puncture_iff {q : Nat} :
    Eval (Command.puncture q) s t ↔
      q ∈ s.Q ∧ t = punctureState s q :=
  ⟨fun h => by cases h with | puncture h1 h2 => exact ⟨h1, h2⟩,
   fun ⟨h1, h2⟩ => Eval.puncture h1 h2⟩

theorem eval_hadamard_iff {T : List Nat} :
    Eval (Command.hadamard T) s t ↔
      ((T.Perm s.Q ∨ T = []) ∧ t = hadamardState s T) ∨
      (ProperSubset T s.Q ∧ splitGuard s T = true ∧ t = splitHadamardState s T ∧
        MintsWithinCapacity s.used (splitMintCount s T)) := by
  constructor
  · intro h
    cases h with
    | hadamard h1 h2 => exact Or.inl ⟨h1, h2⟩
    | hadamardSplit h1 h2 h3 h6 => exact Or.inr ⟨h1, h2, h3, h6⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3, h6⟩)
    · exact Eval.hadamard h1 h2
    · exact Eval.hadamardSplit h1 h2 h3 h6

theorem eval_rebase_iff {sector : Sector} {matrix : List (List Nat)} :
    Eval (Command.rebase sector matrix) s t ↔
      sectorRows s sector ≠ [] ∧
      rebaseMatrix_ok matrix (sectorRows s sector).length ∧
      t = rebaseState s sector matrix ∧
      MintsWithinCapacity s.used matrix.length :=
  ⟨fun h => by cases h with | rebase h1 h2 h3 h5 => exact ⟨h1, h2, h3, h5⟩,
   fun ⟨h1, h2, h3, h5⟩ => Eval.rebase h1 h2 h3 h5⟩

theorem eval_cnotSwap_iff {U : List (List Bool)} :
    Eval (Command.cnotSwap U) s t ↔
      cnotMatrix_ok U s.Q.length ∧ t = cnotSwapState s U :=
  ⟨fun h => by cases h with | cnotSwap h1 h2 => exact ⟨h1, h2⟩,
   fun ⟨h1, h2⟩ => Eval.cnotSwap h1 h2⟩

theorem eval_split_iff {QA R : List Nat} :
    Eval (Command.split QA R) s t ↔
      QA.Nodup ∧ (∀ q ∈ QA, q ∈ s.Q) ∧ R.Nodup ∧ (∀ r ∈ R, DisplayedGenerator r s) ∧
      (∀ row ∈ s.rows,
        (∀ q ∈ row.support, q ∈ QA) ∨ (∀ q ∈ row.support, q ∉ QA) ∨ row.id ∈ R) ∧
      t = deleteAll s R :=
  ⟨fun h => by cases h with | split h1 h2 h3 h4 h5 h6 => exact ⟨h1, h2, h3, h4, h5, h6⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ => Eval.split h1 h2 h3 h4 h5 h6⟩

theorem eval_relabel_iff {σ : List (Nat × Nat)} :
    Eval (Command.relabel σ) s t ↔ relabel_ok s σ ∧ t = relabelState s σ :=
  ⟨fun h => by cases h with | relabel h1 h2 => exact ⟨h1, h2⟩,
   fun ⟨h1, h2⟩ => Eval.relabel h1 h2⟩

end

instance decEvalExtend (delta : List Nat) (adds : List (Sector × List Nat)) (s t : CodeState) :
    Decidable (Eval (Command.extend delta adds) s t) :=
  decidable_of_iff _ eval_extend_iff.symm
instance decEvalPeel (q : Nat) (tau : Sector) (r_id : Nat) (s t : CodeState) :
    Decidable (Eval (Command.peel q tau r_id) s t) :=
  decidable_of_iff _ eval_peel_iff.symm
instance decEvalPuncture (q : Nat) (s t : CodeState) :
    Decidable (Eval (Command.puncture q) s t) :=
  decidable_of_iff _ eval_puncture_iff.symm
instance decEvalRebase (sector : Sector) (matrix : List (List Nat)) (s t : CodeState) :
    Decidable (Eval (Command.rebase sector matrix) s t) :=
  decidable_of_iff _ eval_rebase_iff.symm
instance decEvalCnotSwap (U : List (List Bool)) (s t : CodeState) :
    Decidable (Eval (Command.cnotSwap U) s t) :=
  decidable_of_iff _ eval_cnotSwap_iff.symm
instance decEvalSplit (QA R : List Nat) (s t : CodeState) :
    Decidable (Eval (Command.split QA R) s t) :=
  decidable_of_iff _ eval_split_iff.symm
instance decEvalRelabel (σ : List (Nat × Nat)) (s t : CodeState) :
    Decidable (Eval (Command.relabel σ) s t) :=
  decidable_of_iff _ eval_relabel_iff.symm

/-! ### Covers: every parameter of a step lies in a finite candidate list -/

/-- Label pairs from `A × B`. -/
def pairs (A B : List Nat) : List (Nat × Nat) := A.flatMap (fun a => B.map (a, ·))

/-- Square 0/1 matrices of size `m`. -/
def natMats (m : Nat) : List (List (List Nat)) := wordsG (wordsG [0, 1] m) m

/-- Square Boolean matrices of size `n`. -/
def boolMats (n : Nat) : List (List (List Bool)) := wordsG (wordsG [false, true] n) n

/-- Candidate added records of an extension whose child is `t`. -/
def recCands (t : CodeState) : List (Sector × List Nat) :=
  sectors.flatMap (fun σ => (upTo t.Q t.Q.length).map (σ, ·))

theorem lookup_of_mem : ∀ {σ : List (Nat × Nat)} {p : Nat × Nat},
    (σ.map Prod.fst).Nodup → p ∈ σ → σ.lookup p.1 = some p.2
  | [], _, _, hp => nomatch hp
  | (a, b) :: rest, p, hn, hp => by
    simp only [List.map_cons] at hn
    have hn' := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hp with rfl | hp
    · show (match a == a with | true => some b | false => rest.lookup a) = some b
      rw [show (a == a) = true from Nat.beq_refl a]
    · have hne : p.1 ≠ a := fun e => hn'.1 (by rw [← e]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hf : (p.1 == a) = false := beq_eq_false_iff_ne.mpr hne
      show (match p.1 == a with | true => some b | false => rest.lookup p.1) = some p.2
      rw [hf]
      exact lookup_of_mem hn'.2 hp

section
variable {s t : CodeState}

theorem cover_delete {r : Nat} (h : Eval (Command.delete r) s t) : r ∈ s.rows.map Row.id :=
  let ⟨⟨row, hrow, hid⟩, _, _⟩ := eval_delete_iff.mp h
  List.mem_map.mpr ⟨row, hrow, hid⟩

theorem cover_graft {q : Nat} {σ : Sector} {ids : List Nat}
    (h : Eval (Command.graft q σ ids) s t) :
    q ∈ s.Q ∧ ids ∈ words ((touchingRows s σ q).map Row.id) (touchingRows s σ q).length :=
  let ⟨hq, _, _, hlen, _, hsub, _⟩ := eval_graft_iff.mp h
  ⟨hq, (mem_words _ _ _).mpr ⟨hlen, hsub⟩⟩

theorem cover_puncture {q : Nat} (h : Eval (Command.puncture q) s t) : q ∈ s.Q :=
  (eval_puncture_iff.mp h).1

theorem cover_peel {q : Nat} {tau : Sector} {r_id : Nat}
    (h : Eval (Command.peel q tau r_id) s t) : q ∈ s.Q ∧ r_id ∈ s.rows.map Row.id :=
  let ⟨hq, ⟨row, hrow, hid, _⟩, _⟩ := eval_peel_iff.mp h
  ⟨hq, List.mem_map.mpr ⟨row, hrow, hid⟩⟩

/-- The global Hadamard rule's premises other than `T`'s shape. Core's
    `List.Perm` decision depends on `Classical.choice`, so `T` is not decided
    against `Q` directly: the update depends on `T` only through
    `T.isEmpty`, and `[]` and `Q` stand for every admissible `T`. -/
def GlobalH (s t : CodeState) (T : List Nat) : Prop :=
  t = hadamardState s T

/-- The split Hadamard rule's premises. -/
def SplitH (s t : CodeState) (T : List Nat) : Prop :=
  ProperSubset T s.Q ∧ splitGuard s T = true ∧ t = splitHadamardState s T ∧
    MintsWithinCapacity s.used (splitMintCount s T)

instance decGlobalH (s t : CodeState) (T : List Nat) : Decidable (GlobalH s t T) := by
  unfold GlobalH; infer_instance

instance decSplitH (s t : CodeState) (T : List Nat) : Decidable (SplitH s t T) := by
  unfold SplitH; infer_instance

theorem isEmpty_of_perm : ∀ {T Q : List Nat}, T.Perm Q → T.isEmpty = Q.isEmpty
  | [], [], _ => rfl
  | _ :: _, _ :: _, _ => rfl
  | [], _ :: _, hp => absurd hp.length_eq (by simp only [List.length_nil, List.length_cons]; omega)
  | _ :: _, [], hp => absurd hp.length_eq (by simp only [List.length_nil, List.length_cons]; omega)

theorem global_of {T : List Nat} (h : Eval (Command.hadamard T) s t)
    (hg : T.Perm s.Q ∨ T = []) : GlobalH s t T := by
  rcases eval_hadamard_iff.mp h with ⟨_, h2⟩ | ⟨⟨hne, _, _, hnot⟩, _⟩
  · exact h2
  · rcases hg with hp | rfl
    · exact absurd (fun q hq => hp.mem_iff.mpr hq) hnot
    · exact absurd rfl hne

theorem split_of {T : List Nat} (h : Eval (Command.hadamard T) s t)
    (hp : ProperSubset T s.Q) : SplitH s t T := by
  rcases eval_hadamard_iff.mp h with ⟨hg, _⟩ | h'
  · obtain ⟨hne, _, _, hnot⟩ := hp
    rcases hg with hpm | rfl
    · exact absurd (fun q hq => hpm.mem_iff.mpr hq) hnot
    · exact absurd rfl hne
  · exact h'

theorem cover_split_hadamard {T : List Nat} (hp : ProperSubset T s.Q) :
    T ∈ upTo s.Q s.Q.length :=
  mem_upTo (nodup_len_le hp.2.1 hp.2.2.1) hp.2.2.1

theorem cover_rebase {sector : Sector} {matrix : List (List Nat)}
    (h : Eval (Command.rebase sector matrix) s t) :
    matrix ∈ natMats (sectorRows s sector).length := by
  obtain ⟨_, ⟨hlen, hrows, _⟩, _⟩ := eval_rebase_iff.mp h
  have hm : matrix ∈ wordsG (wordsG [0, 1] (sectorRows s sector).length) matrix.length := by
    apply mem_wordsG
    intro row hrow
    obtain ⟨hrl, hent⟩ := hrows row hrow
    rw [← hrl]
    apply mem_wordsG
    intro c hc
    rcases hent c hc with rfl | rfl
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
  unfold natMats
  rw [hlen] at hm
  exact hm

theorem mem_bools (b : Bool) : b ∈ [false, true] := by
  cases b
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)

theorem cover_cnot {U : List (List Bool)} (h : Eval (Command.cnotSwap U) s t) :
    U ∈ boolMats s.Q.length := by
  obtain ⟨hok, _⟩ := eval_cnotSwap_iff.mp h
  unfold cnotMatrix_ok cnotMatrixOkBool at hok
  have hshape := ((Bool.and_eq_true _ _).mp hok).1
  unfold boolMatShape at hshape
  obtain ⟨hlen, hall⟩ := (Bool.and_eq_true _ _).mp hshape
  have hlen' : U.length = s.Q.length := beq_iff_eq.mp hlen
  have hm : U ∈ wordsG (wordsG [false, true] s.Q.length) U.length := by
    apply mem_wordsG
    intro row hrow
    have hrl : row.length = s.Q.length := beq_iff_eq.mp (List.all_eq_true.mp hall row hrow)
    rw [← hrl]
    exact mem_wordsG (fun b _ => mem_bools b)
  unfold boolMats
  rw [hlen'] at hm
  exact hm

theorem cover_split {QA R : List Nat} (h : Eval (Command.split QA R) s t) :
    QA ∈ upTo s.Q s.Q.length ∧ R ∈ upTo (s.rows.map Row.id) (s.rows.map Row.id).length := by
  obtain ⟨hqn, hqs, hrn, hrd, _, _⟩ := eval_split_iff.mp h
  have hrs : ∀ r ∈ R, r ∈ s.rows.map Row.id := fun r hr =>
    let ⟨row, hrow, hid⟩ := hrd r hr
    List.mem_map.mpr ⟨row, hrow, hid⟩
  exact ⟨mem_upTo (nodup_len_le hqn hqs) hqs, mem_upTo (nodup_len_le hrn hrs) hrs⟩

theorem cover_relabel {σ : List (Nat × Nat)} (h : Eval (Command.relabel σ) s t) :
    σ ∈ upTo (pairs s.Q t.Q) s.Q.length := by
  obtain ⟨⟨hfn, _, hfq⟩, ht⟩ := eval_relabel_iff.mp h
  have hfs : ∀ q ∈ σ.map Prod.fst, q ∈ s.Q := fun q hq => (hfq q).mp hq
  have hlen : σ.length ≤ s.Q.length := by
    have := nodup_len_le hfn hfs
    rwa [List.length_map] at this
  refine mem_upTo hlen (fun p hp => ?_)
  have hp1 : p.1 ∈ s.Q := hfs p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hp2 : p.2 ∈ t.Q := by
    rw [ht]
    show p.2 ∈ s.Q.map (relabelLabel σ)
    refine List.mem_map.mpr ⟨p.1, hp1, ?_⟩
    rw [relabelLabel, lookup_of_mem hfn hp]
    rfl
  exact List.mem_flatMap.mpr ⟨p.1, hp1, List.mem_map.mpr ⟨p.2, hp2, rfl⟩⟩

theorem cover_extend {delta : List Nat} {adds : List (Sector × List Nat)}
    (h : Eval (Command.extend delta adds) s t) :
    delta ∈ upTo t.Q t.Q.length ∧ adds ∈ upTo (recCands t) t.rows.length := by
  obtain ⟨⟨_, hd2, hrec, _⟩, ht, _⟩ := eval_extend_iff.mp h
  have htQ : ∀ x, x ∈ s.Q ++ delta → x ∈ t.Q := fun x hx => by
    rw [ht]
    show x ∈ sortNat ((s.Q ++ delta).eraseDups)
    exact (sortNat_perm _).mem_iff.mpr (List.mem_eraseDups.mpr hx)
  have hdsub : ∀ x ∈ delta, x ∈ t.Q := fun x hx => htQ x (List.mem_append_right _ hx)
  have hl : t.rows.length = s.rows.length + adds.length := by
    rw [ht]
    simp only [extendState, extendMintedRows, List.length_append, List.length_map,
      List.length_zip, mintFresh_length, Nat.min_self]
  refine ⟨mem_upTo (nodup_len_le hd2 hdsub) hdsub, mem_upTo (by omega) (fun rec hr => ?_)⟩
  obtain ⟨hn, _, _, hsub⟩ := hrec rec hr
  have hsub' : ∀ x ∈ rec.2, x ∈ t.Q := fun x hx => htQ x (hsub x hx)
  exact List.mem_flatMap.mpr ⟨rec.1, mem_sectors _, List.mem_map.mpr
    ⟨rec.2, mem_upTo (nodup_len_le hn hsub') hsub', rfl⟩⟩

end

/-! ### The transport premises by position -/

/-- The transports one step contributes, with every parameter drawn from its
    finite candidate list. -/
def TrFacts (s t : CodeState) (c c' : Claim) : Prop :=
  (Eval Command.skip s t ∧ c' = c) ∨
  (∃ r' ∈ s.rows.map Row.id, Eval (Command.delete r') s t ∧ c.1 ≠ r' ∧ c' = c) ∨
  (AddS s t ∧ c' = c) ∨
  (∃ q ∈ s.Q, ∃ σ ∈ sectors,
    ∃ ids ∈ words ((touchingRows s σ q).map Row.id) (touchingRows s σ q).length,
      Eval (Command.graft q σ ids) s t ∧ c.1 ∉ ids ∧
      c' = (c.1, c.2.1, graftSupport q σ c.2.1 c.2.2)) ∨
  (∃ delta ∈ upTo t.Q t.Q.length, ∃ adds ∈ upTo (recCands t) t.rows.length,
    Eval (Command.extend delta adds) s t ∧ c' = c) ∨
  (∃ q ∈ s.Q, ∃ tau ∈ sectors, ∃ r_id ∈ s.rows.map Row.id,
    Eval (Command.peel q tau r_id) s t ∧ c.1 ≠ r_id ∧ c' = (c.1, c.2.1, peelSupport q c.2.2)) ∨
  (∃ q ∈ s.Q, Eval (Command.puncture q) s t ∧ ¬ c.2.2.contains q ∧ c' = c) ∨
  (∃ T ∈ [[], s.Q], GlobalH s t T ∧
    c' = (c.1, if T.isEmpty then c.2.1 else oppositeSector c.2.1, c.2.2)) ∨
  (∃ sector ∈ sectors, ∃ matrix ∈ natMats (sectorRows s sector).length,
    Eval (Command.rebase sector matrix) s t ∧ c.2.1 ≠ sector ∧ c' = c) ∨
  (∃ U ∈ boolMats s.Q.length, Eval (Command.cnotSwap U) s t ∧
    c' = (c.1, c.2.1, cnotSwapSupport s.Q U c.2.1 c.2.2)) ∨
  (∃ QA ∈ upTo s.Q s.Q.length, ∃ R ∈ upTo (s.rows.map Row.id) (s.rows.map Row.id).length,
    Eval (Command.split QA R) s t ∧ c.1 ∉ R ∧ c' = c) ∨
  (∃ sig ∈ upTo (pairs s.Q t.Q) s.Q.length, Eval (Command.relabel sig) s t ∧
    c' = (c.1, c.2.1, sortNat (c.2.2.map (relabelLabel sig))))

def trAt (cs : List CodeState) (i : Nat) (c c' : Claim) : Prop :=
  match cs[i]?, cs[i + 1]? with
  | some s, some t => TrFacts s t c c'
  | _, _ => False

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
instance decTrAt (cs : List CodeState) (i : Nat) (c c' : Claim) : Decidable (trAt cs i c c') := by
  unfold trAt TrFacts
  split <;> infer_instance

theorem trAt_of {cs : List CodeState} {i : Nat} {s t : CodeState} {c c' : Claim}
    (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t) (h : TrFacts s t c c') :
    trAt cs i c c' := by
  unfold trAt; rw [hi, hj]; exact h

theorem gtr_iff {cs : List CodeState} {i : Nat} {c c' : Claim} :
    GTr cs i c c' ↔ trAt cs i c c' := by
  constructor
  · intro h
    cases h with
    | genSkip r σ S s t hi hj hs =>
      exact trAt_of hi hj (Or.inl (⟨hs, rfl⟩))
    | genDelete r r' σ S s t hi hj hs hv =>
      exact trAt_of hi hj (Or.inr (Or.inl (⟨r', cover_delete hs, hs, hv, rfl⟩)))
    | genAdd r σ S sector support s t hi hj hs =>
      exact trAt_of hi hj (Or.inr (Or.inr (Or.inl (⟨⟨sector, support, hs⟩, rfl⟩))))
    | genGraft r σ S q sector ids s t hi hj hs hv =>
      exact trAt_of hi hj (Or.inr (Or.inr (Or.inr (Or.inl (⟨q, (cover_graft hs).1, sector, mem_sectors _, ids, (cover_graft hs).2, hs, hv, rfl⟩)))))
    | genExtend r σ S delta adds s t hi hj hs =>
      exact trAt_of hi hj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨delta, (cover_extend hs).1, adds, (cover_extend hs).2, hs, rfl⟩))))))
    | genPeel r r_id σ S q tau s t hi hj hs hv =>
      exact trAt_of hi hj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨q, (cover_peel hs).1, tau, mem_sectors _, r_id, (cover_peel hs).2, hs, hv, rfl⟩)))))))
    | genPuncture r σ S q s t hi hj hs hv =>
      exact trAt_of hi hj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨q, cover_puncture hs, hs, hv, rfl⟩))))))))
    | genHadamard r σ S T s t hi hj hs hg =>
      rcases hg with hpm | rfl
      · have he := isEmpty_of_perm hpm
        have hG := global_of hs (Or.inl hpm)
        refine trAt_of hi hj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨s.Q, List.Mem.tail _ (List.Mem.head _), ?_, ?_⟩))))))))
        · show t = hadamardState s s.Q
          rw [hG]; unfold hadamardState; rw [he]
        · rw [he]
      · exact trAt_of hi hj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨[], List.Mem.head _, global_of hs (Or.inr rfl), rfl⟩))))))))
    | genRebase r σ S sector matrix s t hi hj hs hv =>
      exact trAt_of hi hj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨sector, mem_sectors _, matrix, cover_rebase hs, hs, hv, rfl⟩))))))))))
    | genCnotSwap r σ S U s t hi hj hs =>
      exact trAt_of hi hj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨U, cover_cnot hs, hs, rfl⟩)))))))))))
    | genSplit r σ S QA R s t hi hj hs hv =>
      exact trAt_of hi hj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨QA, (cover_split hs).1, R, (cover_split hs).2, hs, hv, rfl⟩))))))))))))
    | genRelabel r σ S sig s t hi hj hs =>
      exact trAt_of hi hj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨sig, cover_relabel hs, hs, rfl⟩))))))))))))
  · intro h
    obtain ⟨r, σ, S⟩ := c
    unfold trAt at h
    cases hi : cs[i]? with
    | none => rw [hi] at h; exact h.elim
    | some s =>
      cases hj : cs[i + 1]? with
      | none => rw [hi, hj] at h; exact h.elim
      | some t =>
        rw [hi, hj] at h
        rcases h with ⟨hs, rfl⟩ | ⟨r', _, hs, hv, rfl⟩ | ⟨⟨sector, support, hs⟩, rfl⟩ |
          ⟨q, _, sector, _, ids, _, hs, hv, rfl⟩ | ⟨delta, _, adds, _, hs, rfl⟩ |
          ⟨q, _, tau, _, r_id, _, hs, hv, rfl⟩ | ⟨q, _, hs, hv, rfl⟩ | ⟨T, hT, h1, rfl⟩ |
          ⟨sector, _, matrix, _, hs, hv, rfl⟩ | ⟨U, _, hs, rfl⟩ | ⟨QA, _, R, _, hs, hv, rfl⟩ |
          ⟨sig, _, hs, rfl⟩
        · exact GTr.genSkip i r σ S s t hi hj hs
        · exact GTr.genDelete i r r' σ S s t hi hj hs hv
        · exact GTr.genAdd i r σ S sector support s t hi hj hs
        · exact GTr.genGraft i r σ S q sector ids s t hi hj hs hv
        · exact GTr.genExtend i r σ S delta adds s t hi hj hs
        · exact GTr.genPeel i r r_id σ S q tau s t hi hj hs hv
        · exact GTr.genPuncture i r σ S q s t hi hj hs hv
        · have hg : T.Perm s.Q ∨ T = [] := by
            rcases List.mem_cons.mp hT with rfl | hT
            · exact Or.inr rfl
            · rcases List.mem_cons.mp hT with rfl | hT
              · exact Or.inl (List.Perm.refl _)
              · exact nomatch hT
          exact GTr.genHadamard i r σ S T s t hi hj (Eval.hadamard hg h1) hg
        · exact GTr.genRebase i r σ S sector matrix s t hi hj hs hv
        · exact GTr.genCnotSwap i r σ S U s t hi hj hs
        · exact GTr.genSplit i r σ S QA R s t hi hj hs hv
        · exact GTr.genRelabel i r σ S sig s t hi hj hs

instance decGTr (cs : List CodeState) (i : Nat) (c c' : Claim) : Decidable (GTr cs i c c') :=
  decidable_of_iff _ gtr_iff.symm

/-! ### The source premises by position -/

/-- The `decouple` source premise, the one step this module does not decide. -/
def DecoupleSrc (s t : CodeState) (c : Claim) : Prop :=
  ∃ (L : List Nat) (q : Nat) (A : List Sector) (gates : List TorusGate)
    (TX TZ : List (List (List (List Nat)))) (row : Row),
    Eval (Command.decouple L q A gates TX TZ) s t ∧
    row ∈ (decoupleState s L q A gates).rows ∧ c = (row.id, row.sector, row.support)

/-- The sources one step contributes at its child position. -/
def SrcFacts (s t : CodeState) (c : Claim) : Prop :=
  (Eval (Command.addStab c.2.1 c.2.2) s t ∧ c.1 = canonicalMint s.used) ∨
  (∃ q ∈ s.Q, ∃ σ ∈ sectors,
    ∃ ids ∈ words ((touchingRows s σ q).map Row.id) (touchingRows s σ q).length,
      Eval (Command.graft q σ ids) s t ∧
      ∃ row ∈ graftMintedRows s q σ ids, c = (row.id, row.sector, row.support)) ∨
  (∃ T ∈ upTo s.Q s.Q.length, SplitH s t T ∧
    ∃ row ∈ (splitHadamardState s T).rows, c = (row.id, row.sector, row.support)) ∨
  (∃ sector ∈ sectors, ∃ matrix ∈ natMats (sectorRows s sector).length,
    Eval (Command.rebase sector matrix) s t ∧
    ∃ row ∈ rebaseMintedRows s sector matrix, c = (row.id, row.sector, row.support)) ∨
  (∃ delta ∈ upTo t.Q t.Q.length, ∃ adds ∈ upTo (recCands t) t.rows.length,
    Eval (Command.extend delta adds) s t ∧
    ∃ row ∈ extendMintedRows s adds, c = (row.id, row.sector, row.support)) ∨
  DecoupleSrc s t c

def srcAt (cs : List CodeState) (i : Nat) (c : Claim) : Prop :=
  match cs[i]?, cs[i + 1]? with
  | some s, some t => SrcFacts s t c
  | _, _ => False

def inputAt (cs : List CodeState) (c : Claim) : Prop :=
  match cs[0]? with
  | some s => ∃ row ∈ s.rows, row = (⟨c.1, c.2.1, c.2.2⟩ : Row)
  | none => False

theorem srcAt_of {cs : List CodeState} {i : Nat} {s t : CodeState} {c : Claim}
    (hi : cs[i]? = some s) (hj : cs[i + 1]? = some t) (h : SrcFacts s t c) :
    srcAt cs i c := by
  unfold srcAt; rw [hi, hj]; exact h

theorem gsrc_iff {cs : List CodeState} {j : Nat} {c : Claim} :
    GSrc cs j c ↔ (j = 0 ∧ inputAt cs c) ∨
      ∃ i ∈ List.range cs.length, j = i + 1 ∧ srcAt cs i c := by
  constructor
  · intro h
    cases h with
    | genMint i sector support s t hi hj hs =>
      exact Or.inr ⟨i, List.mem_range.mpr (CodeCalculus.DerivesDecision.lt_of_getElem? hi), rfl,
        srcAt_of hi hj (Or.inl ⟨hs, rfl⟩)⟩
    | genInput r σ S s h0 hrow =>
      refine Or.inl ⟨rfl, ?_⟩
      unfold inputAt; rw [h0]; exact ⟨_, hrow, rfl⟩
    | genGraftMint i q sector ids s t row hi hj hs hrow =>
      exact Or.inr ⟨i, List.mem_range.mpr (CodeCalculus.DerivesDecision.lt_of_getElem? hi), rfl,
        srcAt_of hi hj (Or.inr (Or.inl (⟨q, (cover_graft hs).1, sector, mem_sectors _, ids, (cover_graft hs).2, hs, row, hrow, rfl⟩)))⟩
    | genHadamardSplit i T s t row hi hj hs hsplit hrow =>
      exact Or.inr ⟨i, List.mem_range.mpr (CodeCalculus.DerivesDecision.lt_of_getElem? hi), rfl,
        srcAt_of hi hj (Or.inr (Or.inr (Or.inl (⟨T, cover_split_hadamard hsplit, split_of hs hsplit, row, hrow, rfl⟩))))⟩
    | genRebaseMint i sector matrix s t row hi hj hs hrow =>
      exact Or.inr ⟨i, List.mem_range.mpr (CodeCalculus.DerivesDecision.lt_of_getElem? hi), rfl,
        srcAt_of hi hj (Or.inr (Or.inr (Or.inr (Or.inl (⟨sector, mem_sectors _, matrix, cover_rebase hs, hs, row, hrow, rfl⟩)))))⟩
    | genExtendMint i delta adds s t row hi hj hs hrow =>
      exact Or.inr ⟨i, List.mem_range.mpr (CodeCalculus.DerivesDecision.lt_of_getElem? hi), rfl,
        srcAt_of hi hj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨delta, (cover_extend hs).1, adds, (cover_extend hs).2, hs, row, hrow, rfl⟩))))))⟩
    | genDecouple i L q A gates TX TZ s t row hi hj hs hrow =>
      exact Or.inr ⟨i, List.mem_range.mpr (CodeCalculus.DerivesDecision.lt_of_getElem? hi), rfl,
        srcAt_of hi hj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨L, q, A, gates, TX, TZ, row, hs, hrow, rfl⟩))))))⟩
  · rintro (⟨rfl, h⟩ | ⟨i, _, rfl, h⟩)
    · unfold inputAt at h
      cases h0 : cs[0]? with
      | none => rw [h0] at h; exact h.elim
      | some s =>
        rw [h0] at h
        obtain ⟨row, hrow, rfl⟩ := h
        exact GSrc.genInput c.1 c.2.1 c.2.2 s h0 hrow
    · unfold srcAt at h
      cases hi : cs[i]? with
      | none => rw [hi] at h; exact h.elim
      | some s =>
        cases hj : cs[i + 1]? with
        | none => rw [hi, hj] at h; exact h.elim
        | some t =>
          rw [hi, hj] at h
          rcases h with ⟨hs, hc⟩ | ⟨q, _, sector, _, ids, _, hs, row, hrow, rfl⟩ |
            ⟨T, _, ⟨h1, h2, h3, h6⟩, row, hrow, rfl⟩ | ⟨sector, _, matrix, _, hs, row, hrow, rfl⟩ |
            ⟨delta, _, adds, _, hs, row, hrow, rfl⟩ |
            ⟨L, q, A, gates, TX, TZ, row, hs, hrow, rfl⟩
          · have e : c = (canonicalMint s.used, c.2.1, c.2.2) := by rw [← hc]
            rw [e]
            exact GSrc.genMint i c.2.1 c.2.2 s t hi hj hs
          · exact GSrc.genGraftMint i q sector ids s t row hi hj hs hrow
          · exact GSrc.genHadamardSplit i T s t row hi hj
              (Eval.hadamardSplit h1 h2 h3 h6) h1 hrow
          · exact GSrc.genRebaseMint i sector matrix s t row hi hj hs hrow
          · exact GSrc.genExtendMint i delta adds s t row hi hj hs hrow
          · exact GSrc.genDecouple i L q A gates TX TZ s t row hi hj hs hrow

section
variable [∀ s t c, Decidable (DecoupleSrc s t c)]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
instance decSrcAt (cs : List CodeState) (i : Nat) (c : Claim) : Decidable (srcAt cs i c) := by
  unfold srcAt SrcFacts
  split <;> infer_instance

instance decInputAt (cs : List CodeState) (c : Claim) : Decidable (inputAt cs c) := by
  unfold inputAt
  split <;> infer_instance

instance decGSrc (cs : List CodeState) (j : Nat) (c : Claim) : Decidable (GSrc cs j c) :=
  decidable_of_iff _ gsrc_iff.symm

/-- On an evaluation chain with a well-formed head, `gen` derivability is
    decidable, given a decision for the `decouple` source premise. -/
def decGenChain {dM : Field → CodeState → Nat} {cs : List CodeState}
    (hchain : Chain cs) (hhead : ∀ s, cs.head? = some s → EncodingWellFormed s)
    (j r : Nat) (σ : Sector) (S : List Nat) : Decidable (Derives dM cs (Ann.gen j r σ S)) :=
  decGen hchain hhead j r σ S

end

end CodeCalculus.GenStepRecognition
