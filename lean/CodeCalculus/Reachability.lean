import CodeCalculus.WellFormedness
import CodeCalculus.Gate6Exact
import CodeCalculus.ExpandedSoundness

namespace CodeCalculus

/-!
# Elementary completeness and reachability

Mechanizes `OBL-ELEMENTARY-CODE-REACHABILITY` (`spec/OBLIGATIONS.md`;
`spec/OPERATIONAL_SEMANTICS.md` §4.59) over `EvalExpr` / `Eval`.

* `elementary_generation_complete` (clause 1): every well-formed state whose
  row count fits the identifier enumeration is the value, up to identifiers
  and the order of the qubit list, of a closed term `m ▷ empty` with `m`
  built from `C-SKIP`, single bare-qubit `E-EXTEND`, `C-ADD-CHECK`, and
  `C-SEQUENCE`.
* `elementary_transition_complete` (clause 2): between any two well-formed
  states, under the H-4 capacity bound, there is a command built from
  `C-SKIP`, `C-DELETE-CHECK`, `C-ADD-CHECK`, `E-PUNCTURE`, single bare-qubit
  `E-EXTEND`, and `C-SEQUENCE`.
* `constructor_reachable`: the value of every state expression is reached
  from `empty` in the same sense.
* `used_subset_of_eval` and `exact_reachability_fails`: `used` only grows
  along an evaluation, so reachability up to `≡` fails.
* `generating_noSkip_grows` and `empty_needs_skip`: without `C-SKIP` the
  generating fragment cannot produce the empty code from `empty`.

The reached state agrees with the target in the sense of `SameDisplay`: the
same namespace as a set, and the same sectors and supports row by row, in the
target's row order. Identifiers are the canonical mints, which is why the
agreement is not `≡`.
-/

/-! ### The fragments -/

/-- The elementary fragment of `OBL-ELEMENTARY-CODE-REACHABILITY`, clause 2. -/
def Elementary : Command → Prop
  | .skip => True
  | .delete _ => True
  | .addStab _ _ => True
  | .puncture _ => True
  | .extend delta adds => delta.length = 1 ∧ adds = []
  | .seq m1 m2 => Elementary m1 ∧ Elementary m2
  | _ => False

/-- The generating fragment of clause 1: no deletion and no puncture. -/
def Generating : Command → Prop
  | .skip => True
  | .addStab _ _ => True
  | .extend delta adds => delta.length = 1 ∧ adds = []
  | .seq m1 m2 => Generating m1 ∧ Generating m2
  | _ => False

theorem elementary_of_generating : ∀ m : Command, Generating m → Elementary m
  | .skip, _ => trivial
  | .addStab _ _, _ => trivial
  | .extend _ _, h => h
  | .seq a b, h => ⟨elementary_of_generating a h.1, elementary_of_generating b h.2⟩
  | .delete _, h => False.elim h
  | .graft _ _ _, h => False.elim h
  | .peel _ _ _, h => False.elim h
  | .puncture _, h => False.elim h
  | .hadamard _, h => False.elim h
  | .rebase _ _, h => False.elim h
  | .cnotSwap _, h => False.elim h
  | .split _ _, h => False.elim h
  | .relabel _, h => False.elim h
  | .decouple _ _ _ _ _ _, h => False.elim h

/-- The commands built by `C-SEQUENCE` from `C-SKIP` and the elementary moves
    the four flags allow: `C-DELETE-CHECK`, `C-ADD-CHECK`, `E-PUNCTURE`, and
    single bare-qubit `E-EXTEND`. Each phase of the reachability path uses one
    move only, and the flags record which. -/
def Uses (del add punct ext : Bool) : Command → Prop
  | .skip => True
  | .delete _ => del = true
  | .addStab _ _ => add = true
  | .puncture _ => punct = true
  | .extend delta adds => ext = true ∧ delta.length = 1 ∧ adds = []
  | .seq m1 m2 => Uses del add punct ext m1 ∧ Uses del add punct ext m2
  | _ => False

theorem uses_elementary {del add punct ext : Bool} :
    ∀ m : Command, Uses del add punct ext m → Elementary m
  | .skip, _ => trivial
  | .delete _, _ => trivial
  | .addStab _ _, _ => trivial
  | .puncture _, _ => trivial
  | .extend _ _, h => h.2
  | .seq a b, h => ⟨uses_elementary a h.1, uses_elementary b h.2⟩
  | .graft _ _ _, h => False.elim h
  | .peel _ _ _, h => False.elim h
  | .hadamard _, h => False.elim h
  | .rebase _ _, h => False.elim h
  | .cnotSwap _, h => False.elim h
  | .split _ _, h => False.elim h
  | .relabel _, h => False.elim h
  | .decouple _ _ _ _ _ _, h => False.elim h

theorem uses_generating {add ext : Bool} :
    ∀ m : Command, Uses false add false ext m → Generating m
  | .skip, _ => trivial
  | .addStab _ _, _ => trivial
  | .extend _ _, h => h.2
  | .seq a b, h => ⟨uses_generating a h.1, uses_generating b h.2⟩
  | .delete _, h => Bool.noConfusion (h : false = true)
  | .puncture _, h => Bool.noConfusion (h : false = true)
  | .graft _ _ _, h => False.elim h
  | .peel _ _ _, h => False.elim h
  | .hadamard _, h => False.elim h
  | .rebase _ _, h => False.elim h
  | .cnotSwap _, h => False.elim h
  | .split _ _, h => False.elim h
  | .relabel _, h => False.elim h
  | .decouple _ _ _ _ _ _, h => False.elim h

/-- The sector and support of a row, without its identifier. -/
def display (r : Row) : Sector × List Nat := (r.sector, r.support)

/-- Code-level agreement with a target: the same namespace as a set, and the
    same sectors and supports row by row. -/
def SameDisplay (t c : CodeState) : Prop :=
  (∀ q, q ∈ t.Q ↔ q ∈ c.Q) ∧ t.rows.map display = c.rows.map display

/-! ### Span membership, pointwise in the qubit -/

/-- The `q`-th entry of the combination of the supports `sups` with
    coefficients `cs`. -/
def pointCombine : List (List Nat) → List Bool → Nat → Bool
  | [], _, _ => false
  | s :: ss, true :: cs, q => (s.contains q) != pointCombine ss cs q
  | _ :: ss, false :: cs, q => pointCombine ss cs q
  | _, _, _ => false

theorem map_const_false (Q : List Nat) :
    Q.map (fun _ => false) = List.replicate Q.length false := by
  induction Q with
  | nil => rfl
  | cons q qs ih => simp [List.replicate_succ, ih]

theorem xorVec_map (Q : List Nat) (a b : Nat → Bool) :
    xorVec (Q.map a) (Q.map b) = Q.map (fun q => a q != b q) := by
  induction Q with
  | nil => rfl
  | cons q qs ih => simp [xorVec, ih]

theorem combineRows_pointwise (Q : List Nat) :
    ∀ (rows : List Row) (cs : List Bool),
      combineRows Q.length (rows.map (rowVector Q)) cs =
        Q.map (pointCombine (rows.map Row.support) cs) := by
  intro rows
  induction rows with
  | nil =>
      intro cs
      have h : pointCombine ([] : List (List Nat)) cs = fun _ => false := by
        funext q; simp [pointCombine]
      simp only [List.map_nil, combineRows, h]
      exact (map_const_false Q).symm
  | cons r rows ih =>
      intro cs
      cases cs with
      | nil =>
          have h : pointCombine (r.support :: rows.map Row.support) [] = fun _ => false := by
            funext q; simp [pointCombine]
          simp only [List.map_cons, combineRows, h]
          exact (map_const_false Q).symm
      | cons c cs =>
          cases c with
          | true =>
              have h : pointCombine (r.support :: rows.map Row.support) (true :: cs) =
                  fun q => (r.support.contains q) != pointCombine (rows.map Row.support) cs q := by
                funext q; simp [pointCombine]
              simp only [List.map_cons, combineRows, h, ih cs]
              exact xorVec_map Q _ _
          | false =>
              have h : pointCombine (r.support :: rows.map Row.support) (false :: cs) =
                  pointCombine (rows.map Row.support) cs := by
                funext q; simp [pointCombine]
              simp only [List.map_cons, combineRows, h, ih cs]

theorem inSpanRows_rowVector_iff (Q : List Nat) (rows : List Row) (row : Row) :
    inSpanRows Q rows (rowVector Q row) ↔
      ∃ cs : List Bool, cs.length = rows.length ∧
        ∀ q ∈ Q, pointCombine (rows.map Row.support) cs q = row.support.contains q := by
  unfold inSpanRows
  constructor
  · rintro ⟨cs, hl, h⟩
    rw [combineRows_pointwise] at h
    exact ⟨cs, hl, List.map_inj_left.mp h⟩
  · rintro ⟨cs, hl, h⟩
    refine ⟨cs, hl, ?_⟩
    rw [combineRows_pointwise]
    exact List.map_inj_left.mpr h

/-- Span membership depends on the qubit list only through its members, and
    on the rows only through their supports. -/
theorem inSpanRows_transfer {Q Q' : List Nat} {rows rows' : List Row} {row row' : Row}
    (hQ : ∀ q, q ∈ Q' → q ∈ Q)
    (hrows : rows'.map Row.support = rows.map Row.support)
    (hsup : row'.support = row.support)
    (h : inSpanRows Q rows (rowVector Q row)) :
    inSpanRows Q' rows' (rowVector Q' row') := by
  obtain ⟨cs, hl, hpt⟩ := (inSpanRows_rowVector_iff Q rows row).mp h
  refine (inSpanRows_rowVector_iff Q' rows' row').mpr ⟨cs, ?_, ?_⟩
  · have hlen := congrArg List.length hrows
    simp only [List.length_map] at hlen
    omega
  · intro q hq
    rw [hrows, hsup]
    exact hpt q (hQ q hq)

theorem sectorSupports_of_display (σ : Sector) :
    ∀ (rows rows' : List Row), rows.map display = rows'.map display →
      (rows.filter (fun r => r.sector = σ)).map Row.support =
        (rows'.filter (fun r => r.sector = σ)).map Row.support := by
  intro rows
  induction rows with
  | nil =>
      intro rows' h
      cases rows' with
      | nil => rfl
      | cons _ _ => simp at h
  | cons r rows ih =>
      intro rows' h
      cases rows' with
      | nil => simp at h
      | cons r' rows' =>
          simp only [List.map_cons, List.cons.injEq, display, Prod.mk.injEq] at h
          obtain ⟨⟨hs, hp⟩, ht⟩ := h
          have ih' := ih rows' ht
          simp only [List.filter_cons, hs]
          split
          · simp only [List.map_cons, hp, ih']
          · exact ih'

/-! ### List and mint facts -/

theorem not_mem_of_nodup_append_cons {α : Type} (l1 : List α) (a : α) (l2 : List α) :
    (l1 ++ a :: l2).Nodup → a ∉ l1 := by
  induction l1 with
  | nil => intro _ h; cases h
  | cons b l1 ih =>
      intro h hmem
      simp only [List.cons_append, List.nodup_cons] at h
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact h.1 (List.mem_append_right _ (List.Mem.head _))
      · exact ih h.2 hm

theorem nodup_append_singleton (Q : List Nat) (q : Nat) (hQ : Q.Nodup) (hq : q ∉ Q) :
    (Q ++ [q]).Nodup := by
  induction Q with
  | nil => simp
  | cons a Q ih =>
      simp only [List.nodup_cons] at hQ
      simp only [List.cons_append, List.nodup_cons]
      refine ⟨?_, ih hQ.2 (fun h => hq (List.mem_cons_of_mem _ h))⟩
      intro h
      rcases List.mem_append.mp h with h | h
      · exact hQ.1 h
      · simp only [List.mem_singleton] at h
        exact hq (h ▸ List.Mem.head _)

theorem length_filter_ne_lt (l : List Nat) (a : Nat) (h : a ∈ l) :
    (l.filter (fun x => x ≠ a)).length < l.length := by
  induction l with
  | nil => cases h
  | cons b l ih =>
      match Nat.decEq b a with
      | isFalse hne =>
          have hl : a ∈ l := by
            rcases List.mem_cons.mp h with h | h
            · exact absurd h.symm hne
            · exact h
          have hd : decide (b ≠ a) = true := decide_eq_true hne
          rw [List.filter_cons, hd]
          exact Nat.succ_lt_succ (ih hl)
      | isTrue heq =>
          have hd : decide (b ≠ a) = false := decide_eq_false (fun hn => hn heq)
          rw [List.filter_cons, hd]
          exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem length_ge_of_initial (c : Nat) :
    ∀ used : List Nat, (∀ m, m < c → m ∈ used) → c ≤ used.length := by
  induction c with
  | zero => intro _ _; exact Nat.zero_le _
  | succ c ih =>
      intro used h
      have hc := h c (Nat.lt_succ_self c)
      have h' := ih (used.filter (fun x => x ≠ c)) (fun m hm =>
        List.mem_filter.mpr ⟨h m (Nat.lt_succ_of_lt hm), decide_eq_true (Nat.ne_of_lt hm)⟩)
      have hlt := length_filter_ne_lt used c hc
      omega

/-- The canonical mint is at most the number of identifiers already used. -/
theorem canonicalMint_le_length (used : List Nat) : canonicalMint used ≤ used.length :=
  length_ge_of_initial _ used (fun m hm =>
    List.contains_iff_mem.mp (canonicalMint_least used m hm))

theorem wf_rowless (Q u : List Nat) (hQ : Q.Nodup) :
    EncodingWellFormed ⟨Q, [], u⟩ :=
  ⟨hQ, List.Pairwise.nil, rfl, rfl, rfl, rfl,
    (fun _ _ h => by cases h), (fun _ h => by cases h)⟩

/-! ### The four phases -/

/-- Phase (i): delete every displayed check. -/
theorem delete_all_reach :
    ∀ (n : Nat) (s : CodeState), s.rows.length ≤ n → EncodingWellFormed s →
      ∃ m, Uses true false false false m ∧ Eval m s ⟨s.Q, [], s.used⟩ := by
  intro n
  induction n with
  | zero =>
      intro s hlen _
      obtain ⟨Q, rows, used⟩ := s
      have : rows = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst this
      exact ⟨.skip, trivial, Eval.skip _⟩
  | succ n ih =>
      intro s hlen hwf
      cases hrows : s.rows with
      | nil =>
          obtain ⟨Q, rows, used⟩ := s
          simp only at hrows
          subst hrows
          exact ⟨.skip, trivial, Eval.skip _⟩
      | cons r rest =>
          have hmem : r ∈ s.rows := by rw [hrows]; exact List.Mem.head _
          have hI2 := hwf.2.2.2.2.2.2.2 r hmem
          have hev : Eval (.delete r.id) s (deleteState s r.id) :=
            Eval.delete ⟨r, hmem, rfl⟩ hI2 rfl
          have hlen' : (deleteState s r.id).rows.length ≤ n := by
            show (s.rows.filter (fun row => row.id ≠ r.id)).length ≤ n
            rw [hrows] at hlen ⊢
            simp only [List.length_cons] at hlen
            simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
              Bool.false_eq_true, ↓reduceIte]
            exact Nat.le_trans (List.length_filter_le _ _) (by omega)
          obtain ⟨m, hm, hev2⟩ := ih (deleteState s r.id) hlen' (wf_deleteState s r.id hwf)
          exact ⟨.seq (.delete r.id) m, ⟨rfl, hm⟩, Eval.seq hev hev2⟩

/-- Phase (ii): puncture every qubit of a check-free state. -/
theorem puncture_all_reach :
    ∀ (n : Nat) (Q u : List Nat), Q.length ≤ n → Q.Nodup →
      ∃ m, Uses false false true false m ∧ Eval m ⟨Q, [], u⟩ ⟨[], [], u⟩ := by
  intro n
  induction n with
  | zero =>
      intro Q u hlen _
      have : Q = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst this
      exact ⟨.skip, trivial, Eval.skip _⟩
  | succ n ih =>
      intro Q u hlen hnd
      cases Q with
      | nil => exact ⟨.skip, trivial, Eval.skip _⟩
      | cons q qs =>
          have hsub : ((q :: qs).filter (fun qa => qa ≠ q)).Sublist (q :: qs) :=
            List.filter_sublist
          have hev : Eval (.puncture q) ⟨q :: qs, [], u⟩
              ⟨(q :: qs).filter (fun qa => qa ≠ q), [], u⟩ :=
            Eval.puncture (List.Mem.head _) rfl
          have hlen' : ((q :: qs).filter (fun qa => qa ≠ q)).length ≤ n := by
            simp only [List.length_cons] at hlen
            simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
              Bool.false_eq_true, ↓reduceIte]
            exact Nat.le_trans (List.length_filter_le _ _) (by omega)
          obtain ⟨m, hm, hev2⟩ := ih _ u hlen' (hnd.sublist hsub)
          exact ⟨.seq (.puncture q) m, ⟨rfl, hm⟩, Eval.seq hev hev2⟩

/-- Phase (iii): add the qubits of `L` one at a time. -/
theorem extend_all_reach :
    ∀ (L Q u : List Nat), Q.Nodup → L.Nodup → (∀ q ∈ L, q ∉ Q) →
      ∃ m Q', Uses false false false true m ∧ Eval m ⟨Q, [], u⟩ ⟨Q', [], u⟩ ∧ Q'.Nodup ∧
        ∀ q, q ∈ Q' ↔ (q ∈ Q ∨ q ∈ L) := by
  intro L
  induction L with
  | nil =>
      intro Q u hQ _ _
      exact ⟨.skip, Q, trivial, Eval.skip _, hQ, by simp⟩
  | cons q L ih =>
      intro Q u hQ hL hdisj
      have hqQ : q ∉ Q := hdisj q (List.Mem.head _)
      have hnd1 : (Q ++ [q]).Nodup := nodup_append_singleton Q q hQ hqQ
      have herase : (Q ++ [q]).eraseDups = Q ++ [q] := eraseDups_of_nodup _ hnd1
      have hperm : (sortNat ((Q ++ [q]).eraseDups)).Perm (Q ++ [q]) := by
        rw [herase]; exact sortNat_perm _
      have hnd2 : (sortNat ((Q ++ [q]).eraseDups)).Nodup := hperm.nodup_iff.mpr hnd1
      have hmem : ∀ x, x ∈ sortNat ((Q ++ [q]).eraseDups) ↔ (x ∈ Q ∨ x = q) := by
        intro x
        rw [hperm.mem_iff, List.mem_append, List.mem_singleton]
      have hc : Q.contains q = false := by
        cases h : Q.contains q with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp h) hqQ
      have hok : extend_ok ⟨Q, [], u⟩ [q] [] := by
        refine ⟨?_, by simp, (fun _ h => by cases h), ?_⟩
        · intro x hx
          simp only [List.mem_singleton] at hx
          subst hx
          simp [hqQ]
        · simp [extendRun, sectorRows, hqQ]
      have hst : (⟨sortNat ((Q ++ [q]).eraseDups), [], u⟩ : CodeState) =
          extendState ⟨Q, [], u⟩ [q] [] := by
        simp [extendState, extendMintedRows, mintFresh]
      have hev : Eval (.extend [q] []) ⟨Q, [], u⟩ ⟨sortNat ((Q ++ [q]).eraseDups), [], u⟩ :=
        Eval.extend hok hst (fun _ h => by simp [mintFresh] at h)
      have hL' : L.Nodup := (List.nodup_cons.mp hL).2
      have hqL : q ∉ L := (List.nodup_cons.mp hL).1
      obtain ⟨m, Q', hm, hev2, hQ', hmem'⟩ := ih _ u hnd2 hL' (by
        intro x hx hx2
        rcases (hmem x).mp hx2 with h | h
        · exact hdisj x (List.mem_cons_of_mem _ hx) h
        · exact hqL (h ▸ hx))
      refine ⟨.seq (.extend [q] []) m, Q', ⟨⟨rfl, rfl, rfl⟩, hm⟩, Eval.seq hev hev2, hQ', ?_⟩
      intro x
      rw [hmem' x, hmem x, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

/-- Phase (iv): add the rows of the target, in the target's row order. -/
theorem add_all_reach (c2 : CodeState) (h2 : EncodingWellFormed c2) :
    ∀ (suffix pre : List Row) (t : CodeState), c2.rows = pre ++ suffix →
      EncodingWellFormed t → (∀ q, q ∈ t.Q ↔ q ∈ c2.Q) →
      t.rows.map display = pre.map display →
      t.used.length + suffix.length ≤ totalIdentifiers →
      ∃ m t', Uses false true false false m ∧ Eval m t t' ∧ EncodingWellFormed t' ∧
        t'.Q = t.Q ∧
        t'.rows.map display = c2.rows.map display ∧
        t'.used = t.used ++ mintFresh t.used suffix.length := by
  intro suffix
  induction suffix with
  | nil =>
      intro pre t hsplit hwf _ hdisp _
      refine ⟨.skip, t, trivial, Eval.skip t, hwf, rfl, ?_, ?_⟩
      · rw [hdisp, hsplit, List.append_nil]
      · simp [mintFresh]
  | cons r rest ih =>
      intro pre t hsplit hwf hQ hdisp hcap
      have hsupQ := supports_subset_of_wf h2
      obtain ⟨_, hids2, _, _, hnd2, hsort2, hI1, hI2⟩ := h2
      have hr : r ∈ c2.rows := by
        rw [hsplit]; exact List.mem_append_right _ (List.Mem.head _)
      have hsupr : supportSubset r.support t.Q :=
        fun q hq => (hQ q).mpr (hsupQ r hr q hq)
      have hndOf : ∀ p ∈ c2.rows, p.support.Nodup :=
        fun p hp => of_decide_eq_true (List.all_eq_true.mp hnd2 p hp)
      have hndr : r.support.Nodup := hndOf r hr
      have hsr : r.support.Pairwise (· ≤ ·) :=
        of_decide_eq_true (List.all_eq_true.mp hsort2 r hr)
      have hpre : ∀ p ∈ pre, p ∈ c2.rows :=
        fun p hp => by rw [hsplit]; exact List.mem_append_left _ hp
      have hcorr : ∀ row ∈ t.rows, ∃ p ∈ pre, p.sector = row.sector ∧
          p.support = row.support := by
        intro row hrow
        have hm : display row ∈ pre.map display := by
          rw [← hdisp]; exact List.mem_map.mpr ⟨row, hrow, rfl⟩
        obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
        exact ⟨p, hp, congrArg Prod.fst hpe, congrArg Prod.snd hpe⟩
      have hcomm : ∀ row ∈ t.rows, row.sector = oppositeSector r.sector →
          supportIntersectionSize r.support row.support % 2 = 0 := by
        intro row hrow hsec
        obtain ⟨p, hp, hps, hpsup⟩ := hcorr row hrow
        rw [← hpsup]
        cases hrs : r.sector with
        | X =>
            have hpz : p.sector = Sector.Z := by rw [hps, hsec, hrs]; rfl
            exact hI1 r p hr (hpre p hp) hrs hpz
        | Z =>
            have hpx : p.sector = Sector.X := by rw [hps, hsec, hrs]; rfl
            rw [supportIntersectionSize_comm r.support p.support hndr (hndOf p (hpre p hp))]
            exact hI1 p r (hpre p hp) hr hpx hrs
      have hidne : ∀ p ∈ pre, p.id ≠ r.id := by
        intro p hp heq
        have hnd : (pre.map Row.id ++ r.id :: rest.map Row.id).Nodup := by
          have := hids2
          rw [hsplit] at this
          simpa using this
        exact not_mem_of_nodup_append_cons _ _ _ hnd
          (heq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hspan : ¬ inSpanRows t.Q (sectorRows t r.sector)
          (rowVector t.Q ⟨canonicalMint t.used, r.sector, r.support⟩) := by
        intro hin
        have h1 : inSpanRows c2.Q (pre.filter (fun x => x.sector = r.sector))
            (rowVector c2.Q r) :=
          inSpanRows_transfer (fun q hq => (hQ q).mpr hq)
            (sectorSupports_of_display r.sector _ _ hdisp).symm rfl hin
        have hfil : pre.filter (fun x => x.sector = r.sector) =
            pre.filter (fun r' => r'.sector = r.sector ∧ r'.id ≠ r.id) := by
          apply List.filter_congr
          intro p hp
          have := hidne p hp
          simp [this]
        have hsub : (pre.filter (fun x => x.sector = r.sector)).Sublist
            (c2.rows.filter (fun r' => r'.sector = r.sector ∧ r'.id ≠ r.id)) := by
          rw [hfil, hsplit]
          exact (List.sublist_append_left pre (r :: rest)).filter _
        exact (independentGenerator_iff c2 hids2 r hr).mp (hI2 r hr)
          (inSpanRows_of_sublist c2.Q hsub _ h1)
      have hmint : canonicalMint t.used < totalIdentifiers := by
        have := canonicalMint_le_length t.used
        simp only [List.length_cons] at hcap
        omega
      have hev : Eval (.addStab r.sector r.support) t (addState t r.sector r.support) :=
        Eval.add hsupr hndr hsr hcomm hspan rfl hmint
      have hwf1 := wf_addState t r.sector r.support hwf hsupr hndr hsr hcomm hspan
      obtain ⟨m, t', hm, hev2, hwf', hQ', hdisp', hused'⟩ :=
        ih (pre ++ [r]) (addState t r.sector r.support)
          (by rw [hsplit]; simp) hwf1 hQ
          (by
            show (t.rows ++ [_]).map display = _
            simp [hdisp, display])
          (by
            show (t.used ++ [_]).length + rest.length ≤ _
            simp only [List.length_append, List.length_cons, List.length_nil] at hcap ⊢
            omega)
      refine ⟨.seq (.addStab r.sector r.support) m, t', ⟨rfl, hm⟩,
        Eval.seq hev hev2, hwf', hQ', hdisp', ?_⟩
      rw [hused']
      show (t.used ++ [canonicalMint t.used]) ++
          mintFresh (t.used ++ [canonicalMint t.used]) rest.length =
        t.used ++ mintFresh t.used (rest.length + 1)
      simp [mintFresh]

/-! ### The two clauses -/

/-- `OBL-ELEMENTARY-CODE-REACHABILITY`, clause 2: variable-namespace elementary
    transition completeness under the H-4 capacity bound. -/
theorem elementary_transition_complete (c1 c2 : CodeState)
    (h1 : EncodingWellFormed c1) (h2 : EncodingWellFormed c2)
    (hcap : c1.used.length + c2.rows.length ≤ totalIdentifiers) :
    ∃ m t, Elementary m ∧ Eval m c1 t ∧ EncodingWellFormed t ∧ SameDisplay t c2 ∧
      t.used = c1.used ++ mintFresh c1.used c2.rows.length := by
  obtain ⟨md, hmd, hed⟩ := delete_all_reach c1.rows.length c1 (Nat.le_refl _) h1
  obtain ⟨mp, hmp, hep⟩ := puncture_all_reach c1.Q.length c1.Q c1.used (Nat.le_refl _) h1.1
  obtain ⟨me, Q', hme, hee, hndQ', hmemQ'⟩ :=
    extend_all_reach c2.Q [] c1.used List.Pairwise.nil h2.1 (fun _ _ h => by cases h)
  obtain ⟨ma, t, hma, hea, hwf, hQ, hdisp, hused⟩ :=
    add_all_reach c2 h2 c2.rows [] ⟨Q', [], c1.used⟩ rfl (wf_rowless Q' c1.used hndQ')
      (fun q => by rw [hmemQ' q]; simp) rfl hcap
  refine ⟨.seq md (.seq mp (.seq me ma)), t,
    ⟨uses_elementary _ hmd, uses_elementary _ hmp, uses_elementary _ hme,
      uses_elementary _ hma⟩,
    Eval.seq hed (Eval.seq hep (Eval.seq hee hea)), hwf, ⟨?_, hdisp⟩, hused⟩
  intro q
  rw [hQ]
  rw [hmemQ' q]
  simp

/-- `OBL-ELEMENTARY-CODE-REACHABILITY`, clause 1: elementary generation
    completeness from `L-EMPTY`. -/
theorem elementary_generation_complete (c : CodeState) (h : EncodingWellFormed c)
    (hcap : c.rows.length ≤ totalIdentifiers) :
    ∃ m t, Generating m ∧ EvalTerm { command := m, expr := StateExpr.empty } t ∧
      EncodingWellFormed t ∧ SameDisplay t c ∧ t.used = mintFresh [] c.rows.length := by
  obtain ⟨me, Q', hme, hee, hndQ', hmemQ'⟩ :=
    extend_all_reach c.Q [] [] List.Pairwise.nil h.1 (fun _ _ h => by cases h)
  obtain ⟨ma, t, hma, hea, hwf, hQ, hdisp, hused⟩ :=
    add_all_reach c h c.rows [] ⟨Q', [], []⟩ rfl (wf_rowless Q' [] hndQ')
      (fun q => by rw [hmemQ' q]; simp) rfl (by simpa using hcap)
  have hempty : emptyCodeState = ⟨[], [], []⟩ := rfl
  refine ⟨.seq me ma, t, ⟨uses_generating _ hme, uses_generating _ hma⟩,
    EvalTerm.eval EvalExpr.empty (hempty ▸ Eval.seq hee hea), hwf, ⟨?_, hdisp⟩, ?_⟩
  · intro q
    rw [hQ]
    rw [hmemQ' q]
    simp
  · rw [hused]; rfl

/-- Constructor-level reachability: the value of every state expression whose
    embedded base states are well-formed is generated from `empty` by
    elementary moves, up to `SameDisplay`. -/
theorem constructor_reachable {e : StateExpr} {s : CodeState}
    (he : EvalExpr e s) (hbase : ExprBaseWF e)
    (hcap : s.rows.length ≤ totalIdentifiers) :
    ∃ m t, Generating m ∧ EvalTerm { command := m, expr := StateExpr.empty } t ∧
      EncodingWellFormed t ∧ SameDisplay t s ∧ t.used = mintFresh [] s.rows.length :=
  elementary_generation_complete s (wf_of_evalExpr he hbase) hcap

/-! ### `used` only grows, so `≡`-exact reachability fails -/

/-- Along every evaluation, the identifier history only grows. -/
theorem used_subset_of_eval {m : Command} {s t : CodeState} (h : Eval m s t) :
    ∀ x, x ∈ s.used → x ∈ t.used := by
  induction h with
  | skip _ => intro x hx; exact hx
  | seq _ _ ih1 ih2 => intro x hx; exact ih2 x (ih1 x hx)
  | decouple _ _ _ _ _ ih => exact ih
  | split _ _ _ _ _ heq => subst heq; intro x hx; rw [deleteAll_used]; exact hx
  | delete _ _ heq => subst heq; intro x hx; exact hx
  | add _ _ _ _ _ heq _ => subst heq; intro x hx; exact List.mem_append_left _ hx
  | graft _ _ _ _ _ _ _ _ heq _ =>
      subst heq; intro x hx; exact List.mem_append_left _ hx
  | rebase _ _ heq _ => subst heq; intro x hx; exact List.mem_append_left _ hx
  | hadamard _ heq =>
      subst heq
      intro x hx
      unfold hadamardState
      split
      · exact hx
      · exact hx
  | hadamardSplit _ _ heq _ =>
      subst heq; intro x hx; exact List.mem_append_left _ hx
  | peel _ _ _ _ heq => subst heq; intro x hx; exact hx
  | puncture _ heq => subst heq; intro x hx; exact hx
  | extend _ heq _ => subst heq; intro x hx; exact List.mem_append_left _ hx
  | cnotSwap _ heq => subst heq; intro x hx; exact hx
  | relabel _ heq => subst heq; intro x hx; exact hx

/-- A state reached by an evaluation can be `≡` to a target only if the
    target's history contains the source's. -/
theorem equiv_reach_needs_used {m : Command} {s t c : CodeState} (h : Eval m s t)
    (heq : t ≡ c) : ∀ x, x ∈ s.used → x ∈ c.used :=
  fun x hx => List.contains_iff_mem.mp
    ((heq.2.2 x).mp (List.contains_iff_mem.mpr (used_subset_of_eval h x hx)))

/-- `≡`-exact reachability fails: two well-formed states with the same
    namespace and display, the second unreachable from the first up to `≡`
    by any command. -/
theorem exact_reachability_fails :
    ∃ c1 c2 : CodeState, EncodingWellFormed c1 ∧ EncodingWellFormed c2 ∧
      SameDisplay c1 c2 ∧ ∀ m t, Eval m c1 t → ¬ (t ≡ c2) := by
  refine ⟨⟨[], [], [0]⟩, ⟨[], [], []⟩, wf_rowless [] [0] List.Pairwise.nil,
    wf_rowless [] [] List.Pairwise.nil, ⟨fun _ => Iff.rfl, rfl⟩, ?_⟩
  intro m t h heq
  have h0 := equiv_reach_needs_used h heq 0 (List.Mem.head _)
  cases h0

/-! ### `C-SKIP` is needed at the empty code -/

/-- The generating fragment without `C-SKIP`. -/
def GeneratingNoSkip : Command → Prop
  | .addStab _ _ => True
  | .extend delta adds => delta.length = 1 ∧ adds = []
  | .seq m1 m2 => GeneratingNoSkip m1 ∧ GeneratingNoSkip m2
  | _ => False

/-- Every skip-free generating command strictly increases the number of
    qubits plus the number of displayed rows. -/
theorem generating_noSkip_grows {m : Command} {s t : CodeState} (h : Eval m s t) :
    GeneratingNoSkip m → EncodingWellFormed s →
      EncodingWellFormed t ∧ s.Q.length + s.rows.length < t.Q.length + t.rows.length := by
  induction h with
  | skip _ => intro hm; exact False.elim hm
  | seq _ _ ih1 ih2 =>
      intro hm hwf
      obtain ⟨w1, l1⟩ := ih1 hm.1 hwf
      obtain ⟨w2, l2⟩ := ih2 hm.2 w1
      exact ⟨w2, by omega⟩
  | add hsub hnd hsort hcomm hspan heq _ =>
      intro _ hwf
      subst heq
      exact ⟨wf_addState _ _ _ hwf hsub hnd hsort hcomm hspan, by simp [addState]⟩
  | @extend delta adds s s' hok heq _ =>
      intro hm hwf
      obtain ⟨hd, ha⟩ := hm
      subst ha
      subst heq
      refine ⟨wf_extendState _ _ _ hwf hok, ?_⟩
      match delta, hd, hok with
      | [q], _, hok =>
          have hqQ : q ∉ s.Q := fun hin =>
            hok.1 q (List.Mem.head _) (List.contains_iff_mem.mpr hin)
          have hnd1 : (s.Q ++ [q]).Nodup := nodup_append_singleton s.Q q hwf.1 hqQ
          have hlen : (sortNat ((s.Q ++ [q]).eraseDups)).length = s.Q.length + 1 := by
            rw [eraseDups_of_nodup _ hnd1, (sortNat_perm _).length_eq]
            simp
          show s.Q.length + s.rows.length <
            (sortNat ((s.Q ++ [q]).eraseDups)).length +
              (s.rows ++ extendMintedRows s []).length
          rw [hlen]
          simp only [List.length_append]
          omega
  | delete _ _ _ => intro hm; exact False.elim hm
  | graft _ _ _ _ _ _ _ _ _ _ => intro hm; exact False.elim hm
  | rebase _ _ _ _ => intro hm; exact False.elim hm
  | hadamard _ _ => intro hm; exact False.elim hm
  | hadamardSplit _ _ _ _ => intro hm; exact False.elim hm
  | peel _ _ _ _ _ => intro hm; exact False.elim hm
  | puncture _ _ => intro hm; exact False.elim hm
  | cnotSwap _ _ => intro hm; exact False.elim hm
  | split _ _ _ _ _ _ => intro hm; exact False.elim hm
  | relabel _ _ => intro hm; exact False.elim hm
  | decouple _ _ _ _ _ _ => intro hm; exact False.elim hm

/-- Without `C-SKIP`, no generating command evaluates `empty` to the empty
    code, so clause 1 needs `C-SKIP` in its fragment. -/
theorem empty_needs_skip :
    ¬ ∃ m t, GeneratingNoSkip m ∧ Eval m emptyCodeState t ∧ SameDisplay t emptyCodeState := by
  rintro ⟨m, t, hm, hev, hQ, hrows⟩
  have hwf : EncodingWellFormed emptyCodeState := wf_rowless [] [] List.Pairwise.nil
  have hgrow := (generating_noSkip_grows hev hm hwf).2
  have hQnil : t.Q = [] := by
    cases hq : t.Q with
    | nil => rfl
    | cons a _ =>
        have : a ∈ emptyCodeState.Q := (hQ a).mp (by rw [hq]; exact List.Mem.head _)
        cases this
  have hrnil : t.rows = [] := by
    have := congrArg List.length hrows
    simp only [List.length_map] at this
    exact List.eq_nil_of_length_eq_zero this
  rw [hQnil, hrnil] at hgrow
  exact Nat.lt_irrefl _ hgrow

end CodeCalculus
