import CodeCalculus.XOnlyPaths
import CodeCalculus.EquivalenceLaws

/-! # Deletion descent reduces transition completeness (§4.80, Lemma 5)

`spec/OPERATIONAL_SEMANTICS.md` §4.80 (2026-12-11) reduces transition
completeness of the balanced family `F_{L-BALANCED}` for the elementary
fragment to a property of single members: a member *descends* when some
command of `C-DELETE-CHECK` steps from it passes only through members and
ends in the subfamily `F_{≤ 1}` of members whose `Z` row space has dimension
at most `1`. Lemma 5 there joins any two descending members by an elementary
path that passes only through descending members, given that `F_{≤ 1}` is
transition complete (§4.75, Corollary 5).

This module mechanizes Lemma 5 for an arbitrary family. Lean has no
membership predicate for the balanced family, so the family `F` and the
subfamily `F1` are parameters, and the two facts the hand proof takes from
elsewhere are hypotheses:

* `RowInvariant F` and `RowInvariant F1`: membership depends on a
  well-formed state only through its namespace and its displayed rows as a
  set (`SameRows`). A family defined, like `F_{L-BALANCED}`, by the row
  spaces of a state has this property, since two well-formed states with the
  same namespace and the same displayed rows have the same row spaces.
* `TransitionInside F1`: any two members of `F1` are joined, under the H-4
  capacity bound, by an elementary path inside `F1` that mints at most as
  many identifiers as the target displays rows and ends at a state with the
  target's namespace and displayed rows as a set (`SameRows`). For `F_{≤ 1}`
  this is §4.75, Corollary 5, which is stated in exactly that form, and
  whose path is that of Corollary 3 (§4.59, Lemma 1); it is a hand
  derivation.

The theorems:

* `descent_transition_inside` (Lemma 5, first sentence): two descending
  states with `|used(c1)| + ρ(c2) ≤ N` are joined by an elementary path that
  ends at a state with the namespace and displayed rows of `c2` and passes,
  after each atomic command, only through descending states.
* `transition_inside_of_all_descend` (Lemma 5, second sentence): if every
  well-formed member descends, the family is transition complete for the
  elementary fragment under that bound.
* `descends_sameRows`: descending is itself invariant under `SameRows`.

Nothing here decides whether the members of `F_{L-BALANCED}` descend; that
is Proposition 14 on at most four qubits (`BalancedDescent.lean`) and is
`open` in general. -/

namespace CodeCalculus

/-! ### Agreement on namespace and displayed rows -/

/-- Two states agree on rows: the same namespace as a set and the same
    displayed rows, by sector and support, as a set. -/
def SameRows (t c : CodeState) : Prop :=
  (∀ q, q ∈ t.Q ↔ q ∈ c.Q) ∧ (∀ d, d ∈ t.rows.map display ↔ d ∈ c.rows.map display)

theorem SameRows.refl (s : CodeState) : SameRows s s :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem SameRows.symm {s t : CodeState} (h : SameRows s t) : SameRows t s :=
  ⟨fun q => (h.1 q).symm, fun d => (h.2 d).symm⟩

theorem SameRows.trans {s t u : CodeState} (h1 : SameRows s t) (h2 : SameRows t u) :
    SameRows s u :=
  ⟨fun q => (h1.1 q).trans (h2.1 q), fun d => (h1.2 d).trans (h2.2 d)⟩

theorem SameRows.of_sameDisplay {t c : CodeState} (h : SameDisplay t c) : SameRows t c :=
  ⟨h.1, fun d => by rw [h.2]⟩

/-- Membership that depends on a well-formed state only through its namespace
    and its displayed rows as a set. -/
def RowInvariant (F : CodeState → Prop) : Prop :=
  ∀ s t, EncodingWellFormed s → EncodingWellFormed t → SameRows s t → F s → F t

/-- `c` is a member of `F` and descends: some command of `C-DELETE-CHECK`
    steps from `c` passes, after each step, only through members of `F` and
    ends at a member of `F1`. -/
def Descends (F F1 : CodeState → Prop) (c : CodeState) : Prop :=
  F c ∧ ∃ m cs t, Uses true false false false m ∧ Trace m c cs t ∧ F1 t ∧ ∀ x ∈ cs, F x

/-- `F1` is transition complete for the elementary fragment under the H-4
    capacity bound, by paths inside `F1` that mint at most as many
    identifiers as the target displays rows. -/
def TransitionInside (F1 : CodeState → Prop) : Prop :=
  ∀ c1 c2, F1 c1 → F1 c2 → EncodingWellFormed c1 → EncodingWellFormed c2 →
    c1.used.length + c2.rows.length ≤ totalIdentifiers →
    ∃ m cs t, Elementary m ∧ Trace m c1 cs t ∧ EncodingWellFormed t ∧ SameRows t c2 ∧
      t.used.length ≤ c1.used.length + c2.rows.length ∧ ∀ x ∈ cs, F1 x

/-! ### Rows of a well-formed state -/

/-- In a well-formed state a displayed row is determined by its sector and
    support: two rows with the same display would put one in the span of
    the other's peers, against I2. -/
theorem eq_of_display_eq {s : CodeState} (hwf : EncodingWellFormed s) {a b : Row}
    (ha : a ∈ s.rows) (hb : b ∈ s.rows) (h : display a = display b) : a = b := by
  have hsec : a.sector = b.sector := congrArg Prod.fst h
  have hsup : a.support = b.support := congrArg Prod.snd h
  match Nat.decEq a.id b.id with
  | isTrue hid => exact id_inj_of_nodup hwf.2.1 ha hb hid
  | isFalse hid =>
      exfalso
      have hI2 := hwf.2.2.2.2.2.2.2 a ha
      rw [independentGenerator_iff s hwf.2.1 a ha] at hI2
      apply hI2
      have hbmem : b ∈ s.rows.filter (fun r' => r'.sector = a.sector ∧ r'.id ≠ a.id) :=
        List.mem_filter.mpr ⟨hb, decide_eq_true ⟨hsec.symm, fun h' => hid h'.symm⟩⟩
      have hvec : rowVector s.Q a = rowVector s.Q b := by
        unfold rowVector
        rw [hsup]
      rw [hvec]
      exact inSpanRows_of_mem _ hbmem

/-- The displays left after deleting a displayed row of a well-formed state
    are the others. -/
theorem mem_display_delete_iff {s : CodeState} (hwf : EncodingWellFormed s) {r : Row}
    (hr : r ∈ s.rows) (d : Sector × List Nat) :
    d ∈ (deleteState s r.id).rows.map display ↔ (d ∈ s.rows.map display ∧ d ≠ display r) := by
  constructor
  · intro hd
    obtain ⟨z, hz, hzd⟩ := List.mem_map.mp hd
    have hz' := List.mem_filter.mp hz
    have hne : z.id ≠ r.id := of_decide_eq_true hz'.2
    refine ⟨List.mem_map.mpr ⟨z, hz'.1, hzd⟩, fun heq => hne ?_⟩
    rw [← hzd] at heq
    rw [eq_of_display_eq hwf hz'.1 hr heq]
  · rintro ⟨hd, hne⟩
    obtain ⟨z, hz, hzd⟩ := List.mem_map.mp hd
    have hid : z.id ≠ r.id := by
      intro heq
      apply hne
      rw [← hzd, id_inj_of_nodup hwf.2.1 hz hr heq]
    exact List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz, decide_eq_true hid⟩, hzd⟩

/-- Deleting a displayed row removes exactly one row. -/
theorem length_filter_id_ne : ∀ (rows : List Row) (r : Row), (rows.map Row.id).Nodup →
    r ∈ rows → (rows.filter (fun z => z.id ≠ r.id)).length + 1 = rows.length
  | [], _, _, hr => nomatch hr
  | z :: zs, r, hnd, hr => by
      rw [List.map_cons] at hnd
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hr with heq | hmem
      · subst heq
        have hall : zs.filter (fun z' => z'.id ≠ r.id) = zs := by
          apply List.filter_eq_self.mpr
          intro z' hz'
          apply decide_eq_true
          intro hid
          exact hnd'.1 (hid ▸ List.mem_map.mpr ⟨z', hz', rfl⟩)
        rw [List.filter_cons, decide_eq_false (fun h : r.id ≠ r.id => h rfl)]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        rw [hall]
      · have hne : z.id ≠ r.id := by
          intro hid
          exact hnd'.1 (hid ▸ List.mem_map.mpr ⟨r, hmem, rfl⟩)
        rw [List.filter_cons, decide_eq_true hne]
        simp only [↓reduceIte, List.length_cons]
        rw [length_filter_id_ne zs r hnd'.2 hmem]

/-! ### Traces -/

/-- The last state of a trace is among the states it passes through. -/
theorem trace_last_mem {m : Command} {s t : CodeState} {cs : List CodeState}
    (h : Trace m s cs t) : t ∈ cs := by
  induction h with
  | step _ _ => exact List.mem_singleton_self _
  | seq _ _ _ ih2 => exact List.mem_append_right _ ih2

/-- A deletion-only command keeps the identifier history. -/
theorem eval_delete_used {m : Command} {s t : CodeState} (h : Eval m s t) :
    Uses true false false false m → t.used = s.used := by
  induction h with
  | skip _ => intro _; rfl
  | seq _ _ ih1 ih2 => intro hm; exact (ih2 hm.2).trans (ih1 hm.1)
  | delete _ _ heq => intro _; subst heq; rfl
  | add _ _ _ _ _ _ _ => intro hm; exact Bool.noConfusion (hm : false = true)
  | puncture _ _ => intro hm; exact Bool.noConfusion (hm : false = true)
  | extend _ _ _ => intro hm; exact Bool.noConfusion (hm.1 : false = true)
  | graft _ _ _ _ _ _ _ _ _ _ => intro hm; exact False.elim hm
  | rebase _ _ _ _ => intro hm; exact False.elim hm
  | hadamard _ _ => intro hm; exact False.elim hm
  | hadamardSplit _ _ _ _ => intro hm; exact False.elim hm
  | peel _ _ _ _ _ => intro hm; exact False.elim hm
  | cnotSwap _ _ => intro hm; exact False.elim hm
  | split _ _ _ _ _ _ => intro hm; exact False.elim hm
  | relabel _ _ => intro hm; exact False.elim hm
  | decouple _ _ _ _ _ _ => intro hm; exact False.elim hm

/-- From any state a trace passes through, the rest of the trace is a trace
    of a command with the same moves. -/
theorem trace_suffix {m : Command} {s t : CodeState} {cs : List CodeState}
    (h : Trace m s cs t) : Uses true false false false m →
    ∀ x ∈ cs, ∃ m' cs', Uses true false false false m' ∧ Trace m' x cs' t ∧
      ∀ z ∈ cs', z ∈ cs := by
  induction h with
  | @step _ _ t _ _ =>
      intro _ x hx
      rw [List.mem_singleton.mp hx]
      exact ⟨.skip, [t], trivial, Trace.step rfl (Eval.skip t), fun z hz => hz⟩
  | seq _ h2 ih1 ih2 =>
      intro hm x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨m', cs', hm', ht', hsub⟩ := ih1 hm.1 x hx
        exact ⟨.seq m' _, cs' ++ _, ⟨hm', hm.2⟩, Trace.seq ht' h2, fun z hz => by
          rcases List.mem_append.mp hz with hz | hz
          · exact List.mem_append_left _ (hsub z hz)
          · exact List.mem_append_right _ hz⟩
      · obtain ⟨m', cs', hm', ht', hsub⟩ := ih2 hm.2 x hx
        exact ⟨m', cs', hm', ht', fun z hz => List.mem_append_right _ (hsub z hz)⟩

/-! ### Descending states -/

/-- Every state a descent passes through descends, by the rest of it. -/
theorem descends_of_mem {F F1 : CodeState → Prop} {c : CodeState}
    {m : Command} {cs : List CodeState} {t : CodeState}
    (hm : Uses true false false false m) (ht : Trace m c cs t) (hF1 : F1 t)
    (hF : ∀ x ∈ cs, F x) : ∀ x ∈ cs, Descends F F1 x := by
  intro x hx
  obtain ⟨m', cs', hm', ht', hsub⟩ := trace_suffix ht hm x hx
  exact ⟨hF x hx, m', cs', t, hm', ht', hF1, fun z hz => hF z (hsub z hz)⟩

/-- A member of `F1` descends by the empty command. -/
theorem descends_of_F1 {F F1 : CodeState → Prop} (hsub : ∀ x, F1 x → F x) {x : CodeState}
    (hx : F1 x) : Descends F F1 x :=
  ⟨hsub x hx, .skip, [x], x, trivial, Trace.step rfl (Eval.skip x), hx, fun z hz => by
    rw [List.mem_singleton.mp hz]
    exact hsub x hx⟩

/-- A deletion-only trace from `y` is mirrored from any well-formed state `x`
    with the namespace and displayed rows of `y`: delete, at each step, the
    row of `x` with the display of the row `y` deletes. -/
theorem mirror_delete {m : Command} {y t : CodeState} {cs : List CodeState}
    (h : Trace m y cs t) : Uses true false false false m → EncodingWellFormed y →
    ∀ x, EncodingWellFormed x → SameRows x y →
      ∃ m' cs' t', Uses true false false false m' ∧ Trace m' x cs' t' ∧ SameRows t' t ∧
        ∀ z' ∈ cs', ∃ z ∈ cs, SameRows z' z := by
  induction h with
  | @step m y t hmseq hstep =>
      intro hm hwfy x hwfx hxy
      cases hstep with
      | skip _ =>
          exact ⟨.skip, [x], x, trivial, Trace.step rfl (Eval.skip x), hxy,
            fun z' hz' => ⟨y, List.mem_singleton_self _, by
              rw [List.mem_singleton.mp hz']; exact hxy⟩⟩
      | @delete r _ _ hdisp _ heq =>
          subst heq
          obtain ⟨row, hrow, hid⟩ := hdisp
          subst hid
          have hdx : display row ∈ x.rows.map display :=
            (hxy.2 _).mpr (List.mem_map.mpr ⟨row, hrow, rfl⟩)
          obtain ⟨row', hrow', hdd⟩ := List.mem_map.mp hdx
          have hev : Eval (.delete row'.id) x (deleteState x row'.id) :=
            Eval.delete ⟨row', hrow', rfl⟩ (hwfx.2.2.2.2.2.2.2 row' hrow') rfl
          have hsame : SameRows (deleteState x row'.id) (deleteState y row.id) := by
            refine ⟨fun q => hxy.1 q, fun d => ?_⟩
            rw [mem_display_delete_iff hwfx hrow' d, mem_display_delete_iff hwfy hrow d, hdd]
            exact and_congr_left (fun _ => hxy.2 d)
          exact ⟨.delete row'.id, [deleteState x row'.id], deleteState x row'.id, rfl,
            Trace.step rfl hev, hsame, fun z' hz' => ⟨deleteState y row.id,
              List.mem_singleton_self _, by rw [List.mem_singleton.mp hz']; exact hsame⟩⟩
      | seq _ _ => cases hmseq
      | add _ _ _ _ _ _ _ => exact Bool.noConfusion (hm : false = true)
      | puncture _ _ => exact Bool.noConfusion (hm : false = true)
      | extend _ _ _ => exact Bool.noConfusion (hm.1 : false = true)
      | graft _ _ _ _ _ _ _ _ _ _ => exact False.elim hm
      | rebase _ _ _ _ => exact False.elim hm
      | hadamard _ _ => exact False.elim hm
      | hadamardSplit _ _ _ _ => exact False.elim hm
      | peel _ _ _ _ _ => exact False.elim hm
      | cnotSwap _ _ => exact False.elim hm
      | split _ _ _ _ _ _ => exact False.elim hm
      | relabel _ _ => exact False.elim hm
      | decouple => exact False.elim hm
  | seq h1 _ ih1 ih2 =>
      intro hm hwfy x hwfx hxy
      obtain ⟨m1', cs1', u', hm1', ht1', hsu, hcs1⟩ := ih1 hm.1 hwfy x hwfx hxy
      have hwfu : EncodingWellFormed _ := wf_of_eval_all h1.eval hwfy
      have hwfu' : EncodingWellFormed u' := wf_of_eval_all ht1'.eval hwfx
      obtain ⟨m2', cs2', t', hm2', ht2', hst, hcs2⟩ := ih2 hm.2 hwfu u' hwfu' hsu
      refine ⟨.seq m1' m2', cs1' ++ cs2', t', ⟨hm1', hm2'⟩, Trace.seq ht1' ht2', hst, ?_⟩
      intro z' hz'
      rcases List.mem_append.mp hz' with hz' | hz'
      · obtain ⟨z, hz, hsz⟩ := hcs1 z' hz'
        exact ⟨z, List.mem_append_left _ hz, hsz⟩
      · obtain ⟨z, hz, hsz⟩ := hcs2 z' hz'
        exact ⟨z, List.mem_append_right _ hz, hsz⟩

/-- Descending is a property of the namespace and the displayed rows. -/
theorem descends_sameRows {F F1 : CodeState → Prop} (hinv : RowInvariant F)
    (hinv1 : RowInvariant F1) {x y : CodeState} (hwfx : EncodingWellFormed x)
    (hwfy : EncodingWellFormed y) (hxy : SameRows x y) (hy : Descends F F1 y) :
    Descends F F1 x := by
  obtain ⟨hFy, m, cs, t, hm, ht, hF1t, hcs⟩ := hy
  obtain ⟨m', cs', t', hm', ht', hst, hcs'⟩ := mirror_delete ht hm hwfy x hwfx hxy
  have hwft : EncodingWellFormed t := wf_of_eval_all ht.eval hwfy
  have hwft' : EncodingWellFormed t' := wf_of_eval_all ht'.eval hwfx
  refine ⟨hinv y x hwfy hwfx hxy.symm hFy, m', cs', t', hm', ht',
    hinv1 t t' hwft hwft' hst.symm hF1t, ?_⟩
  intro z' hz'
  obtain ⟨z, hz, hsz⟩ := hcs' z' hz'
  exact hinv z z' (trace_wf ht hwfy z hz) (trace_wf ht' hwfx z' hz') hsz.symm (hcs z hz)

/-! ### Adding the deleted rows back -/

/-- The deletions of a deletion-only trace from `c` to `d`, undone in
    reverse order from any well-formed state `s` with the namespace and
    displayed rows of `d`: each re-added row satisfies the premises of
    `C-ADD-CHECK`, the result has the namespace and displayed rows of `c`, it
    mints one identifier per deleted row, and every state passed through has
    the namespace and displayed rows of `c` or of a state of the trace. -/
theorem readd {m : Command} {c d : CodeState} {cs : List CodeState}
    (h : Trace m c cs d) : Uses true false false false m → EncodingWellFormed c →
    ∀ s, EncodingWellFormed s → SameRows s d →
      s.used.length + c.rows.length ≤ totalIdentifiers + d.rows.length →
      ∃ m' cs' s', Uses false true false false m' ∧ Trace m' s cs' s' ∧
        EncodingWellFormed s' ∧ SameRows s' c ∧
        s'.used.length + d.rows.length = s.used.length + c.rows.length ∧
        ∀ x ∈ cs', ∃ y, (y = c ∨ y ∈ cs) ∧ SameRows x y := by
  induction h with
  | @step m c d hmseq hstep =>
      intro hm hwfc s hwfs hsd hcap
      cases hstep with
      | skip _ =>
          exact ⟨.skip, [s], s, trivial, Trace.step rfl (Eval.skip s), hwfs, hsd, rfl,
            fun x hx => ⟨c, Or.inl rfl, by rw [List.mem_singleton.mp hx]; exact hsd⟩⟩
      | @delete r _ _ hdisp _ heq =>
          subst heq
          obtain ⟨row, hrow, hid⟩ := hdisp
          subst hid
          have hids := hwfc.2.1
          have hlen := length_filter_id_ne c.rows row hids hrow
          have hdl : (deleteState c row.id).rows.length + 1 = c.rows.length := hlen
          -- every row of `s` has the display of a row of `c` other than `row`
          have hcorr : ∀ z ∈ s.rows, ∃ p ∈ c.rows, p.id ≠ row.id ∧ display p = display z := by
            intro z hz
            have hd : display z ∈ (deleteState c row.id).rows.map display :=
              (hsd.2 _).mp (List.mem_map.mpr ⟨z, hz, rfl⟩)
            obtain ⟨p, hp, hpd⟩ := List.mem_map.mp hd
            have hp' := List.mem_filter.mp hp
            exact ⟨p, hp'.1, of_decide_eq_true hp'.2, hpd⟩
          have hsupr : supportSubset row.support s.Q := fun q hq =>
            (hsd.1 q).mpr (supports_subset_of_wf hwfc row hrow q hq)
          have hndOf : ∀ p ∈ c.rows, p.support.Nodup :=
            fun p hp => of_decide_eq_true (List.all_eq_true.mp hwfc.2.2.2.2.1 p hp)
          have hsr : row.support.Pairwise (· ≤ ·) :=
            of_decide_eq_true (List.all_eq_true.mp hwfc.2.2.2.2.2.1 row hrow)
          have hcomm : ∀ z ∈ s.rows, z.sector = oppositeSector row.sector →
              supportIntersectionSize row.support z.support % 2 = 0 := by
            intro z hz hsec
            obtain ⟨p, hp, _, hpd⟩ := hcorr z hz
            have hps : p.sector = z.sector := congrArg Prod.fst hpd
            have hpsup : p.support = z.support := congrArg Prod.snd hpd
            rw [← hpsup]
            cases hrs : row.sector with
            | X =>
                have hpz : p.sector = Sector.Z := by rw [hps, hsec, hrs]; rfl
                exact hwfc.2.2.2.2.2.2.1 row p hrow hp hrs hpz
            | Z =>
                have hpx : p.sector = Sector.X := by rw [hps, hsec, hrs]; rfl
                rw [supportIntersectionSize_comm row.support p.support (hndOf row hrow)
                  (hndOf p hp)]
                exact hwfc.2.2.2.2.2.2.1 p row hp hrow hpx hrs
          have hspan : ¬ inSpanRows s.Q (sectorRows s row.sector)
              (rowVector s.Q ⟨canonicalMint s.used, row.sector, row.support⟩) := by
            intro hin
            have h1 : inSpanRows s.Q
                (c.rows.filter (fun r' => r'.sector = row.sector ∧ r'.id ≠ row.id))
                (rowVector s.Q row) := by
              refine inSpanRows_mono_support s.Q (fun z hz => ?_) _ hin
              have hz' := List.mem_filter.mp
                (show z ∈ s.rows.filter (fun r => r.sector = row.sector) from hz)
              obtain ⟨p, hp, hpid, hpd⟩ := hcorr z hz'.1
              have hzs : z.sector = row.sector := of_decide_eq_true hz'.2
              have hps : p.sector = row.sector := (congrArg Prod.fst hpd).trans hzs
              exact ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true ⟨hps, hpid⟩⟩,
                congrArg Prod.snd hpd⟩
            have h2 : inSpanRows c.Q
                (c.rows.filter (fun r' => r'.sector = row.sector ∧ r'.id ≠ row.id))
                (rowVector c.Q row) :=
              inSpanRows_transfer (fun q hq => (hsd.1 q).mpr hq) rfl rfl h1
            exact (independentGenerator_iff c hids row hrow).mp
              (hwfc.2.2.2.2.2.2.2 row hrow) h2
          have hmint : canonicalMint s.used < totalIdentifiers := by
            have := canonicalMint_le_length s.used
            omega
          have hev : Eval (.addStab row.sector row.support) s
              (addState s row.sector row.support) :=
            Eval.add hsupr (hndOf row hrow) hsr hcomm hspan rfl hmint
          have hwfs' : EncodingWellFormed (addState s row.sector row.support) :=
            wf_addState s row.sector row.support hwfs hsupr (hndOf row hrow) hsr hcomm hspan
          have hrd : display row ∈ c.rows.map display := List.mem_map.mpr ⟨row, hrow, rfl⟩
          have hsame : SameRows (addState s row.sector row.support) c := by
            refine ⟨fun q => hsd.1 q, fun d => ?_⟩
            show d ∈ (s.rows ++ [Row.mk (canonicalMint s.used) row.sector row.support]).map display ↔ _
            rw [List.map_append, List.mem_append, hsd.2 d, mem_display_delete_iff hwfc hrow d]
            constructor
            · rintro (⟨hd, _⟩ | hd)
              · exact hd
              · rw [List.map_cons, List.map_nil, List.mem_singleton] at hd
                rw [hd]
                exact hrd
            · intro hd
              match decEq d (display row) with
              | isTrue heq =>
                  refine Or.inr ?_
                  rw [List.map_cons, List.map_nil, List.mem_singleton, heq]
                  rfl
              | isFalse hne => exact Or.inl ⟨hd, hne⟩
          have husedEq : (addState s row.sector row.support).used.length +
              (deleteState c row.id).rows.length = s.used.length + c.rows.length := by
            show (s.used ++ [canonicalMint s.used]).length + _ = _
            rw [List.length_append, List.length_singleton]
            omega
          exact ⟨.addStab row.sector row.support, [addState s row.sector row.support],
            addState s row.sector row.support, rfl, Trace.step rfl hev, hwfs', hsame, husedEq,
            fun x hx => ⟨c, Or.inl rfl, by rw [List.mem_singleton.mp hx]; exact hsame⟩⟩
      | seq _ _ => cases hmseq
      | add _ _ _ _ _ _ _ => exact Bool.noConfusion (hm : false = true)
      | puncture _ _ => exact Bool.noConfusion (hm : false = true)
      | extend _ _ _ => exact Bool.noConfusion (hm.1 : false = true)
      | graft _ _ _ _ _ _ _ _ _ _ => exact False.elim hm
      | rebase _ _ _ _ => exact False.elim hm
      | hadamard _ _ => exact False.elim hm
      | hadamardSplit _ _ _ _ => exact False.elim hm
      | peel _ _ _ _ _ => exact False.elim hm
      | cnotSwap _ _ => exact False.elim hm
      | split _ _ _ _ _ _ => exact False.elim hm
      | relabel _ _ => exact False.elim hm
      | decouple => exact False.elim hm
  | @seq m1 m2 c u d cs1 ds h1 h2 ih1 ih2 =>
      intro hm hwfc s hwfs hsd hcap
      have hwfu : EncodingWellFormed u := wf_of_eval_all h1.eval hwfc
      have hul : u.rows.length ≤ c.rows.length := (eval_delete_phase h1.eval hm.1).2.length_le
      obtain ⟨m2', cs2', s2, hm2', ht2', hwfs2, hs2u, hused2, hcs2⟩ :=
        ih2 hm.2 hwfu s hwfs hsd (by omega)
      obtain ⟨m1', cs1', s1, hm1', ht1', hwfs1, hs1c, hused1, hcs1⟩ :=
        ih1 hm.1 hwfc s2 hwfs2 hs2u (by omega)
      refine ⟨.seq m2' m1', cs2' ++ cs1', s1, ⟨hm2', hm1'⟩, Trace.seq ht2' ht1', hwfs1, hs1c,
        by omega, ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, hxy⟩ := hcs2 x hx
        refine ⟨y, Or.inr ?_, hxy⟩
        rcases hy with hy | hy
        · rw [hy]
          exact List.mem_append_left _ (trace_last_mem h1)
        · exact List.mem_append_right _ hy
      · obtain ⟨y, hy, hxy⟩ := hcs1 x hx
        refine ⟨y, ?_, hxy⟩
        rcases hy with hy | hy
        · exact Or.inl hy
        · exact Or.inr (List.mem_append_left _ hy)

/-! ### Lemma 5 -/

/-- §4.80, Lemma 5, first sentence. Two descending states with
    `|used(c1)| + ρ(c2) ≤ N` are joined by an elementary command whose
    evaluation ends at a well-formed state with the namespace and displayed
    rows of `c2` and passes, after each atomic command, only through
    descending states: the descent of `c1`, the path of `F1` to a state with
    the namespace and displayed rows of the end of the descent of `c2`, and
    the rows that descent deletes, added back in reverse order. -/
theorem descent_transition_inside (F F1 : CodeState → Prop)
    (hinv : RowInvariant F) (hinv1 : RowInvariant F1) (hsub : ∀ x, F1 x → F x)
    (hF1 : TransitionInside F1) (c1 c2 : CodeState)
    (hwf1 : EncodingWellFormed c1) (hwf2 : EncodingWellFormed c2)
    (hd1 : Descends F F1 c1) (hd2 : Descends F F1 c2)
    (hcap : c1.used.length + c2.rows.length ≤ totalIdentifiers) :
    ∃ m cs t, Elementary m ∧ Trace m c1 cs t ∧ EncodingWellFormed t ∧ SameRows t c2 ∧
      ∀ x ∈ cs, Descends F F1 x := by
  obtain ⟨_, m1, cs1, e1, hm1, ht1, hF1e1, hcs1⟩ := hd1
  obtain ⟨hFc2, m2, cs2, e2, hm2, ht2, hF1e2, hcs2⟩ := hd2
  have hwfe1 : EncodingWellFormed e1 := wf_of_eval_all ht1.eval hwf1
  have hwfe2 : EncodingWellFormed e2 := wf_of_eval_all ht2.eval hwf2
  have hused1 : e1.used = c1.used := eval_delete_used ht1.eval hm1
  have hrows2 : e2.rows.length ≤ c2.rows.length := (eval_delete_phase ht2.eval hm2).2.length_le
  obtain ⟨m3, cs3, T, hel3, ht3, hwfT, hTe2, hTused, hcs3⟩ :=
    hF1 e1 e2 hF1e1 hF1e2 hwfe1 hwfe2 (by rw [hused1]; omega)
  rw [hused1] at hTused
  obtain ⟨m4, cs4, t, hm4, ht4, hwft, htc2, _, hcs4⟩ :=
    readd ht2 hm2 hwf2 T hwfT hTe2 (by omega)
  refine ⟨.seq m1 (.seq m3 m4), cs1 ++ (cs3 ++ cs4), t,
    ⟨uses_elementary m1 hm1, hel3, uses_elementary m4 hm4⟩,
    Trace.seq ht1 (Trace.seq ht3 ht4), hwft, htc2, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact descends_of_mem hm1 ht1 hF1e1 hcs1 x hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact descends_of_F1 hsub (hcs3 x hx)
    · obtain ⟨y, hy, hxy⟩ := hcs4 x hx
      have hwfx : EncodingWellFormed x := trace_wf ht4 hwfT x hx
      rcases hy with hy | hy
      · rw [hy] at hxy
        exact descends_sameRows hinv hinv1 hwfx hwf2 hxy
          ⟨hFc2, m2, cs2, e2, hm2, ht2, hF1e2, hcs2⟩
      · exact descends_sameRows hinv hinv1 hwfx (trace_wf ht2 hwf2 y hy) hxy
          (descends_of_mem hm2 ht2 hF1e2 hcs2 y hy)

/-- §4.80, Lemma 5, second sentence. If every well-formed member of `F`
    descends, then `F` is transition complete for the elementary fragment
    under the H-4 capacity bound: any two well-formed members are joined by
    an elementary command whose evaluation passes, after each atomic
    command, only through members, and ends at a well-formed state with the
    namespace and displayed rows of the target. -/
theorem transition_inside_of_all_descend (F F1 : CodeState → Prop)
    (hinv : RowInvariant F) (hinv1 : RowInvariant F1) (hsub : ∀ x, F1 x → F x)
    (hF1 : TransitionInside F1)
    (hall : ∀ c, EncodingWellFormed c → F c → Descends F F1 c) (c1 c2 : CodeState)
    (hwf1 : EncodingWellFormed c1) (hwf2 : EncodingWellFormed c2) (h1 : F c1) (h2 : F c2)
    (hcap : c1.used.length + c2.rows.length ≤ totalIdentifiers) :
    ∃ m cs t, Elementary m ∧ Trace m c1 cs t ∧ EncodingWellFormed t ∧ SameRows t c2 ∧
      ∀ x ∈ cs, F x := by
  obtain ⟨m, cs, t, hm, ht, hwft, hsame, hcs⟩ :=
    descent_transition_inside F F1 hinv hinv1 hsub hF1 c1 c2 hwf1 hwf2
      (hall c1 hwf1 h1) (hall c2 hwf2 h2) hcap
  exact ⟨m, cs, t, hm, ht, hwft, hsame, fun x hx => (hcs x hx).1⟩

/-! ### Descent from a one-step deletion property (§4.97, Lemma 6) -/

/-- Every well-formed member of `F` with at most `n` displayed rows descends,
    when every well-formed member is in `F1` or has a displayed row whose
    deletion leaves a member of `F`. Induction on the number of rows: a
    deletion removes exactly one. -/
theorem descends_of_delete_step_le (F F1 : CodeState → Prop)
    (hstep : ∀ c, EncodingWellFormed c → F c →
      F1 c ∨ ∃ r ∈ c.rows, F (deleteState c r.id)) :
    ∀ n c, c.rows.length ≤ n → EncodingWellFormed c → F c → Descends F F1 c := by
  intro n
  induction n with
  | zero =>
      intro c hlen hwf hF
      rcases hstep c hwf hF with h1 | ⟨r, hr, _⟩
      · exact ⟨hF, .skip, [c], c, trivial, Trace.step rfl (Eval.skip c), h1, fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact hF⟩
      · have : c.rows.length = 0 := Nat.le_zero.mp hlen
        rw [List.length_eq_zero_iff] at this
        rw [this] at hr
        exact nomatch hr
  | succ n ih =>
      intro c hlen hwf hF
      rcases hstep c hwf hF with h1 | ⟨r, hr, hFd⟩
      · exact ⟨hF, .skip, [c], c, trivial, Trace.step rfl (Eval.skip c), h1, fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact hF⟩
      · have hdisp : DisplayedGenerator r.id c := ⟨r, hr, rfl⟩
        have hev : Eval (Command.delete r.id) c (deleteState c r.id) :=
          Eval.delete hdisp (independentGenerator_of_wf hwf hdisp) rfl
        have hwfd : EncodingWellFormed (deleteState c r.id) := wf_of_eval_all hev hwf
        have hlend : (deleteState c r.id).rows.length + 1 = c.rows.length :=
          length_filter_id_ne c.rows r hwf.2.1 hr
        obtain ⟨_, m, cs, t, hm, ht, hF1t, hcs⟩ :=
          ih (deleteState c r.id) (by omega) hwfd hFd
        refine ⟨hF, .seq (.delete r.id) m, [deleteState c r.id] ++ cs, t,
          ⟨rfl, hm⟩, Trace.seq (Trace.step rfl hev) ht, hF1t, ?_⟩
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · rw [List.mem_singleton.mp hz]
          exact hFd
        · exact hcs z hz

/-- §4.97, Lemma 6, first half: under the one-step deletion property, every
    well-formed member descends. -/
theorem descends_of_delete_step (F F1 : CodeState → Prop)
    (hstep : ∀ c, EncodingWellFormed c → F c →
      F1 c ∨ ∃ r ∈ c.rows, F (deleteState c r.id))
    (c : CodeState) (hwf : EncodingWellFormed c) (hF : F c) : Descends F F1 c :=
  descends_of_delete_step_le F F1 hstep c.rows.length c (Nat.le_refl _) hwf hF

/-- §4.97, Lemma 6, second half: under the one-step deletion property, and the
    hypotheses of `transition_inside_of_all_descend`, the family is
    transition complete for the elementary fragment under the H-4 capacity
    bound. -/
theorem transition_inside_of_delete_step (F F1 : CodeState → Prop)
    (hinv : RowInvariant F) (hinv1 : RowInvariant F1) (hsub : ∀ x, F1 x → F x)
    (hF1 : TransitionInside F1)
    (hstep : ∀ c, EncodingWellFormed c → F c →
      F1 c ∨ ∃ r ∈ c.rows, F (deleteState c r.id))
    (c1 c2 : CodeState)
    (hwf1 : EncodingWellFormed c1) (hwf2 : EncodingWellFormed c2) (h1 : F c1) (h2 : F c2)
    (hcap : c1.used.length + c2.rows.length ≤ totalIdentifiers) :
    ∃ m cs t, Elementary m ∧ Trace m c1 cs t ∧ EncodingWellFormed t ∧ SameRows t c2 ∧
      ∀ x ∈ cs, F x :=
  transition_inside_of_all_descend F F1 hinv hinv1 hsub hF1
    (descends_of_delete_step F F1 hstep) c1 c2 hwf1 hwf2 h1 h2 hcap

end CodeCalculus
