import CodeCalculus.KernelEquivCore

namespace CodeCalculus

/-!
# Theorem 8, Reduction 1: at most one kept row

`spec/OPERATIONAL_SEMANTICS.md` §4.73 (Theorem 8) and §4.78.

Let `L` hold the deleted literals of both atom lists. A row of the input whose
identifier is not in `L` is *kept*: no atom deletes it. Write the input as
`withBG K c`, the kept rows `K` in front of a state `c` whose rows all have
identifiers in `L`. Along a run the kept rows stay in front and unchanged
(`kRes_withBG`); they are read only by the commutation and span premises of the
additions.

* **Domination.** Replacing `K` by rows `K'` that each lie in the span of the
  kept rows of their sector keeps every admitted run admitted
  (`kRunOK_dom`): the span premise only shrinks, and the commutation premise
  is linear in the row.
* **Reduction 1** (`reduction1`). A disagreement on a well-formed input
  survives on a well-formed input with the same namespace, the same `used`, the
  same non-kept rows, and at most one kept row. When both runs are admitted,
  or one fails on a deletion, a support premise, or capacity, no kept row is
  needed; when one fails on commutation against a kept row, that row is kept;
  when one fails on the span premise, the kept part of the combination is
  merged into one row with an identifier of a kept row. The merged row is
  independent of the other rows because the kept and non-kept rows of the
  input are jointly independent (`inSpanF_disjoint`).
-/

/-! ## Inputs with kept rows in front -/

/-- The state `c` with the rows `K` in front. -/
def withBG (K : List Row) (c : CodeState) : CodeState :=
  { Q := c.Q, rows := K ++ c.rows, used := c.used }

theorem filter_eq_self_of_all' {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true) → l.filter p = l
  | [], _ => rfl
  | x :: xs, h => by
      rw [List.filter_cons_of_pos (h x List.mem_cons_self),
        filter_eq_self_of_all' (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem deleteState_withBG {K : List Row} {c : CodeState} {r : Nat}
    (hK : ∀ ρ ∈ K, ρ.id ≠ r) : deleteState (withBG K c) r = withBG K (deleteState c r) := by
  show ({ Q := c.Q, rows := (K ++ c.rows).filter (fun row => row.id ≠ r), used := c.used } :
    CodeState) = { Q := c.Q, rows := K ++ c.rows.filter (fun row => row.id ≠ r), used := c.used }
  rw [List.filter_append, filter_eq_self_of_all' (fun ρ hρ => decide_eq_true (hK ρ hρ))]

theorem addState_withBG (K : List Row) (c : CodeState) (σ : Sector) (S : List Nat) :
    addState (withBG K c) σ S = withBG K (addState c σ S) := by
  simp only [addState, withBG, List.append_assoc]

theorem kLits_append : ∀ (l l' : List KAtom), kLits (l ++ l') = kLits l ++ kLits l'
  | [], _ => rfl
  | KAtom.del r :: l, l' => by
      show r :: kLits (l ++ l') = r :: (kLits l ++ kLits l')
      rw [kLits_append l l']
  | KAtom.add _ _ :: l, l' => kLits_append l l'

theorem kRes_withBG {K : List Row} : ∀ (l : List KAtom) (c : CodeState),
    (∀ ρ ∈ K, ρ.id ∉ kLits l) → kRes (withBG K c) l = withBG K (kRes c l)
  | [], _, _ => rfl
  | KAtom.del r :: l, c, hK => by
      show kRes (deleteState (withBG K c) r) l = withBG K (kRes (deleteState c r) l)
      rw [deleteState_withBG (fun ρ hρ he => hK ρ hρ (he ▸ List.mem_cons_self))]
      exact kRes_withBG l _ (fun ρ hρ hm => hK ρ hρ (List.mem_cons_of_mem _ hm))
  | KAtom.add σ S :: l, c, hK => by
      show kRes (addState (withBG K c) σ S) l = withBG K (kRes (addState c σ S) l)
      rw [addState_withBG]
      exact kRes_withBG l _ hK

theorem displayed_withBG_iff {K : List Row} {c : CodeState} {r : Nat}
    (hK : ∀ ρ ∈ K, ρ.id ≠ r) : DisplayedGenerator r (withBG K c) ↔ DisplayedGenerator r c := by
  constructor
  · rintro ⟨row, hrow, hid⟩
    rcases List.mem_append.mp hrow with h | h
    · exact absurd hid (hK row h)
    · exact ⟨row, h, hid⟩
  · rintro ⟨row, hrow, hid⟩
    exact ⟨row, List.mem_append_right K hrow, hid⟩

/-! ## Domination -/

/-- Every row of `K'` lies, on `Q`, in the span of the rows of `K` of its
    sector. -/
def Dominated (Q : List Nat) (K K' : List Row) : Prop :=
  ∀ ρ' ∈ K', InSpanF Q (K.filter (fun x => x.sector = ρ'.sector)) (rowF ρ')

theorem dominated_of_subset {Q : List Nat} {K K' : List Row} (h : ∀ ρ ∈ K', ρ ∈ K) :
    Dominated Q K K' := fun ρ' hρ' =>
  inSpanF_of_mem Q (List.mem_filter.mpr ⟨h ρ' hρ', decide_eq_true rfl⟩)

theorem sectorRows_withBG (K : List Row) (c : CodeState) (σ : Sector) :
    sectorRows (withBG K c) σ = K.filter (fun r => r.sector = σ) ++ sectorRows c σ :=
  by unfold sectorRows withBG; exact List.filter_append K c.rows

theorem addPremises_dom {K K' : List Row} {c : CodeState} {σ : Sector} {S : List Nat}
    (hdom : Dominated c.Q K K') (h : AddPremises (withBG K c) σ S) :
    AddPremises (withBG K' c) σ S := by
  obtain ⟨hsub, hnd, hsrt, hcomm, hspan, hcap⟩ := h
  refine ⟨hsub, hnd, hsrt, fun row hrow hsec => ?_, fun hin => hspan ?_, hcap⟩
  · rcases List.mem_append.mp hrow with h' | h'
    · obtain ⟨d, hd⟩ := hdom row h'
      rw [supportIntersectionSize_eq_cnt]
      show cnt S (rowF row) % 2 = 0
      rw [cnt_congr (fun q hq => (hd q (hsub q hq)).symm)]
      refine cnt_combo_even S _ d (fun k hk => ?_)
      obtain ⟨hkK, hks⟩ := List.mem_filter.mp hk
      have := hcomm k (List.mem_append_left _ hkK)
        (by rw [of_decide_eq_true hks]; exact hsec)
      rw [supportIntersectionSize_eq_cnt] at this
      exact this
    · exact hcomm row (List.mem_append_right K h') hsec
  · rw [inSpanRows_iff_inSpanF] at hin ⊢
    refine inSpanF_trans (fun ρ hρ => ?_) _ hin
    rw [sectorRows_withBG] at hρ ⊢
    rcases List.mem_append.mp hρ with h' | h'
    · obtain ⟨hρK, hρs⟩ := List.mem_filter.mp h'
      have hsecρ : ρ.sector = σ := of_decide_eq_true hρs
      refine inSpanF_mono (fun x hx => List.mem_append_left _ ?_) (hdom ρ hρK)
      obtain ⟨hxK, hxs⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨hxK, decide_eq_true
        ((of_decide_eq_true hxs).trans hsecρ)⟩
    · exact inSpanF_of_mem _ (List.mem_append_right _ h')

/-- Admitted runs survive replacing the kept rows by dominated ones. -/
theorem kRunOK_dom {K K' : List Row} {Q : List Nat} (hdom : Dominated Q K K') :
    ∀ (l : List KAtom) (c : CodeState), c.Q = Q →
      (∀ ρ ∈ K, ρ.id ∉ kLits l) → (∀ ρ ∈ K', ρ.id ∉ kLits l) →
      KRunOK (withBG K c) l → KRunOK (withBG K' c) l
  | [], _, _, _, _, _ => trivial
  | KAtom.del r :: l, c, hQ, hK, hK', ⟨hd, hrest⟩ => by
      have hKr : ∀ ρ ∈ K, ρ.id ≠ r := fun ρ hρ he => hK ρ hρ (he ▸ List.mem_cons_self)
      have hK'r : ∀ ρ ∈ K', ρ.id ≠ r := fun ρ hρ he => hK' ρ hρ (he ▸ List.mem_cons_self)
      refine ⟨(displayed_withBG_iff hK'r).mpr ((displayed_withBG_iff hKr).mp hd), ?_⟩
      rw [deleteState_withBG hK'r]
      rw [deleteState_withBG hKr] at hrest
      exact kRunOK_dom hdom l _ hQ (fun ρ hρ hm => hK ρ hρ (List.mem_cons_of_mem _ hm))
        (fun ρ hρ hm => hK' ρ hρ (List.mem_cons_of_mem _ hm)) hrest
  | KAtom.add σ S :: l, c, hQ, hK, hK', ⟨hp, hrest⟩ => by
      refine ⟨addPremises_dom (hQ ▸ hdom) hp, ?_⟩
      rw [addState_withBG]
      rw [addState_withBG] at hrest
      exact kRunOK_dom hdom l _ hQ hK hK' hrest

/-! ## Well-formedness of a sub-presentation -/

/-- A state whose rows are rows of a well-formed state, with the same
    namespace and `used`, and distinct identifiers, is well-formed. -/
theorem wf_of_rows_mem {s v : CodeState} (hs : EncodingWellFormed s) (hQ : v.Q = s.Q)
    (hU : v.used = s.used) (hmem : ∀ ρ ∈ v.rows, ρ ∈ s.rows) (hnd : (v.rows.map Row.id).Nodup) :
    EncodingWellFormed v := by
  obtain ⟨hQn, _, hids, hsupp, hsnd, hsrt, hI1, _⟩ := hs
  refine ⟨hQ ▸ hQn, hnd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.all_eq_true.mpr (fun x hx => ?_)
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
    rw [hU]
    exact List.all_eq_true.mp hids ρ.id (List.mem_map.mpr ⟨ρ, hmem ρ hρ, rfl⟩)
  · refine List.all_eq_true.mpr (fun ρ hρ => ?_)
    rw [hQ]
    exact List.all_eq_true.mp hsupp ρ (hmem ρ hρ)
  · exact List.all_eq_true.mpr (fun ρ hρ => List.all_eq_true.mp hsnd ρ (hmem ρ hρ))
  · exact List.all_eq_true.mpr (fun ρ hρ => List.all_eq_true.mp hsrt ρ (hmem ρ hρ))
  · exact fun rX rZ hX hZ => hI1 rX rZ (hmem rX hX) (hmem rZ hZ)
  · refine i2_of_inSpanF hnd (fun ρ hρ R hR hspan => ?_)
    have hP := indepF_of_wf ⟨hQn, ‹_›, hids, hsupp, hsnd, hsrt, hI1, ‹_›⟩ ρ.sector
    refine hP ρ (List.mem_filter.mpr ⟨hmem ρ hρ, decide_eq_true rfl⟩) R
      (fun x hx => ?_) (by rw [← hQ]; exact hspan)
    obtain ⟨hxv, hxs, hxid⟩ := hR x hx
    exact ⟨List.mem_filter.mpr ⟨hmem x hxv, decide_eq_true hxs⟩, hxid⟩

/-! ## Witnesses -/

theorem exists_not_of_not_forall {α : Type} {P : α → Prop} [DecidablePred P] :
    ∀ {l : List α}, ¬ (∀ x ∈ l, P x) → ∃ x ∈ l, ¬ P x
  | [], h => absurd (fun _ hx => nomatch hx) h
  | x :: xs, h => by
      by_cases hx : P x
      · obtain ⟨y, hy, hny⟩ := exists_not_of_not_forall (l := xs)
          (fun hall => h (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hx
            · exact hall z hz))
        exact ⟨y, List.mem_cons_of_mem _ hy, hny⟩
      · exact ⟨x, List.mem_cons_self, hx⟩

theorem nodup_single (x : Nat) : [x].Nodup :=
  List.nodup_cons.mpr ⟨(fun h => nomatch h), List.nodup_nil⟩

theorem true_ne_false' : true ≠ false := fun h => Bool.noConfusion h

/-! ## Commutation is symmetric -/

theorem comm_symm {a b : List Nat} (ha : a.Nodup) (hb : b.Nodup)
    (h : supportIntersectionSize a b % 2 = 0) : supportIntersectionSize b a % 2 = 0 := by
  rw [supportIntersectionSize_comm b a hb ha]
  exact h

/-! ## The merged row -/

/-- The row with identifier `i`, sector `σ`, and support the qubits of `Q`
    where `g` holds, listed in increasing order. -/
def mergedRow (Q : List Nat) (i : Nat) (σ : Sector) (g : Nat → Bool) : Row :=
  ⟨i, σ, (List.range (bound Q)).filter (fun q => Q.contains q && g q)⟩

theorem mem_mergedRow_support {Q : List Nat} {i : Nat} {σ : Sector} {g : Nat → Bool} {q : Nat} :
    q ∈ (mergedRow Q i σ g).support ↔ q ∈ Q ∧ g q = true := by
  show q ∈ (List.range (bound Q)).filter _ ↔ _
  rw [List.mem_filter, List.mem_range, Bool.and_eq_true, List.contains_iff_mem]
  exact ⟨fun h => h.2, fun h => ⟨mem_lt_bound Q q h.1, h⟩⟩

theorem rowF_mergedRow {Q : List Nat} {i : Nat} {σ : Sector} {g : Nat → Bool} :
    ∀ q ∈ Q, rowF (mergedRow Q i σ g) q = g q := by
  intro q hq
  show (mergedRow Q i σ g).support.contains q = g q
  cases hg : g q with
  | true => exact List.contains_iff_mem.mpr (mem_mergedRow_support.mpr ⟨hq, hg⟩)
  | false =>
    cases hc : (mergedRow Q i σ g).support.contains q with
    | false => rfl
    | true =>
      have := (mem_mergedRow_support.mp (List.contains_iff_mem.mp hc)).2
      rw [hg] at this
      exact absurd this Bool.false_ne_true

theorem mergedRow_nodup (Q : List Nat) (i : Nat) (σ : Sector) (g : Nat → Bool) :
    (mergedRow Q i σ g).support.Nodup :=
  (nodup_range_cf _).sublist List.filter_sublist

theorem mergedRow_sorted (Q : List Nat) (i : Nat) (σ : Sector) (g : Nat → Bool) :
    (mergedRow Q i σ g).support.Pairwise (· ≤ ·) :=
  ((pairwise_lt_range_cf _).sublist List.filter_sublist).imp Nat.le_of_lt

/-! ## Reduction 1 -/

section Reduction1

variable {L : List Nat}

/-- The kept rows of a state, and the others. -/
def keptRows (L : List Nat) (s : CodeState) : List Row :=
  s.rows.filter (fun ρ => !L.contains ρ.id)

def litRows (L : List Nat) (s : CodeState) : List Row :=
  s.rows.filter (fun ρ => L.contains ρ.id)

/-- The input split as kept rows in front of the others. -/
def splitState (L : List Nat) (s : CodeState) : CodeState :=
  { Q := s.Q, rows := litRows L s, used := s.used }

theorem withBG_split_equiv (L : List Nat) (s : CodeState) :
    s ≡ withBG (keptRows L s) (splitState L s) := by
  refine codeStateEquiv_of_mem (fun _ => Iff.rfl) (fun x => ?_) (fun _ => Iff.rfl)
  show x ∈ s.rows ↔ x ∈ keptRows L s ++ litRows L s
  unfold keptRows litRows
  rw [List.mem_append, List.mem_filter, List.mem_filter]
  constructor
  · intro h
    cases hc : L.contains x.id with
    | true => exact Or.inr ⟨h, rfl⟩
    | false => exact Or.inl ⟨h, rfl⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h

theorem nodup_map_filter_id {rows : List Row} (h : (rows.map Row.id).Nodup) (p : Row → Bool) :
    ((rows.filter p).map Row.id).Nodup :=
  h.sublist (List.filter_sublist.map Row.id)

theorem nodup_append_of {l1 l2 : List Nat} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hd : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons a l ih =>
    have h1' := List.nodup_cons.mp h1
    refine List.nodup_cons.mpr ⟨fun ha => ?_, ih h1'.2 (fun x hx => hd x (List.mem_cons_of_mem _ hx))⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact h1'.1 ha
    · exact hd a List.mem_cons_self ha

theorem wf_withBG_split {s : CodeState} (hs : EncodingWellFormed s) (L : List Nat) :
    EncodingWellFormed (withBG (keptRows L s) (splitState L s)) := by
  refine wf_of_rows_mem hs rfl rfl (fun ρ hρ => ?_) ?_
  · rcases List.mem_append.mp hρ with h | h
    · exact (List.mem_filter.mp h).1
    · exact (List.mem_filter.mp h).1
  · show ((keptRows L s ++ litRows L s).map Row.id).Nodup
    rw [List.map_append]
    refine nodup_append_of (nodup_map_filter_id hs.2.1 _) (nodup_map_filter_id hs.2.1 _)
      (fun x hx hx' => ?_)
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ρ', hρ', he⟩ := List.mem_map.mp hx'
    have h1 := (List.mem_filter.mp hρ).2
    have h2 := (List.mem_filter.mp hρ').2
    rw [he] at h2
    rw [h2] at h1
    exact absurd h1 Bool.false_ne_true

/-- The failing half of Reduction 1: if `l₁` is admitted on `withBG K c` and `l₂`
    is not, the same holds with at most one kept row. -/
theorem reduce_fail {l1 l2 : List KAtom} (hL1 : ∀ x ∈ kLits l1, x ∈ L)
    (hL2 : ∀ x ∈ kLits l2, x ∈ L) {K : List Row} {c : CodeState}
    (hK : ∀ ρ ∈ K, ρ.id ∉ L) (hD : ∀ ρ ∈ c.rows, ρ.id ∈ L)
    (hwf : EncodingWellFormed (withBG K c))
    (h1 : KRunOK (withBG K c) l1) (h2 : ¬ KRunOK (withBG K c) l2) :
    ∃ W : List Row, W.length ≤ 1 ∧ (∀ ρ ∈ W, ∃ k ∈ K, ρ.id = k.id) ∧
      EncodingWellFormed (withBG W c) ∧ KRunOK (withBG W c) l1 ∧
      ¬ KRunOK (withBG W c) l2 := by
  have hK1 : ∀ ρ ∈ K, ρ.id ∉ kLits l1 := fun ρ hρ hm => hK ρ hρ (hL1 _ hm)
  -- a state with kept rows `W` drawn from `K` or merged from them
  have wfsub : ∀ W : List Row, (∀ ρ ∈ W, ρ ∈ K) → W.length ≤ 1 →
      EncodingWellFormed (withBG W c) := by
    intro W hW hlen
    refine wf_of_rows_mem hwf rfl rfl (fun ρ hρ => ?_) ?_
    · rcases List.mem_append.mp hρ with h | h
      · exact List.mem_append_left _ (hW ρ h)
      · exact List.mem_append_right _ h
    · have hcn : (c.rows.map Row.id).Nodup := by
        have := hwf.2.1
        rw [show (withBG K c).rows = K ++ c.rows from rfl, List.map_append] at this
        exact this.sublist (List.sublist_append_right _ _)
      show ((W ++ c.rows).map Row.id).Nodup
      rw [List.map_append]
      refine nodup_append_of ?_ hcn (fun x hx hx' => ?_)
      · match W, hlen with
        | [], _ => exact List.nodup_nil
        | [_], _ => exact nodup_single _
        | _ :: _ :: _, h => exact absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
      · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
        obtain ⟨ρ', hρ', he⟩ := List.mem_map.mp hx'
        exact hK ρ (hW ρ hρ) (he ▸ hD ρ' hρ')
  obtain ⟨pre, a, post, rfl, hfail⟩ := kRunOK_first_failure l2 _ h2
  have hKpre : ∀ ρ ∈ K, ρ.id ∉ kLits pre := fun ρ hρ hm =>
    hK ρ hρ (hL2 _ (by rw [kLits_append]; exact List.mem_append_left _ hm))
  rw [kRes_withBG pre c hKpre] at hfail
  have hQc : (kRes c pre).Q = c.Q := kRes_Q pre c
  -- the conclusion from a choice of kept rows and a failure on it
  have finish : ∀ W : List Row, (∀ ρ ∈ W, ∃ k ∈ K, ρ.id = k.id) → W.length ≤ 1 →
      EncodingWellFormed (withBG W c) → Dominated c.Q K W →
      ¬ AtomOK (withBG W (kRes c pre)) a →
      ∃ W : List Row, W.length ≤ 1 ∧ (∀ ρ ∈ W, ∃ k ∈ K, ρ.id = k.id) ∧
        EncodingWellFormed (withBG W c) ∧ KRunOK (withBG W c) l1 ∧
        ¬ KRunOK (withBG W c) (pre ++ a :: post) := by
    intro W hWK hlen hwfW hdom hfW
    have hWL : ∀ ρ ∈ W, ρ.id ∉ L := fun ρ hρ => by
      obtain ⟨k, hk, he⟩ := hWK ρ hρ
      rw [he]
      exact hK k hk
    refine ⟨W, hlen, hWK, hwfW, kRunOK_dom hdom l1 c rfl hK1
      (fun ρ hρ hm => hWL ρ hρ (hL1 _ hm)) h1, not_kRunOK_of_atom ?_⟩
    rw [kRes_withBG pre c (fun ρ hρ hm => hWL ρ hρ
      (hL2 _ (by rw [kLits_append]; exact List.mem_append_left _ hm)))]
    exact hfW
  have hnil : Dominated c.Q K [] := fun _ h => nomatch h
  have hnilK : ∀ ρ ∈ ([] : List Row), ∃ k ∈ K, ρ.id = k.id := fun _ h => nomatch h
  cases a with
  | del r =>
    have hrL : r ∈ L := hL2 r (by
      rw [kLits_append]
      show r ∈ kLits pre ++ r :: kLits post
      exact List.mem_append_right _ List.mem_cons_self)
    refine finish [] hnilK (Nat.zero_le _) (wfsub [] (fun _ h => nomatch h) (Nat.zero_le _))
      hnil (fun hd => hfail ?_)
    exact (displayed_withBG_iff (fun ρ hρ he => hK ρ hρ (he ▸ hrL))).mpr
      ((displayed_withBG_iff (K := []) (fun _ h => nomatch h)).mp hd)
  | add σ S =>
    have hfail' : ¬ AddPremises (withBG K (kRes c pre)) σ S := hfail
    let y := withBG K (kRes c pre)
    by_cases hcomm : ∀ row ∈ y.rows, row.sector = oppositeSector σ →
        supportIntersectionSize S row.support % 2 = 0
    · by_cases hspan : inSpanRows y.Q (sectorRows y σ) (rowVector y.Q ⟨canonicalMint y.used, σ, S⟩)
      · -- the span premise fails
        rw [inSpanRows_iff_inSpanF, show sectorRows y σ = _ from sectorRows_withBG K _ σ] at hspan
        obtain ⟨g, hgK, hgc⟩ := inSpanF_append_split hspan
        by_cases hg0 : ∀ q ∈ c.Q, g q = false
        · refine finish [] hnilK (Nat.zero_le _) (wfsub [] (fun _ h => nomatch h) (Nat.zero_le _))
            hnil (fun hp => hp.2.2.2.2.1 ?_)
          show inSpanRows (kRes c pre).Q (sectorRows (withBG [] (kRes c pre)) σ)
            (rowVector (kRes c pre).Q ⟨canonicalMint (kRes c pre).used, σ, S⟩)
          rw [inSpanRows_iff_inSpanF, sectorRows_withBG]
          refine inSpanF_congr (fun q hq => ?_) hgc
          show (S.contains q != g q) = S.contains q
          rw [hg0 q (hQc ▸ hq)]
          cases S.contains q <;> rfl
        · obtain ⟨q0, hq0, hgq0⟩ := exists_not_of_not_forall hg0
          have hgq0' : g q0 = true := by
            cases h : g q0 with
            | true => rfl
            | false => exact absurd h hgq0
          -- the kept rows of sector `σ` are not empty
          match hKσ : K.filter (fun r => decide (r.sector = σ)) with
          | [] =>
            rw [hKσ] at hgK
            exact absurd (inSpanF_nil hgK q0 (hQc ▸ hq0)) (by rw [hgq0']; exact true_ne_false')
          | k0 :: Kr =>
            have hk0 : k0 ∈ K.filter (fun r => decide (r.sector = σ)) := by
              rw [hKσ]; exact List.mem_cons_self
            have hk0K := (List.mem_filter.mp hk0).1
            rw [hKσ] at hgK
            let w := mergedRow c.Q k0.id σ g
            have hwg : ∀ q ∈ c.Q, rowF w q = g q := rowF_mergedRow
            have hgK' : InSpanF c.Q (K.filter (fun r => decide (r.sector = σ))) g := by
              rw [hKσ]; rw [← hQc]; exact hgK
            -- `g` is in the span of no family of non-kept rows of sector `σ`
            have hindep := indepF_of_wf hwf σ
            have hgB : ∀ B : List Row, (∀ x ∈ B, x ∈ c.rows ∧ x.sector = σ) →
                ¬ InSpanF c.Q B g := by
              intro B hB hBg
              have hz := inSpanF_disjoint hindep (K.filter (fun r => decide (r.sector = σ))) B
                (fun x hx => by
                  rw [sectorRows_withBG]; exact List.mem_append_left _ hx)
                (fun x hx => by
                  rw [sectorRows_withBG]
                  exact List.mem_append_right _
                    (List.mem_filter.mpr ⟨(hB x hx).1, decide_eq_true (hB x hx).2⟩))
                (fun a ha b hb he => hK a (List.mem_filter.mp ha).1 (he ▸ hD b (hB b hb).1))
                (nodup_map_filter_id (by
                  have := hwf.2.1
                  rw [show (withBG K c).rows = K ++ c.rows from rfl, List.map_append] at this
                  exact this.sublist (List.sublist_append_left _ _)) _)
                g hgK' hBg q0 hq0
              rw [hgq0'] at hz
              exact true_ne_false' hz
            have hwK : ∀ ρ ∈ [w], ∃ k ∈ K, ρ.id = k.id := by
              intro ρ hρ
              rw [List.mem_singleton.mp hρ]
              exact ⟨k0, hk0K, rfl⟩
            have hdomw : Dominated c.Q K [w] := by
              intro ρ hρ
              rw [List.mem_singleton.mp hρ]
              exact inSpanF_congr (fun q hq => (hwg q hq).symm) hgK'
            have hwfs := hwf
            obtain ⟨hQn, hidn, hids, hsupp, hsnd, hsrt, hI1, hI2⟩ := hwfs
            have hcrows : ∀ ρ ∈ c.rows, ρ ∈ (withBG K c).rows :=
              fun ρ hρ => List.mem_append_right K hρ
            have hsupQ : ∀ ρ ∈ c.rows, ∀ q ∈ ρ.support, q ∈ c.Q := fun ρ hρ q hq =>
              List.contains_iff_mem.mp (List.all_eq_true.mp
                (List.all_eq_true.mp hsupp ρ (hcrows ρ hρ)) q hq)
            have hsnd' : ∀ ρ ∈ c.rows, ρ.support.Nodup := fun ρ hρ =>
              of_decide_eq_true (List.all_eq_true.mp hsnd ρ (hcrows ρ hρ))
            have hKrows : ∀ ρ ∈ K, ρ ∈ (withBG K c).rows :=
              fun ρ hρ => List.mem_append_left _ hρ
            -- `w` commutes with every non-kept row of the opposite sector
            have hwcomm : ∀ T ∈ c.rows, T.sector = oppositeSector σ →
                cnt T.support (rowF w) % 2 = 0 := by
              intro T hT hTs
              obtain ⟨d, hd⟩ := hgK'
              rw [cnt_congr (fun q hq => (hwg q (hsupQ T hT q hq)).trans (hd q (hsupQ T hT q hq)).symm)]
              refine cnt_combo_even _ _ d (fun k hk => ?_)
              obtain ⟨hkK, hks⟩ := List.mem_filter.mp hk
              have hks' : k.sector = σ := of_decide_eq_true hks
              have hkn : k.support.Nodup :=
                of_decide_eq_true (List.all_eq_true.mp hsnd k (hKrows k hkK))
              rw [show cnt T.support (rowF k) = supportIntersectionSize T.support k.support from
                (supportIntersectionSize_eq_cnt _ _).symm]
              cases σ with
              | X =>
                exact comm_symm hkn (hsnd' T hT) (hI1 k T (hKrows k hkK) (hcrows T hT) hks' hTs)
              | Z =>
                exact hI1 T k (hcrows T hT) (hKrows k hkK) hTs hks'
            have hwfW : EncodingWellFormed (withBG [w] c) := by
              have hcn : (c.rows.map Row.id).Nodup := by
                have := hidn
                rw [show (withBG K c).rows = K ++ c.rows from rfl, List.map_append] at this
                exact this.sublist (List.sublist_append_right _ _)
              have hnd : ((withBG [w] c).rows.map Row.id).Nodup := by
                show (([w] ++ c.rows).map Row.id).Nodup
                rw [List.map_append]
                refine nodup_append_of (nodup_single _) hcn (fun x hx hx' => ?_)
                obtain ⟨ρ', hρ', he⟩ := List.mem_map.mp hx'
                obtain ⟨ρ, hρ, hxρ⟩ := List.mem_map.mp hx
                have hx0 : x = k0.id := by rw [← hxρ, List.mem_singleton.mp hρ]; rfl
                exact hK k0 hk0K (by rw [← hx0, ← he]; exact hD ρ' hρ')
              refine ⟨hQn, hnd, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · refine List.all_eq_true.mpr (fun x hx => ?_)
                obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
                rcases List.mem_append.mp hρ with h | h
                · rw [List.mem_singleton.mp h]
                  exact List.all_eq_true.mp hids k0.id (List.mem_map.mpr ⟨k0, hKrows k0 hk0K, rfl⟩)
                · exact List.all_eq_true.mp hids ρ.id (List.mem_map.mpr ⟨ρ, hcrows ρ h, rfl⟩)
              · refine List.all_eq_true.mpr (fun ρ hρ => ?_)
                rcases List.mem_append.mp hρ with h | h
                · rw [List.mem_singleton.mp h]
                  exact List.all_eq_true.mpr (fun q hq =>
                    List.contains_iff_mem.mpr (mem_mergedRow_support.mp hq).1)
                · exact List.all_eq_true.mp hsupp ρ (hcrows ρ h)
              · refine List.all_eq_true.mpr (fun ρ hρ => ?_)
                rcases List.mem_append.mp hρ with h | h
                · rw [List.mem_singleton.mp h]
                  exact decide_eq_true (mergedRow_nodup _ _ _ _)
                · exact List.all_eq_true.mp hsnd ρ (hcrows ρ h)
              · refine List.all_eq_true.mpr (fun ρ hρ => ?_)
                rcases List.mem_append.mp hρ with h | h
                · rw [List.mem_singleton.mp h]
                  exact decide_eq_true (mergedRow_sorted _ _ _ _)
                · exact List.all_eq_true.mp hsrt ρ (hcrows ρ h)
              · intro rX rZ hX0 hZ0 hsX hsZ
                have hX1 : rX ∈ [w] ++ c.rows := hX0
                have hZ1 : rZ ∈ [w] ++ c.rows := hZ0
                rcases List.mem_append.mp hX1 with hX | hX <;>
                  rcases List.mem_append.mp hZ1 with hZ | hZ
                · rw [List.mem_singleton.mp hX] at hsX
                  rw [List.mem_singleton.mp hZ] at hsZ
                  rw [hsX] at hsZ
                  cases hsZ
                · rw [List.mem_singleton.mp hX] at hsX ⊢
                  have hσ : σ = Sector.X := hsX
                  subst hσ
                  have : supportIntersectionSize rZ.support w.support % 2 = 0 := by
                    rw [supportIntersectionSize_eq_cnt]; exact hwcomm rZ hZ hsZ
                  exact comm_symm (hsnd' rZ hZ) (mergedRow_nodup _ _ _ _) this
                · rw [List.mem_singleton.mp hZ] at hsZ ⊢
                  have hσ : σ = Sector.Z := hsZ
                  subst hσ
                  rw [supportIntersectionSize_eq_cnt]; exact hwcomm rX hX hsX
                · exact hI1 rX rZ (hcrows rX hX) (hcrows rZ hZ) hsX hsZ
              · refine i2_of_inSpanF hnd (fun ρ hρ R hR hspanR => ?_)
                rcases List.mem_append.mp hρ with h | h
                · rw [List.mem_singleton.mp h] at hR hspanR
                  refine hgB R (fun x hx => ?_) (inSpanF_congr (fun q hq => hwg q hq) hspanR)
                  obtain ⟨hxv, hxs, hxid⟩ := hR x hx
                  rcases List.mem_append.mp hxv with hx' | hx'
                  · exact absurd (by rw [List.mem_singleton.mp hx']) hxid
                  · exact ⟨hx', hxs⟩
                · -- a non-kept row
                  have hρc : ρ ∈ c.rows := h
                  let R0 := R.filter (fun x => decide (x ≠ w))
                  have hR0 : ∀ x ∈ R0, x ∈ sectorRows (withBG K c) ρ.sector ∧ x.id ≠ ρ.id := by
                    intro x hx
                    obtain ⟨hxR, hxw⟩ := List.mem_filter.mp hx
                    obtain ⟨hxv, hxs, hxid⟩ := hR x hxR
                    rcases List.mem_append.mp hxv with hx' | hx'
                    · exact absurd (List.mem_singleton.mp hx') (of_decide_eq_true hxw)
                    · exact ⟨List.mem_filter.mpr ⟨hcrows x hx', decide_eq_true hxs⟩, hxid⟩
                  have hρP : ρ ∈ sectorRows (withBG K c) ρ.sector :=
                    List.mem_filter.mpr ⟨hcrows ρ hρc, decide_eq_true rfl⟩
                  have hsp : InSpanF c.Q (w :: R0) (rowF ρ) := inSpanF_mono (fun x hx => by
                    by_cases hxw : x = w
                    · rw [hxw]; exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx, decide_eq_true hxw⟩))
                    hspanR
                  rcases inSpanF_cons_cases hsp with h0 | h0
                  · exact indepF_of_wf hwf ρ.sector ρ hρP R0 hR0 h0
                  · by_cases hs : ρ.sector = σ
                    · refine hgB (ρ :: R0) (fun x hx => ?_) ?_
                      · rcases List.mem_cons.mp hx with rfl | hx
                        · exact ⟨hρc, hs⟩
                        · obtain ⟨hxP, _⟩ := hR0 x hx
                          obtain ⟨hxs, hxsec⟩ := List.mem_filter.mp hxP
                          refine ⟨?_, (of_decide_eq_true hxsec).trans hs⟩
                          rcases List.mem_append.mp hxs with hk | hk
                          · exact absurd (hK x hk) (by
                              have := hD
                              intro hn
                              obtain ⟨hxR, hxw⟩ := List.mem_filter.mp hx
                              obtain ⟨hxv, _, _⟩ := hR x hxR
                              rcases List.mem_append.mp hxv with hx' | hx'
                              · exact of_decide_eq_true hxw (List.mem_singleton.mp hx')
                              · exact hn (hD x hx'))
                          · exact hk
                      · have h3 := inSpanF_xor (inSpanF_of_mem c.Q (List.mem_cons_self (a := ρ) (l := R0)))
                          (inSpanF_mono (fun x hx => List.mem_cons_of_mem ρ hx) h0)
                        refine inSpanF_congr (fun q hq => ?_) h3
                        show (rowF ρ q != (rowF ρ q != rowF w q)) = g q
                        rw [← hwg q hq]
                        cases rowF ρ q <;> cases rowF w q <;> rfl
                    · refine indepF_of_wf hwf ρ.sector ρ hρP R0 hR0
                        (inSpanF_mono (fun x hx => ?_) hspanR)
                      have hxs := (hR x hx).2.1
                      refine List.mem_filter.mpr ⟨hx, decide_eq_true (fun hxw => hs ?_)⟩
                      rw [← hxs, hxw]
                      rfl
            refine finish [w] hwK (Nat.le_refl _) hwfW hdomw (fun hp => hp.2.2.2.2.1 ?_)
            show inSpanRows (kRes c pre).Q (sectorRows (withBG [w] (kRes c pre)) σ)
              (rowVector (kRes c pre).Q ⟨canonicalMint (kRes c pre).used, σ, S⟩)
            rw [inSpanRows_iff_inSpanF, sectorRows_withBG]
            have hw1 : InSpanF (kRes c pre).Q
                ([w].filter (fun r => decide (r.sector = σ)) ++ sectorRows (kRes c pre) σ) (rowF w) :=
              inSpanF_of_mem _ (List.mem_append_left _ (List.mem_filter.mpr
                ⟨List.mem_singleton_self w, decide_eq_true rfl⟩))
            have hw2 := inSpanF_xor hw1
              (inSpanF_mono (fun x hx => List.mem_append_right _ hx) hgc)
            refine inSpanF_congr (fun q hq => ?_) hw2
            show (rowF w q != (S.contains q != g q)) = S.contains q
            rw [hwg q (hQc ▸ hq)]
            cases S.contains q <;> cases g q <;> rfl
      · -- the commutation premise holds and the span premise holds: another conjunct fails
        refine finish [] hnilK (Nat.zero_le _) (wfsub [] (fun _ h => nomatch h) (Nat.zero_le _))
          hnil (fun hp => hfail' ⟨hp.1, hp.2.1, hp.2.2.1, hcomm, hspan, hp.2.2.2.2.2⟩)
    · -- the commutation premise fails against some row
      obtain ⟨row, hrow, hbad⟩ := exists_not_of_not_forall hcomm
      by_cases hsec : row.sector = oppositeSector σ
      · have hodd : ¬ supportIntersectionSize S row.support % 2 = 0 := fun h => hbad (fun _ => h)
        rcases List.mem_append.mp hrow with hk | hc
        · refine finish [row] (fun ρ hρ => ⟨row, hk, by rw [List.mem_singleton.mp hρ]⟩)
            (Nat.le_refl _) (wfsub [row] (fun ρ hρ => by rw [List.mem_singleton.mp hρ]; exact hk)
              (Nat.le_refl _))
            (dominated_of_subset (fun ρ hρ => by rw [List.mem_singleton.mp hρ]; exact hk))
            (fun hp => hodd (hp.2.2.2.1 row (List.mem_append_left _ (List.mem_singleton_self _)) hsec))
        · refine finish [] hnilK (Nat.zero_le _) (wfsub [] (fun _ h => nomatch h) (Nat.zero_le _))
            hnil (fun hp => hodd (hp.2.2.2.1 row (List.mem_append_right _ hc) hsec))
      · exact absurd (fun h => absurd h hsec) hbad


/-- The literals of both atom lists. -/
def litsOf (l1 l2 : List KAtom) : List Nat := kLits l1 ++ kLits l2

/-- **Reduction 1.** A disagreement on a well-formed input survives on a
    well-formed input with the same namespace and `used`, the same rows with
    literal identifiers, and at most one kept row, whose identifier is used
    and not a literal. -/
theorem reduction1 {l1 l2 : List KAtom} {s : CodeState} (hwf : EncodingWellFormed s)
    (h : ¬ KAgree l1 l2 s) :
    ∃ W : List Row, W.length ≤ 1 ∧ (∀ ρ ∈ W, ρ.id ∈ s.used ∧ ρ.id ∉ litsOf l1 l2) ∧
      EncodingWellFormed (withBG W (splitState (litsOf l1 l2) s)) ∧
      ¬ KAgree l1 l2 (withBG W (splitState (litsOf l1 l2) s)) := by
  let L := litsOf l1 l2
  let K := keptRows L s
  let c := splitState L s
  have hwf' : EncodingWellFormed (withBG K c) := wf_withBG_split hwf L
  have hn : ¬ KAgree l1 l2 (withBG K c) := fun ha =>
    h (kAgree_of_equiv hwf' hwf (codeStateEquiv_symm (withBG_split_equiv L s)) ha)
  have hK : ∀ ρ ∈ K, ρ.id ∉ L := by
    intro ρ hρ hm
    have := (List.mem_filter.mp hρ).2
    rw [List.contains_iff_mem.mpr hm] at this
    exact Bool.false_ne_true this
  have hD : ∀ ρ ∈ c.rows, ρ.id ∈ L := fun ρ hρ =>
    List.contains_iff_mem.mp (List.mem_filter.mp hρ).2
  have hL1 : ∀ x ∈ kLits l1, x ∈ L := fun x hx => List.mem_append_left _ hx
  have hL2 : ∀ x ∈ kLits l2, x ∈ L := fun x hx => List.mem_append_right _ hx
  have hWid : ∀ W : List Row, (∀ ρ ∈ W, ∃ k ∈ K, ρ.id = k.id) →
      ∀ ρ ∈ W, ρ.id ∈ s.used ∧ ρ.id ∉ L := by
    intro W hW ρ hρ
    obtain ⟨k, hk, he⟩ := hW ρ hρ
    rw [he]
    exact ⟨ids_subset_used_of_wf hwf k (List.mem_filter.mp hk).1, hK k hk⟩
  have hnil : Dominated c.Q K [] := fun _ h => nomatch h
  have hK1 : ∀ ρ ∈ K, ρ.id ∉ kLits l1 := fun ρ hρ hm => hK ρ hρ (hL1 _ hm)
  have hK2 : ∀ ρ ∈ K, ρ.id ∉ kLits l2 := fun ρ hρ hm => hK ρ hρ (hL2 _ hm)
  by_cases a1 : KRunOK (withBG K c) l1 <;> by_cases a2 : KRunOK (withBG K c) l2
  · -- both admitted: the results differ, and no kept row is needed
    have hne : ¬ (kRes (withBG K c) l1 ≡ kRes (withBG K c) l2) :=
      fun he => hn ⟨⟨fun _ => a2, fun _ => a1⟩, fun _ _ => he⟩
    refine ⟨[], Nat.zero_le _, (fun _ h => nomatch h), ?_, fun ha => hne ?_⟩
    · refine wf_of_rows_mem hwf' rfl rfl (fun ρ hρ => List.mem_append_right K hρ) ?_
      have := hwf'.2.1
      rw [show (withBG K c).rows = K ++ c.rows from rfl, List.map_append] at this
      exact this.sublist (List.sublist_append_right _ _)
    · have b1 := kRunOK_dom hnil l1 c rfl hK1 (fun _ h => nomatch h) a1
      have b2 := kRunOK_dom hnil l2 c rfl hK2 (fun _ h => nomatch h) a2
      have he := ha.2 b1 b2
      rw [kRes_withBG (K := []) l1 c (fun _ h => nomatch h),
        kRes_withBG (K := []) l2 c (fun _ h => nomatch h)] at he
      rw [kRes_withBG l1 c hK1, kRes_withBG l2 c hK2]
      refine codeStateEquiv_of_mem (fun q => codeStateEquiv_Q_mem he q) (fun x => ?_)
        (fun x => codeStateEquiv_used_mem he x)
      show x ∈ K ++ (kRes c l1).rows ↔ x ∈ K ++ (kRes c l2).rows
      have hx := codeStateEquiv_rows_mem he x
      have e1 : x ∈ (withBG [] (kRes c l1)).rows ↔ x ∈ (kRes c l1).rows := Iff.rfl
      have e2 : x ∈ (withBG [] (kRes c l2)).rows ↔ x ∈ (kRes c l2).rows := Iff.rfl
      rw [List.mem_append, List.mem_append, ← e1, ← e2, hx]
  · obtain ⟨W, hlen, hWK, hwfW, b1, b2⟩ := reduce_fail hL1 hL2 hK hD hwf' a1 a2
    exact ⟨W, hlen, hWid W hWK, hwfW, fun ha => b2 (ha.1.mp b1)⟩
  · obtain ⟨W, hlen, hWK, hwfW, b2, b1⟩ := reduce_fail hL2 hL1 hK hD hwf' a2 a1
    exact ⟨W, hlen, hWid W hWK, hwfW, fun ha => b1 (ha.1.mpr b2)⟩
  · exact absurd ⟨⟨fun h' => absurd h' a1, fun h' => absurd h' a2⟩, fun h' => absurd h' a1⟩ hn

end Reduction1

end CodeCalculus
