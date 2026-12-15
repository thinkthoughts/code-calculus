import CodeCalculus.ExtendWellFormedness
import CodeCalculus.Gate6WellFormedness
import CodeCalculus.RebaseWellFormedness
import CodeCalculus.Soundness
import CodeCalculus.Gate6Exact
import CodeCalculus.ExactDistance

/-!
# Output well-formedness of every `Eval` rule, derived

No `Eval` rule carries an output well-formedness premise (maintainer decision
of 2026-12-11; `spec/VERSIONING.md` §8 condition (2)). Every child's
well-formedness is derived from the parent's through the per-rule lemmas:
`wf_deleteState`, `wf_addState`, `wf_graftState`, `wf_rebaseState`,
`wf_hadamardState`, `wf_splitHadamardState`, `wf_peelState`,
`wf_punctureState`, `wf_extendState`, `wf_cnotSwapState`, `wf_deleteAll` and
`wf_relabelState`. Those lemmas sit late in the import order, so the lift to
every command lives here:

* `wf_of_eval_all`: every evaluation of every command preserves
  well-formedness;
* `wf_of_eval`: the same restricted to `GraftFree` commands (kept for its
  callers);
* `evalPreservesWF`: the proposition `EvalPreservesWF` that the generic
  interval soundness theorems of `PricedInterval.lean` and
  `Gate6Soundness.lean` take as a hypothesis, because they sit below these
  lemmas in the import order.

The theorems that read the lift and were stated without that hypothesis
(`Chain.wellFormedContext`, `judgment_soundness_of_head`,
`judgment_soundness_of_head_exact`, `gate6_interval_soundness_exact`) are
stated here with their statements unchanged.
-/

namespace CodeCalculus

/-- Well-formedness is preserved by every evaluation of every command. The
    output of each rule is proved well formed from the parent's
    well-formedness by that rule's derived lemma; no rule premise is read. -/
theorem wf_of_eval_all {m : Command} {s t : CodeState} (h : Eval m s t)
    (hwf : EncodingWellFormed s) : EncodingWellFormed t := by
  induction h with
  | skip _ => exact hwf
  | seq _ _ ih1 ih2 => exact ih2 (ih1 hwf)
  | delete _ _ heq =>
    rw [heq]
    exact wf_deleteState _ _ hwf
  | add hsub hnodup hsorted hcomm hspan heq =>
    rw [heq]
    exact wf_addState _ _ _ hwf hsub hnodup hsorted hcomm hspan
  | graft hq _ htouch hlen hnodup hids _ hk hst =>
    rw [hst]
    exact wf_graftState _ _ _ _ hwf hq htouch hlen hnodup hids hk
  | rebase _ hok heq _ =>
    rw [heq]
    exact wf_rebaseState _ _ _ hwf hok
  | hadamard _ heq =>
    rw [heq]
    exact wf_hadamardState _ _ hwf
  | hadamardSplit _ hg heq _ =>
    rw [heq]
    exact wf_splitHadamardState _ _ hwf hg
  | peel hq hrow hlen1 _ heq =>
    rw [heq]
    obtain ⟨row, hmem, rfl, hsec, hc⟩ := hrow
    obtain ⟨Q1, Q2, hQeq, h1, h2⟩ := split_of_mem_nodup hq hwf.1
    exact wf_peelState ⟨hwf, hmem, hsec, hc, touching_unique hmem hsec hc hlen1, hQeq, h1, h2⟩
  | puncture hq heq =>
    rw [heq]
    exact wf_punctureState _ _ hwf hq
  | extend hok heq _ =>
    rw [heq]
    exact wf_extendState _ _ _ hwf hok
  | cnotSwap hok heq =>
    rw [heq]
    exact wf_cnotSwapState _ _ hwf hok
  | split _ _ _ _ _ heq =>
    rw [heq]
    exact wf_deleteAll _ _ hwf
  | relabel hok heq =>
    rw [heq]
    exact wf_relabelState hwf hok
  | decouple _ _ _ _ _ ih => exact ih hwf

/-- `wf_of_eval_all` restricted to graft-free commands. -/
theorem wf_of_eval {m : Command} {s t : CodeState} (_hm : GraftFree m) (h : Eval m s t)
    (hwf : EncodingWellFormed s) : EncodingWellFormed t :=
  wf_of_eval_all h hwf

/-- `EvalPreservesWF` holds. -/
theorem evalPreservesWF : EvalPreservesWF :=
  fun _ _ _ h hwf => wf_of_eval_all h hwf

/-- The FD1 context of §4.11 from the input state alone, on any chain,
    through `wf_of_eval_all`. -/
theorem Chain.wellFormedContext {cs : List CodeState} (h : Chain cs)
    (hhead : ∀ s, cs.head? = some s → EncodingWellFormed s) : WellFormedContext cs := by
  induction h with
  | single s =>
    intro x hx
    rw [List.mem_singleton] at hx
    rw [hx]
    exact hhead s rfl
  | @cons m s t cs' hstep _ ih =>
    have hs : EncodingWellFormed s := hhead s rfl
    have ht : EncodingWellFormed t := wf_of_eval_all hstep hs
    have ih' := ih (fun x hx => by
      rw [← Option.some.inj hx]
      exact ht)
    intro x hx
    rcases List.mem_cons.mp hx with hxs | hx'
    · rw [hxs]
      exact hs
    · exact ih' x hx'

/-- The graft-free special case, kept for the worked example. -/
theorem GraftFreeChain.wellFormedContext {cs : List CodeState} (h : GraftFreeChain cs)
    (hhead : ∀ s, cs.head? = some s → EncodingWellFormed s) : WellFormedContext cs :=
  h.toChain.wellFormedContext hhead

/-- Soundness from the input state's well-formedness alone, on any chain: the
    chain hypothesis of `judgment_soundness` is then FD1's hypothesis on the
    input, and every later state's well-formedness is derived rather than
    assumed. -/
theorem judgment_soundness_of_head (dMeasure : Field → CodeState → Nat)
    (hmono : MeasureMonotone dMeasure) (cs : List CodeState)
    (hchain : Chain cs) (hhead : ∀ s, cs.head? = some s → EncodingWellFormed s) :
    ∀ a, Derives dMeasure cs a → Models dMeasure cs a :=
  judgment_soundness dMeasure hmono cs (hchain.wellFormedContext hhead) hchain

/-- The two well-formedness cells at the two evaluation sites, and the
    composed `n` sentence, from the input state's well-formedness alone: the
    intermediate and final states' well-formedness is derived by
    `wf_of_eval`, not supplied. -/
theorem models_two_step_of_head (dMeasure : Field → CodeState → Nat)
    (hmono : MeasureMonotone dMeasure) :
    Models dMeasure [twoDeleteState, deleteState twoDeleteState 1,
      deleteState (deleteState twoDeleteState 1) 2]
      (Ann.eq (AExpr.atom ⟨2, Field.n⟩) (AExpr.atom ⟨0, Field.n⟩)) ∧
    Models dMeasure [twoDeleteState, deleteState twoDeleteState 1,
      deleteState (deleteState twoDeleteState 1) 2] (Ann.wf 2) := by
  have hhead : ∀ s, [twoDeleteState, deleteState twoDeleteState 1,
      deleteState (deleteState twoDeleteState 1) 2].head? = some s → EncodingWellFormed s := by
    intro s hs
    rw [← Option.some.inj hs]
    exact encodingWellFormed_twoDeleteState
  refine ⟨?_, ?_⟩
  · exact judgment_soundness_of_head dMeasure hmono _ graftFreeChain_twoDeletes.toChain hhead _
      (derives_two_step_n dMeasure)
  · exact judgment_soundness_of_head dMeasure hmono _ graftFreeChain_twoDeletes.toChain hhead _
      (Derives.instDeleteWF 1 2 _ _ rfl rfl eval_delete_2_of_deleteState)

/-- `judgment_soundness_exact` from the input state's well-formedness alone. -/
theorem judgment_soundness_of_head_exact (cs : List CodeState) (hchain : Chain cs)
    (hhead : ∀ s, cs.head? = some s → EncodingWellFormed s) :
    ∀ a, Derives exactMeasure cs a → Models exactMeasure cs a :=
  judgment_soundness_of_head exactMeasure measureMonotone_exactMeasure cs hchain hhead

/-- `gate6_interval_soundness` for the exact distance. Every distance
    relation is a theorem: the full-distance identity, the `k = 0` reading,
    and the deletion, addition, graft, rebase, Hadamard, peel, and `Δ = ∅`
    extension relations. The priced inputs of `Hyp` are the only hypotheses
    left. -/
theorem gate6_interval_soundness_exact
  (H : Hyp)
  : ∀ (L : DistanceLedger) (s s' : CodeState) (m : Command),
      EncodingWellFormed s →
      Eval m s s' →
      HypTrue exactDist H m s s' →
      LedgerSound (exactDist s) L →
      LedgerSound (exactDist s') (propagateGate6K m s s' L H) :=
  gate6_interval_soundness exactDist exactDist_full exactDist_k0
    (fun _ _ _ _ h => exactDist_delete h)
    (fun _ _ _ _ _ h => exactDist_add h)
    (fun _ _ _ _ _ hwf h => exactDist_graft_relations hwf h)
    (fun σ M s s' hwf h => by
      cases h with
      | rebase _ hok hs' _ =>
          subst hs'
          exact exactDist_rebaseState s σ M hwf.1 hok)
    (fun T s s' _ h hT hp => by
      cases h with
      | hadamardSplit hsub _ _ _ =>
          exact absurd hp (not_coversQ_of_properSubset hsub)
      | hadamard _ hs' =>
          subst hs'
          cases T with
          | nil => exact absurd rfl hT
          | cons a T' => exact exactDist_swapState s)
    (fun T s s' hwf h hT hnc => by
      cases h with
      | hadamard hg _ =>
          rcases hg with hp | hn
          · exact absurd (coversQ_of_perm hp) hnc
          · exact absurd hn hT
      | hadamardSplit _ hguard hs' _ =>
          subst hs'
          exact exactDist_splitHadamardState s hwf.1 T hguard)
    (fun _ _ _ _ _ hwf h => exactDist_peel_relations hwf h)
    (fun _ _ _ hwf h => exactDist_extend_nil hwf h) evalPreservesWF H

end CodeCalculus
