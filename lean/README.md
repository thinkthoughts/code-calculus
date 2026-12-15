# Lean development

This directory contains a partial Lean 4 mechanization of the code-calculus.
It certifies only the theorems it states; it does not establish soundness of
the whole calculus. See the repository `README.md` and `spec/GATES.md` for
what is and is not claimed.

## Building

Toolchain is pinned in `lean-toolchain`. From this directory:

```sh
lake build
```

## Layout

- `CodeCalculus.lean` — top-level module that imports everything below.
- `CodeCalculus/` — one module per concern:
 - `ChoiceFree.lean`: restatements of core-library facts whose library
 proofs depend on `Classical.choice`, proved without it.
 - `State.lean` — presented code state, equality, canonical mint.
 - `Term.lean` / `Eval.lean` — term language and big-step evaluation
 (`StateExpr.glue` / `EvalExpr.glue` render the binary `E-GLUE`
 transition; see `spec/TERM_LANGUAGE.md` §2). `StateExpr.hgp`, `lift`,
 `twoblock`, and `concat` are the four typed constructors admitted
 2026-11-11, with rules `EvalExpr.hgp`, `lift`, `twoblock`, and `concat`. `StateExpr.product`, `double`, `balanced`, `tanner`, and
 `tile` are the five admitted the same day, with rules of
 the same names. `StateExpr.liftTable`, `twoblockTable`, and
 `balancedTable` are the productions of `L-LIFTED`, `L-GROUP-ALGEBRA`,
 and `L-BALANCED` with the group given by its multiplication table
 (`spec/OPERATIONAL_SEMANTICS.md` §4.44), with rules of the same names.
 `StateExpr.liftCoset` is the coset lift `lift_{G;H}(A, B)` of §4.49 (the
 table, generators of `H`, and the two matrices), with rule
 `EvalExpr.liftCoset`.
 - `Constructors.lean`: the state updates of the nine typed constructors,
 as the retained display of their natural rows (`constructedState`,
 `hgpState`, `liftState`, `twoblockState`, `concatState`,
 `productState`, `doubleState`, `balancedState`, `tannerState`,
 `tileState`).
 - `CayleyGroups.lean`: the definitions of the three group constructors
 over an arbitrary finite group: the structure `FiniteGroup`, the left
 and right regular rows, the right and left actions, and the states
 `cayleyTwoblockState`, `cayleyLiftState`, and `cayleyBalancedState`.
 Definitions only. They sit ahead of `Eval.lean` so that the evaluation
 relation can name them.
 - `CayleyTables.lean`: a group as raw data. `tableGroupTyped` is the
 typing check of a multiplication table (nonempty and square with
 entries in range, a two-sided identity, two-sided inverses,
 associativity), `tableGroup` the `FiniteGroup` of a table that passes
 it, and `tableLiftState`, `tableTwoblockState`, and
 `tableBalancedState` the states of the three table productions. The
 actions of `balancedTable` are one permutation per group element
 (`tableRightActionTyped`, `tableLeftActionTyped`,
 `tableEquivariantTyped`). A group given by permutation generators has
 no production: it is the table `gensTable d gens`, which the table
 productions carry. No theorem says that `gensTable` is the table of the
 generated group, and the extension of an action from the generators to
 the group is not transcribed.
 - `CosetGroups.lean`: the definitions of the coset lift (§4.49). Over a
 finite group, with `H` given by a membership test: the coset relation
 `cosetRel`, the least-member representative `cosetRep`, the cosets
 `cosetReps`, the rows of `L_H(x)` and `R_H(y)` (`cosetLeftRow`,
 `cosetRightRow`), and `cosetLiftState`. Over a table: the closure of the
 generators (`subgroupMembers`), the typing checks `tableSubgroupTyped`
 (closure contains `e`, closed under product and inverse) and
 `tableNormalizerTyped` (every term of `B` normalizes `H`, both
 inclusions), and `tableCosetLiftState`. Definitions only, ahead of
 `Eval.lean`.
 - `CosetLift.lean`: the theorems of §4.49. `cosetRep_eq_iff` (one
 representative exactly on one coset), `coset_pair_iff` (the entry of
 `L_H(x) R_H(y) = R_H(y) L_H(x)`, using the normalizer premise),
 `dotPar_coset_inv_inv` (the two shared blocks count the same pairs), the
 matrix identities entrywise (`cosetLeft_transpose` for
 `L_H(x)ᵀ = L_H(x*)`, `cosetRight_transpose` for `R_H(y)ᵀ = R_H(y*)`,
 `cosetLeftRight_commute` for `L_H(x) R_H(y) = R_H(y) L_H(x)`),
 `cosetLift_naturalOrthogonal` and `wf_cosetLiftState`, and for the
 production `evalExpr_liftCoset_wf`, `evalExpr_liftCoset_n`
 (`n = [G:H] (n_A n_B + m_A m_B)`) and `evalExpr_liftCoset_k` (rank
 bookkeeping). `subgroupPred_of_typed` and `normalizes_of_tableTyped`
 turn the Boolean checks into the premises. With no generators the coset
 lift is the regular lift (`cosetLiftState_trivial`,
 `tableCosetLiftState_nil`). The generated
 instance `coset_s3` (`H = ⟨s⟩`, `n = 9`) is the consumer's state
 (`coset_s3_state`), and `coset_s3_outside_normalizer_refused` is a term
 of `B` the consumer refuses.
 - `ConstructorWellFormedness.lean`: the retained display is a sequence of
 additions, so natural rows with pairwise even overlap give a
 well-formed state (`wf_constructedState`); `n` for the four.
 - `ConstructorOrthogonality.lean`: the overlap for `L-HGP`, proved for
 every input (`hgp_naturalOrthogonal`, `evalExpr_hgp_wf`);
 `stateK_of_wf`.
 - `ConstructorOverlap.lean`: the overlap for `L-LIFTED`,
 `L-GROUP-ALGEBRA`, and `A-CONCAT`:
 `lift_naturalOrthogonal` and `twoblock_naturalOrthogonal` for every
 group and every algebra input, and `concat_naturalOrthogonal` for
 well-formed factors and typed blocks and representatives. Their
 well-formedness theorems (`evalExpr_lift_wf`, `evalExpr_twoblock_wf`,
 `evalExpr_concat_wf`) take no hypothesis. The same over an arbitrary
 finite group (`cayleyLift_naturalOrthogonal`,
 `cayleyTwoblock_naturalOrthogonal`), so every evaluation of a table
 production yields a well-formed state (`evalExpr_liftTable_wf`,
 `evalExpr_twoblockTable_wf`), with `n` (`evalExpr_liftTable_n`,
 `evalExpr_twoblockTable_n`).
 - `ConstructorRank.lean`: `k` of a constructed state from the natural
 rows, with no hypothesis (`stateK_constructedState`); the rank lemmas
 for mask lists it rests on; and `k = 2 k_C` for `A-DOUBLE` with the
 empty wiring (`doubleState_empty_k`).
 - `ConstructorRankTyped.lean`: `k = 2(ℓ - rank[L(a) | L(b)])` for
 `L-GROUP-ALGEBRA` on every input (`twoblockState_k_closed`), and
 `k = k_O` for `A-CONCAT` under the hypothesis that the display retains
 every natural row (`concatState_k_of_retention`). The closed forms for
 `L-HGP` and `A-PRODUCT` are proved in `ClosedK.lean`.
 - `ConcatRetention.lean`: the `A-CONCAT` display retains every natural
 row (`concatState_rows_length`), so `k = k_O` (`concatState_k_closed`,
 `evalExpr_concat_k`), for well-formed factors and typed blocks and
 representatives. It rests on the block-projection corollary
 (`combineRows_take_drop`, from `combineRows_map_additive` and
 `additive_blockAt`), on the inner and outer independence theorems
 (`vecIndep_concatInner`, `vecIndep_concat`), on the independence of
 the displayed rows of a well-formed state (`vecIndep_sectorRows`), and
 on the general statement that a constructed state with independent
 natural rows displays all of them
 (`constructedState_rows_length_of_indep`).
 - `BalancedOverlap.lean`: the pairwise even overlap for `L-BALANCED` on
 every typed input (`balanced_naturalOrthogonal`), so every evaluation
 yields a well-formed state with no hypothesis
 (`evalExpr_balanced_wellFormed`). It carries the group
 action of exponent tuples (`actF`, `actF_gadd`, `actF_gneg`), the
 invariance of an equivariant matrix (`matEntry_actF`), and the least
 pair of an orbit (`pairRep_mem`, `pairRep_act`). The same over an
 arbitrary finite group with a right and a left action
 (`cayleyBalanced_naturalOrthogonal`), so every evaluation of
 `balancedTable` yields a well-formed state
 (`evalExpr_balancedTable_wf`), with `n` (`evalExpr_balancedTable_n`).
 - `RankNullity.lean`: the rank is monotone in the span
 (`rankBitmasks_le_of_span`); rank and nullity for an additive map
 (`rank_nullity`); the combination of a mask list by a coefficient mask
 (`comb`) and a list spanning its kernel (`kerList`, `rank_kerList`).
 - `TensorRank.lean`: the tensor of two masks (`tens`), its bits and
 slices, and the rank of a family of tensors as the product of the ranks
 (`rank_tens`).
 - `HgpRank.lean`: row rank equals column rank (`rank_colMasks`), and the
 rank of the two-block tensor family `(A_s ⊗ e_t, e_s ⊗ D_t)`
 (`rank_hgRows`).
 - `MaskBlocks.lean`: masks of Boolean lists over index pairs as tensors
 with unit masks, and the two placements of a pair of blocks.
 - `ProductRank.lean`: the rank of the natural rows of a tensor product
 of two complexes (`rank_prodRows`), by counting the dependencies among
 the rows.
 - `ClosedK.lean`: the ranks of the natural matrices of `L-HGP`
 (`hgp_rankX`, `hgp_rankZ`) and of `A-PRODUCT` (`product_rankX`,
 `product_rankZ`), and the closed forms
 `k = k_1 k_2 + k_1ᵀ k_2ᵀ` (`hgpState_k_closed`, `evalExpr_hgp_k`) and
 `k = k_A k_B` (`productState_k_closed`, `evalExpr_product_k`). The four
 rank statements were axioms of `lean/extra/ClosedK.lean` until
 2026-11-24.
 - `ConstructorRankNatural.lean`: `k` of `L-BALANCED`, `L-TANNER`, and
 `L-TILE` as `n` minus the ranks of the two matrices of natural rows
 (`balancedState_k_closed`, `tannerState_k_closed`,
 `tileState_k_closed`). These are instances of
 `stateK_constructedState`, not formulas in the input parameters. For
 `L-TANNER` and `L-TILE`, the counting bound: `k` is at least `n` minus the
 number of natural rows (`tannerState_k_ge`, `tileState_k_ge`), with
 equality iff the natural rows of each sector are independent
 (`tannerState_k_of_indep`, `tileState_k_of_indep`,
 `tannerState_k_eq_counting_iff`, `tileState_k_eq_counting_iff`, and the
 `evalExpr_*` forms). For `L-TANNER`, the local-code rank bound
 (`tannerState_k_ge_localRank`, `evalExpr_tanner_k_ge_localRank` — no weaker
 than `tannerState_k_ge`, and tighter when a sector with a view has redundant
 local checks) and its exact closed form on vertex-disjoint views
 (`tannerState_k_of_disjoint_views`, `evalExpr_tanner_k_of_disjoint_views`).
 Finally, the formal no-go theorems (`tanner_k_not_determined_by_params`,
 `tile_k_not_determined_by_params`) proving that no function of
 `(n, L_X, L_Z, |V_X|, |V_Z|)` equals `stateK` on all valid `L-TANNER`
 evaluations and no function of the tile list, qubit count, placement count,
 and two kept-row counts equals `stateK` on all valid `L-TILE` evaluations
 (closed forms in richer invariants of the views or placements are not
 excluded).
 - `SplitCommand.lean`: the admitted `E-SPLIT` separating deletion
 (`Command.split` / `Eval.split` in `Term.lean` and `Eval.lean`, admitted
 2026-11-25, `spec/OPERATIONAL_SEMANTICS.md` §4.48) and its factorization into
 the deletion sequence `splitCommand` (`eval_split_iff_eval_splitCommand`).
 Covers applicability on a well-formed state (`eval_splitCommand_iff`),
 `k' = k + |R|` (`stateK_of_eval_split`, `stateK_of_eval_split_cmd`),
 non-increase of each sector distance (`exactDistanceExt_split_le`,
 `exactDistanceExt_split_cmd_le`), separation of the child
 (`separated_deleteAll`, `separated_of_eval_split`), the partial inverse law
 against `E-GLUE` up to the growth of `used` (`deleteAll_glueState_rows`,
 `deleteAll_glueState_used`, `eval_split_glueState`), the block-minimum
 decomposition (`exactDistanceExt_separated_eq_min`), the exact price
 decomposition (`exactDistanceExt_split_eq_min_price`), and the unpriced and
 `split_block_intervals`-priced interval transformers
 (`splitLedger_unpriced_sound`, `splitLedger_priced_sound`,
 `splitLedger_priced_monotone`). Well-formedness preservation (`wf_deleteAll`)
 lives in `WellFormedness.lean`; `Derives.genSplit` / `not_derivable_gen_of_split`
 and worked instances live in `Soundness.lean`, `Transport.lean`,
 `SeamChains.lean`, and `ExpandedSoundness.lean`; sector-swap conjugation
 (`swapState_deleteAll`) lives in `DualityAdjunction.lean`.
 - `ConstructorAssembly.lean`: the five constructors of. The
 overlap for `A-PRODUCT`, proved for every pair of well-formed factors
 (`product_naturalOrthogonal`, `evalExpr_product_wf`); well-formedness
 for `A-DOUBLE`, `L-TANNER`, and `L-TILE` from the commutation premise
 of their rules; the well-formedness theorem of `L-BALANCED`, which
 takes the overlap as a hypothesis (the overlap is proved in
 `BalancedOverlap.lean`); `n` for the five. Also
 `L-NESTED-CSS`: well-formedness from the premise of its
 rule (`evalExpr_nested_wf`) and `n` (`evalExpr_nested_n`).
 `L-MAPPING-CONE`: well-formedness from the premise of its
 rule (`evalExpr_cone_wf`) and `n` (`evalExpr_cone_n`), plus the rank
 statement `evalExpr_cone_k`. `L-BRUHAT`, `L-MONOMIAL`, and `L-BOOTSTRAP`:
 well-formedness from the commutation premise of their rules
 (`evalExpr_bruhat_wf`, `evalExpr_monomial_wf`, `evalExpr_bootstrap_wf`)
 and `n` (`evalExpr_bruhat_n`, `evalExpr_monomial_n`,
 `evalExpr_bootstrap_n`). The derivation of commutation from thinness for
 `L-BRUHAT` is mechanized on a certified class of finite Coxeter matrices
 and its relabellings (`BruhatCode.lean`, `BruhatLocal.lean`,
 `BruhatFast.lean`, `BruhatFastClass.lean` and `BruhatRelabel.lean`, below)
 (`OBL-BRUHAT-MONOMIAL-BOOTSTRAP`). Outside it the implication is an
 accepted boundary of v1.0.0, hand-derived only (§4.50; maintainer decision
 2026-12-13, recorded in the decision log), and its mechanization is tracked
 as open work.
 - `BruhatCode.lean`: the commutation premise of `L-BRUHAT` for every typed
 input whose Coxeter matrix admits a finite certificate `bruhatCert M O`, a
 decidable check on the matrix and a finite orbit list that reads neither the
 words nor `p` (`bruhat_naturalCommute_of_cert`, `wf_bruhatState_of_cert`,
 `evalExpr_bruhat_of_cert`). The subword weights of a word are a computed
 interval (`subword_interval`), the stored lengths are the descent lengths
 (`stored_length`), and the overlap counts the middle elements of a computed
 length-2 interval (`bruhat_cross`). Its kernel evaluation on concrete
 matrices is retired in favour of `BruhatLocal.lean` (decision 2026-12-11);
 the affine `Ã₁` still fails it (`bruhat_cert_affine_A1_fails`). Infinite
 types, including every affine type, have no finite certificate (spec
 §4.79).
 - `BruhatLocal.lean`: the same conclusion from a cheaper, local certificate
 `bruhatLocalCert M N Ls` on the orbit read as layers by length
 (`bruhat_naturalCommute_of_localCert`, `wf_bruhatState_of_localCert`,
 `evalExpr_bruhat_of_localCert`). Subword sets are closed under computed
 lower covers by induction on the word, from the two cases of the lifting
 property checked one orbit element and one generator at a time
 (`subword_downClosed_L`, `reflectWeight_involutive`); thinness is checked
 from each element downwards (`bruhat_cross_L`). The kernel checks it for
 every finite crystallographic Coxeter matrix of rank at most three, in every
 labelling of its nodes, and for `A₄` (`bruhatLocalCertified_cert`), giving
 `bruhat_naturalCommute_localCertified` and `evalExpr_bruhat_localCertified`
 (spec §4.88).
 - `BruhatFast.lean`: the same conclusion from a certificate on layered data
 `bruhatFastCert M Ls Ts Ms`: the layers of the orbit, one neighbour code per
 element and generator, and one cover mask per element
 (`bruhat_naturalCommute_of_fastCert`, `wf_bruhatState_of_fastCert`,
 `evalExpr_bruhat_of_fastCert`). The covers of an element are those of its
 parent in the descent, moved by the first descent letter, plus the parent
 (`fast_cover_step`, from the definition of the weight of a word); so each
 mask is checked against its parent's, and the masks are proved to select
 the covers the rule reads (`fast_cov`). Thinness is the exclusive or of the
 masks (`selW_parity`). The certificate gives the facts of `BruhatLocal.lean`
 (`localFacts_of_fastCert`). `BruhatFastClass.lean` checks it, one layer per
 theorem, for `D₄`, `B₄`, `C₄`, `F₄` and `A₅` in one labelling each, giving
 `bruhat_naturalCommute_fastCertified`; with the class above it gives
 `bruhat_naturalCommute_certified`, `wf_bruhatState_certified` and
 `evalExpr_bruhat_certified` on `bruhatCertifiedMatrices` (spec §4.96).
 - `BruhatRelabel.lean`: the same conclusion transported, with no further
 certificate evaluation, to every relabelling of the nodes by a bijection that
 keeps the orientation of the edges of label `4` and `6`
 (`localFacts_relabel`, `bruhat_naturalCommute_relabel`,
 `wf_bruhatState_relabel`, `evalExpr_bruhat_relabel`). From the facts a
 certificate yields, every negative coordinate is a descent, by the rank-two
 sign and braid computation (`negative_descends`, `rank2_finite`,
 `altSeq_braid`), and the covers read off any reduced word are the computed
 covers, by the lifting property and thinness (`lift_up`, `delW_reduced`); so
 the descent and covers of a relabelled weight are those of the weight
 (`bLen_relabel`, `rawLC_relabel`). On the certified class this gives
 `bruhat_naturalCommute_relabelCertified`, `wf_bruhatState_relabelCertified`
 and `evalExpr_bruhat_relabelCertified`, covering every labelling of `A₄`,
 `D₄`, `B₄`, `C₄`, `F₄` and `A₅` (`relabelCertified_A4` …
 `relabelCertified_A5`; spec §4.100).
 - `MonomialCode.lean`: the commutation premise of `L-MONOMIAL` holds for
 every input (`monomial_naturalOrthogonal`, `monomial_naturalCommute`), with
 the introduction lemma `evalExpr_monomial_of_typed` and `wf_monomialState`.
 On typed input the natural rows of each sector are independent
 (`monomial_ranks`), and `k = |Γ|` (`monomialState_k`,
 `evalExpr_monomial_k_closed`), which the `ExtDerives` row `instMonomialK`
 reads.
 - `BootstrapCode.lean`: the commutation premise of `L-BOOTSTRAP` follows
 from the typing and the bootstrap equation (`bootstrap_naturalOrthogonal`,
 `bootstrap_naturalCommute`), with the introduction lemma
 `evalExpr_bootstrap_of_equation` and `wf_bootState`. The overlap is the
 number of common components times one coefficient (`bootOverlap_eq`), and
 the equation makes that number even (`bootComponents_even`).
 `L-SHEAF`: well-formedness from the cochain-condition premise of its rule
 (`evalExpr_sheaf_wf`), `n = dim C^i` (`evalExpr_sheaf_n`), and the rank
 statement `evalExpr_sheaf_k`.

`L-CLIFFORD-IMAGE` (admitted 2026-11-27 as a typed expression constructor): the production `cliffordImage` takes
the block size, the symplectic block Cliffords and the stabilizer generators;
its rule's premises are the typing, the split of the image into pure-`X` and
pure-`Z` stabilizers, and the even overlap of the natural rows. Well-formedness,
`n` and the rank form of `k` are `evalExpr_cliffordImage_wf`, `_n` and `_k`,
with the judgment-soundness instances `instCliffordImageN` and `instCliffordImageK`;
the kernel-checked instances `clifford_hadamard4` and `clifford_block4` cover a
Hadamard on four qubits and a non-CSS parent under a two-qubit block Clifford.
 - `ConstructorInstances.lean`: generated by
 `machine/experiments/constructor_lean_instances.py`. Instances of the
 eleven constructors whose Lean states equal the consumer's, by kernel
 `decide`, and `nested_steane_eq_tanner`, the equality of the
 `L-NESTED-CSS` and `L-TANNER` states on the Steane instance. For the
 table productions: `twoblock_s3`, `lift_s3`, and `balanced_s3` over
 `S_3`, two inputs the consumer refuses that fail the Lean typing checks
 (`nonassociative_table_refused`, `balanced_s3_left_action_refused`),
 and `s3_gens_table`, the equality of `gensTable` with the consumer's
 table on two generators of `S_3`. For `L-SHEAF`: `sheaf_torus2` and
 `sheaf_twisted2` on the 2 x 2 torus, and `sheaf_torus2_eq_nested`, the
 equality with the `L-NESTED-CSS` state of the two coboundaries; and
 `twoblock_poly_z7`, `L-GROUP-ALGEBRA` from its cyclic-polynomial
 presentation.
 - `Invariants.lean` / `WellFormedness.lean` — well-formedness (I1–I5).
 - `Soundness.lean` — annotated-judgment soundness metatheorem.
 - `TermSoundness.lean` — the metatheorem over the evaluation of a closed
 term: `Trace` is the chain a command unfolds through, one state per
 primitive step, and `judgment_soundness_of_term` needs no chain
 hypothesis.
 - `ExpandedSoundness.lean` — annotated-term soundness over the expanded
 operation set: the models predicate `ExtModels` / `TermModels` over
 `ExtNat = ℕ ∪ {+∞}`, the metatheorems `ext_judgment_soundness` and its
 `_exact`, `_exact_uncertified`, and `_exact_admissible` instances, seam-
 certificate equality retained as `SeamCertSound` with the `AdmissibleSeam`
 discharge, structural carry rows for `Command.cnotSwap` and all twenty-one
 admitted `StateExpr` constructors (`instCnotSwap*`, `instCone*`,
 `instEmpty*`, `instFree*`, `instPullbackN`, `instPushoutN`,
 `instPairPartitionN`, `instPpScaleN`, `instBruhatN`, `instMonomialN`,
 `instBootstrapN`, `instSheaf*`, `instLiftTableN`, `instTwoblockTableN`,
 `instBalancedTableN`, `instLiftCoset*`), and worked closed-term derivations. For
 `Command.cnotSwap`, `Eval.cnotSwap` carries no output well-formedness
 premise (decided 2026-12-11), so `instCnotSwapWF` covers it through
 `wf_of_eval_all`, which derives the child's well-formedness by
 `wf_cnotSwapState`, as `eval_cnotSwap_k` does; preservation of I1–I5 under an invertible column map `U` (§4.42) is proved in `CnotWellFormedness.lean` (`wf_cnotSwapState`, `eval_cnotSwap_of_wf`). It is the
 expanded-system counterpart of `Soundness.lean` / `TermSoundness.lean`;
 the two derivation systems are documented in their headers and related by
 `DerivesTranslation.lean`.
 - `DerivesTranslation.lean` — the translation between the two derivation
 systems. `Derives.toExt` turns every derivation of `Derives`
 into a derivation of `ExtDerives` on the same chain, over any
 `ExtNat`-valued measure and any seam-certificate policy. The rows agree one
 for one except `min_le_left` and `min_le_right`: `Derives` lets a `min`
 absorb an argument that does not denote, `ExtDerives` reads `min` strictly,
 and the translation of terms (`AExpr.toExt`) drops such an argument. It is
 the literal translation on a term whose atoms all lie inside the chain
 (`AExpr.toExt_eq_literal`). `annTrue_toExt` carries truth across under the
 finite reading of the measure, and `derives_sound_ext` gets the truth of a
 translated derivation from `ext_judgment_soundness`. The translation is
 one-way: `ExtDerives` has more rows, so a non-derivability result for
 `Derives` says nothing about it.
 - `Reachability.lean` — `OBL-ELEMENTARY-CODE-REACHABILITY`
 (`spec/OPERATIONAL_SEMANTICS.md` §4.59). Clause 1 is
 `elementary_generation_complete`: every well-formed state within capacity is
 the value of `m ▷ empty` for a command of `C-SKIP`, single bare-qubit
 `E-EXTEND`, `C-ADD-CHECK`, and `C-SEQUENCE`, up to `SameDisplay` (the same
 namespace as a set, and the same sector and support row by row). Clause 2 is
 `elementary_transition_complete`, with `C-DELETE-CHECK` and `E-PUNCTURE`
 added. `constructor_reachable` applies clause 1 to the value of any state
 expression. `used_subset_of_eval` shows `used` only grows along an evaluation
 of any command, and `exact_reachability_fails` gives two well-formed states
 with the same display that no command joins up to `≡`. `empty_needs_skip`
 shows the generating fragment needs `C-SKIP` at the empty code. The four
 phase lemmas record the one move each uses through the predicate `Uses`.
 Not mechanized: the judgment-completeness statements of §4.59.
 - `FamilyTransitions.lean` — Proposition 7 of §4.59: an
 elementary command that starts at a check-free state and passes only
 through states that display both sectors or neither ends at a check-free
 state (`elementary_step_rowless`, `rowless_trace`, `not_joined_of_rowless`).
 That HGP members have that property (Lemma 3) is mechanized in
 `HgpSectorsTogether.lean`; for lifted members it is hand-derived.
 - `BalancedDescent.lean` — the four-qubit case of Proposition 14 of
 §4.80, by `decide` over bitmasks. `balanced_descent_four_qubits`: for every
 `X` row space (`rref4`, 67 distinct spans) and every independent set of two
 to four vectors (`bases4`) that gives a CSS code not excluded by §4.75,
 Proposition 12 (`relevant4`), some deletion order passes only through
 codes that are, under a qubit permutation, one of 27 certified codes
 (`descends4`). `certs4_realized`: each certified code is the code of the
 value of a recorded `L-BALANCED` input with a group by multiplication table,
 evaluated by `EvalExpr.balancedTable`. Taken as given: Proposition 12 and
 the count of 67 subspaces of `F₂⁴`. §4.80, Lemma 5, the reduction, is in
 `DescentReduction.lean`.
 - `DescentReduction.lean` — Lemma 5 of §4.80, for an arbitrary family `F`
 with a subfamily `F1`. `descent_transition_inside`: two states that
 descend (`Descends F F1`: a member of `F` from which a deletion-only command
 passes only through members and ends in `F1`) are joined, under the H-4
 capacity bound, by an elementary command that ends at a state with the
 target's namespace and displayed rows as a set (`SameRows`) and passes only
 through descending states. `transition_inside_of_all_descend`: if every
 well-formed member descends, `F` is transition complete. Hypotheses: that
 membership depends only on the namespace and the displayed rows
 (`RowInvariant`), and that `F1` is transition complete by paths that mint at
 most as many identifiers as the target has rows (`TransitionInside`; for
 `F_{≤ 1}` this is §4.75, Corollary 5, by hand, which is stated in that
 strong form: same displayed rows as a set, at most `ρ(C₂)` mints). `readd` adds the deleted
 rows back in reverse order and checks the `C-ADD-CHECK` premises;
 `descends_sameRows` and `eq_of_display_eq` (two displayed rows of a
 well-formed state with the same sector and support are the same row, by
 I2) carry descent across `SameRows`. §4.97, Lemma 6:
 `descends_of_delete_step` (every well-formed member descends when each is in
 `F1` or displays a row whose deletion stays in `F`; induction on the number
 of rows in `descends_of_delete_step_le`) and
 `transition_inside_of_delete_step` (with Lemma 5, transition completeness
 from that one-step property). Not mechanized: a membership predicate
 for the balanced family, so no family-level statement about it.
 - `HgpSectorsTogether.lean` — Lemma 3 of §4.59 for `L-HGP`, and
 Proposition 7 applied to it. `hgpState_sectorsTogether`: the value of a
 typed `hgp(H₁, H₂)` displays an `X`-row exactly when it displays a `Z`-row,
 since both sectors' natural rows vanish exactly when both matrices are zero
 (`hgp_x_masks_zero_iff`, `hgp_z_masks_zero_iff`, through
 `sectorRows_constructedState_nil_iff` and `rankBitmasks_eq_zero_iff`).
 `codeEquiv_sector_nil_iff` carries this along `CodeEquiv`, so
 `hgpMember_sectorsTogether` holds for every well-formed `HgpMember`, and
 `hgp_rowless_not_joined`: an elementary command from a well-formed
 check-free state whose `Trace` stays among HGP members ends check-free.
 Not mechanized: the lifted half of Lemma 3 and Corollary 2, which also
 needs the closed form of `k` and the trivial-group reading of `lift`.
 - `XOnlyPaths.lean` — the path half of Corollary 3 of §4.67:
 between two states that satisfy `XOnlyProper` (well-formed, at least two
 qubits, `X`-rows only, fewer rows than qubits), the delete, extend,
 puncture, add path passes only through such states
 (`xOnly_transition_inside`, with the phase lemmas `trace_delete_phase`,
 `trace_rowless_phase`, `trace_add_phase`). That these states are members
 of the balanced family (Proposition 10) is hand-derived, so no family-level
 statement is machine-checked.
 - `RelativeCompleteness.lean` — the finite instance of Proposition 9 of
 §4.67: a split-subset `E-LOCAL-HADAMARD` step whose parent has
 `d = d_X = d_Z = 1` and whose child has `d_X = 2` (`rc_eval`,
 `rc_parent_exact`, `rc_child_exact`, `rc_child_k`), and from every ledger
 sound for the parent the transformer of `propagateGate6K` emits an `X`
 lower endpoint of at most `1` (`rc_split_lower_le_one`). That no other rule
 of the consumer reaches the child's `X` distance is the hand argument of
 §4.67.
 - `RelativeCompletenessFull.lean` — the finite instance of Proposition 13
 of §4.75: an `E-EXTEND` step that adds the qubits `1, 2, 3` and the rows
 `X{0,1,2,3}` and `Z{0,1,2,3}` to the check-free state on one qubit, so the
 parent has `d = d_X = d_Z = 1` and the child, the `[[4, 2, 2]]` code, has
 all three equal to `2` (`rf_eval`, `rf_parent_exact`, `rf_child_exact`,
 `rf_child_k`). From every ledger sound for the parent, the unpriced
 transformer of `propagateGate6K` and the distance-loss transformer
 `extendLossLedger`, for every supplied loss, emit full-distance and sector
 lower endpoints of at most `1` (`rf_extend_lower_le_one`,
 `rf_extend_loss_lower_le_one`), so the reduced-product closure cannot raise
 the full one. That no other rule of the consumer reaches
 the child's full distance is the hand argument of §4.75.
 - `ExactReachability.lean` — Theorem 4 of §4.59:
 `exact_reach_iff`, for well-formed `c1` and `c2`, an elementary command
 evaluates `c1` to a state `≡` to `c2` exactly when `ExactCond c1 c2`
 (history inclusion, the new identifiers being the next canonical mints
 inside the enumeration, and rows with old identifiers unchanged). Necessity
 is `exact_reach_necessary`; sufficiency is `exact_reach_sufficient`, by
 `delete_unshared`, `extend_missing`, `puncture_extra`, and `mint_loop`, the
 last using `add_target_row` and `burn_one`. `wf_reframe`: a well-formed
 display stays well-formed over any namespace containing its supports.
 - `ConstrainedReachability.lean` — constrained reachability
 (`spec/OPERATIONAL_SEMANTICS.md` §4.77). `Along φ m s t`: `m`
 evaluates `s` to `t` and every visited state satisfies `φ`;
 `ConstrainedReach` adds agreement on display with the target. A predicate
 preserved by every move holds along every path from a state satisfying it
 (`along_forward`), and one reflected by every move along every path to such a
 state (`along_backward`). The §4.17 path stays inside `k ≥ k0` and `w ≤ w0`
 (`kernel_valley_reach`, `kernel_k_ge_reach`, `kernel_w_le_reach`), and the
 §4.59 path inside `w ≤ w0` (`elementary_w_le_reach`). A kernel path with
 constant `k` does not move (`along_kernel_k_frozen`). An add-then-delete
 kernel path keeps `d ≥ t` (`along_add_then_delete`), and along a kernel path
 with `d_σ ≥ t` the σ-stabilizers of weight below `t` persist
 (`lowWeight_persists`). On one qubit, `X₀` reaches `Z₀` but not under
 `k ≤ 0` (`k_le_zero_counterexample`) nor under `d ≥ 2`
 (`distance_counterexample`); on five qubits, two states with `k = 2` and
 `d = 2` are reachable but not under `d ≥ 2`
 (`distance_counterexample_five`, decided on the explicit states). The
 `k`-band theorem (Theorem 4) and the
 reordering propositions beyond one row are hand-derived only.
 - `ConstrainedDetour.lean` — constrained reachability, continued
 (`spec/OPERATIONAL_SEMANTICS.md` §4.81). For a predicate
 reflected by deletions and preserved by additions, such as `d ≥ t`, a
 delete-then-add path stays inside it iff its valley does
 (`along_valley_iff`, `along_delete_then_add_dist`), and an add-then-delete
 path iff its endpoints do (`along_peak_iff`, `along_add_then_delete_dist`).
 For one deletion and one addition in the same sector, add-then-delete
 applies iff delete-then-add applies and the added support is outside the
 sector span (`add_delete_applicable_iff_same`); `detour_one_row` is the
 one-row detour characterization under `d ≥ t`. `swap_witness` replays
 §4.77, Example 3, and `exchange_blocked` is a basis exchange that no
 reordering rescues, both by `decide`. A bound on any maximum over the
 displayed supports, in particular `r ≤ r0` in a fixed layout, restricts
 neither kernel nor elementary reachability beyond its endpoints
 (`kernel_dispMax_le_reach`, `elementary_dispMax_le_reach`,
 `kernel_r_le_reach`, `elementary_r_le_reach`).
 - `ConstrainedExchange.lean` — constrained reachability, the exchange
 normal form (`spec/OPERATIONAL_SEMANTICS.md` §4.90). The exact
 distance reads only the namespace list and the display
 (`exactDistanceExt_le_of_display`, `distAtLeast_of_display`). §4.81,
 Lemma 5, at every threshold: the valley of one deletion has `d ≥ t` in the
 deleted row's sector iff the state does and every vector of
 `ρ + span(C_τ ∖ ρ)` has weight at least `t` (`valley_dist_same`), and in the
 opposite sector iff the state does and every vector orthogonal to `C_τ ∖ ρ`
 with odd overlap with `ρ` has weight at least `t` (`valley_dist_opp`); at
 `k = 0` these two bounds decide an exchange (`exchange_valley_iff`). §4.81,
 Proposition 5, under the capacity bound: a delete-then-add command reaches
 the display of `c2` with `d ≥ t` throughout iff the state that keeps a
 longest prefix of that display, as a sublist of the rows of `c1`, has
 `d ≥ t` (`one_valley_iff`; `delete_to_sublist` reaches it). Raising a
 valley, path half: a one-row detour `delete a; add b` is replaced by
 `add y; delete a; add b; delete y`, which keeps a predicate preserved by
 additions and read off the display, and ends at the same display
 (`along_raise`, `along_raise_dist`); the choice of `y` and the normal form
 itself (Theorem 10) are hand-derived only. Example 7: a five-qubit pair
 joined under `d ≥ 2` by a four-phase path (`four_phase_witness`, by
 `decide`) and by no delete-then-add or add-then-delete command
 (`four_phase_no_valley`, `four_phase_no_peak`, proved for every command of
 the two shapes from `deletions_rows` and `additions_rows`).
 - `DerivabilityFragment.lean` — decidability of derivability for a
 standalone model of the `Derives` rules without `minOf` and without the
 instance rules: base edges, reflexivity, `=`-symmetry, label-joined
 transitivity. `der_iff` reduces `Der B l x y` to membership in a finite
 saturation, and stability is reached within the candidate count. The
 decision instance runs `fastFix`, a saturation that generates each step from
 pairs and stops at the first step that adds nothing (`der_iff_fast`).
 - `DerivabilityMeet.lean` — the same for `≤` with the three `minOf` rules
 added, by deciding on canonical atom lists (`der_iff_le`). Neither module
 links its model to `Derives` itself; the instance rules and `Nat`-truncated
 `sub` stay outside.
 - `DerivesDecision.lean` — the order sentences (`Ann.le`, `Ann.eq`) of
 `Derives` itself. `derives_le_iff` and `derives_eq_iff`: for a list `B` of
 exactly the chain's instance facts (`BaseSpec`), derivability equals a
 syntactic normal form, so transitivity through `minOf` middle terms is never
 needed. `instBase` builds `B` from the finite candidate list `cands`, so the
 two sentences are decidable whenever `Inst` is. The `Ann.wf` sentences are
 treated in `WfDecision.lean`.
 - `StepRecognition.lean` — decides `Inst`: `Eval` inverted on `skip`,
 `delete`, `addStab`, and `graft` (`eval_*_iff`), their parameters recovered
 from finite candidate lists, and `inst_iff`. With it the order sentences of
 `Derives` are decidable for every chain, with no hypothesis
 (`decLeChain`, `decEqChain`). The `gen` premises over the Gate 6 and later
 commands are not decided.
 - `GenDecision.lean` — the `Ann.gen` sentences of `Derives`. The `gen*`
 rules split into seven sources (`GSrc`) and twelve transports (`GTr`), and
 `derives_gen_iff` proves `Derives` on a `gen` sentence equal to their
 closure `GenR`, so `gen` derivability does not read the distance measure.
 `mem_reach`: for any finite candidate cover, a forward pass over the chain
 (`reach`) computes exactly the derivable claims, so the refutation that no
 derivation closes is a finite computation. `displayCover_spec`: the
 displayed rows are such a cover on an evaluation chain with a well-formed
 head.
 - `MixedPolarity.lean` — mixed opposite-polarity distance chains
 (`OPERATIONAL_SEMANTICS.md` §4.65): an addition step between two positions
 leaves `d_b ≤ d_a` underivable and a deletion step leaves `d_a ≤ d_b`
 underivable (`not_derives_le_of_add`, `not_derives_le_of_del`,
 `mixed_not_derivable`), by an integer valuation that satisfies every
 instance fact under the normal form of `DerivesDecision.lean`; eight
 four-qubit chains, checked by `decide`, on which each sector distance
 falls and rises in each order; and `restore_exactDistance?`, the equality
 across a deletion followed by the addition of the same sector and support.
 - `GenStepRecognition.lean` — decides the `gen` premises `GTr` and
 `GSrc`: `Eval` inverted on `extend`, `peel`, `puncture`, both Hadamard
 rules, `rebase`, `cnotSwap`, `split`, and `relabel`, each command's
 parameters drawn from a finite candidate list (`cover_*`), and `gtr_iff`,
 `gsrc_iff`. `GTr` is decidable outright; `GSrc` and the `gen` sentences
 (`decGenChain`) are decidable given a decision for the `decouple` source
 premise (`DecoupleSrc`), which quantifies over gate lists, torus periods, and
 certificate matrices with no size bound. `DecoupleStep.lean` and
 `DecoupleDecision.lean` supply that decision.
 - `WfDecision.lean` — the `Ann.wf` sentences of `Derives`.
 `derives_wf_iff`: `Ann.wf j` is derivable exactly when `j = i + 1` for a
 chain position `i` at which `skip`, some `delete`, some `addStab`, or some
 `graft` relates the states at `i` and `i + 1`. `decWfChain` decides them on
 every chain, with no hypothesis.
 - `GenCover.lean` — a `gen` cover from the rules' syntax. `synCover` is the
 displayed rows at each position and the transport images (`trImg`) of the
 cover at the position before; `synCover_spec` proves it a cover on every
 chain, without soundness. `decGenAll` decides the `gen` sentences on every
 chain given a decision for `DecoupleSrc`.
 - `DecoupleStep.lean` — `eval_decouple_state`: an `E-DECOUPLE` step
 determines its child state. `decoupleSrc_iff` splits `DecoupleSrc s t c` into
 the step predicate `DecoupleStep s t` and a decidable row check on `t`, so
 `decGenStep` decides the `gen` sentences on every chain given only a decision
 for `DecoupleStep`.
 - `DecoupleDecision.lean` — decides `DecoupleStep` (`decDecoupleStep`), so
 `decGen` decides the `gen` sentences on every chain with no hypothesis.
 `decoupleStep_iff`: a step exists exactly when one exists with parameters
 from finite candidate lists. Periods equal to `1` are dropped together with
 the matching exponent coordinate (`drop_one`, `normalize`), so the periods
 are bounded by the namespace size. The step reads its gates only through the
 label-level circuit's action on the labels below a bound (`label_lt`,
 `apply_local`), recorded in a finite `table`; exponents reduce modulo the
 periods, and a repeated prefix table can be cut out of a `sum` gate's
 exponent list and of the gate list (`shorten`, `gates_short`,
 `decoupleU_eq_of_peq`). If any certificate works, the maximal one does
 (`maxRows`, `cert_max`), its entries reduced and shortened the same way. The
 candidate lists are astronomically large: decidability, not a procedure.
 - `Locality.lean` — the display-derived properties of `design/SCOPE.md` §3
 that the sentence language does not name: the maximum stabilizer weight
 (`maxWeight`), the interaction radius relative to a layout (`radius δ`), and
 connectivity of the combined Tanner graph (`Conn`). The layout is a parameter
 `δ` beside the state, not a state field. Carry rows across `C-SKIP`,
 `C-DELETE-CHECK`, `C-ADD-CHECK`, `C-DIRECT-SUM`, and sequences of these
 (`dispMax_kernel`), plus `maxWeight_relabel` and the global Hadamard. The
 `E-GRAFT` radius bound of §4.21 is `radius_graft_le` under a relaxed triangle
 inequality: `r' ≤ 2r` for a metric (`radius_graft_le_two_mul`), and
 `r'² ≤ 4r²` for squared Euclidean distance of integer coordinates
 (`relaxedTriangle_sqDist`). Honesty passes to sub-namespaces
 (`honest_sublist`, `honest_graft`). Tanner rows of §4.22 are stated on the
 connection relation: `conn_add`, `conn_add_new`, `conn_of_delete`, and
 `directSum_not_conn`.
 - `Tanner.lean` — the Tanner component count `κ` (`components`), defined
 without choice as the number of nodes with no earlier node reachable within
 `|nodes|` steps. `reachB_full_iff`: on a placed state that bounded
 reachability is `Conn`, so `components_eq_conn` shows `κ` counts connected
 components. Rows: `components_skip`, `components_add_le` (`κ' ≤ κ`),
 `components_delete_ge` (`κ ≤ κ'`, well-formed parent),
 `components_directSum` (the exact count `κ = κ_A + κ_B` on well-formed
 disjoint factors), `components_directSum_ge_two` (`κ ≥ 2` for nonempty
 well-formed factors), and `components_hadamard` (global Hadamard).
 - `TannerMoves.lean` — the Tanner rows outside the kernel
 (`spec/OPERATIONAL_SEMANTICS.md` §4.86): `components_relabel` (`P-RELABEL`
 keeps `κ`, §4.56) and `components_split_ge_two` (`κ' ≥ 2` after `E-SPLIT`
 with both parts nonempty, §4.48), through `two_le_components_of_not_conn`.
 - `ConstructorProperties.lean` — constructor property rows
 (§4.86): `k` by rank bookkeeping for `PP-SCALE` (`evalExpr_ppScale_k`),
 `A-DOUBLE` with any wiring (`evalExpr_double_k`, `evalExpr_double_k_gen`) and
 the table forms (`evalExpr_liftTable_k`, `evalExpr_twoblockTable_k`,
 `evalExpr_balancedTable_k`); `w = L` for `PP-SCALE` (`evalExpr_ppScale_w`);
 `w`, `κ`, `r` of `L-EMPTY` and `L-FREE` (`evalExpr_empty_w`/`_kappa`/`_r`,
 `evalExpr_free_w`/`_kappa`/`_r`, with `κ = |Q|` for `L-FREE`); and
 `w' ≤ w` for `A-QUOTIENT` (`quotientState_w_le`; the evaluation form
 `evalExpr_quotient_w_le` and `evalExpr_double_k_gen` are in
 `ExpandedSoundness.lean`). These cells are the `ExtDerives` rows `instPpScaleK`, `instPpScaleW`, `instDoubleK`, `instLiftTableK`, `instTwoblockTableK`, `instBalancedTableK`, `instEmptyW`, `instEmptyKappa`, `instFreeW`, `instFreeKappa`, `instQuotientW`;
 the `r = 0` cells stay theorems.
 - `QuotientCommute.lean` — §4.58 Lemma B (§4.86):
 `quotient_commute` derives the commutation of the projected rows from a
 well-formed parent, typing, freeness and invariance; `wf_quotientState` is
 output well-formedness without it, and `evalExpr_quotient_wf` is proved
 through it. `EvalExpr.quotient` and `denoteExpr` no longer carry the
 commutation premise (maintainer decision 2026-12-11);
 `evalExpr_quotient_of_premises` is the rule's evaluation.
 - `PeelUnit.lean` — §4.61 Theorem 1 (§4.86):
 `exactDist_peel_unit`, `E-PEEL` carries every exact distance when the unit
 vector of the peeled qubit lies in the selected row space
 (`peelUnitBool`). Its row is `ExtDerives.instPeelUnit`, through the law
 `peel_unit_eq` of `ExtMeasureLaws`.
 - `ConeDistanceCell.lean` — the `L-MAPPING-CONE` conditional cell of §4.41
 (§4.86): `coneConditionalLedger_sound`, in the shape of the
 §2g.1 cells of `PricedInterval.lean`, with `min(D_B, D_A) ≤ d_Z` as its
 hypothesis. The relation itself is hand-derived (§4.41) and not
 mechanized; the theorem mechanizes the cell's shape.
 - `Gate6Locality.lean` — the §2d.5 and §2n cells after `E-GRAFT`: `w' ≤ w`
 and `r' ≤ r` for split-subset Hadamard, `E-PEEL`, `E-PUNCTURE` and `E-SPLIT`;
 the recomputed `P-REBASE` values (`radius_rebase`, `maxWeight_rebase`);
 `E-EXTEND` under a supplied layout agreeing on `Q` (`radius_extend`);
 `E-GLUE` under a merged layout agreeing with each factor (`radius_glue`,
 `maxWeight_glue`); and `P-RELABEL` under the transported layout
 (`radius_relabel`).
 - **Sentences.** `Field` (`Soundness.lean`) has `w`, `r` and `kappa`. `w` and
 `kappa` read the display; `r` reads through the supplied measure, because the
 radius depends on the layout, which is ledger data beside the state, and
 `withLayout δ dMeasure` reads `r` as `radius δ`. `Derives` and `ExtDerives`
 have the kernel rows `instDeleteW`, `instAddW`, `instDeleteR`, `instAddR`,
 `instDeleteKappa` and `instAddKappa`, covered by `judgment_soundness` and
 `ext_judgment_soundness`. `MeasureMonotone` and `ExtMeasureLaws` gain the
 radius directions; `measureMonotone_withLayout` proves them for every layout,
 so `judgment_soundness_withLayout` has no hypothesis on `r`. The `ExtDerives`
 `P-REBASE` carry row now requires `Field.isSpan`, because rebase recomputes
 `w`, `r` and `κ`. The decision modules (`DerivesDecision.lean`,
 `StepRecognition.lean`) cover the new rows. The `E-GRAFT`, direct-sum and
 Gate 6 cells are theorems about `Eval`, not `Derives` rows.
 - `FamilyPaths.lean` — Theorem 3 and Proposition 5 of §4.59.
 `expressivity`: a well-formed state is expressed, up to `SameDisplay`, by a
 term `m ▷ empty` of the generating fragment exactly when it displays at most
 `totalIdentifiers` rows. `evalTerm_rows_le` and `expressivity_of_term`: the
 value of any closed term is well-formed, has at most that many rows, and is
 so expressed, under the hypothesis that the value of the term's expression
 has its identifier history inside the enumeration. That hypothesis is proved
 for `empty` only (`evalExpr_empty_used_within_capacity`).
 `elementary_transition_inside` and `elementary_transition_inside_ge`: the
 elementary path between two well-formed states can be taken so that every
 state of its `Trace` is well-formed and has at least as many qubits as the
 source or the target. Not mechanized: the identification of a named family
 with `CSS_{>= c}` (`spec/TAXONOMY.md`, derivation (U)), so no family-level
 statement is machine-checked.
 - `HgpNonReachability.lean` — Proposition 6 of §4.59.
 `hgp_not_elementary_transition_complete`: no elementary command evaluates
 the value of `hgp([1], [1])` to a state with the code of `hgp([0], [0])`
 while every state of its `Trace` is a member of the HGP family. Membership
 is `HgpMember`: some `hgp(H₁, H₂)` evaluates to a state that is `CodeEquiv`
 to the given one, that is, a bijection of the qubits carries each sector's
 row space onto the other's. `codeEquiv_weightSig` shows `CodeEquiv`
 preserves the qubit count and the row weights of a state with at most one
 row per sector. `hgp_small_sigs` is the finite part: a kernel-checked
 `decide` (not `native_decide`) over the 26 binary matrices with at most two
 rows and two columns. `hgpMember_11` and `hgpMember_00` show both endpoints
 are members. `machine/experiments/hgp_transition_search.py` enumerates the
 same cases in the consumer and is a cross-check, not the proof. Not
 mechanized: any statement for members with `k ≥ 1` or above a size.
 - `CommandEquivalence.lean` — observational equivalence of commands
 (`spec/OPERATIONAL_SEMANTICS.md` §1b, §4.66). `CmdEquiv` (results
 up to `≡`, partiality counted) and the finer `CmdAgree`, both equivalence
 relations, with `seq` congruence on the right of a kernel command
 (`cmdEquiv_seq_right`, via `kernelCmd_preserves_wf`). Sound laws: skip
 identity, associativity, and unconditional order-independent deletion
 (`cmdAgree_delete_delete`). Refuted on concrete states: add-then-delete as
 `skip`, delete/add commutation (`W8`, and the mint-binding case), and
 opposite-sector add/add commutation. The failure law
 (`cmdEquiv_of_neverDefined`) with an instance no existing law derives, and
 the flattening normal form (`cmdAgree_ofAtoms_atoms`). Congruence on the
 left, the derivation system, the missing law, and the two decidable
 fragments are in `EquivalenceLaws.lean`.
 - `PunctureHolePrice.lean` — the `E-PUNCTURE` hole-price cell
 (`OBL-PUNCTURE-HOLE-PRICE`), conditional on its relation in the shape of
 `gate6_interval_soundness`: `punctureHoleLedger` and
 `puncture_hole_price_interval_soundness`, from the premise `HoleRelation`
 for the given step, and its exact-distance instance
 `puncture_hole_price_interval_soundness_exact`. The relation and the
 supplied minima are not proved.
 - `RelabelLedger.lean` — the exact `P-RELABEL` carry of §4.56: the
 transported state has the parent's logical vectors (`logicalVectors_relabel`),
 so every exact distance is unchanged (`exactDistance_relabel`,
 `exactDist_relabel`). `propagateRelabelK` carries the ledger across `relabel`
 and is `propagateGate6K` elsewhere; `relabel_interval_soundness_exact` is its
 soundness for the exact distance, and
 `propagateRelabel_refines_propagateGate6` its comparison with the reset.
 - `RelabelGraft.lean` — the `E-GRAFT` clause of `OBL-PRESENTATION-CONJUGATION`
 (`relabel_graft_comm`, from `eval_graft_relabel` / `eval_graft_of_relabel`):
 `graft_{q,τ,ids} ; relabel_{σ|Q∖q}` and `relabel_σ ; graft_{σq,τ,ids}` have
 the same evaluations on a well-formed state, for `σ` applicable and
 `q ∈ Q`. It rests on the state identity `relabelState_graftState` and on
 `coverage_relabel_iff` and `stateK_relabelState`, which need no
 well-formedness, only supports inside the namespace.
 - `KernelPermutation.lean` — the §4.10 permutation cases over `Eval`, with
 their applicability premises (`OBL-CROSS-SECTOR-PERMUTATION`).
 Delete/delete: `eval_delete_delete_iff`, `delete_delete_applicable_iff`.
 Delete/add: `delete_add_results_eq` (both orders apply ⇒ equal results, any
 sectors), `eval_add_delete_to_delete_add` (no reverse single-order case when
 the deleted identifier is not the minted one), `delete_add_applicable_iff`
 and `delete_add_case3_iff` (for a row of the opposite sector, Case 3 is
 exactly delete-then-add applying with an anticommuting support), and
 `delete_add_cases`. Add/add, in corrected form: `add_add_applicable_iff`,
 `add_add_applicable_comm` (no Case 3), `add_add_not_applicable_of_odd`
 (Case 4), and `add_add_results_transpose` (when both apply, the results are
 `≡`-equal after transposing the two minted identifiers and are never
 `≡`-equal themselves).
 - `DeleteQuotient.lean` — the `C-DELETE-CHECK` part of the §4.39
 logical-sector quotient clause, on representatives. No
 quotient type is built; a class is a representative and the class
 relation is span membership of the sum. Same sector:
 `deleteQuot_normalizer_same`, `deleteQuot_class_project`, `deleteQuot_kernel`,
 `deleteQuot_kernel_nonzero`, `deleteQuot_promoted`. Opposite sector:
 `deleteQuot_stab_other`, `deleteQuot_normalizer_other_mono`,
 `deleteQuot_ell_descends`, `deleteQuot_normalizer_other_iff`,
 `deleteQuot_exposed_exists`, `deleteQuot_exposed_logical`,
 `deleteQuot_exposed_coset`, `deleteQuot_surviving`, and
 `deleteQuot_conjugate_pair`. The orthogonality lemma is
 `inSpanRows_or_dual`, restated as `double_dualCode_spanCode`
 (`(W^⊥)^⊥ ⊆ W`). Not mechanized: a quotient type, class counts, and the
 direct-sum and addition parts of §4.39.
 - `EquivalenceLaws.lean` — command equivalence, continued
 (`spec/OPERATIONAL_SEMANTICS.md` §4.69). Kernel evaluation
 respects `≡` on well-formed states (`kernelCmd_eval_respects`, from
 `canonicalMint_congr` and the qubitwise span characterization
 `inSpanRows_rowVector_iff_comboAt`), so `CmdEquiv` is a congruence on both
 sides of kernel commands (`cmdEquiv_seq_left`, `cmdEquiv_seq`). The
 derivation system `LawDerivable` (skip identity, associativity, deletion
 commutation, the failure law, closed under equivalence and congruence) is
 sound (`cmdEquiv_of_lawDerivable`), and each derivable pair is a pair of
 never-defined commands or agrees with the same addition list
 (`lawInvariant_of_lawDerivable`). A missing law: two opposite-sector
 additions whose rows a forcing context retires commute
 (`cmdAgree_retiredSwap`) but are not derivable
 (`not_lawDerivable_retiredSwap`), so the laws are not complete on the kernel
 fragment (`lawDerivable_not_complete`); the semantic schema it instantiates is
 `cmdAgree_retiredSwap_schema`, and late retirement does not suffice
 (`not_cmdEquiv_lateSwap`). Deletion-only fragment: normal form
 `cmdEquiv_deleteOnly_iff`, decision `deleteOnlyEquivB_iff`, completeness
 `lawDerivable_of_cmdEquiv_deleteOnly`, through a well-formed probe displaying
 any duplicate-free identifier list (`probeState_wf`). Addition-only fragment:
 normal form `cmdEquiv_addOnly_iff`, completeness
 `lawDerivable_of_cmdEquiv_addOnly`, the empty-probe reduction
 `exists_eval_iff_probe`, and decision `addOnlyEquivB_iff`. Not mechanized: a
 decision procedure for `CmdEquiv` on the whole kernel fragment, and a
 complete axiomatization there.
 - `StabilizerSort.lean` — line `stdStab-1` (admitted 2026-12-11;
 `spec/STATE_MODEL.md` §7, `spec/OPERATIONAL_SEMANTICS.md` §4.83). The
 stabilizer sort `StabState` beside `CodeState`, with J1, J2 and the
 list-level J3–J4. The embedding `embedCSS`: `j1_embedCSS_iff`, `embedCSS_k`,
 and `embedCSS_injective` on nonempty rows, with `embedCSS_not_injective`
 without that condition. `X-SYMPLECTIC-DOUBLE` as the retained display
 `symplecticDoubleState`: `wf_symplecticDoubleState`, `n' = 2n`, `k' = 2k`,
 and `symplecticDouble_distance` (`d ≤ d' ≤ 2d` against `exactDistance?` of
 the child). `X-SYMPLECTIC-HALVE` in paired coordinates, `halveState`:
 isotropy, `n/2`, `k/2`, `halveState_distance` (`d' ≤ d ≤ 2d'`) and
 `halve_exactDistance_X_eq_Z`; `halveBy π` for ordered halving data. Witness
 transport across both moves (`doubleWitness_sound`, `halveWitness_sound`).
 `XEval`, a two-sorted relation lifting `Eval`, and `xeval_cssOnly_iff`, its
 conservativity over the CSS fragment. `StabState.signs_consistent`: under J2
 no product of signed rows is `-I`, for any signs. `XCommand` also carries
 the stabilizer-sort kernel commands `sskip`, `sdelete`, `sadd` (admitted
 by maintainer decision of 2026-12-11), whose properties are
 `StabilizerKernel.lean`.
 - `StabilizerSigns.lean` — the sign facts that license the signless
 stabilizer sort (`spec/OPERATIONAL_SEMANTICS.md` §4.83 (8)): every element
 of a signed group is a subset product (`inGroup_subsetProduct`), no element
 is `-I` (`inGroup_ne_minusI`, `StabState.signedGroup_consistent`), the
 syndrome map of independent vectors is onto (`exists_dual`), any two sign
 assignments are conjugate by a Pauli operator (`signs_conjugate`,
 `inGroup_conjugate`), and `n`, `k`, `w`, `d` do not depend on the signs
 (`inGroup_vec_iff`, `commutes_inGroup_iff`, `signedLogical_iff`,
 `StabState.sign_independence`). The statements are about a written-out phase
 model (`PhasedPauli`, `pmul`); its bridge to the Pauli group of the finite
 operator model is `StabilizerPauliBridge.lean` (2026-12-13).
 - `SymplecticHalving.lean` — `X-SYMPLECTIC-HALVE` along arbitrary ordered
 halving data (`spec/OPERATIONAL_SEMANTICS.md` §4.83 (6), (9)): the relabeling
 to paired order preserves I2, `k` and both exact sector distances
 (`I2_pairedState`, `stateK_pairedState`, `exactDistance?_pairedState`); the
 halved state satisfies J1–J4 for every applicable transition
 (`halveBy_wellFormed`, `xeval_shalve_wf`); and the `n`, `k` and distance
 cells hold against the parent (`halveBy_n`, `halveBy_k`,
 `halveBy_distance`, `halveBy_exactDistance_X_eq_Z`).
 - `StabilizerKernel.lean` — the stabilizer-sort kernel of line `stdStab-1`
 (`spec/OPERATIONAL_SEMANTICS.md` §2, *Stabilizer-sort kernel rules*, and
 §4.92 (1)–(5), (8), (9)). The dimension bound `dim S ≤ n` from J1
 through the doubling (`StabState.vrank_le`) and `dim S` = number of rows
 under J2 (`StabState.vrank_eq_length`). Output well-formedness, `n` and `k`
 of deletion, addition and the direct sum (`wf_stabDeleteState`,
 `stabDeleteState_k`, `wf_stabAddState`, `stabAddState_k`,
 `wf_stabDirectSumState`, `stabDirectSumState_k`, `stabEvalExpr_wf`), at the
 evaluation level `xeval_sdelete_wf`, `xeval_sadd_wf`, `xeval_sskip_iff`, and
 single-valuedness. Sequencing across sorts: `xeval_xseq_assoc`, the skip
 laws `xeval_sskip_xseq` and `xeval_xseq_sskip`, sort typing `XTyped` with
 `xeval_typed` and `xtyped_xseq_assoc`. Fragment exclusion:
 `cssOnly_crossFree`, the `not_cssOnly_*` theorems, and `xeval_css_not_stab`,
 `xeval_sdouble_not_css`, `xeval_shalve_not_stab`, `xeval_stabKernel_not_css`.
 `PauliDistExt` reads the Pauli distance in `ExtNat`.
 - `StabilizerEmbedding.lean` — items E2 and E4 of the embedding relation
 (`spec/OPERATIONAL_SEMANTICS.md` §4.92 (6), (7)): `j2_embedCSS_iff` (J2 of
 the embedding iff I2, on repeat-free identifiers) through the splitting
 lemma `inSpan_image_iff`, and `embedCSS_pauliDist` (the Pauli distance of the
 embedding is `min (d_X) (d_Z)` in `ExtNat`) through
 `embed_pauliLogical_iff`. The span case split is decided by
 `inSpanRowsBool`, so `Classical.choice` is not used.
 - `SymplecticIntervals.lean` — interval soundness and weight cells of the two
 cross-sort commands (`spec/OPERATIONAL_SEMANTICS.md` §4.92 (10)–(12),
 `spec/JUDGMENT_LAYER.md` §2o): `doubleT_sound` and `doubleT_monotone` (the
 doubling transformer `[L, U] ↦ [L, 2U]` in the S2 schema), `sdouble_step`,
 `sdouble_interval_sound`, `halveBy_none_iff`, `halveBy_ext_X_eq_Z`
 (`d_X = d_Z` including `+∞`), `shalve_interval_sound` (meet, then
 `[⌈L*/2⌉, U*]`), and the weight cells `symplecticDouble_maxWeight_le`
 (`w' ≤ 2 w`) and `halveBy_maxWeight_le` (`w' ≤ w_X`). The Pauli-model
 bridge is `StabilizerPauliBridge.lean`.
 - `StabilizerCells.lean` — Pauli-distance and weight cells of the
 stabilizer-sort kernel (`spec/OPERATIONAL_SEMANTICS.md` §4.94; cells signed
 off 2026-12-12): `dist_le_of_logical_imp`, `pauliDistExt_unique`,
 `stabSkip_dist`; deletion `stabDelete_dist` (`d' ≤ d`, `d' ≤ |g|`, via
 `deleted_row_logical`) and `stabDelete_interval_sound`; addition
 `stabAdd_dist` (`d ≤ d'`) and `stabAdd_interval_sound`; direct sum
 `stabDirectSum_dist` (`d = min (d₁, d₂)`, via `split_logical`, `lift_left`,
 `lift_right`) and `stabDirectSum_interval_sound`; weights
 `stabDelete_maxWeight_le`, `stabAdd_maxWeight`, `stabDirectSum_maxWeight`;
 and the lower doubling bound `symplecticDouble_maxWeight_ge` (`w ≤ w'`,
 through `double_retains_row`).
 - `StabilizerAudit.lean` — re-discharge evidence for the stabilizer-sort
 kernel (`spec/OPERATIONAL_SEMANTICS.md` §4.95): partial-inverse laws
 (`xeval_add_then_delete`, `xeval_add_then_delete_result`,
 `add_then_delete_used_grows`, `xeval_delete_then_add`,
 `delete_then_add_span_iff`), direct-sum laws (`stabDirectSum_assoc`,
 `stabDirectSum_comm_equiv` with `StabEquiv`), the deletion clause of the
 frame law, applicability included (`stab_frame_delete_applicable`,
 `stab_frame_delete_not_both`, `xeval_stab_frame_delete_left`,
 `xeval_stab_frame_delete_right`, with the state equalities
 `stab_frame_delete_left`, `stab_frame_delete_right`), and
 single-polarity transport (`AddChain`, `DeleteChain`, `addChain_dist`,
 `deleteChain_dist`).
 - `StabilizerPauliBridge.lean` — `OBL-STDSTAB-1-CONTRACT` item 7
 (`spec/OPERATIONAL_SEMANTICS.md` §4.101.1): the phase model of
 `StabilizerSigns.lean` read in the finite operator model of
 `PauliModel.lean`. `toPauli` sends `pmul` to the operator product
 (`toPauli_pmul`, `act_pmul`, `act_pauliId`, `act_pauliMinusId`); the
 representation is faithful on normal forms when `1 ≠ 0` (`eqv_of_act_eq`,
 `eq_of_act_eq`); phase-model commutation is operator commutation
 (`anticommutes_toPauli`, `pmul_comm_iff_act`); and the sign facts read on
 operators (`StabState.signedGroup_act_ne_neg`, `signs_conjugate_act`). No
 phase map `ζ` enters. The instance `R = ℂ` stays the hand step of §4.93,
 Proposition 1.
 - `KernelDecision.lean` — failure decided on the whole kernel fragment
 (`spec/OPERATIONAL_SEMANTICS.md` §4.73). A kernel command runs
 on some well-formed state iff it runs on one of the generic probes
 `genProbe QA U`, for `U` a subset of `[0, M)`, with `M` bounding the deleted
 literals (`exists_eval_iff_kernelDefinedB`). A probe has one `X` row per
 identifier of `U`, each on a private qubit, and `used = U`. The proof is the
 simulation `kRun_sim`, through the invariant `Sim`: binding class
 `bindingClass`, mint comparison `mint_low_eq` / `mint_high_eq`, and generic
 rows dropped from span witnesses by `comboAt_drop_private`. Decision
 `neverDefined_kernel_iff` and `neverDefinedKernelDecidable`, with instances
 checked by `decide` (`neverDefined_deleteAddDelete`,
 `not_neverDefined_addDelete`, `kernelDefinedB_lateRight`,
 `kernelDefinedB_retiredSwapLeft`). The finite-probe reduction of `CmdEquiv`
 (§4.73 Theorem 8) is in the `KernelEquiv*` modules below.
 - `KernelEquivCore.lean` — runs and spans for Theorem 8
 (`spec/OPERATIONAL_SEMANTICS.md` §4.78). The total result `kRes`
 of an atom list (`eval_kAtoms_iff`), agreement on one input `KAgree`, which
 is decidable through the Boolean test `equivB` for `≡` (`equivB_iff`),
 `CmdEquiv` as agreement on every well-formed input (`cmdEquiv_iff_kAgree`),
 and agreement transported along `≡` (`kAgree_of_equiv`). Spans as qubit
 predicates `InSpanF`, with closure, transitivity, the split over `A ++ B`
 (`inSpanF_append_split`), and the disjointness of the spans of two disjoint
 parts of an independent family (`inSpanF_disjoint`); overlap parity is
 linear (`cnt_combo_even`).
 - `KernelEquivMerge.lean` — Theorem 8, Reduction 1 (§4.78). Kept rows in
 front (`withBG`, `kRes_withBG`), domination by rows in the span of the kept
 rows (`kRunOK_dom`), the merged row (`mergedRow`), and `reduction1`: a
 disagreement survives with at most one kept row.
 - `KernelEquivCompress.lean` — Theorem 8, Reduction 2 (§4.78). Patterns of
 the high qubits (`pat`), the parity-preserving layout (`layOf`,
 `mem_expand_layOf`, `xorl_expand_layOf`, `length_compE_le`), the compressed
 state `compState`, the key equivalence `zero_iff_tau`, the two-way
 simulation `kRun_rel2`, and `reduction2`: a disagreement survives on a
 well-formed state with namespace below `QA + 2 · 2ⁿ`.
 - `KernelEquivIds.lean` — Theorem 8, Reduction 3 (§4.78). Mint streams
 (`mintList`, `mintAt`) and the mints of the reduced used set
 (`mintAt_reduced`), runs against an explicit mint stream (`kRun_bridge`,
 `mRunOK`, `mRes`), renaming identifiers (`mRun_ren`), the renaming `phi`
 (`phi_lit`, `phi_inj`), and `reduction3`.
 - `KernelEquivDecision.lean` — Theorem 8 (§4.78). The finite family
 `probeFamily`, the canonical member of a reduced state
 (`canonical_mem_probeFamily`), `disagree_probe`, the decision
 `cmdEquiv_kernel_iff` with the test `kernelEquivB`, and
 `cmdEquivKernelDecidable`, a decision for each pair of kernel commands (it
 takes `KernelCmd` proofs, so it is not a `Decidable` instance on `Command`),
 all without `Classical.choice`. The family is far too large to evaluate on
 instances, and the procedure is not meant to run.
 `not_cmdEquiv_addDelete_delAdd` refutes the deletions-then-additions shape
 as a normal form.
 - `KernelAxiomatization.lean` — §4.91 Proposition 10. The
 decided law, whose instances are the pairs `kernelEquivB` accepts, added to
 the laws of `LawDerivable`, gives a sound and complete system on the kernel
 fragment (`DecidedLawDerivable`, `decidedLawDerivable_iff`); it derives the
 retired swap (`decidedLawDerivable_retiredSwap`).
 - `KernelSwapFamily.lean` — §4.91.2 Theorem 9, item 1. The
 family `swapLeft k`, `swapRight k` ($L_k$, $R_k$) and `cmdEquiv_swap`:
 $L_k \cong R_k$ for every `k` (both defined on `emptyState (k + 2)` when
 `k + 4 ≤ totalIdentifiers`), by the binding of the two retired mints (`tail_forces`, `d2_eq`) and the premise
 transfers (`kRunOK_padsFrom_mono`, `kRunOK_padsFrom_exchange`). The run of
 $L_k$ on `emptyState (k + 2)` (`kRunOK_swapL_empty`) and the pad rows it
 displays.
 - `KernelBoundedLaws.lean` — §4.91.2 Theorem 9, item 2, and Corollary 9.1′.
 Law sets (`LawSet.Sound`, `LawSet.Bounded k`), the system
 `SysDerivable Λ` on kernel commands (structural, deletion-commutation and
 failure laws, the instances of `Λ`, `seq` congruences) and its soundness
 (`sound_of_sysDerivable`). The head-sector invariant
 (`headInv_of_sysDerivable`, from `kRes_structure`, `inClass_pads`,
 `probe_separates`) gives `not_sysDerivable_swap` for every `k` with
 `k + 4 ≤ totalIdentifiers`, `sysDerivable_not_complete`,
 `no_bounded_normal_form` (no common reduct by bounded rewriting), and
 `decidedLaw_not_bounded`. The `LawDerivable`-shaped system of §4.69.2 with
 the instances of `Λ` (`LawDerivableWith Λ`, whose rules are not restricted
 to kernel commands) restricts to `SysDerivable Λ` on every derivation with
 one end a kernel command defined somewhere
 (`sysDerivable_of_lawDerivableWith`), so the same results hold for it
 (`not_lawDerivableWith_swap`, `lawDerivableWith_not_complete`). All of this
 is for bounds `k ≤ totalIdentifiers - 4`; a complete bounded system exists
 vacuously at about `2 * totalIdentifiers` atoms (§4.91.2, hand argument).
 - `KernelSchemata.lean` — §4.91.4. Law schemata with command
 metavariables (`PatItem`, `instPat`, `Schema`, `Schema.laws`), every kernel
 command derivably equal to its atom list (`sysDerivable_cmdOf_kAtoms`),
 Proposition 11: the decided schema, whose condition reads only the atom
 lists, is sound and complete (`decidedSchema_complete`); and the swap law
 of the pairs `(L_k, R_k)` (`swapLaw_sound`, `swapLaw_not_bounded`).
 - `KernelParityFamily.lean` — §4.98. The parity family
 `parLeft b n`, `parRight b n` ($L_{b,n}$, $R_{b,n}$): $L \cong R$ exactly
 when `n` is even (`cmdEquiv_par_even`, `not_cmdEquiv_par_odd`,
 `not_cmdEquiv_par3_odd`). For even `n`, the class of $L$ is $\{L, R\}$
 (`parClass`, by `kRes_structure`, `kLits_run` and the `Z`-row probe
 `kRunOK_extZ`). The critical step (`not_sysDerivable_par`,
 `not_lawDerivableWith_par`): a sound law set with no instance equal to
 $(L, R)$ or to their three-atom prefixes, in either orientation, does not
 derive $L = R$. The twin (`schemata_not_derive_par`,
 `schemata_not_complete_par`, `schemata_no_normal_form_par`): for schemata
 whose fixed atoms avoid qubit `b`, if every condition that accepts a
 critical instantiation also accepts its bump (`bumpInst`, qubit `b+n` added
 to every support that contains `b`), the system does not derive $L = R$.
 That first-order (Variant B) conditions satisfy this hypothesis is
 Lemma 13.4 of §4.98, a hand derivation (Lean has no model theory here).
 - `Relabel.lean` — the 2026-11-27 admissions. For
 `Command.relabel` (`P-RELABEL`): structural carries, six clauses of
 `OBL-PRESENTATION-CONJUGATION` as a law about commands: deletion
 (`relabel_delete_comm`, from `eval_delete_relabel` / `eval_delete_of_relabel`),
 skip (`relabelConj_skip`), and sequence (`relabelConj_seq`), the last two over
 the predicate `RelabelConj` for commands that keep the namespace; addition
 (`relabel_add_comm`, from `eval_add_relabel` / `eval_add_of_relabel`) for a
 support presented on the namespace, with `relabel_add_unsorted_witness`
 showing the sortedness side condition is needed; and permutation (`relabel_relabel_comm`,
 the conjugate as `relabelConjugate`) for a permutation of the namespace;
 split (`relabel_split_comm`) for a part inside the namespace, with
 `relabel_split_outside_witness`; and the separate composition and inverse
 law (`relabel_compose_comm`, `relabel_inverse_skip`). Well-formedness is
 `wf_relabelState` in `GraftWellFormedness.lean`, derived from the parent and
 not a premise. `propagateCmd` and `propagateGate6` use the sound reset for
 `relabel` and `decouple`; the exact relabel carry of §4.56 is
 `RelabelLedger.lean`. The transformer that models the consumer on
 `relabel` is `propagateRelabelK`, which carries every interval as
 `machine/intervals.py` does; `propagateCmd` and `propagateGate6` still
 reset on `relabel`, which is sound but coarser. For `Command.decouple` (`E-DECOUPLE`): exact `n` and `k`
 (`eval_decouple_n`, `eval_decouple_k`) through the `extend ; cnotSwap`
 factorization its `Eval` rule carries. For `StateExpr.quotient`
 (`A-QUOTIENT`): worked instances; well-formedness and `n` are
 `evalExpr_quotient_wf`, `evalExpr_quotient_n`, and `evalExpr_quotient_k_gen`
 (`ExpandedSoundness.lean`, `QuotientCommute.lean`); the rule has no
 commutation premise, since `quotient_commute` (`QuotientCommute.lean`)
 derives the commutation. The `E-DECOUPLE` distance window is mechanized in
 `DecoupleWindow.lean`. The `n`, `k`, and well-formedness rows of `relabel` and
 `decouple` in `ExtDerives`, and the `n` and `k` rows of `quotient`, were
 added 2026-11-28; `eval_relabel_n`, `eval_relabel_k`,
 `eval_decouple_n`, and `eval_decouple_k` live in `ExpandedSoundness.lean`.
 - `ExtendDistanceLoss.lean` — the Lean counterpart of
 `OBL-EXTEND-DISTANCE-LOSS`: `extend_loss_transformer_sound`,
 the soundness of the `E-EXTEND` distance-loss transformer under the supplied
 relation `d'_τ ≥ d_τ - ℓ_τ`. The relation is a hypothesis.
 - `DecoupleWindow.lean` — the `C-COLUMN-CNOT` and `E-DECOUPLE` distance
 windows (`spec/OPERATIONAL_SEMANTICS.md` §4.42, §4.57, §4.72) over
 `exactDistance?`, with the four norms of §2k computed from `U`
 (`colNorm`, `colNormInv`): `exactDistance?_cnotSwap_window` and
 `eval_cnotSwap_window` give `d_σ ≤ ρ⁻_σ d'_σ` and `d'_σ ≤ ρ_σ d_σ`, hence
 `⌈d_σ / ρ⁻_σ⌉ ≤ d'_σ` (`WindowRel.ceil`), with `+∞` on one side exactly when
 on the other; the ancilla extension keeps both sector distances
 (`exactDistance?_extendState_units`, `decouple_extend_distance`), read as a
 permuted direct sum with a state that has no logical; the composed
 `E-DECOUPLE` window is `eval_decouple_window`. The consumer's transformers
 `columnWindowLedger` and `decoupleColumnLedger` are proved sound in the shape
 of `gate6_interval_soundness` (`cnotSwap_window_interval_soundness`,
 `decouple_window_interval_soundness`), with no hypothesis left for the exact
 distance (`_exact`). `propagateCmd` and `propagateGate6` still reset on both
 commands; that is sound but coarser.
 - `ColumnCnot.lean` — mechanization of `Command.cnotSwap` (`C-COLUMN-CNOT`,
 `spec/OPERATIONAL_SEMANTICS.md` §4.42): identifier retention,
 determinism (`eval_cnotSwap_unique`), skip identity (`eval_cnotSwap_skip_left`,
 `eval_cnotSwap_skip_right`), sequence associativity (`eval_cnotSwap_seq_assoc`),
 positive CNOT/SWAP instances, singular/wrong-shape/wrong-size refusals (both
 malformed and singular matrices fail the single `cnotMatrix_ok` premise), and a
 worked `TermModels` derivation (`termModels_cnotSwap_example`). As with every
 `Eval` rule since 2026-12-11, `Eval.cnotSwap` carries no output
 well-formedness premise: `wf_of_eval_all` and `instCnotSwapWF` cover
 `Command.cnotSwap` through the derivation `wf_cnotSwapState`, which
 `eval_cnotSwap_k` also uses; preservation of I1–I5 under an invertible column map `U` (§4.42) is proved in `CnotWellFormedness.lean` (`wf_cnotSwapState`, `eval_cnotSwap_of_wf`).
 - `Transport.lean` — judgment transport through sequences, including the
 W13 refutation shape and its derivation-level instance for the
 generator-referencing claim `Ann.gen`, with the
 input-display source rule, the graft rows, and the seam condition for
 transporting the source rule through a sequence, and the
 Gate 6 rows `genExtend`, `genExtendMint`, `genPeel`, `genPuncture`,
 `genHadamard`, `genRebase`, and `genRebaseMint` with refusals
 `not_derivable_gen_of_peeled`, `not_derivable_gen_of_punctured`,
 `not_derivable_gen_of_punctured_id`, and `not_derivable_gen_of_rebased`,
 plus worked instances for all five Gate 6 commands.
 - `SeamChains.lean` — the seam condition on every chain of single
 (non-sequence) steps and every command `Trace`: at every position the
 claim of every displayed row is derivable (`derives_gen_of_displayed`),
 so `SeamRowsDerived` holds on every `StepChain` (`seamRowsDerived_of_stepChain`,
 `seamRowsDerived_of_prefix_stepChain`, `stepChain_append`) and on every
 command evaluation trace (`Trace.stepChain`, `seamRowsDerived_of_trace`,
 `Derives.shift_gen_of_trace`, `derives_gen_iff_displayed_of_trace`), with
 a worked three-step Gate 6 seam chain.
 - `PricedInterval.lean` — priced interval transport.
 - `Gate6Soundness.lean`: the Gate 6 interval transformers of
 `spec/OPERATIONAL_SEMANTICS.md` §4.32, their soundness and monotonicity
 conditional on the per-cell distance relations (for `E-PEEL`, the three
 §4.28 relations and the two price cells through `Hyp`),
 `E-GLUE` as a closed term, and the rebase and Hadamard relations for the
 exact distance. Audited by `AxiomAudit.lean` since 2026-11-10.
 - `ExactPeel.lean`: the three §4.28 peel relations for the exact distance
 (`exactDist_peel_relations`, `peel_transformer_sound_exact`) and the
 `k = 0` reading `hk0` (`exactDist_k0`: a well-formed state with no
 logical qubit has no logical operator). The positional
 vector operations `dropAt`, `insertAt`, and `entryAt` live here.
 - `CnotWellFormedness.lean`: output well-formedness of `C-COLUMN-CNOT`
 derived from the parent's and the invertibility premise
 (`wf_cnotSwapState`), with the introduction lemma `eval_cnotSwap_of_wf`
 (statement kept; the rule has no output premise), and `eval_extend_cnotSwap_of_extend`
 for the `extend ; cnotSwap` sequence `E-DECOUPLE` evaluates through. The
 `F₂` matrix algebra on lists it needs (`xsum`, `vecMulMat_inv`,
 `xdot_cnot`) is in the namespace `ColumnMap`. `stateK_cnotSwapState` and
 `eval_cnotSwap_k` (`ExpandedSoundness.lean`) use it.
 - `SplitHadamardWellFormedness.lean`: output well-formedness and `k' = k`
 of the split-subset `E-LOCAL-HADAMARD`, derived from the parent's
 well-formedness and the splitting guard (`wf_splitHadamardState`,
 `stateK_splitHadamardState`), with the introduction lemma
 `eval_hadamardSplit_of_wf` (statement kept; the rule has neither premise
 since 2026-12-11).
 - `ExtendWellFormedness.lean`: output well-formedness of `E-EXTEND`, derived
 from the parent's and `extend_ok` (`wf_extendState`), with the introduction
 lemma `eval_extend_of_wf` (statement kept; the rule has no output premise).
 Mint capacity stays a premise of the rule and of both lemmas.
 - `Gate6WellFormedness.lean`: output well-formedness derived from the
 parent's for `E-LOCAL-HADAMARD` at `T = Q` and `T = ∅`
 (`wf_hadamardState`), `E-PUNCTURE` (`wf_punctureState`), and `E-PEEL`
 (`wf_peelState`, which does not use the zero-check guard), with the
 introduction lemmas `eval_hadamard_of_wf`, `eval_puncture_of_wf`, and
 `eval_peel_of_wf` (statements kept; the rules have no output premise). Also the
 skip identities for every command (`eval_skip_seq_iff`,
 `eval_seq_skip_iff`). `E-EXTEND`, the split-subset Hadamard, and
 `C-COLUMN-CNOT` are in their own modules.
 - `GateRealization.lean` (namespace `GateRows`): the tests of the
 gate-realization rows of `spec/JUDGMENT_LAYER.md` §2h as computable
 functions, for a gate with angles `num * π / den`. Row A's any-angle test
 `preservesTest` with its cells across `C-SKIP`, `C-ADD-CHECK`
 (`preserves_addCheck`), and commuting-addition sequences
 (`preserves_commutingAdds`), the decided `C-DELETE-CHECK` counterexample,
 and the monotonicity of the Row C, D, and E tests in the group
 (`preservesIn_add`, `phaseTest_of_refines`, `imageScalarTest_of_refines`).
 - `GateFrames.lean` (namespace `GateRows`): Rows C–F. The frame
 is the logical-witness field (`List LogRep`), a parameter of the tests;
 the state is unchanged. The frame group's sign function `frameSign`
 (Lemma 8: `sectorConsistent_iff`, `signedIn_unique`, `frameSign_nil`,
 `stabSign_refines_frameSign`); the tests `preservesFrameTest`,
 `phaseFrameTest`, `imageSignTest`, `imageQuarterTest`, `addressesTest`;
 their cells across `C-SKIP`, `C-ADD-CHECK` (`preservesFrame_addCheck`,
 `phaseFrame_addCheck`, `imageSign_addCheck`, `addresses_addCheck`, with
 `frameSign_refines_addCheck` for a transport that keeps every entry), and
 `C-SEQUENCE` (`FrameRun.carry` and the `_run` theorems, Row A's
 `preserves_run` among them); invariance under `≡`, the frame's entry set
 and list order, and relabeling (`frameSign_equiv`, `frameSign_perm`,
 `frameSign_relabel`); and the §4.37 counterexamples, decided. `FrameRun`
 has no constructor for deletion, graft, Gate 6, or `C-COLUMN-CNOT`.
 - `GateFrameGroup.lean` (namespace `GateRows`): the groups the
 tests read, as generated groups (`GenBy`, `InGroup`) in the same phase
 model. Lemma 1 at the state (`inStabGroup_iff`) and Lemma 8's membership
 (`inFrameGroup_iff`, `frameGroup_negOne_iff`); the realized patterns of
 Lemma 6 defined from the group (`InLambda`, `realized_frameSign_iff`) and
 each test as its condition over them (`preservesFrameTest_iff_lambda` and
 the other `_iff_lambda` lemmas); and the decision of
 `S_F(C) ⊆ S_{F'}(C')` from the generators (`frameInclBool_iff`, and `frameInclBool_iff_groups` for the generated
 groups), used by
 `preservesFrame_addCheck_decided` and `phaseFrame_addCheck_decided`
 (§4.74).
 - `GateDirectSum.lean` (namespace `GateRows`): the
 `C-DIRECT-SUM` cells of Rows A and C–F for a gate on the first summand and
 the frame `F₁ ⊕ F₂` extended by zero (`frameSign_directSum`,
 `preservesTest_directSum`, `preservesFrameTest_directSum`,
 `phaseFrameTest_directSum`, `imageSignTest_directSum_left`,
 `imageSignTest_directSum_right`, `addressesTest_directSum`), and Row A's
 cell for a gate on the second summand, which reads only the stabilizer
 group (`stabSign_directSum_right`, `preservesTest_directSum_right`,
 §4.87).
 The link from each predicate to its condition is stated in the finite
 operator model of `PauliModel.lean` and `PauliModelConverse.lean`.
 - `PauliModel.lean` (namespace `PauliModel`): link 1, from each
 predicate to its condition, in a finite operator model (§4.93). States are
 functions from `F₂ⁿ` to any commutative ring with `i`, no `2`-torsion, and
 a phase map `ζ` for the gate's denominator (`Scalars`, `Phases`; `F₁₇` is a
 finite instance, `scalars17`, `phases17`); Pauli operators act by
 permutation with phase (`act`, a homomorphism by `act_mul`), and the gate
 is `2^q U` (`gateOp`). Lemma 5 (`act_gateOp`, and `gateOp_quarter` at
 `π/4`); the gate on the joint eigenspaces of its generators (`gateOp_proj`,
 `eq_of_proj`, `gateOp_injective`); Lemma 6, step 1
 (`proj_eq_zero_of_not_realized`); Lemma 2, `→` for the frame group
 (`act_of_inFrameGroup`) and `←` on a CSS display (`stabSign_of_fixes`,
 `fixesCode_iff`). Composed with link 2, each test implies its predicate:
 `preserves_of_test`, `preservesFrame_of_test`, `phaseFrame_of_test`,
 `imageSign_of_test`, `addresses_of_test`. Lemma 3 at angle `π/4` in both
 directions, against the Lemma 3 test `quarterPreservesTest` (not the
 any-angle `preservesTest`): `preserves_quarter_iff`.
 - `PauliModelConverse.lean` (namespace `PauliModel`): link 1
 in the direction predicate ⇒ test, and the at-state rules in both
 directions (§4.93, Proposition 3). The half of Lemma 6 that reads
 `E_l V* ≠ 0` is a trace computation with no positivity: over finite sums
 on `F₂ⁿ` (`bsum`) the trace of a Pauli operator is `2^n i^k` or `0`
 (`trace_act`), the trace of `E_l Π̃` is a power of two for a realized `l`
 (`trace_sector`, with `bsum_indicator_pow2` for the subgroup count), and a
 scalar identity on the frame sector cancels (`scalar_eq_of_sector`).
 Lemma 2 in both directions for every consistent frame group
 (`fixesSector_iff`). With `ζ` of exact order (`Phases.Primitive`,
 `phases17_primitive`): `preserves_iff`, `preservesFrame_iff`,
 `phaseFrame_iff`, `imageSign_iff`, `addresses_iff`,
 `addresses_iff_of_sound`; Row E case 1 at `π/4`: `imageQuarter_iff`.
 `F₁₇` instantiates exact order only for `den ∈ {1, 2, 4, 8}`
 (`phases17_primitive` at `den = 8`). Without exact order the converse
 fails: `converse_fails_without_order` (`F₁₇`, `ζ m = i^m`, `den = 6`).
 - `GateWeightFloor.lean` (namespace `GateRows`, §4.87): §2h
 Row B, which needs no Hilbert space and is stated as the row itself.
 Equal-syndrome families of Hermitian operators (`EqualSyndrome`,
 `Nontrivial`, read in the generated group `InStabGroup`); `omegaOf`, the
 least `w_max`, computed over phase-normalized pairs and shown to be the
 least over all families (`omegaOf_le_family`, `omegaOf_attained`,
 `omegaOf_eq_none_iff`); Lemma 4 (`dist_le_two_wmax`, and at the state
 `omegaOf_ge_ceilHalf`); the transport by weakening (`omegaFloor_sound`,
 `omegaFloor_mono`) with its cells (`omegaFloor_skip`,
 `omegaFloor_addCheck`, `omegaFloor_step` through the consumer transport,
 `omegaFloor_directSum`); and the Shor-code refutation of parent-value
 substitution across `C-DELETE-CHECK` (`shor_omega_not_carried`).
 - `SplitHadamard.lean`: the split-subset `E-LOCAL-HADAMARD`
 for the exact distance. Each child sector distance is at least the
 parent's full distance (`exactDistance_split_ge`, needing no guard), and
 under the splitting guard the full distance is unchanged
 (`exactDistance_split_min`). Combined in `Option Nat` as
 `exactDist_splitHadamardState`, the `hsplit` premise of
 `gate6_interval_soundness`. The same relations are also the
 `ExtDerives` rows `instHadamardSplitD`, `instHadamardSplitDX` and
 `instHadamardSplitDZ`, through the law `ExtMeasureLaws.hadamard_split`. The mechanized `splitLedger` transport floors
 each sector at `L.full.lower`, which is weaker than the consumer's
 `max(L.full.lower, min(ℓ_X, ℓ_Z))` (both are sound; the `min(ℓ_X, ℓ_Z)`
 floor is hand-derived in §4.27(b) and not mechanized in Lean). The proof
 rests on span facts about the canonical update, which reads rows in
 identifier order (`sortRowsByRank`) and is `≡`-input invariant
 (`splitHadamardState_equiv`): every child row is a piece of a parent row
 (`splitRow_origin`), every piece lies in the child span of its output
 sector (`piece_inSpan_child`), and the guard puts each inner piece in its
 own sector's span (`guard_inner`).
 - `Gate6Exact.lean`: `gate6_interval_soundness` instantiated with the
 exact distance (`gate6_interval_soundness_exact`, with no distance
 hypothesis), and the `glueLedger` transformer on the
 `E-GLUE` constructor's update (`glue_state_transformer_sound`,
 `glue_expr_sound`, `glue_expr_sound_exact`). `glueLedger` sets
 every upper endpoint to `+∞` (the seam certificate sets none, as in
 `DistanceLedger.glue`), so the glue statement keeps only the factors'
 well-formedness as a premise. The closed-term reading of `E-GLUE` has
 the same instance (`glue_transformer_sound_at`,
 `glue_transformer_sound_exact`, `glue_term_sound_exact`).
 - `PricedExact.lean`: `OBL-PRICED-INTERVAL-SOUNDNESS` for the exact
 distance. `priced_interval_soundness_exact` is
 `priced_interval_soundness` with every distance law proved, so price truth
 (`HypTrue`) is its only premise. The priced deletion cell holds when the
 price is the pair of least weights of new logicals in the two sectors
 (`DeletionPriceTrue`, `hypTrue_delete_exact`, `priced_delete_sound_exact`),
 from `exactDistance?_of_logical_subset`. The priced graft cell holds when
 the price is the `w_expose` of `spec/JUDGMENT_LAYER.md` §2c
 (`GraftExposeTrue`, `hypTrue_graft_exact`, `priced_graft_sound_exact`),
 from `GraftCtx.exactDistance?_opp_eq` and its parity lift
 `GraftCtx.logical_lift`. Witness tightening is `tightenWitness_sound` and
 `witness_ge_lower`. The §2b verdicts on the executable ledger are
 `ledgerVerdict`, with `ledgerVerdict_certify_sound`,
 `ledgerVerdict_prune_sound`, and `verdict_after_step_exact` after a Gate 6
 step. The priced inputs stay inputs: the theorems say what a true price is
 and assume one. Not covered: strict improvement and the two `E-PEEL`
 prices. Identifying `DeletionPriceTrue` with the two minima of §2c uses I1
 and is argued in the module note, not proved.
 - `ExactDirectSum.lean`: the direct-sum law for the exact distance on
 disjoint namespaces (`exactDist_directSumState`).
 - `ExactPermute.lean`: the exact distance does not depend on the order of
 the namespace (`exactDist_perm`).
 - `ExactGraft.lean`: the two unpriced §4.13 graft relations for the exact
 distance (`exactDist_graft_relations`).
 - `DualityAdjunction.lean`: the classical `puncture ⊣ shorten` Galois
 connections (`zeroExtend_adj_shorten`, `puncture_adj_pullDrop`), the
 antitone dual-code Galois connection (`sub_dualCode_iff_symm`), the
 pointwise duality identity $P_i(C)^\perp = S_i(C^\perp)$
 (`dualCode_puncture_iff_shorten_dualCode`,
 `puncture_dualCode_sub_dualCode_shorten`), and the sector-swap
 involution and conjugation laws $H(m_\sigma(C)) = m_{\bar\sigma}(H(C))$
 across the kernel and Gate 6 state updates (`swapState_deleteState`,
 `swapState_addState`, `swapState_directSumState`, `swapState_glueState`,
 `swapState_peelState`, `swapState_punctureState`,
 `swapState_hadamardState`, `swapState_rebaseState`,
 `swapState_extendState`, `swapState_graftState`).
 - `ExactGlue.lean`: Claim 1 of §4.33 for the glued state (`glue_claim1`),
 the lower bound `glue_exactDistance_ge_min`, and two lemmas toward
 Claim 2 (`phi_well_defined`, `seam_checks_commute_split`).
 - `ExactGluePairs.lean`: steps 3 and 4 of Claim 2 of §4.33 on
 representatives. `glue_normalizer_iff` reads the
 normalizer of the glued state as the pairs in `GlueK`,
 `glue_stabilizer_iff` reads its stabilizer as the pairs in `GlueW`, and
 `glueW_subset_glueK`, `glueK_xor`, `glue_class_eq_iff`, and
 `glue_logical_iff` give the bijection between the logical classes of
 the glued state and the classes of `GlueK` modulo `GlueW`. No quotient
 type is built.
 - `ExactGlueDistance.lean`: step 5 of Claim 2 of §4.33.
 `classWeight` is the least weight of a representative of a class
 (`classWeight_attained`, `classWeight_congr`, `classWeight_of_span`).
 `glue_exactDistance?_eq_some_iff` and `glue_exactDistance?_eq_none_iff`
 state the class-pair distance formula for `exactDistance?` of a
 well-formed glued state: the distance is the least sum of two class
 weights over the pairs in `GlueK` outside `GlueW`, and `none` when
 there is no such pair.
 - `ExactGlueSurvival.lean`: the survival statement of §4.31 and §4.33. `SurvivesA` and `SurvivesB` say that a factor logical,
 extended by zero, is a logical of the glued state. `survivesA_iff` and
 `survivesB_iff` are the criterion (even overlap with every seam check
 of the opposite sector, and not spanned by the glued rows of its own
 sector), `survivesA_congr` and `survivesB_congr` show survival depends
 only on the factor class, `glue_exactDistance_eq_min_of_survivesA` and
 its `B` form are the instance-wise equality, and
 `glue_survivor_of_min_logical` is its converse. No statement says that
 a seam certificate guarantees a survivor.
 - `LogicalWitness.lean`: the logical-witness field of
 `spec/STATE_MODEL.md` §1 as a definition outside `CodeState`, and its
 transport under `E-GLUE`. `glueLog` keeps the factor
 entries that survive (`mem_glueLog_iff_survives`) and is sound
 (`glueLog_sound`). `glueExact_iff_carriesMin` proves that, for sound,
 complete, and tight factor fields, the glued state has a logical of
 weight `min (d_σ a) (d_σ b)` iff the transported field has an entry of
 that weight, and `family_glueExact_iff` is the same statement over an
 arbitrary family of glues. `glueLog_not_onePerClass` and
 `glueLog_empty_instance` pin a glue whose transport holds two entries
 of one class and the §4.33 counterexample, whose transport is empty. No
 statement says that the admissible seams of §2e form a family on which
 a minimum-weight entry is carried.
 - `WitnessFields.lean`: the two future-`Π` fields of
 `spec/STATE_MODEL.md` §1a and their transport.
 `transportLog` keeps the candidates that are logicals of the child, one
 of least weight per class; it is sound (`transportLog_sound`), has one
 entry per class (`transportLog_onePerClass`), and loses no class and no
 minimum among the candidates (`transportLog_keeps`). `glueField` is the
 `E-GLUE` instance and `carriesMin_glueField_iff` relates it to
 `glueLog`. `BdLabel` and `transportBd` are the boundary-label field,
 `transportBd_names_class` couples the two fields, and
 `bdLabel_extendA_valid_iff` and its `B` form show that a factor label
 crosses a seam exactly when its representative survives. The candidate
 lists of the other transitions and the hand derivations of §1a are not
 mechanized.
 - `FuturePiFields.lean`: candidate sketch-refinement definitions and
 transport soundness proofs for the two proposed future-`Π` fields cataloged in
 the project's design note on future state fields (outside `CodeState`, not admitted to
 `spec/STATE_MODEL.md` §1a): `ConstructionRecord` (`Option ClosedTerm`,
 `constructionRecord_transportCmd_valid`,
 `constructionRecord_transportCmdPure_valid`, and constructor lifts
 `constructionRecord_directSum_valid`, `constructionRecord_glue_valid`,
 `constructionRecord_concat_valid`, `constructionRecord_product_valid`,
 `constructionRecord_double_valid`, `constructionRecord_ppScale_valid`)
 and `LogicalFrame` (`List FramePair` with canonical symplectic pairing
 `LogicalFrame.Dual`, automatic `LogField.OnePerClass` projection
 `frame_toLogField_onePerClass`, generic filter transport
 `transportFrame_wellFormed_of_dual`, and transition theorems
 `frame_wellFormed_deleteState`, `frame_wellFormed_addState`,
 `frame_wellFormed_rebaseState`, `frame_wellFormed_swapState`,
 `frame_wellFormed_directSumState`, `frame_wellFormed_glueState`, plus
 a kernel-checked `[[4, 2, 2]]` frame instance `frame422_wellFormed`).
 - `AdmissibleSeamFamily.lean`: the admissible-seam family guarantee for
 `E-GLUE` (`spec/OPERATIONAL_SEMANTICS.md` §4.31, `ADMISSIBLE_SEAM_FAMILY.md`): `AdmissibleSeam` and `HasMinLogical` package survival of
 minimum-weight factor representatives across the seam, `admissible_carriesMin`
 derives `CarriesMin`, and `admissible_family_exactDistance_eq_min` derives
 the family-level `exactDistance` equality.
 - `GlueExtraction.lean`: completion of the CSS-level algebraic mechanization
 of `E-GLUE` (`spec/OPERATIONAL_SEMANTICS.md` §4.31, §4.33):
 `evalExpr_glue_iff_evalTerm_glueCommand`, `wf_glueState_of_eval_glueCommand`,
 and `stateK_glueState_add_seams` (equivalence of `EvalExpr.glue` with
 `glueCommand`, deriving output well-formedness and `k` drop);
 `reExposedVectors_eq_nil`, `wRe?_eq_none`, `glue_exactDistance?_ge_min`, and
 `glue_theorem4_lower_bound` ($w_{\mathrm{re},\sigma} = +\infty$ and the
 Theorem 4 / claim 7.4 bound in `Option Nat`); `phiSeam_congr`,
 `phiSeam_linear`, `glue_exactDistance?_ge_add_of_no_pure_survivor`, and
 `glue_universal_min_equality_false` (Claim 2 Step 1, Consequence (iii), and its refutation); and `admissibleSeam_exactDistance?_eq_min`,
 `admissible_carriesMin_glueField`, `admissible_family_glueField_exact`,
 (`Option Nat` / `glueField` equality from `AdmissibleSeam`); and
 `glue_expr_tighten_sound_exact`, `glueLedger_tighten_survivesA_z_upper` /
 `_survivesB_z_upper`, and `glue_witness_closes_z_of_admissibleA` / `B`
 (the `glueLedger` upper endpoints come only from witnesses validated in the
 child, and a lifted minimum-weight factor `Z` logical closes the `Z` upper
 endpoint at the exact child distance under `AdmissibleSeam`). The geometric
 implication from planar move-word equality `w(c_A) = w(c_B)` to
 `AdmissibleSeam` remains outside the CSS state model.
 - `GlueWellFormedness.lean` (`spec/OPERATIONAL_SEMANTICS.md`
 §4.76, §4.85): why the order-wise seam conditions of §4.31
 (`SeamsAdmissible`, `Eval.lean`: the `C-ADD-CHECK` premises of each seam
 against the factor rows and the earlier seams), which `EvalExpr.glue` takes
 as its premise since 2026-12-11, are the right premise: on well-formed
 disjoint factors within capacity they hold exactly when the glued state is
 well formed (`seamsAdmissible_of_wf_glueState`,
 `wf_glueState_iff_seamsAdmissible`; sufficiency
 `wf_glueState_of_seamsAdmissible` is in `WellFormedness.lean`).
 `glue_seamVsFactor_insufficient` decides §4.31's example: each seam passes
 every check against the factor rows alone, and the glued state is not well
 formed, so the seam-against-factor checks are not enough. The introduction
 lemma `evalExpr_glue_of_wf` keeps its statement.
 - `EvalWellFormedness.lean` (§4.85): `wf_of_eval_all` proves
 every `Eval` child well formed from the parent's well-formedness through
 each rule's derived lemma; no `Eval` rule carries an output
 well-formedness premise. Also `wf_of_eval` (graft-free commands),
 `evalPreservesWF` (the hypothesis `EvalPreservesWF` that
 `priced_interval_soundness` and `gate6_interval_soundness` take, because
 they sit below the derivations in the import order), and the statements
 that read the lift: `Chain.wellFormedContext`,
 `judgment_soundness_of_head`, `judgment_soundness_of_head_exact`,
 `gate6_interval_soundness_exact`.
 - `CarryAttainment.lean`: one attainment statement of
 `spec/OPERATIONAL_SEMANTICS.md` §4.63 over the exact distance.
 `glueLedger_lower_attained`: from point ledgers at the two factors' exact
 distances, every lower endpoint of `glueLedger` is the exact distance of the
 glue with the empty seam list, which `EvalExpr.glue` admits
 (`evalExpr_glue_nil`, `glueState_nil`). Second pass (§4.68):
 `skipLedger_attained`, `directSumLedger_attained`, `rebaseLedger_attained`,
 and `hadamardLedger_attained` (the global swap; the split-subset cell of
 §4.27(b) is hand-derived only): these transformers map point ledgers at the
 parents' exact distances to the point ledger at the child's. The module also
 states `pointLedger_refines_of_sound`, which holds by the definition of
 `LedgerSound`: it is the definitional reading of "no sound rule is tighter"
 at a realized input, not a separate result. The other attainment statements of §4.63 and §4.68,
 the one-seam family §4.63 uses for `E-GLUE`, and every interval input are
 hand-derived only.
 - `CarryWitnessPairs.lean`: the smallest instance of each witness pair of
 §4.63 and §4.68, every transition replayed under `Eval` and every exact
 distance decided by the kernel. `wpDelete_pair` (`C-DELETE-CHECK`) and
 `wpSplit_pair` (`E-SPLIT`): `S(2,1) ⊕ F_Z` against `S(2,1) ⊕ K_Z(1,2)`, equal
 parent distances, children with `d_X = 1` and `2`; `wpPuncture_pair`
 (`E-PUNCTURE`): `S(2,1) ⊕ F_Z` against `S(2,1) ⊕ H(1,1)`, children with
 `d_X = 2` and `1`; `wpAdd_pair` (`C-ADD-CHECK`, strict improvement without
 the enumeration and the exact value, `unavailable` since 2026-12-11): one
 parent with `d = 1`, two added rows giving `d = 2` and `d = 1`. Instances
 only; that the hand families are pairs at every parameter is not mechanized.
 - `CarryTightenings.lean`: soundness over the exact distance of the
 tightenings T1–T3 admitted 2026-12-11 (`spec/OPERATIONAL_SEMANTICS.md`
 §4.84). T1, `E-GRAFT`: `two_le_weight_of_coverage` and
 `exactDist_graft_floor` (the coverage guard leaves no logical of weight at
 most one, §4.63 Lemma 6), `exactDist_graft_opp_pred` (the non-spliced sector
 loses at most one, by `GraftCtx.logical_lift`),
 `graftLowerLedger_sound_exact`, `graftPriced_floor_sound_exact` (conditional
 on `GraftExposeTrue`; the priced cell with the full lower endpoint raised by
 `closeFullLower`, which never coarsens, `closeFullLower_refines`), and `graftLowerLedger_refines`. T2, `E-PUNCTURE`:
 `PunctureCtx.logical_dropAt` and `exactDistance?_puncture_le` (§4.63 Lemma
 11: a sector distance of at least two does not rise), `punctureCap_sound`,
 and `punctureCapLedger_sound_exact` (unpriced, and the hole-price cell with
 the cap, conditional on `HoleRelation` in each priced sector). T3:
 `closeSectorUppers_sound`, `closeSectorUppers_sound_exact`, and
 `closeSectorUppers_refines`. T4, the gauging pin, has no Lean counterpart,
 since the gauging cell has none. The new transformers sit beside
 `propagateCmd` and `propagateGate6`, which are unchanged.
 - `CertificateChecker.lean`: the mechanized certificate checker. `checkCertificate` accepts a kill certificate for a sector
 distance lower bound; `checkCertificate_sound`,
 `certificate_lower_bound` (and its `ExtNat` and `Nat` readings), and
 `certificate_equality` prove that acceptance implies the bound, and with
 a checked witness the exact value, for the exact distance.
 `checkPruneCertificate` accepts a pruning-tree certificate, which covers
 the vectors of weight below the bound by classes and is walked once;
 `checkPrune_sound`, `checkPruneCertificate_sound`, and the
 `pruneCertificate_` theorems prove the same four conclusions for it.
 - `CertificateInstances.lean`: generated by
 `machine/experiments/certificate_lean_instances.py`. Per-state theorems
 for the `W3` result state and the pinned `[[10,2,3]]` parent, with every
 acceptance premise discharged by kernel `decide`, and for a cyclic
 two-block code on 30 qubits, whose two sector distances are proved equal
 to 6 from pruning-tree certificates by `decide +kernel`. That term is
 not proved well-formed, because the kernel evaluation of `wellFormedBool`
 on it is too slow.
 - `Ingestion.lean`: external code ingestion (`spec/REPRESENTATION.md` §9).
 `presentationBinds` is the computable statement that a state is an
 ingestion of a matrix presentation; `presentationBinds_Q`,
 `presentationBinds_retained`, and `presentationBinds_span` read off that
 the qubits are `0, …, n − 1`, that every row of the state is a presented
 row, and that every presented row is in the span of the state's rows.
 - `IngestedInstances.lean`: generated by
 `machine/experiments/code_state_lean_instances.py`. The pinned
 `[[10,2,3]]` entry and a redundant presentation of the `[[8,2,2]]` toric
 code, each with its presentation literal, recorded binding hash,
 `_binds` theorem by kernel `decide`, and exact sector distances from
 checked certificates.
 - `ExactDistance.lean`: exact sector distance over F₂, in `Nat` with the
 sentinel `|Q| + 1`, in `Option Nat` (`exactDistance?`, `none` for `+∞`),
 and in the domain `ExtNat` (`exactDistanceExt`), with the sentinel
 proved exact and its order proved faithful on a common namespace.
 - `KernelObligations.lean` — kernel obligation lemmas (determinism,
 associativity, direct-sum laws, frame law, cross-sector permutation on the
 state functions, partial-inverse clauses). The permutation cases over `Eval`
 are in `KernelPermutation.lean`.
 - `RanksFit.lean` — the dimension bound behind deletion/addition k-cells.
 - `GraftWellFormedness.lean` — well-formedness for E-GRAFT.
 - `Rebase*.lean` — presentation-rebase rank preservation.
 - `Fixtures.lean` / `FixtureReplay.lean` / `FixtureEvalReplay.lean` —
 fixture transcription and replay checks. Every fixture of
 `machine/fixtures/mvp_fixtures.json` is transcribed except `W24`, a
 119-qubit state whose well-formedness the Boolean test cannot decide in
 the kernel: its independence check enumerates the coefficient vectors of
 a 46-row sector. `machine/lean_fixture_coverage.py` reports the coverage
 and compares the transcribed states with the JSON.
 - `WellFormedBool.lean` — boolean well-formedness helpers.
 - `Property.lean`, `Judgment.lean`, `Interval.lean`, `Refinement.lean`,
 `MaskRank.lean`, `MixSupport.lean` — supporting definitions.
 - `AxiomAudit.lean`: build-time check of the trust basis below.
- `CodeCalculus.lean` is the entry point imported by `lake build`.

## The mechanized soundness statement

The one theorem to cite for `OBL-JUDGMENT-SOUNDNESS` is
`ext_judgment_soundness_of_term` (`ExpandedSoundness.lean`). It says: if a
closed term evaluates, then along its unique evaluation trace every sentence
`ExtDerives` derives is true (`TermModels`). Its hypotheses:

1. `dMeasure : ExtMeasure` with `ExtMeasureLaws dMeasure`, the ten distance
   laws of the expanded operation set. `extMeasureLaws_exact` proves them for
   the exact sector distance, so `ext_judgment_soundness_of_term_exact` has
   no distance hypothesis.
2. `seamCert : SeamCertPolicy` with `SeamCertSound dMeasure seamCert`.
   `seamCertSound_none` discharges it for the policy that certifies nothing
   (`ext_judgment_soundness_of_term_exact_uncertified`), and
   `seamCertSound_admissibleSeam` for the survival-based policy
   (`ext_judgment_soundness_of_term_exact_admissible`).
3. `EvalTerm term t`: the term has a derivation.
4. `ExprBaseWF term.expr`: every base state embedded in the term's expression
   is well-formed. It is vacuous for a term built from constructors only.

What the theorem does not cover: the conditional priced cells, which are not
rows of `ExtDerives` (`PricedInterval.lean`, `Gate6Exact.lean`), and the
calculus itself, of which `ExtDerives` is a transcription. The `E-GLUE`
output is covered: `instExprWF` reads its well-formedness through
`wf_of_evalExpr`, which derives it from the factors and the §4.31 seam
conditions the rule takes as its premise (`wf_glueState_of_seamsAdmissible`). `judgment_soundness_of_term`
(`TermSoundness.lean`) remains as the statement over `Derives`, and every
derivation it covers is covered by the theorem above through `Derives.toExt`.

## External code ingestion

A code written outside this repository as a pair of check matrices is brought
into Lean under the contract of `spec/REPRESENTATION.md` §9.

```sh
python3 machine/experiments/code_state_lean_instances.py \
    --presentation entry.json --name my_code > CodeCalculus/MyCode.lean
```

The input is a document of the shape `CodeState.from_challenge` accepts (`n`,
`k`, `checks.X`, `checks.Z`). The output defines `my_code_presentation`,
`my_code_checks_sha256`, the state `my_code`, and the theorems
`my_code_wellFormed` and `my_code_binds`. Certificates for the state are
added with `lean_instance_block` of `machine/certificates.py`, as
`IngestedInstances.lean` does.

- The translation is untrusted. `my_code_binds` is checked by the kernel, so a
  state whose rows are not rows of the presentation, or whose row spaces
  differ from it, does not build.
- Lean does not compute the binding hash. `binding_failures` in
  `machine/ingestion.py` reads the presentation literal back out of the Lean
  source, hashes it, and compares it with the recorded string and with the
  hash and `n` of the source document. For the committed instances this is
  `python3 machine/experiments/code_state_lean_instances.py --verify`, and
  `machine/test_code_state_lean.py` runs it. The hash is the `checks_sha256`
  of `qldpc-challenge`.
- Ingestion makes the state available. It proves nothing about distance. A
  lower bound needs a certificate, and `checkCertificate` enumerates every
  vector of weight below the bound, so kernel-checked bounds are practical
  only for small codes (about 20 qubits). Larger codes wait on a scalable
  certificate format.

## Formal certificates for challenge entries

`machine/experiments/formal_cert_from_challenge.py` turns a qldpc-challenge
entry into a Lean module and, once that module is committed, into the
`certs/<slug>.json` payload of a `formal` certificate. Run it from the
repository root; it needs `lake` on the path. For `codes/10-2-3-b.json`,
with qldpc-challenge checked out beside this repository:

```sh
python3 machine/experiments/formal_cert_from_challenge.py \
    ../qldpc-challenge/codes/10-2-3-b.json --name qldpc_10_2_3_b
```

This ingests the entry, builds a pruning-tree certificate per sector at the
entry's witnessed values (`--sector X --bound B` pairs override them), and
writes `lean/CodeCalculus/FormalCerts/qldpc_10_2_3_b.lean`. The module holds
the ingestion block, the tree blocks, and one theorem,
`CodeCalculus.FormalCert_qldpc_10_2_3_b.qldpc_10_2_3_b_certified`: the
binding theorem conjoined with each sector's bound, or its exact distance
when the entry's witness has the bound's weight. The script checks the
module's binding hash against the entry, runs
`lake build CodeCalculus.FormalCerts.qldpc_10_2_3_b`, and refuses a theorem
that depends on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`. The generated module is not imported by `CodeCalculus.lean`,
so `AxiomAudit.lean` does not cover it; this check is the audit. Progress
goes to stderr.

The payload names a commit that holds the theorem, so it is printed only
when the module at that commit is the one just generated. Commit the module
(on a branch of a public repository), then run again:

```sh
git add lean/CodeCalculus/FormalCerts/qldpc_10_2_3_b.lean
git commit -m "Formal certificate module for 10-2-3-b"
git push
python3 machine/experiments/formal_cert_from_challenge.py \
    ../qldpc-challenge/codes/10-2-3-b.json --name qldpc_10_2_3_b \
    --repo https://github.com/OWNER/REPO > ../qldpc-challenge/certs/10-2-3-b.json
```

`--repo` has no default: only the caller knows where the commit is
published. `--commit` defaults to `HEAD`. The payload's
`verification.replay` holds `repo`, `commit`, `theorem` (the
`_certified` theorem), `build`
(`cd lean && lake build CodeCalculus.FormalCerts.<name>`) and `toolchain`
(read from `lean/lean-toolchain` at the commit). There is no `mathlib`
field: the development uses the Lean core library only.
`verification.checks_sha256` is the hash of the entry's presentation, not of
the retained rows, so a redundant presentation binds to its entry. The
definition is generated from the entry, never transcribed. The payload is
exact when the least bound is the entry's `d` and partial otherwise; a run
with one `--sector` builds the module and prints no payload, since the board
takes no single-side bound. Then, in the qldpc-challenge checkout (its
command, which needs `jsonschema`):

```sh
python3 verify/check_certs.py
```

The development repository's CI runs this workflow end to end on the
board's `codes/10-2-3-b.json`: a pipeline script generates and builds the module,
pins it in a commit object no branch points at, and passes the payload
through `verify/check_certs.py` of a pinned qldpc-challenge commit in a
temporary tree. `machine/test_challenge_certificate.py` runs the same
checker on its payloads when `QLDPC_CHALLENGE_DIR` names a checkout, as
it does in CI.

The payload is built by `export_challenge_certificate` in
`machine/certificates.py`, which refuses a state that is not the entry's
ingestion, a missing sector, a certificate the prototype checker rejects, a
witness that is not a logical or is lighter than a proven bound or than
`d`, a partial bound outside `2 .. d - 1`, an exact payload without a
weight-`d` witness, and a `replay` or `checker` the schema does not allow.
It has no defaults for `replay`, `checker` or `solver`.

**Size limits** (`machine/ingestion.py`, measured by
`machine/experiments/benchmark_formal_cert.py` on an Apple-silicon laptop
with a warm build cache, lower bounds at the sector distance, no witness):

| code | n | retained rows per sector | bound | tree nodes | build (s) | build with `_wellFormed` (s) |
| --- | --- | --- | --- | --- | --- | --- |
| `10-2-3-b` | 10 | 4 | 3 | 86 | 0.9 | 1.4 |
| two-block, `Z_9` | 18 | 7 | 4 | 612 | 1.1 | 1.8 |
| two-block, `Z_12` | 24 | 8 | 2 | 98 | 4.1 | 2.8 |
| two-block, `Z_12` | 24 | 10 | 4 | 808 | 2.0 | fails |
| two-block, `Z_15` | 30 | 13 | 6 | 9,030 | 12.1 | fails |
| two-block, `Z_21` | 42 | 19 | 6 | 10,030 | 24.0 | fails |
| two-block, `Z_24` | 48 | 22 | 8 | 118,928 | stopped unfinished after > 10 min | not run |
Generation takes under 0.1 s for each. `<name>_wellFormed` is proved by
`decide`, which reaches Lean's maximum recursion depth at 10 retained rows;
the certified theorem does not use it, and the generator leaves it out above
`LEAN_WELL_FORMEDNESS_ROW_LIMIT = 8` rows (`--well-formedness always` keeps
it). The certificate theorems grow with the tree, which grows with the bound
and the number of qubits. The generator refuses entries above
`LEAN_GENERATION_QUBIT_LIMIT = 42` qubits, the largest size built here,
unless `--allow-large` is given; the 500-qubit board composites are far
outside it. Times are single runs.

## Extra modules

`lean/extra/` holds modules that are **not** part of the default `lake build`
target and are **not** covered by `AxiomAudit.lean`:

- `ClosedK.lean`: no declaration. The closed forms for `stateK` of `L-HGP`
 and `A-PRODUCT`, and the four rank statements it held as axioms, are
 proved in `CodeCalculus/ClosedK.lean`. The file remains so that
 `lake build ClosedK` names a target.
- `Retention.lean`: no declaration. The `A-CONCAT` retention statement it
 held as an axiom is proved in `CodeCalculus/ConcatRetention.lean`. The file remains so that `lake build Retention` names a
 target.

Build them explicitly with `lake build ClosedK Retention`. Neither CI nor
the audit covers them, so a broken statement there will not fail the
default build.

## Status

Mechanization is partial and ongoing. Modules marked with `sorry` are
incomplete; the build is expected to be green (`0 sorry` on `main`), and
`CodeCalculus/AxiomAudit.lean` fails the build on a `sorry`. Gates 0–6 are
ratified (2026-11-19); Gate 7 is ratified for `stdCSS-3` (2026-11-26). See
`spec/GATES.md`.

## Trust basis

Every theorem is checked by the kernel, and the axioms the development
rests on are recorded here. `CodeCalculus/AxiomAudit.lean` checks the
statements below when the library is built, so `lake build` fails if one of
them stops holding. Its summary line counts the constants that depend on no
axiom, on `propext`, and on `Quot.sound`, and lists the constants that depend
on `Classical.choice`.

- `propext` and `Quot.sound` are the only axioms outside the denotation.
 `propext` says that two propositions that imply each other are equal. It
 enters wherever a proof rewrites with an `↔` statement, which `simp`, `rw`,
 and `omega` do, and through the core-library lemmas about `List`, `Nat`,
 and `Bool` that are proved that way. `Quot.sound` says that related
 elements have equal classes in a quotient. It enters through function
 extensionality, which Lean derives from it, and so through `simp` under a
 binder and the core lemmas that use `funext`. Both are declared by Lean's
 core library, and neither is declared here. They are not eliminated because
 that would mean giving up those tactics and re-proving the core lemmas the
 development uses. Neither gives excluded middle or choice: a case split on
 a proposition here is `Decidable.em` on a decidable proposition, and the
 audit fails the build if `Classical.choice`, which Lean's excluded middle
 depends on, appears outside the denotation.

- `Classical.choice` is confined to the noncomputable denotation. The only
 constants whose axioms include it are `denoteExpr` and `denote`
 (`CodeCalculus/Eval.lean`, both `open Classical`), their generated
 auxiliaries, and the theorems stated about them (`denote_eval`,
 `denote_some_eval`, `eval_denote`, `denoteExpr_eval`,
 `denoteExpr_some_eval`, `eval_denoteExpr`, and `denote_seq_assoc`). Every
 other theorem depends on `propext` and `Quot.sound` at most. The
 core-library facts whose library proofs are classical are restated with
 choice-free proofs in `CodeCalculus/ChoiceFree.lean`, and the identifier
 enumeration is rendered and parsed as `List Char` (`identifierCharsAt?`,
 `rankOfChars?`), because every `String` inspection in Lean core depends on
 `Classical.choice` through UTF-8 decoding.
- `native_decide` is not used, and the audit accepts no `native_decide`
 axiom. The one former site, the identifier round trip `rankOf_identifierAt`
 (`CodeCalculus/State.lean`), is proved by a case split on the seven blocks
 and a kernel evaluation of the 10000 indices of a block
 (`digitsRoundTripBelow_block`, by `decide +kernel`), and depends on
 `propext` and `Quot.sound` (2026-11-28). The fixture replays
 (`FixtureReplay.lean`, `FixtureEvalReplay.lean`) are kernel `decide`
 throughout.
- No constant depends on `sorryAx`.

Certificates: the theorems of `CertificateInstances.lean` rest
on the kernel and on the definition of the exact distance. The certificate
producer and the generator that writes that module are Python and are not
trusted; a wrong certificate or a wrong translation fails `by decide` or
yields a true theorem about a different state term. The pruning-tree
instances use `decide +kernel`, which asks the kernel to evaluate the
checker directly and adds no axiom (`native_decide` is not used). That a state term is the
intended state is checked by reading (`spec/CLAIMS.md`, *Mechanized
checker*).

Capacity (H-4, 2026-11-11): the five minting rules (`Eval.add`,
`Eval.graft`, `Eval.rebase`, `Eval.extend`, `EvalExpr.glue`) carry a capacity
premise over the finite enumeration (`MintsWithinCapacity`, `totalIdentifiers`
in `CodeCalculus/Eval.lean` and `State.lean`), so a transition that would mint
past the 70,000 names has no derivation, matching the Python consumer's
refusal; `eval_used_within_capacity` shows that evaluation never mints an
identifier outside the enumeration. `canonicalMint` itself stays total over
`Nat`; the refusal lives in the rules.

This is a qualification, not an evidence status: the evidence vocabulary of
`spec/CLAIMS.md` has no slot for it, and the obligation ledger keeps its
statuses and cites this section.
