# Machine (derived transcription and executable consumer)

This directory holds the **derived** side of the repository: a transcription of
the normative specification into machine-readable form, plus the executable
interval consumer, fixtures, and pinned replay. It is **not** normative — where
it disagrees with [`../spec/`](../spec/), the prose wins and this directory is
fixed (the layout table in [`../README.md`](../README.md)).

No soundness claim is established here. `priced_calculus.py` evaluates the
implemented transition subset and propagates distance intervals without
searching for exact distance; its traces are evidence about the interface, not
proofs.

## Layout

- `state.json`, `semantics.json` — transcription of `spec/STATE_MODEL.md`,
 `spec/REPRESENTATION.md`, `spec/TERM_LANGUAGE.md`, and
 `spec/OPERATIONAL_SEMANTICS.md`; `semantics.json` also carries the layout
 cells of `spec/JUDGMENT_LAYER.md` §2d.5 under `layout_cells` (how the
 layout travels with each transition, the radius direction, and the honesty
 verdict).
- `consumer.json` — transcription of the interval consumer contract
 (`spec/JUDGMENT_LAYER.md` §§2a–2f, 5).
- `operation_registry.json` — derived index of `spec/TAXONOMY.md` and
 `spec/CLAIMS.md`.
- `priced_calculus.py` — compatibility shim re-exporting the focused modules below.
- `state.py`, `intervals.py`, `layout.py`, `connectivity.py`, `tower_prices.py`, `constructors.py`, `sequence.py`, `entrypoints.py` — the executable interval consumer, split by concern. `priced_calculus.py` remains the documented implementation path for `semantics.json` / `consumer.json`.
- `layout_provider.py` — **Experimental / Not Admitted** (no default path). Consumer-side layout provider. It
  synthesizes an honest planar layout from a state's displayed Tanner graph
  in the three stages of He and Brun, *Constructively Embedding Quantum
  Error-Correcting Codes* (arXiv:2611.33389): a spectral, classical-MDS,
  spring (Fruchterman-Reingold, after the paper's Appendix D, on the qubit
  adjacency graph) or graph-blind (`blind`, the paper's type-stratified
  control) embedding, a rank-preserving packing onto an
  integer grid with at most `layers` qubits per site, and a deterministic
  move/swap refinement of `(r^2, sum of squared row diameters)`. It reports the
  exact radius, the locality class, a rectilinear total grid distance `W`, and
  (applying He & Brun's third-stage formulas to this provider's layout, where
  checks are placed at row medians and are not assigned sites) the rectilinear
  communication lower bound `LB`, footprint `F` and congestion lower bound
  `ParLB` as ledger metadata, plus octilinear (`_octilinear`, routed to each
  row's Chebyshev star centre) variants of `W`, `F` and `ParLB` and the paper's
  congestion-aware A* baseline as `*_astar` variants of `F`, `ParLB` and the
  routed length (an ablation comparison, never a better layout; skipped, reading
  `None`, above `ASTAR_MAX_N` qubits). These proxies are this repository's
  definitions and are not claimed to coincide with the paper's Tanner-graph
  metrics. `scale_sweep=True` tries several grid slacks and keeps the best by
  `(r^2, sum of squared diameters, F, ParLB, W)`. The output does not depend
  on qubit labels, row identifiers or row order: the pipeline runs on a
  canonical relabeling (colour refinement with individualization on the
  Tanner graph, exact within `CANONICAL_LEAF_BUDGET` search leaves and
  reported as `provenance["canonical_order"]`), and A* routes pairs in
  endpoint-site order. It is ledger-only:
  it never alters a state, it refuses to replace a document's existing
  layout unless asked, and it writes no `contributed_by` credit of its own.
  The layout is a witness with no optimality claim
  (`spec/JUDGMENT_LAYER.md` §2d.5). Run it as
  `python3 -m machine.layout_provider entry.json out.json --layers 1`.
 `compose_layouts` and `extend_layout` provide incremental
 blockwise-isometric layout composition for `C-DIRECT-SUM`/`E-GLUE` and
 graft-extension placement without re-embedding the parent; both inherit
 `layout_provider.py`'s **Experimental / Not Admitted** status.
- `staging.py` — candidate staging for submissions to the qldpc-challenge
  leaderboard (the "board"). `staging_report` groups existing entries and candidates by
  `(n, k, d, w)` and reports each group's distinct fingerprints (the exact
  canonical form of the rows under qubit relabeling; equal means equal up to
  a permutation, unequal does not mean inequivalent) and the colliding slugs.
  `stage_candidates` names the candidates deterministically (`<n>-<k>-<d>`,
  then `-b`, `-c`, ...), skips duplicates of an existing entry, and never
  overwrites an existing file without `overwrite=True`. With a `certifier`
  callable (an external exact-distance solver) and a `time_limit`, it first
  runs `certify_candidate`: validated witnesses tighten upper endpoints, and
  lower endpoints rise only on a certificate the prototype checker accepts
  or on a sourced input bound, so they stay `conditional`; only a checked
  certificate makes the outcome `certified`. A candidate whose claimed
  distance a validated witness undercuts is `refuted` and not staged, and a
  candidate whose document does not describe its state and ledger is refused.
  The in-repo oracle is not a certifier on this path.
- `parent_pool.py` — reading a qldpc-challenge parent pool.
  `ledger_from_record` starts a record's ledger from its witnesses and the
  `lower_bound` of an `exact` or `lower_bounded` record (an `input lower
  bound` whose source states the field, tier, and slug read; 0 otherwise).
  `DistanceLedger.from_challenge` reads that field only with
  `document_lower_bound=True`; it is off by default, so `run_sequence` does
  not read it. A bound under another tier is ignored; an `exact` record whose
  bound is not `d`, or a certified tier without a bound, is malformed.
  `select_parents` filters by tier, lower bound, or gap; under every filter it
  leaves out a record whose bound the ledger would refuse (malformed, or above
  a witness value). It builds no ledger. `lower_bound_coverage` reports how much
  of a pool is exact, lower-bounded, or upper-bound only, with the ignored
  bounds (`refused`) and the malformed records.
  `planner.lower_bound_transport`, recorded as `lower_transport` on every
  `plan` result and campaign record, says whether each lower endpoint is
  unchanged, raised, lowered, or vacuous (an infinite endpoint, `k = 0`)
  across the step.
- `symplectic_calculus.py` — off the default consumer path; driven opt-in by
 the stabilizer-sort frontier search below. Machine-side companion for general (non-CSS)
 stabilizer codes: the symplectic state, the move set (`SYM-SKIP`,
 `SYM-DELETE-CHECK`, `SYM-ADD-CHECK`, `SYM-DIRECT-SUM`, and the cross-layer
 `X-SYMPLECTIC-DOUBLE` and `X-SYMPLECTIC-HALVE`), and the Pauli-distance
 ledger. Since 2026-12-11 the two cross-layer moves are admitted on line
 `stdStab-1` (`spec/VERSIONING.md` §4.3), at `contract-proved` since
 2026-12-13, and its `SYM-`
 kernel moves are the admitted stabilizer-sort kernel commands
 (`spec/OPERATIONAL_SEMANTICS.md` §2, *Stabilizer-sort kernel rules*). This
 module is a derived transcription of those cards (`OBL-STDSTAB-1-CONTRACT`
 item 8): doubled and halved qubits are labelled by card position, and the
 halving data is an ordered list of pairs. `Q` is kept in written order and a
 direct sum's namespace is the concatenation `Q₁ ++ Q₂`, because
 `X-SYMPLECTIC-DOUBLE` reads that order (`≡` is not a congruence for it,
 maintainer decision of 2026-12-12). Its interval
 rules agree with `spec/JUDGMENT_LAYER.md` §2o. It stays off the default
 consumer path (`priced_calculus.py` evaluates CSS states only). It also
 ingests and exports stabilizer challenge entries
 (`SymplecticState.from_challenge`, `to_challenge_checks`;
 `SymplecticLedger.from_challenge` reads only the entry's Pauli witness) and
 draws seeded random stabilizer-sort states (`random_stabilizer_state`).
- Stabilizer-sort frontier search, opt-in: a campaign with no
 stabilizer source, family or seed is unchanged. `stabilizer_source.py`
 (`StabilizerSource`) proposes `SYM-DELETE-CHECK`, `SYM-ADD-CHECK`,
 `SYM-DIRECT-SUM`, `X-SYMPLECTIC-DOUBLE` and `X-SYMPLECTIC-HALVE` children
 from the beam; `halving_data.py` supplies the halving data by search (the
 doubled shape, then a budgeted finder; the transition checks the premise)
 and the data rides on each halved child's provenance and lineage;
 `pauli_search.py` is the Pauli witness search (bounded enumeration by Pauli
 weight, then information-set sampling of the symplectic centralizer) and the
 search-control connectivity over Pauli supports, which is not the calculus
 property κ. `frontier_search.py` dispatches witness search, connectivity and
 report fields on the candidate's sort and, with `stabilizer_board=`, judges
 a stabilizer-sort candidate against the stabilizer leaderboard
 (`board.stabilizer_board_entries`). `plan` stays CSS-only and refuses a
 stabilizer-sort state and the cross-sort families. A stabilizer find goes to
 the gate as a `code_type: "stabilizer"` entry (`challenge_gate`). The
 modules read the stabilizer sort by shape and do not import
 `symplectic_calculus.py` (an import-boundary check in the development
 repository enforces this); halving
 takes the transition as the injected `halve=` callable.
 `experiments/stabilizer_frontier_run.py` runs a campaign and checks small
 finds against the exhaustive oracles (a test, never a lower bound).
- Campaigns: use `run_campaign` rather than a hand-rolled loop over `plan`.
 It takes a `verifier` callable for deep refutation, which drops a child
 whose returned distance differs from its witnessed upper endpoint in
 either direction (`command_verifier` wraps an external dry-run;
 `deep_verify=True` names no verifier, so it screens nothing and warns),
 and `experiments/campaign_with_gate.py` is the end-to-end example:
 `run_campaign(..., staged=True, log_path=...)`, export, then staging
 through `staging.py` or the qldpc-challenge `coordination` gate.
- `planner.py`, `certificates.py` — consumer-side planning and certificate
 helpers (including `compositional_search` for multi-parent `A-PRODUCT`,
 `A-CONCAT`, `A-PULLBACK`, `A-PUSHOUT`, and `E-GLUE` candidate
 filtering). Bounded searches (the planner's sector-targeted search and the
 strict-improvement enumeration fallback) attach a `heuristic_outcome`
 record in the admitted `probabilistic` claim shape (`spec/CLAIMS.md`,
 *Admission*): a claim about the search that moves no ledger
 endpoint. `certificates.py` also translates a state and a kill certificate
 into Lean source for the mechanized checker
 (`lean/CodeCalculus/CertificateChecker.lean`);
 `experiments/certificate_lean_instances.py` regenerates
 `lean/CodeCalculus/CertificateInstances.lean`, and
 `test_certificate_lean.py` pins the committed file to the generator. The
 translation is untrusted and the Python checker stays the prototype: a
 certificate is `certificate-checked` only when `lake build` accepts the
 theorem generated for it.
 A second format, the pruning tree
 (`build_sector_lower_bound_tree_certificate`,
 `check_sector_lower_bound_tree_certificate`, `lean_tree_instance_block`),
 covers the vectors below the bound by classes, so its size follows the
 search and not the ball: about 4,500 nodes against 174,437 vectors for
 the bound 6 on the 30-qubit cyclic two-block code over `Z_15` that
 `experiments/certificate_lean_instances.py` uses. It uses no code symmetry.
 `ingestion.py` translates an external matrix presentation into a Lean
 `CodeState` under the contract of `spec/REPRESENTATION.md` §9: the
 canonical row order, the binding hash (`checks_sha256`, the one
 qldpc-challenge computes), the Lean block with its kernel-checked binding
 theorem, and `binding_failures`, which re-derives the hash from the Lean
 source. `experiments/code_state_lean_instances.py` regenerates
 `lean/CodeCalculus/IngestedInstances.lean`, prints a module for one
 presentation with `--presentation FILE --name NAME`, and checks the
 committed bindings with `--verify`; `test_code_state_lean.py` pins all
 three. `challenge_entries.py` sorts a directory of challenge entries into
 CSS parents (converted by `ingest`), stabilizer entries, and refused
 documents, under the contract in [`../README.md`](../README.md)
 (*Challenge entries: CSS only*).
 The planner enumerates removals (deletion, peel, puncture),
 screens them, transports the carried ledger, and ranks the survivors;
 `bounded_support_search` is its recorded-budget search over
 supports: a child's supports are enumerated by weight under `budget` and
 `max_weight` (defaults `DEFAULT_SUPPORT_BUDGET`,
 `DEFAULT_SUPPORT_MAX_WEIGHT`), a witness found is handed to the ledger's
 own transport as a post-step observation, and a sector without one is
 recorded as "no survivor found up to weight `w`" with no lower endpoint
 raised. Sectors the enumeration leaves open can then be searched by
 information-set sampling (`information_set_trials`,
 `machine/witness_search.py` `information_set_witness`): light vectors of
 the sector's logical cosets, each validated before use. They reach the
 distances of the qldpc-challenge leaderboard's codes, where the enumeration
 stops at weight 2 or 3. The stage
 only lowers upper endpoints. When `support_search` is set,
 `plan(..., support_search=...)` runs the search on every surviving child
 with the stage on (`DEFAULT_INFORMATION_SET_TRIALS`);
 a direct call and `tighten_ledger_with_search` leave it off unless asked.
 `plan` and `candidate_moves` raise `TypeError` on a keyword they do not read
 (`PLAN_EXTRA_KEYWORDS`, `CANDIDATE_MOVES_EXTRA_KEYWORDS`).
 `board.py` is the one board-snapshot parser of the planner and the
 compositional pool.
- **Move-family registry (`move_families.py`):** one record per move family
  the planner proposes (taxonomy ID, arity, default, legacy keyword,
  enumerator, configuration bounds). `candidate_moves` enumerates through it,
  and `plan`/`candidate_moves` take `families=`: a collection of IDs, or a
  mapping from ID to `True` or a configuration dict, which can also leave a
  default family out. The legacy keywords (`add_check=`, `rebase=`, ...)
  resolve to the same batches.
- **One-step children (`one_step.py`):** for a campaign script that applies
  each family once to a parent. `one_step_children(state, ledger, ...)` yields
  one proposal per candidate, lazily: the operation with its row identifiers,
  the child with `(n, k, w)` and checks hash, its transported ledger, the
  parent witnesses that did not survive, or the refusal. `w_max`, `min_upper`
  and a `prefilter` callback drop a peel or graft before the child is built,
  from its display weight and `carried_ceiling`; `graft_order` is `"natural"`,
  `"best"` or `"all"`; `counts` is filled with per-family totals.
  `resolve_move(state, op, sector, qubit, order)` applies one qubit-keyed move.
  Enumeration order, class representatives, chain order and filters are search
  control: they widen no admitted operation, a proposal is a child only as the
  value of `apply_operation`, and its ledger only as the value of
  `DistanceLedger.propagate`. Deduplication by colour class is a heuristic and
  can lose an inequivalent child (`dedup_classes=False` tries every qubit).
- **Import report and export (`state.py`, `ingestion.py`):**
  `CodeState.from_challenge_with_report` (and `ingest_with_report`) return,
  with the state, an `ImportReport` that maps each presented row to its
  `Row.id` or, for a dependent row the import dropped, to the retained rows it
  is the sum of. `CodeState.renumber_qubits` closes the gap a peel, graft or
  puncture leaves in the labels, and `export_challenge(state, witnesses)`
  writes the state as a challenge presentation on `0 .. n - 1`, with the qubit
  and row maps, the witnesses carried by them, and `transport_recipe` for
  operations written against the state.
- **Frontier search (`discovery_sources.py`, `frontier_search.py`):** the
  alternative to `run_campaign`'s greedy descent. Candidates come from three
  sources: `UnarySource` (registry families on the states the search keeps),
  `FactorSource` (`A-PRODUCT` and `A-CONCAT` on a factor library, built only
  when the predicted point is not dominated on the board) and
  `TwoBlockSource` (`L-GROUP-ALGEBRA` codes over Z_l x Z_m at block lengths
  where the board is sparse). `FrontierSearch` screens each candidate
  (board connectivity, duplicates), runs the witness search with the
  information-set stage, keeps the best `beam` states, picks a source each
  round by UCB1 on its yield, and stops a source after `patience` dry
  rounds. Its report gives yield per source and the frontier of what it
  found. A found `d` is a witness upper bound unless a `verifier` answered,
  so a "promising" candidate is a prediction to stage through `staging.py`
  and the challenge's gate. Run it as
  `python3 machine/experiments/frontier_search_run.py --board DIR`.
  With `--allocation yield` (`yield_allocation.py`) the source and the order
  of the beam parents it is fed follow a UCB1 bandit over
  `(source, move, parent family)` arms rewarded by gate passes that strictly
  advance the board snapshot; it only orders work, never changes a candidate.
- **More sources and the challenge's verifier:** `constructor_samplers.py`
  samples constructor specifications at board sizes (`ConstructorSource`):
  two-block, `L-HGP`, `L-LIFTED`, `L-BALANCED` and `L-TANNER` codes, and
  `L-TILE` (periodic), `L-NESTED-CSS`, `L-MAPPING-CONE`, `L-MONOMIAL`,
  `L-BRUHAT`, `L-BOOTSTRAP`, `L-SHEAF`, `L-PAIR-PARTITION` and `PP-SCALE`.
  `composite_sources.py` builds `A-QUOTIENT` (from a constructor's symmetry
  metadata), `L-CLIFFORD-IMAGE` (from the board's stabilizer entries),
  `A-PULLBACK`, `A-PUSHOUT` and `E-GLUE` candidates. `UnarySource` also
  proposes `C-COLUMN-CNOT` and `E-DECOUPLE`. `challenge_gate.py` writes a
  candidate as a challenge entry and runs the challenge's own
  `verify/qldpc_verify.py` on it (`--gate CHECKOUT` in the CLI; `--sources all`
  runs every source). A candidate that passes has the board's `upper_bound`
  tier, not a proven distance. The frontier search also drops candidates
  outside the board's size and check-weight limits (`board_admissible`).
  `A-DOUBLE`, `E-SPLIT`, `C-DIRECT-SUM`, `L-EMPTY` and `L-FREE` have no source:
  the covers a simple wiring gives are disconnected, splits and direct sums
  are disconnected, and the last two have no checks.
- **Designed inputs (`designed_samplers.py`):** samplers that draw from
  structured inputs rather than at random. `L-GROUP-ALGEBRA/bb-form` draws
  bivariate-bicycle polynomials `a = x^i + y^j + y^k`, `b = y^p + x^q + x^r`
  (`bb_form_specs` enumerates them at one group size); `L-LIFTED/girth-6`
  builds `LP(A, A*)` from a monomial base matrix with no 4-cycle; and
  `L-HGP/library` takes hypergraph products of cyclic codes with known
  distance (`CYCLIC_CODES`). `L-GROUP-ALGEBRA/lift` (`TwoBlockLiftSource`)
  builds the degree-2 group covers of the two-block codes the search keeps,
  one per exponent lift; for a base with `k >= 1` these are `L-GROUP-ALGEBRA`
  evaluations, not `A-DOUBLE` ones (`spec/TAXONOMY.md` section 2.16). The
  `A-PULLBACK` source now picks its maps from the partitions every row meets
  evenly and skips a pair whose predicted check weight exceeds the board's
  cap, instead of building it first.
- **Board neighbourhoods (`neighbourhood_source.py`):** `load_parents`
  rebuilds the board's two-block group-algebra entries (bivariate bicycle,
  cyclic, metacyclic, affine, dihedral, dicyclic, and GAP small groups when
  `gap` is installed) from their construction text, or an abelian one from its
  own checks, keeping a parent only when the rebuilt `(n, k)` and check
  weight match. `NeighbourhoodSource` proposes one-term replacements (and,
  optionally, deletions and two-term replacements) of each parent's
  supports with `k >= 1`, records the parent link in provenance, and ranks
  them against the board; the `same-d` mode keeps only neighbours that
  would enter the board at the parent's distance with more logicals or a
  lower weight. `reach_prune` drops a candidate only on a witness lighter
  than the board threshold `reach_threshold`, deepening along an
  `n`-scaled `depth_schedule`; a survivor's distance is an upper bound and
  the candidate a prediction. Sources `neighbourhood` and
  `neighbourhood-same-d` in `frontier_search_run.py`.
- **Verification ladder (`verification_ladder.py`):** the stages a
  frontier-search candidate climbs are the witness search, the confirmation,
  the gate and an optional deep check. A flat 2,000-trial confirmation is too
  shallow above about 250 qubits, so `FrontierSearch(confirm="scaled")` lets
  the confirmation's trials grow with `n` and the board threshold
  (`--confirm scaled`), and `deep_verifier=` adds a long refutation search
  after the gate: `challenge_gate.challenge_deep_verifier` runs the
  challenge's `verify/heuristic_certify.py` (`--deep-trials N`). The deep
  check runs on each find as it appears, or later through
  `deep_check_pending` (`--deep-mode deferred`), which removes refuted finds
  and restores the ones they had displaced. A lighter logical lowers the
  candidate's `d` or refutes it (`refuted on deep check`); its witness enters
  the ledger only through the consumer's transport, and a number without a
  validated witness changes no ledger. Each candidate records its stages
  (`ladder`, `highest_stage`), which the report shows when a ladder option is
  in use, and `YieldAllocation(reward="deepest")` rewards only what survived
  the deepest stage, taking a reward back when a deferred check refutes the
  find (the default reward whenever a deep verifier is set). Scaled
  confirmation saturates at its 20,000-trial cap at large `n`; past that the
  deep check is what looks deeper. Surviving every stage is not evidence of
  a distance: `d` stays a witness upper bound.
  `challenge_deep_verifier(..., seeds=[...])` runs the check once per seed and
  combines the answers (`combine_deep_reports`): the lightest weight found,
  `refuted` when any seed refutes, `corroborated` only when every seed
  answers and corroborates, and `seed_reports` per seed.
  `attach_witnesses=True` records the answer's witnesses on the ledger it
  is handed through `record_witness`, which re-validates each support; a
  refused support is counted in `witnesses_dropped`, and one lighter than a
  carried lower endpoint is reported in `witnesses_conflicting` and not
  written.
- **Long runs (`search_checkpoint.py`, `candidate_store.py`):**
  `FrontierSearch.run(seconds=, round_seconds=, checkpoint=)` bounds a run in
  time, caps one round's proposal for a source that takes a deadline (the
  board neighbourhoods, whose single round could otherwise last minutes), and
  rewrites a checkpoint as it goes; `FrontierSearch.resume(path)` continues
  from it in a new process, in a search built the same way (a different
  board, source set or search setting is refused). A source declares its
  position with `checkpoint_attrs` or `checkpoint_state`/`restore_state`; one
  that declares neither starts over, and the restored fingerprints make the
  search count its repeats as duplicates. The checkpoint is a `pickle` file:
  load only one this machine wrote. `FrontierSearch(store=CandidateStore(path))`
  appends every evaluated candidate to a JSON-lines file with its status,
  ladder and provenance, and a promising candidate's checks, so finds outlive
  the run (`CandidateStore.finds`, `.document`) and, with `skip_stored`, a
  later run does not evaluate them again. `frontier_search.refine_search` is
  the engine on one code with the unary moves and a beam of one: the greedy
  campaign's refining role with this search's ladder, store and checkpoints
  (`run_campaign` keeps distance targets, staged depths and priced moves).
  CLI: `--seconds`, `--round-seconds`, `--checkpoint` (continues when the
  file exists; `--fresh` starts over; `--rounds` is the total across
  resumes), `--store`, `--skip-stored`.
- **Lower endpoints in the search (`search_lower_bounds.py`):** by default
  every seed loads from a board entry file with no lower endpoint, so no
  candidate has one. `--parent-pool MANIFEST` loads seed parents and factors
  through `parent_pool.ledger_from_record`, which reads a record's certified
  tier (`exact`, `lower_bounded`) as a supplied lower bound; the unary
  moves' own transport then carries it to their children
  (the search lower-bound audit of 2026-12-06 lists what each operation
  gives), and `--constructor-cells` lets the `L-HGP` samplers read the cell
  the repository computes. A find with a nonzero lower endpoint reports
  `d_lower`, `d_lower_X`, `d_lower_Z` and `d_lower_basis`, the ledger's
  conditions naming every input it rests on; `d_lower == d` reads "closed
  relative to the listed inputs", followed by the inputs' tier or kind (for
  example "(tier lower_bounded)"), never exact or verified, because the
  consumer checks a supplied bound's shape and not its truth. A candidate
  whose witness search finds a validated witness lighter than a carried
  lower endpoint is `contradicted` (an input is false) and is listed in the
  report with the clash and its inputs, where it used to count as `refused`
  or, at confirmation, stay promising. The inputs behind the clash are then
  contradicted for the rest of the run, checkpoints included: a later
  candidate resting on one is searched with every lower endpoint withdrawn
  (`lower_withdrawn` per source, `children_withdrawn` in `seeding`), and
  `contradicted_inputs` groups the contradictions by input, which is what
  a maintainer corrects in the pool. A lower endpoint does not change
  which candidates are promising. A board entry's `distance.d`, a gate pass
  and a predicted product distance are never read as lower endpoints.
- **Glue children's lower endpoints (`--glue-lower-bounds`):**
  `GlueSource(..., carry_lower=True)` gives each `E-GLUE` child the lower
  endpoints `spec/JUDGMENT_LAYER.md` §2b states without a certificate: in
  every sector and the full distance, the minimum of the factors'. The ledger
  is derived by the transport the glue factors through
  (`composite_sources.glue_child_ledger`): `C-DIRECT-SUM` on the two factors,
  then one `C-ADD-CHECK` per seam check, with a check that the final rows
  equal the glue child's; factor witnesses are kept only where they survive
  every seam check. `DistanceLedger.glue_lower_bounds(other, left_state,
  right_state, seams, child_state)` is the certificate-free half of the
  `E-GLUE` transformer (lower endpoints, plus factor witnesses revalidated in
  the child, with a condition saying it is not an admitted `E-GLUE`
  evaluation); it refuses unless the child equals the direct sum with the
  seam checks added. Both routes raise the full lower endpoint to the
  minimum of the sector lower endpoints (`d = min(d_X, d_Z)`), so they give
  the same endpoints. The provenance names the derivation (`lower_derivation`), and the source's
  `diagnostics` count carried children and fallbacks. No seam certificate is
  read or made, and `DistanceLedger.glue` still refuses without one. The
  endpoints are nonzero only for factors that carry one, so the option pays
  with `--parent-pool`. Off by default: every glue child then starts at
  `[0, +inf)` as before.
- **Targets (`search_targets.py`):** `FrontierSearch(targets=[...])`, or
  `--target 'n=240:320,k>=4,w<=8,d>=26'` (repeatable), names the board cells
  to reach. A target's threshold at `(n, k, w)` is the larger of the board
  threshold `reach_threshold` and its own `d` floor; a point's headroom is
  `d` minus that threshold. A candidate whose `(n, k, w)` is in no target is
  `off target` before any witness search is spent on it, and one whose
  upper bound (after every ladder stage) is below its targets' thresholds is
  `below target`. `FactorSource` drops pairs whose predicted `(n, k, w)` is
  off target or whose predicted upper bound cannot reach, and ranks the rest
  by predicted headroom; `NeighbourhoodSource` skips parents whose `n` no
  target admits (its moves keep `n`) and prunes against the target
  threshold. Kept states are ordered by headroom after the promising flag.
  The report lists per target the candidates in it, those below it, those
  that reached it and the best point. A positive headroom says a candidate
  may reach a target: its `d` is an upper bound. Off-target children leave a
  sample of where they landed, `off_target_points` (up to eight distinct
  `(n, k, w)` points with counts, the rest under `other`), in the search's
  per-source stats, `NeighbourhoodSource`'s per-family stats and
  `FactorSource.diagnostics()`, so a misaimed target shows in one look.
- **Lineage (`search_lineage.py`):** `FrontierSearch(lineage=True)`
  (`--lineage`) records for every candidate its root (a board entry, seed or
  factor) and the moves from it through the states the search kept, read
  from the parent each source names (`parent`, `cover_of`, `factors`); a
  find reports `lineage` and `depth`, and the store keeps them.
  `max_depth` (`--max-depth`) makes a deeper candidate `too deep` before its
  witness search. Moves that read the beam (unary, quotient, two-block
  lift) already chain; two options let the board-seeded sources build on
  the search's own finds: `NeighbourhoodSource(adopt_finds=True,
  max_adopted=)` (`--adopt-finds`) turns its promising finds into parents,
  so their one-move neighbours (two moves from the board entry) are
  enumerated next, and `FactorSource(grow=True, grow_max_n=)`
  (`--grow-factors MAX_N`) takes small promising finds into the factor
  library and queues their pairs. Checkpoints keep adopted parents, the
  grown library and the lineages.
 Sector-swap exploitation is
 `sector_swap_exploitation` in `priced_calculus.py`, which applies
 `E-LOCAL-HADAMARD` at `T=Q` when the carried ledger says the other sector
 is the stronger one for the target and records the reason and the
 full-distance invariance; `plan(..., sector_swap=True)` offers it as a
 candidate and `bounded_sector_search` applies it first.
- **Opt-in `C-ADD-CHECK` and `E-SPLIT` moves:** `plan`,
  `plan_chain` and `run_campaign` take `add_check=` and `split=` (`True`, or a
  dict of bounds over `ADD_CHECK_DEFAULTS` and `SPLIT_DEFAULTS`). Added checks
  are the lightest admissible supports, alternating the sectors. Splits cut the
  rows crossing a connected block of at most `max_block` qubits, one of two
  complementary blocks; a split child is separated, so it is kept only with
  `include_disconnected=True`. A cut-off enumeration sets `truncated` in the
  family's applicability record. No price or enumeration is supplied, and no
  lower endpoint is raised by the search.
- **Constructor seeds:** `constructors.constructor_seed_specs(
  max_qubits=8)` enumerates small specs of the six `SEEDED_CONSTRUCTORS`
  families, four of them (`L-HGP`, `L-NESTED-CSS`, `A-CONCAT`, `A-DOUBLE`)
  with their conditional distance cell (trusted inputs, as for every
  cell); `planner.seeded_parents(target)` builds the parents a campaign starts
  from. `PLANNER_UNPROPOSED_REASONS` records why each other admitted ID is
  neither a move family nor seeded, and `move_applicability_report` returns it
  as `"unproposed"`.
- **Board objective:** `plan(..., board=...)` takes a snapshot (a
  list of entries, a dict, or a directory of entry files, whose stems are the
  slugs) and annotates each result with `board_dominated`, `advances_by` and
  `collision_risk` (whether the board already has its `(n, k, d)`; `None` when
  `d` is unknown). `objective="board"` ranks, within each verdict class,
  undominated candidates that dominate an entry or take a new `(n, k, d)`
  first. `d` is the ledger's upper endpoint when finite, so this is a
  prediction used for ordering only.
- **Applicability diagnostics:** `bounded_sector_search`
  always returns an `"applicability"` record (also fillable in place via
  `diagnostics=new_applicability_record()`). It reports, per move family,
  `enabled`, `enumerated`, and the first stage that rejected each candidate
  (`apply_fail`, `bare_qubit`, `disconnected`, `derive_fail`, `min_upper`,
  `min_lower`, `deep_refuted`, `screened`, `dominated`, `over_budget`,
  `survived`, `improving`). `plan()` fills the same record
  inline, so accounting costs one increment per drop rather than a second
  replay. A family with `enabled: false` (e.g. `P-REBASE` by default) was
  never tested — distinct from one that failed. This is search control: it
  moves no ledger endpoint and discharges no obligation.
  Each family also carries `refusals`, which counts its `apply_fail` drops by
  the premise `apply_operation` named (row identifiers erased).
- **Parent-level applicability report:**
  `move_applicability_report(state, weight_cap=None)` answers, for one parent
  and no ledger, why each move family does or does not give a usable child.
  It tries the whole candidate domain of `C-DELETE-CHECK`, `E-PEEL`,
  `E-PUNCTURE`, `E-GRAFT`, `P-REBASE`, and `E-EXTEND`, where the planner's
  enumerators skip candidates they can see will fail, and the default bounded
  domains of `C-ADD-CHECK` and `E-SPLIT`. Each candidate is
  counted once: under `refusals` by the failed premise, under `screens` when
  the child has a bare qubit, another validated weight-1 logical
  (`weight_one_logicals`, so the child has distance 1), a disconnected Tanner
  graph, or a check weight above `weight_cap`, or as `usable`. `blocking`
  names the most frequent reason when nothing is usable, and `parent` holds
  the per-sector column-weight histogram a peel depends on.
  `experiments/applicability_report.py ENTRY.json [--weight-cap W]` prints
  the report as a table. Search control only: no endpoint moves.
- **Objective-aware search:** `bounded_sector_search(...,
  objective=...)` selects the axis on which a candidate counts as improving:
  `"distance"` (default, the carried sector interval), `"weight"` (maximum
  displayed check weight), `"n"`, `"k"`, `"board"` (ranking candidates against a
  supplied snapshot via `board_annotation`), `"board_frontier"` (also
  `"frontier"`, ranking candidates against a supplied non-empty snapshot by
  guaranteed lower-endpoint `advances_by` and heuristic `collision_risk` /
  `new_slug_score` — not calibrated probabilities — see
  `board_frontier_assessment` and `rank_by_board_frontier`), a dict with
  `axis` and optional `targets` (e.g. a missing-n set) or `board`, or a
  callable. `plan` orders candidates
  by the same objective so a weight/n/frontier-improving child is seen within the
  budget. The distance objective cannot see a weight, n, or board-frontier gain, so campaigns
  targeting those axes must pass the matching objective explicitly.
- **Layout carry and locality search:** `plan`, `plan_chain`, `run_campaign`
  and `bounded_sector_search` take `layout=`, the parent's `locality` block
  (`coordinates` indexed by qubit label, and `layers`). Each candidate then
  carries its inherited layout under `"layout"` and, under `"locality"`, the
  exact squared radius, a display radius and the class of
  `spec/JUDGMENT_LAYER.md` §2d, computed on the child's own display. A removal,
  graft or rebase child reads the parent's points at its qubits; a child with
  a new qubit gets `None` for both, and a deeper search does not expand it
  under a layout objective or screen. `require_locality=` (a class name;
  tighter classes qualify) and `max_radius=` (compared exactly) drop children
  before any witness search, counted as `locality` in the applicability
  record. `objective="radius"` ranks by squared radius then class,
  `objective="locality"` by class then radius, within each verdict class, and
  a candidate improves when it is strictly below the parent's. With a layout,
  `layout=` alone only reports: the candidates and their order are those of the
  same call without it. Under a locality screen or layout objective, domination
  reduction drops a candidate only for a batch-mate that is also at least as
  local, and deduplication keeps equivalent codes that differ in locality, so a
  batch can be larger. `plan_chain` entries and `run_campaign` records hold
  `"locality"` as JSON-serializable data (`radius_squared` as an exact string
  such as `"25/4"`); `plan_chain` entries hold no layout object. A candidate's
  `"layout"` is search data that the exporter does not read:
  `export_challenge_entry` still takes the parent document and derives the
  child's layout, with `modules` and `contributed_by`, from it. The parent's
  radius and class are measured on the display passed in, so a child whose
  display reduction only drops a redundant wide row still counts as an
  improvement. Constructor outputs have no layout. Module
  assignments are not carried by the search. Search control only: no endpoint
  moves.
- **Lower-bound transport soundness and pruning:** Lower-bound
  transport soundness (`proved`, `conditional`, or `unavailable`) and required
  hypotheses per operation are specified in `spec/JUDGMENT_LAYER.md` §2b and
  `machine/consumer.json`. Unsourced or contradictory bounds raise
  `NoDerivation` (or `Malformed` on constructors); heuristic failures are never
  promoted to lower bounds. `DistanceLedger.detect_inflation` and
  `detect_candidate_inflation` check reported distances against carried upper
  bounds (`inflated`) and reported distances or validated witnesses (when
  `state` is provided and `validate_witness` accepts them) against carried
  lower bounds (`lower_contradiction`). `prune_by_lower_bound` and
  `plan(..., min_child_lower=..., max_lower_drop=...)` filter on the **carried
  (proved or conditional) lower bound**, not on the true distance — families
  whose rule resets the lower endpoint to `0` (`C-DELETE-CHECK`, `E-PUNCTURE`,
  `E-SPLIT`, and the non-spliced sector of `E-GRAFT`) cannot pass
  `min_child_lower >= 1` without a sourced conditional price. The two filters
  are recorded under separate drop reasons: `min_lower` and `max_lower_drop`.
- **Presentation and constructor separation:** a sector swap is a presentation
  symmetry (`spec/OPERATIONAL_SEMANTICS.md` §4.27) and is returned under `"presentation_candidates"`, never in
  `"improving"`. `constructor_specs=...` evaluates typed constructors through
  `constructor_candidates()`, filters them by the same objective, and returns
  each with a `structural_profile` (`connected`, `blocks`, `block_sizes`) from
  `constructors.py`; that profile mirrors the gate's direct-sum screen before
  a child is staged. A constructed ledger still starts at `[0, +inf)` with no
  automatic distance rule. The `E-EXTEND` enumerator checks the commutation
  and independence premises before yielding a single-qubit addition, so it
  yields no candidate that could only fail `apply_operation`.
- `constructors.py` (`priced_calculus.construct`): evaluates every admitted
 constructor (`ADMITTED_CONSTRUCTORS`, 23 of them). Among them `L-TILE`,
 `A-PRODUCT`, `A-DOUBLE` and `L-NESTED-CSS` have a commutation premise whose
 failure is `NoDerivation`. `DistanceLedger.for_constructed` starts their
 ledgers at $[0, +\infty)$ with sourced lower bounds only.
 `experiments/constructor_lean_instances.py` regenerates
 `lean/CodeCalculus/ConstructorInstances.lean`, where the kernel checks
 that the Lean state updates equal `construct`'s states on one or two
 instances per constructor; `test_constructor_lean.py` pins
 the committed file to the generator and checks that every admitted
 constructor has a Lean production, rule, and instance.
- `seeder.py`: deterministic parameter-space seeder across all 23
  `ADMITTED_CONSTRUCTORS` (`seed_constructor_specs`, `seed_parents`,
  `seed_discovery_loop`), extending `constructors.constructor_seed_specs`
  beyond `max_qubits <= 8`. Constructed ledgers start at `[0, +inf)` by
  default (`include_cells=False`); `A-PRODUCT` never emits a cell without a
  caller's display certificate. `seed_discovery_loop`'s `budget` is per
  parent by default; `budget_scope="shared"` makes it one verifier budget
  split across constructors, round-robin or by the policy
  (`allocation="policy"`), through `discovery_loop.spend_shared_budget`.
  `discovery_step`, `bounded_search` and `seed_discovery_loop` pass every
  verification outcome to the policy's `observe_outcome`
  (`DecisionRouter.observe`; `feedback=False` turns it off). That changes
  only the policy's later ordering, never a verdict or an interval.
- `constructor_bounds.py`: opt-in, source-tagged analytical
  `constructor_cell`, `lower_bounds`, and `intervals` builders for
  `L-HGP`, `L-MONOMIAL`, `PP-SCALE`, and `L-LIFTED` (`enrich_constructor_spec`,
  `enrich_constructor_specs`). Supplied bounds remain trusted inputs checked
  for shape only; `PP-SCALE` and `L-LIFTED` require an explicit caller
  `source`, and `L-HGP` enrichment omits the cell when either sector has no
  finite classical bound (`k = 0`).
- `lc_to_css.py`: Wang-Krastanov single-qubit (`b = 1`)
  LC-to-CSS decision and conversion adapter emitting `L-CLIFFORD-IMAGE`
  constructor specs via GF(2) linear constraint propagation and backtracking
  search.
- `local_sat_seeder.py`: SAT-based local-grid CSS parent
  synthesizer (`local-sat-css` family) with `pysat` / pure-Python DPLL
  backends, honest layout metadata, and optional `min_distance` screening.
- `experiments/decision_router_benchmark.py`: UCB1 candidate
  ranking benchmark for the decision router (ordering only; touches no verdicts
  or intervals).
- `oracle.py` — **oracle only.** Small-`n` exhaustive exact-distance utility for
 verification/audit; never imported by the consumer or planner. Explicit
 `n` ceiling (`ORACLE_N_CEILING`).
- `fixture_conformance.py` — full fixture-conformance evaluator.
- `lean_obligation_coverage.py` — for each obligation section of
 `spec/OBLIGATIONS.md`, the Lean theorems the section cites that are declared
 under `lean/CodeCalculus/`, and the sections that cite none. It reads text
 and exits non-zero on a theorem cited with its module that is not declared.
 It is a navigation aid, not evidence of mechanization.
- `lean_fixture_coverage.py` — record-by-record conformance against the Lean
 transcription. It reports which fixtures Lean transcribes (all but `W24`),
 and compares each transcribed Lean state, read as text, with the JSON state
 it names; it exits non-zero on a mismatch.
- `fixtures/`: `mvp_fixtures.json` (the state-level fixture surface),
 `qldpc_10_2_3_b.json`, and `symplectic_fixtures.json` (the symplectic
 move set's records, replayed by the symplectic harness; not part of the
 acceptance surface).
- `experiments/`: the priced-conformance harness
 (`priced_conformance_harness.py`), the asserted discovery-loop stress battery
 (`stress_campaign.py`: four quadrants covering oracle import
 hygiene, all 23 admitted constructors + Pareto/domination brute-force +
 small-`n` oracle differential, medium-`n` pinned gate differential with
 operational prune precision and re-measure rate, invariant fuzzing,
 adversarial inputs, and an `n = 100–120` scale ladder; per-quadrant
 wall-clock budgets are advisory metrics rather than consumer-invariant
 violations; committed baseline recorded at
 `experiments/stress_campaign_report.json` (whitelisted in `.gitignore`);
 PR CI runs fast smoke-sized trials in `test_stress_campaign.py` and the full
 battery runs weekly in the development repository's CI; empirical
 falsification only, never a proof),
 the symplectic-conformance harness
 (`symplectic_conformance_harness.py`, with the exhaustive Pauli-distance
 oracle), the layout-conformance harness
 (`layout_conformance_harness.py`: random states and layouts, every
 transition transited, each layout cell's direction, formula, and honesty
 claim checked exactly, and the consumer's own layout transport compared
 against the cells), the exact-distance oracle and challenge replay
 (`pinned_challenge_replay.py`), the column-splitting reduction for the
 exposure price (`weight3_split_reduction.py`: builds the weight-three split
 of a parent and compares exhaustive exposure prices), the
 tower price sweep (`tower_sweep.py`: builds concatenation towers from small
 inner codes and compares `tower_deletion_prices` with exhaustive
 enumeration), the `E-GLUE` class-pair check
 (`glue_class_pairs.py`: enumerates glued logicals for re-exposed classes
 and compares the class-pair distance formula with the oracle),
 layout/graft surveys, and recorded reports.
- `test_*.py` — the test suite run by CI (`python -m pytest -q machine/`).
- `requirements.txt` — Python dependencies.

## Run and validate

Python 3.12.

```sh
python -m pip install -r machine/requirements.txt
python -m pytest -q machine/
python3 machine/fixture_conformance.py
python3 machine/experiments/priced_conformance_harness.py
python3 machine/experiments/symplectic_conformance_harness.py
python3 machine/experiments/layout_conformance_harness.py
```

From the repository root, the documentation lint also checks that every rule
transcribed in `consumer.json` and `semantics.json` carries a `source` resolving
to a `spec/` section naming its operation:

```sh
sh scripts/lint_docs.sh
```

The pinned qLDPC replay and the full discovery-loop stress battery additionally
need the challenge repository at a pinned commit (see [`../README.md`](../README.md));
the offline quadrants of `stress_campaign.py` run without a challenge checkout
(pass `--ci` for the minimal PR CI smoke trial counts):

```sh
python3 machine/experiments/stress_campaign.py --quick
```

A run passes when it finds no invariant violation outside the script's
`KNOWN_VIOLATIONS` allowlist; the per-phase wall-clock budgets are advisory
and never fail a run. The report (schema `stress_campaign.v1`) records, for
each violation, the seed, the serialized state, the move sequence, the
quadrant and the check, which together reproduce it. A clean run means the
battery failed to falsify the consumer and planner on the inputs it tried; it
is not a proof or a confirmation of soundness.

## Opt-in planner and campaign flags

Default reachability enables `C-DELETE-CHECK`, `E-PEEL`, `E-PUNCTURE`,
`E-EXTEND`, `E-GRAFT`, and (when sector-targeted) `E-LOCAL-HADAMARD` at `T=Q`
(`sector_swap=True`). The following opt-in surfaces require explicit caller flags
or inputs:

- `add_check` (`C-ADD-CHECK`): pass `add_check=True` (or a dict of bounds)
  to `plan`, `plan_chain` or `run_campaign`; a single check is also applied
  directly through `apply_operation` / `CodeState.add_check(sector, support)`.
- `split` (`E-SPLIT`): pass `split=True` (or a dict of bounds) to the same
  functions; a single split is applied through `apply_operation` /
  `CodeState.split(block, cut_ids)`.
- `families`: select move families by taxonomy ID instead of these keywords
  (`machine/move_families.py`).
- `rebase` (`P-REBASE`): pass `rebase=True` to `plan` or `run_campaign` to
  include presentation rebasing candidates.
- `sector_swap`: defaults to `True` in `plan`, `run_campaign`, and
  `bounded_sector_search` (for `T=Q` under `sector_targeted=True`); pass
  `sector_swap=False` to disable, or `sector_swap_min_gap` /
  `sector_swap_require_exact` to guard it.
- `constructor_specs`: pass typed constructor specs to
  `bounded_sector_search(..., constructor_specs=...)` or
  `constructor_candidates(...)`.
- `support_search`: defaults to `True` in `run_campaign` and `None` in `plan`;
  pass `support_search=True` or a config dict `{"budget": ..., "max_weight": ...}`
  to `plan` to run `bounded_support_search` on surviving children.
- `layout`: pass a layout dict or coordinates to `plan(..., layout=...)` /
  `run_sequence` to compute interaction radii and locality classes;
  `layout_provider.py` remains experimental and is not called by default.
- `factor_pool`: pass a sequence of `(right_state, right_ledger)` pairs or
  `{"state": ..., "ledger": ..., "seam_checks": ..., "seam_certificate": ...}`
  dicts to `plan(..., factor_pool=...)` or `run_campaign(..., factor_pool=...)`
  to offer `C-DIRECT-SUM` (requires `include_disconnected=True` to survive the
  connectivity screen) and `E-GLUE` as opt-in binary moves. *Transcription note:*
  [`../spec/TERM_LANGUAGE.md`](../spec/TERM_LANGUAGE.md) makes `C-DIRECT-SUM` an
  expression constructor rather than a command; the consumer
  (`machine/sequence.py` and `machine/intervals.py`) reads a direct sum as a
  step (just as it does for `E-GLUE`).

## Authority

- [`../spec/`](../spec/) is the source of truth; this directory is derived.
- [`../AGENTS.md`](../AGENTS.md) states the hard rules, including that priced
 hypotheses are inputs rather than computed facts, and that the consumer
 checks input shape, not truth.
- [`../spec/GATES.md`](../spec/GATES.md) and
 [`../spec/VERSIONING.md`](../spec/VERSIONING.md) state the proof gates,
 explicit non-goals, and release scope for the calculus and this consumer.