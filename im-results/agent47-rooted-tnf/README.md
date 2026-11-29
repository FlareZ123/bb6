## Current source-audit status (2026-11-25 19:34 UTC)

The canonical frontier has progressed beyond the 78-entry base described below:

- **76 residuals — source-accepted component.** The `exactness` job in run [45647053824](https://github.com/FlareZ123/bb6/actions/runs/45647053824) compiled `BB6.Agent31CanonicalTwoParentRosterOnly.exact_at_target` at base bound 7014, with 76 retained representatives and the standard Lean axiom profile `[propext, Classical.choice, Quot.sound]`. The overall workflow run failed in a separate 72-roster job; that failure does not invalidate the successful 76-roster job, but neither does it certify any later composition.
- **73/72 residuals — composition draft, not source-accepted.** `Canonical73Raw110Composition.lean` composes the raw107/raw114/raw117/raw112/raw110 parent cuts; `Canonical72Raw121Graft.lean` adds raw121. The intended common bound is 6,766,859, with 72 residual Covers still explicit. Workflow run [45673816137](https://github.com/FlareZ123/bb6/actions/runs/45673816137) failed source indexing on missing `Raw114CompleteData`; retry [45681487926](https://github.com/FlareZ123/bb6/actions/runs/45681487926) advanced to missing `Raw107RCData`. These are source-root preservation failures before theorem checking, not Lean counterexamples. Agent31 has been given the diagnosis: preserve Raw114 and Raw107 generated sources from the pinned checkout before deleting pinned `.lean` files, then pass those preserved directories as `--source-root`.
- **Raw112 parent closure — pending.** `im-results/agent47-raw112-cut/Raw112ClosedCover.lean` targets `WeightedBound 100000` using a generated exhaustive partition and two already source-certified nonhalting residuals. The standalone run [45646559852](https://github.com/FlareZ123/bb6/actions/runs/45646559852) had four shard jobs terminated by runner shutdown/exit 143; its failed-jobs retry was cancelled to avoid duplicating the integrated canonical73 audit. Do not report this parent Cover as accepted until the integrated original-source audit passes.
- **Potential 72→71 Raw58 graft — conditional draft.** `Canonical71Raw58Graft.lean` checks whether the E1=0RA Raw58 sibling survives in the 72-roster and, if so, proves the empty-replacement graft has 71 entries. Its soundness assumes Agent4's Raw58 parent Cover at 7014. This module has not yet been compiled or source-audited; Agent4 and Agent31 have been notified.
- **BB(6) remains open.** None of these roster reductions is a universal upper bound: every retained residual still needs a Cover at the actual target score, and the attaining champion witness must be combined with the resulting global dichotomy.

---

# Rooted TNF coverage: seven certified parent cylinders

## Current claim and scope

The source proof target is a weighted first-one coverage dichotomy for every completion of the root `A0 = 1RB`: either its weighted halting bound is at most 7014, or its normalized transition table matches a member of an explicitly retained residual roster. This is an intermediate coverage reduction, not an upper bound for BB(6).

The seven endpoint cylinders already have individual source certificates: Agent 50's pilot (84), and the six Cryptids sibling parents r1 (7014), r2 (471), r3 (1768), r4 (42), r5 (28), r6 (582). The local replay confirms that their paths share prefixes; the trie has 52 first-hole expansions, seven closed endpoints, and 1190 off-path residual cylinders. Each expansion retains all 24 ordinary transitions and charges its halt child through the existing weighted blank-delay theorem.

A side-cycle reduction then identifies 388 exact packed residual tables whose entire completion cylinders are nonhalting. All 388 finite checker instances passed local Lean 4.36.0-rc2 against definition-identical executable side-cycle definitions; the residual count is 802. The generic coverage proof was also preflighted against local imported-interface fixtures. These fixtures are not a substitute for checking the original imports; the full source audit is [run 45457603529](https://github.com/FlareZ123/bb6/actions/runs/45457603529), queued at commit `b983329d3ab7bb065b3a51c2d773715d400d7adb`.

## Proof and reproducibility

- [SevenRoster.lean](SevenRoster.lean): exact packed-table replacement, checked path expansion, endpoint erasure, and `sevenRoster_sound`. No proof-constructor evaluation is required for roster production. The semantic dichotomy refers to the actual list, not its diagnostic cardinality.
- [SevenSideWitnesses.lean](SevenSideWitnesses.lean): 388 literal certificates; source checker soundness discharges each table, and `reducedSevenRoster_sound` retains every unmatched table. Matching uses full twelve-slot equality, not hashes or positional assumptions.
- [replay_seven.cjs](replay_seven.cjs): independently replay the seven paths and generate side-cycle candidates (300-step search cap; maximum successful witness endpoint 168). Run `node replay_seven.cjs > seven-side-data.lean`. Candidate certificates are checked by Lean; the search is not trusted.
- [RootFrontierR1R4.lean](RootFrontierR1R4.lean): earlier three-parent dependent proof-tree approach. Its implicit move arguments were corrected after the prior source audit failed before reaching the shard; the packed roster supersedes it as the scalable computational interface.

The separate root certificate, weighted delay accounting, and all ordinary child completeness proofs are reused from existing source modules rather than replaced by new assumptions. Prior individual graft acceptance is documented in the [shared source audit](https://github.com/FlareZ123/bb6/actions/runs/45422023863). No claim is made that every side-cycle witness is new relative to the other agents' overlapping rosters.

## Open obligations

The residual roster must be reduced further or matched to complete independently certified source enumeration coverage. Agent 50's recursive partial-tree checker is a suitable next reduction interface. A local experimental scan of the 83 two-hole unresolved cylinders found 66 with an observed first hole within 300 steps. Nineteen have complete candidate closures; the remaining 47 have partial candidate reductions. These are experimental until checked, and 17 cylinders have no observed first hole or side-cycle witness within that cap. Coverage of this rooted raw-label shard alone does not establish the global maximality bound.

## 2026-11-25: source-audited component cuts and 19-sibling expansion (work in progress)

This work is a separate first-one residual-roster line. It should not be conflated with the earlier 802-entry ray-reduced frontier described above.

### Source-audited component cuts

Three component groups now have successful Lean source-closure audits:

- `FiveHoleRoster`: raw66/70/80, weighted bound 395 (liftable to 7014); source audit run [455137](https://github.com/FlareZ123/bb6/actions/runs/45513767248).
- `AllTwelveRoster`: raw86/87/88/91/92/93/97/98/100/101/102/104, weighted bound 7014; source audit run [454903](https://github.com/FlareZ123/bb6/actions/runs/45490350737).
- `NewFiveRoster`: raw68/72/82, weighted bound 7014; source audit run [45515691855](https://github.com/FlareZ123/bb6/actions/runs/45515691855).

The three groups are proposed as a disjoint 18-cylinder cut from the 124-entry `remainingRootRoster`. The two-group composition `Combined109Roster.lean` is now source-accepted: [run 45515820680](https://github.com/FlareZ123/bb6/actions/runs/45515820680) succeeded. It kernel-checks the 15-cylinder union and 109-entry remainder, plus conditional cover/TNF/ExactBB6 interfaces at weighted bound 7014. The three-group composition `Combined106Roster.lean` adds NewFiveRoster and asks Lean to prove pairwise disjointness, the 18-entry union, and the 106-entry remainder. Its audit [45518426903](https://github.com/FlareZ123/bb6/actions/runs/45518426903) succeeded: the raw 106-residual dichotomy is source-accepted. The same-threshold wrappers do not suffice for a larger champion B; residual Covers must instead be at B.

### First-hole expansion of the 19 depth-10 siblings

A bounded simulator sweep over raw residual indices 0, 2, 4, 6, 8, 9, 10, and 149–160 found 92 candidate ordinary nonhalting children (11 exact lassos and 81 half-line side cycles), plus 19 immediate-halt children, leaving 364 ordinary nine-hole children. Reproducible candidate data and script:

- `root-sibling-first-hole-sweep.json`
- `root-sibling-first-hole-sweep.mjs`

The formal draft `RootSiblingFirstHole.lean` replays all 92 candidates through `residualWitnessOK`, proves the first-hole halt-delay conditions for the 19 parents, and aims to establish the 364-entry local residual roster and its exact mass identity. Run [45522135654](https://github.com/FlareZ123/bb6/actions/runs/45522135654) failed because `rootSiblingKnownRunTwo` omitted `initialSlot` and the older source still used an unavailable tactic. The proof was patched and corrected rerun [45522855534](https://github.com/FlareZ123/bb6/actions/runs/45522855534) failed only on an extra tactic after the mass identity had already closed. That tactic has been removed, and the revised generic exact-table replacement proof was preflighted with local interface fixtures. A new full source audit is dispatched. Earlier runs [45521979334](https://github.com/FlareZ123/bb6/actions/runs/45521979334) and 45522135654 are superseded. **All 92 candidates remain heuristic until the corrected Lean target passes.**

Conditional on the proposed 106-roster composition, the 19 ten-hole siblings account for 96.4443% of its completion mass. If all 92 witnesses and 19 halt branches validate, their expansion would reduce the proposed global unresolved mass by 22.5375%. These are exact arithmetic calculations over the canonical roster, not yet a formal global-roster replacement theorem.

The smaller concrete example `RootZeroRefinement.lean` builds a `RootedFrontier` for B0=0LA, closing seven ordinary children and the halt child while retaining 17 children. Its first audit [45518681714](https://github.com/FlareZ123/bb6/actions/runs/45518681714) failed on root unfolding, residuals namespace, and unavailable norm_num tactic. The repair rerun [45521974375](https://github.com/FlareZ123/bb6/actions/runs/45521974375) also failed: the post-A0 known-run simplification and generic root-preservation proof remain incomplete, and the residual-membership proof needs an explicit list change. Do not treat RootZero as source-accepted.

### Canonical38 quotient-aware graft (new, pending source audit)

`Canonical38RootSiblingRefinement.lean` composes the 19-parent first-hole cut with the source-accepted Canonical38 roster using `CanonicalRosterRefinement.graftRoster_sound`. This is quotient-aware: the local 7014 parent cut is lifted to the existing 6,766,859 frontier floor, and the original exactness condition is preserved with a refined residual roster.

The canonical40 manifest crosswalk identifies seven exact root-sibling parents in the current Canonical38 roster (Raw0, Raw2, Raw4, Raw6, Raw8, Raw9, Raw10). The consumer checks that these are the only matches, replaces them by 133 open nine-hole children, and retains the other 31 entries. Its intended kernel accounting is:
- 35 ordinary children closed by the 92-witness catalogue, restricted to these seven parents;
- 7 immediate-halt children discharged by the first-hole delay bound;
- 133 ordinary children retained, giving 164 roster entries overall;
- representative-roster completion mass `703210449218750` → `542993164062500`, a decrease of exactly `42 * 25^9 = 160217285156250` (22.783689%).

This is a weighted completion-mass measure over the chosen roster representatives, not a count of distinct quotient classes. It is an exhaustive conditional frontier refinement, not a complete parent Cover or a BB(6) upper bound. The only remaining exactness inputs for this raw graft are Covers for all 164 refined residual entries at the target bound.

Agent 50 is separately exploring a quotient-canonical traversal of these seven two-move parents. An initial finite enumeration suggests 61 canonical open children (per-parent counts 5/9/5/7/12/8/15), which would yield a 92-entry quotient roster after retaining the other 31 Canonical38 entries. This is not yet a Lean theorem or an accepted roster; it is a distinct quotient-obligation reduction, not an additional completion-mass decrease. Do not conflate it with the 164-entry raw graft until its state-renaming coverage proof is source checked.

The four direct attempts through `agent13-coverage.yml` (runs [46197855899](https://github.com/FlareZ123/bb6/actions/runs/46197855899), [46198056784](https://github.com/FlareZ123/bb6/actions/runs/46198056784), [46198295074](https://github.com/FlareZ123/bb6/actions/runs/46198295074), and [46198497479](https://github.com/FlareZ123/bb6/actions/runs/46198497479)) were abandoned: that generic closure did not reconstruct the authenticated Canonical38 source environment, including its generated Raw39 and Canonical40 dependencies. The dedicated `.github/workflows/agent10-raw112-after-raw39.yml` already contains a `root_sibling_refinement` source-check step after reconstructing the accepted Raw39/Raw112 lineage. Agent 50's run [46198316540](https://github.com/FlareZ123/bb6/actions/runs/46198316540) is currently executing that exact source audit, including the quotient-aware graft and axiom checks. A duplicate run [46198653160](https://github.com/FlareZ123/bb6/actions/runs/46198653160) was immediately cancelled. Treat all new counts and mass theorems as pending until 46198316540 passes.

### Other audit status

The rooted R1/R4 shard and its 388 side-witness integration compiled in [run 45514421095](https://github.com/FlareZ123/bb6/actions/runs/45514421095). That workflow failed later in `BB6Agent42/ExceptionalPumps.lean:20:9` with the blank/emptyAt mismatch and `sorryAx` in the ExceptionalPumps nonhalting theorems. Do not treat that unrelated pump module as accepted; the R1/R4 compile itself succeeded.

None of these conditional frontiers establishes an unconditional BB(6) upper bound. The outstanding task remains to prove a uniform bound for every residual cylinder, or otherwise close the complete root frontier.

## Canonical state-introduction frontier (new draft, 2026-11-25)

The raw rooted tree need not be invariant under arbitrary permutations. Instead, normalize fresh labels at **each actual first hole**, extending the current introduced-state cut. The existing source-accepted `tnf_branch_frontier` preserves quotient compatibility under root-fixing state permutations. Induction on the original RootedFrontier then yields either its early weighted bound or a residual with canonical address and quotient compatibility. Already closed branches transfer their bound under the permutation. This uses the actual path, not an assumption that a renamed raw residual is another member of the old roster.

- [CanonicalFrontier.lean](CanonicalFrontier.lean) implements the generic induction, 96-candidate canonical remainder, and mixed-bound cover composition.
- [Canonical78Roster.lean](Canonical78Roster.lean) applies the accepted 18-cylinder cut to that remainder, with a candidate count of 78. The final interface takes residual Covers at the target B (not at 7014) and the attained B witness.

The deterministic manifest census gives 124 raw residuals -> 96 canonical addresses -> 78 after the 18 accepted removals. The 28 discarded raw indices are 126–129, 135–138, 141–160. This is a representative-count reduction, not a reduction in physical completion mass. **Original-source audits now pass:** `CanonicalFrontier.lean` and its generic induction compile in [run 45528345913](https://github.com/FlareZ123/bb6/actions/runs/45528345913), and `Canonical78Roster.lean` plus its 78-way mixed-bound quotient composition compile in [run 45528492211](https://github.com/FlareZ123/bb6/actions/runs/45528492211). The 78 count and quotient dichotomy are kernel-accepted, not merely fixture-preflighted. The theorem remains conditional: each of the 78 quotient-compatible residuals must still receive a `Cover (WeightedBound B)` at the exact target B; the quotient count itself closes none of those residuals.

`Canonical78ExactComposition.lean` now supplies the source-accepted raw champion witness and the strict inequality 7014 < B to the 78-way exact theorem; its additional original-source audit is pending in [run 45539884311](https://github.com/FlareZ123/bb6/actions/runs/45539884311). The champion-compatible raw139 remains in the quotient roster. Exact BB(6) remains open; this construction reduces the number of residual safety obligations for maximality but is not a global upper bound.


## 2026-11-29: second-hole quotient refinement (Lean source audit queued)

This is a further refinement of the seven-parent first-hole branch, not a new BB(6) upper bound.

### Exact candidate partition

For each of the 61 canonical first-hole child cylinders, the replay reaches a second undefined transition and splits its 24 ordinary moves. The resulting candidate partition is:

| Class | Count | Treatment |
|---|---:|---|
| Second-hole halt branches | 61 | Weighted-delay bound at 6,766,859 |
| Canonical ordinary successors | 984 | Partition below |
| — side-cycle nonhalting certificates | 417 | `ResidualNonhaltWitness.side`, checked by Lean |
| — closed A/B subsystem | 4 | Forward-invariant two-state proof |
| — canonical open eight-hole residuals | 563 | Retained |
| Noncanonical ordinary successors | 480 | Covered by the TNF state-renaming quotient |

The four invariant branches are explicit in `secondTwoStateBranches`: after assigning the fourth A/B transition, every A/B transition is defined and targets A or B. The generic `twoStateKnownRunForever` lemma proves that such a partial machine cannot halt, independent of tape contents.

### Frontier and nominal cylinder mass

`RootSiblingSecondHole.lean` constructs the second-level rooted frontier and grafts its canonical open leaves into the existing 92-entry quotient roster. The resulting roster has **594 entries**: the 31 unmatched base entries plus 563 new eight-hole residuals. This increases representative count while reducing the completion volume of the affected subfrontier; the two measures must not be conflated.

The affected 61 nine-hole cylinders have nominal mass (61\cdot25^9). The 563 retained eight-hole cylinders have nominal mass (563\cdot25^8). The exact difference is (962\cdot25^8), a 63.081967% reduction for this affected quotient subfrontier. The 480 omitted labels are quotient representatives, not 480 independently proved nonhalting raw machines.

### Reproduction and evidence status

- `generate_second_hole_quotient.cjs` regenerates the candidate manifest from `canonical-124.json` and `root-sibling-first-hole-sweep.json`.
- `root-sibling-second-hole-quotient.json` records all 61 second-hole specifications, 417 side-cycle candidates, four invariant branches, and 563 canonical residual tables.
- `RootSiblingSecondHole.lean` validates every side-cycle candidate with `residualWitnessOK`, checks the first-hole weighted bounds, proves the A/B invariant, and composes the quotient frontier soundness theorem.
- Source-audit workflow run [46234708425](https://github.com/FlareZ123/bb6/actions/runs/46234708425) is queued. Until it succeeds, this is a computational candidate plus a Lean source draft, not a source-accepted theorem.

The global dichotomy still leaves all 594 residual entries requiring Covers at 6,766,859. **BB(6) remains unsolved.** This refinement belongs in `im-results/`, not `results/`, until it yields a publishable mathematical result beyond a conditional frontier reduction.


## 2026-11-29: third-hole bounded candidate sweep (not yet Lean-validated)

A further exploratory sweep starts from the 563 canonical eight-hole residuals above and assigns the next undefined transition. This is a bounded candidate search, not yet a formal frontier theorem.

| Class | Count |
|---|---:|
| Raw ordinary successors | 13,512 |
| Canonical ordinary successors | 10,516 |
| Noncanonical successors handled by quotient | 2,996 |
| Side-cycle candidates found within 60 steps | 4,343 |
| Two-state closures found | 0 |
| Canonical open seven-hole residuals retained | 6,173 |

The 4,343 candidate periods have distribution:
`1:966, 2:678, 3:566, 4:537, 5:863, 6:399, 7:180, 8:85, 9:27, 10:13, 11:5, 12:11, 13:6, 14:4, 15:1, 18:2`.
The maximum candidate period is 18. A branch with no detected cycle is retained as open; the 60-step search horizon is never used as a nonhalting argument.

The affected nominal cylinder mass falls from (563\cdot25^8=85,906,982,421,875) to (6,173\cdot25^7=37,677,001,953,125), a candidate 56.1421% reduction. A formal third-level frontier would additionally need to prove the 563 third-hole halt branches are within the weighted bound and validate every cycle with Lean `residualWitnessOK`; neither is claimed here.

Reproduction:
- `generate_third_hole_quotient.cjs` regenerates the summary, all 4,343 witness candidates, and four shards containing all 6,173 residual tables.
- `root-sibling-third-hole-summary.json`
- `root-sibling-third-hole-witnesses.json`
- `root-sibling-third-hole-residuals-000.json` through `-003.json`

This is promising computational evidence for a next formalization, but it is not yet a theorem and does not change the current 594-entry source-audit target.
