# Raw46 — Canonical37 residual Cover programme

**Status (3 December 2026): Raw46 is not closed.** Raw46 is one of the 37 retained Canonical37 residual hypotheses. Its exact partial machine table is:

```
1RB---_1RC---_0RD---_1LD0LC_------_------
```

The exact first unresolved query is C1. `Raw46Root.lean` closes ten first-level C1 children by translated-cycle witnesses and leaves ten child obligations at `WeightedBound 7014`. Four of those children now have source-accepted full Covers; two more have source-accepted residual refinements. The best source-accepted root interface leaves four whole-child Covers and the exact 0RE/1RA residual frontiers (run 46305893637). Its bound 7014 must be generalized before incorporating the newly discovered C1=1LE long-query candidates; see [the diagnostic frontier](C1OneLEOneRE.md). None of these conditional interfaces is a complete Raw46 Cover or a Canonical37 decrement.

## Current proof state

| C1 child | Status | Evidence / remaining obligation |
|---|---|---|
| 0LE | Partial computational decomposition only | Prior cut summary: 30,996 residuals, weighted mass 21,037,500 (8.617% of the six-hole total); the 91.383% eliminated fraction is not source accepted. Runs 46244970713 and 46297539064 ended with runner shutdown; the latter reached AutoLeaf module 511. Depth-six/3050 discovery with context quotient is diagnostic; run 46316078884 was cancelled. The packed first-hole route now handles the sole reported late leaf using an exact 3044-step F0 query witness (see below). |
| 0RA | **Full Cover accepted**, bound 7014 | Run [46285861665](https://github.com/FlareZ123/bb6/actions/runs/46285861665), pinned source `739f9b680eefad757c547043370bbd247caad089`; zero frontier count/mass, `parent_cover_emitted=true`, 24 declarations audited to standard Lean axioms. Artifact 15320786139, SHA-256 `bc46571a0b25dfdff36b05e8c26e7d9b7f8f44918dc5f1d2e3b78fdcbf659bf6`. |
| 0RB | **Full Cover accepted**, bound 179 | Run 46249603122; 690 FAR/sweep-certified leaves and exact theorem axiom audit. Reuse Agent10's existing generator in `../agent10-raw46-c1rb/`. |
| 0RE | **Residual refinement accepted**, not a full Cover | Run [46286707626](https://github.com/FlareZ123/bb6/actions/runs/46286707626), pinned source `739f9b6`. Lean proves `frontier_count = 10,638` and `frontier_mass = 6,648,750` (2.723% of its six-hole weighted mass); every residual element still requires a Cover. A deeper diagnostic cut now has 5,534 horizon leaves: 5,533 classified by finite automata and the last one proved nonhalting by a [restricted-digit counter invariant](ZeroREHexCounter.md). The counter theorem is source accepted in run 46929119310; parent-cut integration is pending. |
| 1LA | Complete diagnostic classification; no Lean Cover accepted | [C1OneLA.md](C1OneLA.md): 5,602 horizon leaves classified (5,585 base FAR and 17 finite block-RLE automata; largest abstract reachable set 1,998 states). Prior source run 46295557524 attempt 2 ended with runner shutdown during AutoLeaf compilation and uploaded no artifacts. A two-worker source retry, [46306360683](https://github.com/FlareZ123/bb6/actions/runs/46306360683), was cancelled. A cut-4 packed first-hole assembly is now prepared; no new kernel acceptance is claimed. |
| 1LB | **Full Cover accepted**, bound 2135 | Run 46241012064 passed exact-source validation, transitive compilation, axiom audit and claim receipt. Compiled closure artifact 15302543141; standalone closure 15302607535. Generator and census: `../agent12-raw46-oneLB/`. |
| 1LE | Source adapter compiled; diagnostic frontier | 9,584 horizon leaves, four late one-hole arrivals at 115,248–115,674 and one unresolved candidate after extended discovery. Target bound 120000; see [diagnostic frontier](C1OneLEOneRE.md). |
| 1RA | **Residual refinement accepted**, not a full Cover | Run [46286711637](https://github.com/FlareZ123/bb6/actions/runs/46286711637), pinned source `739f9b6`. Lean proves `frontier_count = 11,710` and `frontier_mass = 7,318,750` (2.998% of its six-hole weighted mass); every residual element still requires a Cover. |
| 1RB | **Full Cover accepted**, bound 7014 | Run [46260921847](https://github.com/FlareZ123/bb6/actions/runs/46260921847), artifact 15312993700, SHA-256 `26a2308b838a2c080016901565a5c20a20d59641fc7fcdcd077653428ffe35d6`; zero frontier count/mass and standard-axiom audit. |
| 1RE | Source adapter compiled; diagnostic frontier | 9,950 horizon leaves, one unresolved candidate after extended discovery. See [diagnostic frontier](C1OneLEOneRE.md). |

The 0RE and 1RA refinements are not interchangeable with full Covers: they replace those two whole-child obligations only by their exact residual-frontier Cover assumptions. Their Lean-proved frontiers contain 22,348 residuals in total and have combined weighted mass 13,967,500 out of 488,281,250 (2.861% remains; 97.139% is eliminated). The denominator is exact: `openMass holes cut .unresolved = 25^holes` in `../agent46-raw13-cut/Agent46CanonicalCut.lean`, so each six-hole child has total mass `25^6 = 244,140,625`.

## Accepted root interfaces

All statements below concern the same exact Raw46 parent table and bound 7014. They are conditional interfaces, not a complete parent Cover.

| Interface | Exact theorem | Accepted evidence | Remaining obligations |
|---|---|---|---|
| After 1LB | `BB6.Agent12Raw46.cover_of_nine` | Run 46249595463; full 176-module closure, nine theorem axiom checks and claim receipt. Standalone artifact 15305571497; compiled closure 15305392057. | Nine whole-child Covers |
| After 1LB + 0RB | `BB6.Agent12Raw46.cover_of_eight` | Run 46249603122; exact source, transitive closure, axiom audit and claim receipt. Standalone artifact 15305508659; compiled closure 15305967177. | Eight whole-child Covers |
| After 1LB + 0RB + 0RA | `BB6.Agent12Raw46.cover_of_seven` | **Source accepted** in run [46289033140](https://github.com/FlareZ123/bb6/actions/runs/46289033140): 23 distinct declarations, standard Lean axioms only, exact claim receipt. | Seven whole-child Covers |
| After 1LB + 0RB + 0RE/1RA refinements + 0RA + 1RB | `BB6.Agent12Raw46.cover_of_four` | **Source accepted** in run [46305893637](https://github.com/FlareZ123/bb6/actions/runs/46305893637): exact root compilation, 51-declaration standard-axiom audit and four-child claim receipt all passed. Standalone artifact 15329345776 and compiled closure artifact 15329281117 are available; run completed successfully. The earlier run 46297509130 failed only at the now-repaired fully-qualified type-string gate. | Four whole-child Covers (0LE, 1LA, 1LE, 1RE), plus the exact 0RE and 1RA residual-frontier Covers |

The four-child source is `Raw46RootAfter1LB0RB0RE1RA0RA1RB.lean`. The source-closure profile `raw46-after1lb0rb0ra1rb0re1ra` merges the 1LB, 0RA, 1RB, 0RE and 1RA closures and audits 51 declarations. The post-compile type gate was repaired in `.github/workflows/shared-lean-source-closure.yml` (commit `2c12ddce0f06c87416c0e1effae76cf4c2de23dd`).

## Proof mechanisms and reproducibility

- Exact first-hole tables, cuts, depths, query slots and generator configuration are in `../agent1-multiparent-cut/parents.json`; the shared source generator and emitter are in `../agent1-multiparent-cut/`.
- The 0RA full Cover uses cut 4, depth 6, native late-state handling, static targets, auto FAR and compositional closed-cut checking. Its diagnostic census found 4,743 splits, 78,199 translated-cycle leaves, 11,268 late-state leaves, 18,478 last-query leaves, one growing-block leaf and 1,116 horizon leaves. The seven final horizon cases were handled by five finite automata and two inductive oscillatory returns. The source-accepted proof is the guarded run above; diagnostic classification alone is not the proof.
- `Raw46Oscillatory.lean` and [OscillatoryReturns.md](OscillatoryReturns.md) preserve exact sweep candidates, including return lengths (6k+7), (10k+14), and (10k+20). The standalone oscillatory proofs are not themselves kernel accepted.
- `Raw46ExtendedFAR.lean` preserves five exact source-table automata candidates (87, 100, 110, 132 and 126 reachable abstract states). Their independent graph checks are diagnostic evidence; rely on the accepted 0RA source closure, not on the diagnostic checks alone.
- `census_0ra.cjs` and `far_learner.cjs` reproduce the 0RA diagnostic census and finite-abstraction learner.
- The 0LE and 1LA generators use the same original-source pipeline. Their shutdowns produced no accepted Cover artifacts. The 1LA retry uses two compiler workers to leave more runner headroom; this is a resource experiment, not mathematical evidence.

## Packed completion route for 0LE and 1LA

The existing manual `raw46Packed` target now accepts `raw46_0le` and `raw46_1la`, avoiding the previously interrupted monolithic root compilation. Both use `MixedListCut` with a uniform weighted bound 120000, the existing independent finite-automata checker, and exact original parent adapters. The first-hole partition is computed by the exact source-transcribed scanner and is checked again by Lean; scanner results alone are not certificates.

- **0LE:** initial cut 5, query E0 after 7 moves. Fourteen immediate translated-cycle candidates and ten remaining canonical branch IDs `5,6,10,11,12,13,17,18,22,23`. At the exact one-hole table `1RB1RA1RC0LF0RD0LE1LD0LC1RA1LE---1LB`, the scanner reaches F0 after 3044 executed primitive moves (the first undefined transition would be the 3045th). The packed scanner extends only this literal's horizon to 3050, checks its slot and hole count, and emits the existing `.last` certificate instead of an automata search. This preserves the 1000-move baseline for all other tables. The late witness was independently reported by Agent 1; the source checker still must accept it.
- **1LA:** initial cut 4, query B1 after 8 moves. Nine immediate translated-cycle candidates and eleven canonical branch IDs `0,4,6,7,10,12,13,16,18,19,22`. The cut-4 reduction uses `Raw46_1LaBase.parent_support`, not an ad hoc E/F equivalence; the quotient includes the fresh E option and excludes redundant initial F labels. Both the branch emitter and join use B1, not E0.

First validate a focused 0LE branch 18 (contains the late literal) using the existing workflow and exact source revision; expand only after the actual source checks succeed. The packed learner may still encounter unclassified leaves: its `missing` file is a hard failure, not a proof. No new complete 0LE or 1LA Cover is claimed. Remaining branch artifacts must be joined with exact source-table checks and audited axiom profiles. The local shell and Python execution were unavailable in this invocation (tool-level ClientError), so this new generator configuration is not locally kernel checked.

## Next proof steps

1. Generalize the 7014 root theorem to accommodate the new C1=1LE long-query candidates, retaining every exact residual premise. The four-child predecessor run 46305893637 completed successfully.
2. Recover the 1LA proof via a source-checked replacement for cancelled run 46306360683. The downstream root is already prepared in `Raw46RootAfter1LB0RB0RE1RA0RA1RB1LA.lean`: it imports the four-child root and the 1LA child, and states `cover_of_three`. Once the 1LA and four-child artifacts are source accepted, run the prepared shared-workflow profile `raw46-after1lb0rb0ra1rb0re1ra1la` (inputs `raw46_four_child_run_id` and `raw46_1la_run_id`) to merge the four-child compiled closure with the 1LA artifact and audit this prepared theorem. The profile and its claim-receipt checks are now committed. It leaves three whole-child Covers (0LE, 1LE, 1RE) plus the 0RE/1RA residual-frontier Covers; do not recreate the existing root file.
3. Use the packed branch route above for 0LE and 1LA. Consume the existing hard 1LE/1RE proofs and exact late-query witnesses in the remaining packed joins; do not repeat unchanged monolithic jobs.
4. Discharge every remaining child and residual-frontier quantifier, source-accept the exact Raw46 parent Cover, and only then construct and verify the exact Canonical37 membership/removal edge.

No Raw46 parent Cover, Canonical37-to-36 decrement, universal BB(6) upper bound, or exact BB(6) value is established here. Keep all intermediate material in `im-results/`; promote only a complete, academically publishable mathematical result to `results/`.
