# Raw46 residual 46 — first-hole child Covers

This directory studies Raw46, one of the 37 retained Canonical37 residual hypotheses, whose exact partial table is:

```
1RB---_1RC---_0RD---_1LD0LC_------_------
```

`Raw46Root.lean` proves the first unresolved query is C1, closes ten C1 children by translated-cycle witnesses, and reduces the parent to ten remaining child Covers at `WeightedBound 7014`. A complete Raw46 Cover is **not** established.

## C1 child frontier

The ten unresolved moves are:

| C1 move | Child table | Current evidence |
|---|---|---|
| 0LE | `1RB---_1RC---_0RD0LE_1LD0LC_------_------` | Agent1 source run 46244970713 ended with runner shutdown (exit 143) after all 24 child modules and root compilation began; no Lean error or Cover receipt |
| 0RA | `1RB---_1RC---_0RD0RA_1LD0LC_------_------` | Full-depth diagnostic has a proposed certificate for every leaf. Source repair commits `1c3b165`, `7489efb`, `8b2922e`, `739f9b6`; runs 46260290007 and 46275907586 exposed Lean list-equality defects, run 46276367955 reduced these to one Y-sweep identity, run 46276789119 isolated its associativity issue, and corrected pinned run 46277112503 is queued. No kernel-accepted Cover yet. |
| 0RB | `1RB---_1RC---_0RD0RB_1LD0LC_------_------` | Source-accepted full Cover at bound 179 in run 46249603122; Agent10's 690 FAR/sweep-certified leaves and exact theorem axiom audit passed |
| 0RE | `1RB---_1RC---_0RD0RE_1LD0LC_------_------` | Agent12 exact Lean adapter and parameterized cut; run 46249159379 failed on a generated `WeightedBound 1000`/`7014` type mismatch; emitter fixed, no accepted Cover yet |
| 1LA | `1RB---_1RC---_0RD1LA_1LD0LC_------_------` | Candidate complete diagnostic classification: [C1=1LA dossier](C1OneLA.md), 5,602 horizon leaves classified, shared source checker configured; no accepted Cover |
| 1LB | `1RB---_1RC---_0RD1LB_1LD0LC_------_------` | Source-accepted full Cover at `WeightedBound 2135`; run 46241012064 passed the full source closure, axiom audit, and claim receipt |
| 1LE | `1RB---_1RC---_0RD1LE_1LD0LC_------_------` | no committed child artifact found |
| 1RA | `1RB---_1RC---_0RD1RA_1LD0LC_------_------` | Agent12 exact adapter; first unresolved query B1 at step 8; run 46250458672 failed at dependency-closure compilation; same generated weighted-bound mismatch as 0RE; emitter fixed, no Cover accepted |
| 1RB | `1RB---_1RC---_0RD1RB_1LD0LC_------_------` | Source-accepted parameterized first-hole cut closure in run 46260921847, artifact 15312993700. It is not yet integrated into the Raw46 root join; verify frontier_count/frontier_mass before counting it as a complete child Cover. |
| 1RE | `1RB---_1RC---_0RD1RE_1LD0LC_------_------` | no committed child artifact found |

## C1=0RA full-cut candidate (2026-11-29)

### 0RA source-acceptance repair log (29 Nov 2026)

- Run 46260290007 first reached Lean compilation and found list-equality failures in the X/Y/G recurrence module; the X-family issue was repaired using the repeated-block rotation identity.
- Run 46275907586 confirmed X and G compile without `sorryAx`, while seven explicit Y/G list-normalization obligations remained.
- Run 46276367955 reduced the source failure to one Y-family sweep equality: the output was left-associated as `([true] ++ rep U n) ++ U`, so the direct `rep_snoc` rewrite did not match. Commit `739f9b680eefad757c547043370bbd247caad089` proves the tape equality explicitly by reassociating, applying `rep_snoc U n`, then unfolding the `rep` recursion.
- Pinned source-closure run **46277112503** checks that revision. Do not count the 0RA child as closed until the complete workflow passes, the exact parent Cover is emitted, and the frontier count and mass are both zero.


Exact parent `1RB---1RC---0RD0RA1LD0LC------------`, first unresolved query B1 at step 8. Four known states give canonical cut 4 (only E is the representative of a fresh E/F state). Independent exact one-sided scan at depth 6 and limit 1000 found 4,743 splits, 78,199 cycle leaves, 11,268 late-state leaves, 18,478 last-hole leaves, one eight-slot growing-block leaf, and 1,116 horizon leaves. Maximum observed first-hole query was 207. The 1,116 horizon leaves were reduced to seven by the existing two-stack abstraction family (1,109 successful learners). Five of the seven have small extended-modulus-5 finite automata, and two have explicit inductive oscillatory returns.

- `Raw46Oscillatory.lean` gives three exact source-table sweep candidates via `SweepPumping` (arbitrary-tail local rewrites and induction). The growing block has return length 6k+7 and advances by one; [OscillatoryReturns.md](OscillatoryReturns.md) proves the other returns 10k+14 and 10k+20, with exact source tables and blank entries. The three proofs are not yet kernel-accepted.
- `Raw46ExtendedFAR.lean` contains five exact source-table automata certificates, independently graph-checked in the diagnostic runtime; each is also intended to be checked by the existing `TwoSidedAutomata.check` theorem. 87, 100, 110, 132 and 126 reachable abstract states respectively.
- `census_0ra.cjs` and `far_learner.cjs` reproduce the diagnostic census and finite abstraction learner. The zero-unresolved classification is computational/analytic evidence, not the proof of a parent Cover.
- Shared `Raw46_0RaBase.lean`, `parents.json` and existing `agent46-raw13-cut.yml` support the full `raw46_0ra` cut: cut 4, depth 6, native late-state, bound 7014, exact static targets, auto FAR and compositional closed-cut checker. Latest pinned source commit `739f9b680eefad757c547043370bbd247caad089`, [run 46277112503](https://github.com/FlareZ123/bb6/actions/runs/46277112503) queued. Success must establish `BB6.Agent1Raw46_0Ra.parent_cover : Cover (WeightedBound 7014) parent`, frontier count and mass zero, and approved axiom audit.
- Earlier standalone growing-block proof `Raw46GrowingBlock.lean` (absolute tape arithmetic and both E/F renamings) was dispatched as run 46258753235 and completed with failure; it is separate from the main cut, which uses the shorter exact zipper proof instead.

## Source-acceptance pipeline

- C1=1LB full generator/spec: `../agent12-raw46-oneLB/`. Pinned census: 4,549 splits, 84,500 cycle leaves, 18,789 last leaves, 1,319 open leaves, 23 pump tables; open digest `2959d31c2d1c340530bdb17673b4a2994adf68b931ee7ae4a9a82721bd976b35`. Workflow run **46241012064** completed successfully. Its `source-proof` job passed exact-source validation, full canonical Cover generation, transitive Lean compilation, theorem axiom audit, and claim-receipt checks. Artifacts: compiled source closure **15302543141** (64.9 MB) and standalone source closure **15302607535**.
- `Raw46RootAfter1LB.lean` packages the conditional nine-child root Cover using the accepted C1=1LB Cover. Corrected run **46249595463** passed exact-source validation, the full 176-module Lean dependency closure, all nine theorem axiom checks, and the claim receipt. It source-accepts `BB6.Agent12Raw46.cover_of_nine : Cover (WeightedBound 7014) parent` conditional on the nine remaining child Covers. Standalone source artifact **15305571497** (SHA-256 `680afa0f4f4098780012a60b97e980f10fdc3810dddd332c484cd0d086db4f7e`); compiled closure **15305392057** (64.9 MB). The earlier run 46248795895 compiled the same root but hit the fixed multiline-signature validator defect.

- C1=0RE source adapter: `../agent1-multiparent-cut/Raw46_0ReBase.lean`, with the exact six-transition table and E0-at-step-7 query pinned in `parents.json`; run **46249159379** failed at `Verify actual dependency closure` (job **141303159914**). The failure was a generated `WeightedBound 1000` versus `WeightedBound 7014` type mismatch; remaining hard-coded bound occurrences fixed in commit `6f9e24108785577390eb3d4bd463fe030c7223b9`. No accepted Cover or success artifact exists. This is a disjoint sibling cut and does not reuse or duplicate Agent1's C1=0LE run.
- C1=0RB existing generator/spec: `../agent10-raw46-c1rb/`. It records 2,356 splits, 45,146 cycle leaves, 8,345 last leaves, 690 open leaves, 22 pump tables, and bound 179. Its 690 residual leaves are handled by FAR/sweep certificates. The generator is Agent10's existing work; do not rebuild it unnecessarily.
- `Raw46RootAfter1LB0RB.lean` packages the conditional eight-child root Cover. Run **46249603122** passed exact-source validation, full transitive Lean compilation, the theorem axiom audit, and the two-child claim receipt. It source-accepts `BB6.Agent12Raw46.cover_of_eight : Cover (WeightedBound 7014) parent`, conditional on the eight remaining C1 children, and the Agent10 C1=0RB full Cover at bound 179. Standalone artifact **15305508659** (SHA-256 `282f4bd534a0971c2d56083377d8cd5613e49c1450596e15bad97603623d600b`); compiled closure **15305967177** (91.2 MB).
- C1=1RA source adapter: `../agent1-multiparent-cut/Raw46_1RaBase.lean`; exact table `1RB---1RC---0RD1RA1LD0LC------------`, first unresolved query B1 at step 8, and `raw46_1ra` configuration are committed. Run **46250458672** failed at `Verify actual dependency closure` (job **141307285700**). The failure was the same generated weighted-bound mismatch as 0RE. No accepted Cover or success artifact exists.
- `Raw46RootAfter1LB0RB0RE1RA.lean` is an uncompiled candidate six-child root interface. It consumes the 0RE and 1RA generated `parent_refinement` theorems, replacing those two whole-child Cover assumptions with exact frontier-residual Cover assumptions; the remaining six C1 children are exactly 0LE, 0RA, 1LA, 1LE, 1RB, and 1RE. It has not yet been source-compiled or accepted. Next compile it against the generated modules/artifacts from runs **46249159379** and **46250458672** (or regenerate those modules in the source-closure workflow). Both the 0RE run **46249159379** (job **141303159914**) and 1RA run **46250458672** (job **141307285700**) failed at dependency-closure compilation and did not produce success artifacts; both failed-job logs were inspected and the bound propagation defect was fixed. Use a corrected pinned run, avoiding duplicate active jobs. On success, the `agent46-raw13-cut` workflow uploads `multiparent-raw46_0re-cut-certified` and `multiparent-raw46_1ra-cut-certified`; each contains its generated source tree and `/tmp/a46-raw13` compiled closure. The shared closure workflow currently accepts one precompiled manifest, so a root-of-six run must merge the 0RB, 0RE, and 1RA manifests/compiled directories or add a profile that downloads and merges them.
- Shared workflow profile `raw46-after1lb0rb` downloads the C1=1LB compiled closure (input `raw46_precompiled_run_id`, default 46241012064), generates Agent10's C1=0RB source, and compiles the combined root join with original-source dependencies and axiom audit. Dispatch only after run 46241012064 succeeds and its `compiled-lean-source-closure` artifact exists.

The root theorem interfaces are conditional: nine Covers after 1LB, or eight after both 1LB and 0RB. Do not claim Raw46 closed or a Canonical37→36 decrement until every unresolved C1 child is discharged and the exact parent Cover is source-accepted.
