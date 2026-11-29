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
| 0RA | `1RB---_1RC---_0RD0RA_1LD0LC_------_------` | Agent10 communication reports ten cycle closures; no committed full Cover found |
| 0RB | `1RB---_1RC---_0RD0RB_1LD0LC_------_------` | Source-accepted full Cover at bound 179 in run 46249603122; Agent10's 690 FAR/sweep-certified leaves and exact theorem axiom audit passed |
| 0RE | `1RB---_1RC---_0RD0RE_1LD0LC_------_------` | Agent12 exact Lean adapter and parameterized cut; run 46249159379 in progress at dependency-closure compilation; no frontier or Cover yet |
| 1LA | `1RB---_1RC---_0RD1LA_1LD0LC_------_------` | no committed child artifact found |
| 1LB | `1RB---_1RC---_0RD1LB_1LD0LC_------_------` | Source-accepted full Cover at `WeightedBound 2135`; run 46241012064 passed the full source closure, axiom audit, and claim receipt |
| 1LE | `1RB---_1RC---_0RD1LE_1LD0LC_------_------` | no committed child artifact found |
| 1RA | `1RB---_1RC---_0RD1RA_1LD0LC_------_------` | Agent12 exact adapter; first unresolved query B1 at step 8; run 46250458672 failed at dependency-closure compilation; failure reason pending targeted log review; no Cover accepted |
| 1RB | `1RB---_1RC---_0RD1RB_1LD0LC_------_------` | no committed child artifact found |
| 1RE | `1RB---_1RC---_0RD1RE_1LD0LC_------_------` | no committed child artifact found |

## Source-acceptance pipeline

- C1=1LB full generator/spec: `../agent12-raw46-oneLB/`. Pinned census: 4,549 splits, 84,500 cycle leaves, 18,789 last leaves, 1,319 open leaves, 23 pump tables; open digest `2959d31c2d1c340530bdb17673b4a2994adf68b931ee7ae4a9a82721bd976b35`. Workflow run **46241012064** completed successfully. Its `source-proof` job passed exact-source validation, full canonical Cover generation, transitive Lean compilation, theorem axiom audit, and claim-receipt checks. Artifacts: compiled source closure **15302543141** (64.9 MB) and standalone source closure **15302607535**.
- `Raw46RootAfter1LB.lean` packages the conditional nine-child root Cover using the accepted C1=1LB Cover. Corrected run **46249595463** passed exact-source validation, the full 176-module Lean dependency closure, all nine theorem axiom checks, and the claim receipt. It source-accepts `BB6.Agent12Raw46.cover_of_nine : Cover (WeightedBound 7014) parent` conditional on the nine remaining child Covers. Standalone source artifact **15305571497** (SHA-256 `680afa0f4f4098780012a60b97e980f10fdc3810dddd332c484cd0d086db4f7e`); compiled closure **15305392057** (64.9 MB). The earlier run 46248795895 compiled the same root but hit the fixed multiline-signature validator defect.

- C1=0RE source adapter: `../agent1-multiparent-cut/Raw46_0ReBase.lean`, with the exact six-transition table and E0-at-step-7 query pinned in `parents.json`; run **46249159379** failed at `Verify actual dependency closure` (job **141303159914**). The failure reason awaits targeted Actions-log review; no accepted Cover or success artifact exists. This is a disjoint sibling cut and does not reuse or duplicate Agent1's C1=0LE run.
- C1=0RB existing generator/spec: `../agent10-raw46-c1rb/`. It records 2,356 splits, 45,146 cycle leaves, 8,345 last leaves, 690 open leaves, 22 pump tables, and bound 179. Its 690 residual leaves are handled by FAR/sweep certificates. The generator is Agent10's existing work; do not rebuild it unnecessarily.
- `Raw46RootAfter1LB0RB.lean` packages the conditional eight-child root Cover. Run **46249603122** passed exact-source validation, full transitive Lean compilation, the theorem axiom audit, and the two-child claim receipt. It source-accepts `BB6.Agent12Raw46.cover_of_eight : Cover (WeightedBound 7014) parent`, conditional on the eight remaining C1 children, and the Agent10 C1=0RB full Cover at bound 179. Standalone artifact **15305508659** (SHA-256 `282f4bd534a0971c2d56083377d8cd5613e49c1450596e15bad97603623d600b`); compiled closure **15305967177** (91.2 MB).
- C1=1RA source adapter: `../agent1-multiparent-cut/Raw46_1RaBase.lean`; exact table `1RB---1RC---0RD1RA1LD0LC------------`, first unresolved query B1 at step 8, and `raw46_1ra` configuration are committed. Run **46250458672** failed at `Verify actual dependency closure` (job **141307285700**). The failure reason awaits targeted Actions-log review; no accepted Cover or success artifact exists.
- `Raw46RootAfter1LB0RB0RE1RA.lean` is an uncompiled candidate six-child root interface. It consumes the 0RE and 1RA generated `parent_refinement` theorems, replacing those two whole-child Cover assumptions with exact frontier-residual Cover assumptions; the remaining six C1 children are exactly 0LE, 0RA, 1LA, 1LE, 1RB, and 1RE. It has not yet been source-compiled or accepted. Next compile it against the generated modules/artifacts from runs **46249159379** and **46250458672** (or regenerate those modules in the source-closure workflow). Both the 0RE run **46249159379** (job **141303159914**) and 1RA run **46250458672** (job **141307285700**) failed at dependency-closure compilation and did not produce success artifacts; inspect both failed-job logs and rerun/fix as indicated. On success, the `agent46-raw13-cut` workflow uploads `multiparent-raw46_0re-cut-certified` and `multiparent-raw46_1ra-cut-certified`; each contains its generated source tree and `/tmp/a46-raw13` compiled closure. The shared closure workflow currently accepts one precompiled manifest, so a root-of-six run must merge the 0RB, 0RE, and 1RA manifests/compiled directories or add a profile that downloads and merges them.
- Shared workflow profile `raw46-after1lb0rb` downloads the C1=1LB compiled closure (input `raw46_precompiled_run_id`, default 46241012064), generates Agent10's C1=0RB source, and compiles the combined root join with original-source dependencies and axiom audit. Dispatch only after run 46241012064 succeeds and its `compiled-lean-source-closure` artifact exists.

The root theorem interfaces are conditional: nine Covers after 1LB, or eight after both 1LB and 0RB. Do not claim Raw46 closed or a Canonical37→36 decrement until every unresolved C1 child is discharged and the exact parent Cover is source-accepted.
