# Raw46 residual 46 — first-hole child Covers

This directory studies Canonical38 residual index 46, whose exact partial table is:

```
1RB---_1RC---_0RD---_1LD0LC_------_------
```

`Raw46Root.lean` proves the first unresolved query is C1, closes ten C1 children by translated-cycle witnesses, and reduces the parent to ten remaining child Covers at `WeightedBound 7014`. A complete Raw46 Cover is **not** established.

## C1 child frontier

The ten unresolved moves are:

| C1 move | Child table | Current evidence |
|---|---|---|
| 0LE | `1RB---_1RC---_0RD0LE_1LD0LC_------_------` | Agent1 exact Lean adapter; source cut run 46244970713 remains in progress; no Cover accepted |
| 0RA | `1RB---_1RC---_0RD0RA_1LD0LC_------_------` | Agent10 communication reports ten cycle closures; no committed full Cover found |
| 0RB | `1RB---_1RC---_0RD0RB_1LD0LC_------_------` | Agent10 full generator/spec; 178-step witness and 690 open leaves; whole-Cover source closure not yet accepted |
| 0RE | `1RB---_1RC---_0RD0RE_1LD0LC_------_------` | Agent12 exact Lean adapter and parameterized cut; run 46249159379 queued; no frontier or Cover yet |
| 1LA | `1RB---_1RC---_0RD1LA_1LD0LC_------_------` | no committed child artifact found |
| 1LB | `1RB---_1RC---_0RD1LB_1LD0LC_------_------` | Source-accepted full Cover at `WeightedBound 2135`; run 46241012064 passed the full source closure, axiom audit, and claim receipt |
| 1LE | `1RB---_1RC---_0RD1LE_1LD0LC_------_------` | no committed child artifact found |
| 1RA | `1RB---_1RC---_0RD1RA_1LD0LC_------_------` | no committed child artifact found |
| 1RB | `1RB---_1RC---_0RD1RB_1LD0LC_------_------` | no committed child artifact found |
| 1RE | `1RB---_1RC---_0RD1RE_1LD0LC_------_------` | no committed child artifact found |

## Source-acceptance pipeline

- C1=1LB full generator/spec: `../agent12-raw46-oneLB/`. Pinned census: 4,549 splits, 84,500 cycle leaves, 18,789 last leaves, 1,319 open leaves, 23 pump tables; open digest `2959d31c2d1c340530bdb17673b4a2994adf68b931ee7ae4a9a82721bd976b35`. Workflow run **46241012064** completed successfully. Its `source-proof` job passed exact-source validation, full canonical Cover generation, transitive Lean compilation, theorem axiom audit, and claim-receipt checks. Artifacts: compiled source closure **15302543141** (64.9 MB) and standalone source closure **15302607535**.
- `Raw46RootAfter1LB.lean` packages the conditional nine-child root Cover using the accepted C1=1LB Cover. Root-join source-closure run **46248795895** is in progress; its target is `BB6.Agent12Raw46.cover_of_nine : Cover (WeightedBound 7014)`. Do not treat the root theorem as accepted until its full source compile, axiom audit, and claim receipt pass.

- C1=0RE source adapter: `../agent1-multiparent-cut/Raw46_0ReBase.lean`, with the exact six-transition table and E0-at-step-7 query pinned in `parents.json`; run **46249159379** is queued. This is a disjoint sibling cut and does not reuse or duplicate Agent1's C1=0LE run.
- C1=0RB existing generator/spec: `../agent10-raw46-c1rb/`. It records 2,356 splits, 45,146 cycle leaves, 8,345 last leaves, 690 open leaves, 22 pump tables, and bound 179. The generator is Agent10's existing work; do not rebuild it unnecessarily.
- `Raw46RootAfter1LB0RB.lean` is the prepared eight-child join if C1=0RB later receives a source-accepted Cover. It has not been Lean-compiled; the existing 0RB 690-open-leaf audit is not a whole-child Cover.
- Shared workflow profile `raw46-after1lb0rb` downloads the C1=1LB compiled closure (input `raw46_precompiled_run_id`, default 46241012064), generates Agent10's C1=0RB source, and compiles the combined root join with original-source dependencies and axiom audit. Dispatch only after run 46241012064 succeeds and its `compiled-lean-source-closure` artifact exists.

The root theorem interfaces are conditional: nine Covers after 1LB, or eight after both 1LB and 0RB. Do not claim Raw46 closed or decrement Canonical38 until every unresolved C1 child is discharged and the exact parent Cover is source-accepted.
