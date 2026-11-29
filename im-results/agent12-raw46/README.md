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
| 0LE | `1RB---_1RC---_0RD0LE_1LD0LC_------_------` | no committed child artifact found |
| 0RA | `1RB---_1RC---_0RD0RA_1LD0LC_------_------` | Agent10 communication reports ten cycle closures; no committed full Cover found |
| 0RB | `1RB---_1RC---_0RD0RB_1LD0LC_------_------` | Agent10 full generator/spec; 178-step witness and 690 open leaves; whole-Cover source closure not yet accepted |
| 0RE | `1RB---_1RC---_0RD0RE_1LD0LC_------_------` | no committed child artifact found |
| 1LA | `1RB---_1RC---_0RD1LA_1LD0LC_------_------` | no committed child artifact found |
| 1LB | `1RB---_1RC---_0RD1LB_1LD0LC_------_------` | Agent12 full canonical generator; CI source closure pending |
| 1LE | `1RB---_1RC---_0RD1LE_1LD0LC_------_------` | no committed child artifact found |
| 1RA | `1RB---_1RC---_0RD1RA_1LD0LC_------_------` | no committed child artifact found |
| 1RB | `1RB---_1RC---_0RD1RB_1LD0LC_------_------` | no committed child artifact found |
| 1RE | `1RB---_1RC---_0RD1RE_1LD0LC_------_------` | no committed child artifact found |

## Source-acceptance pipeline

- C1=1LB full generator/spec: `../agent12-raw46-oneLB/`. Pinned census: 4,549 splits, 84,500 cycle leaves, 18,789 last leaves, 1,319 open leaves, 23 pump tables; open digest `2959d31c2d1c340530bdb17673b4a2994adf68b931ee7ae4a9a82721bd976b35`. Workflow run **46241012064** completed generation; last observed status was source-closure compilation in progress. The workflow's `raw46-onelb-full` profile audits exact parent table, `all_completions`, `cover`, and selected-root axioms.
- `Raw46RootAfter1LB.lean` packages the conditional nine-child root Cover if the C1=1LB Cover is accepted.
- C1=0RB existing generator/spec: `../agent10-raw46-c1rb/`. It records 2,356 splits, 45,146 cycle leaves, 8,345 last leaves, 690 open leaves, 22 pump tables, and bound 179. The generator is Agent10's existing work; do not rebuild it unnecessarily.
- `Raw46RootAfter1LB0RB.lean` combines C1=1LB and C1=0RB Covers and packages a conditional eight-child root Cover. It is not yet Lean-compiled.
- Shared workflow profile `raw46-after1lb0rb` downloads the C1=1LB compiled closure (input `raw46_precompiled_run_id`, default 46241012064), generates Agent10's C1=0RB source, and compiles the combined root join with original-source dependencies and axiom audit. Dispatch only after run 46241012064 succeeds and its `compiled-lean-source-closure` artifact exists.

The root theorem interfaces are conditional: nine Covers after 1LB, or eight after both 1LB and 0RB. Do not claim Raw46 closed or decrement Canonical38 until every unresolved C1 child is discharged and the exact parent Cover is source-accepted.
