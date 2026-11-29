# Raw133 E0=0RD / D1=1LA six-hole child

<badge>intermediate / not source-accepted</badge>

This directory tracks the disjoint six-hole child

```
1RB---1RC---0RD---1LE1LA0RD---------
```

The fixed rows are A0=1RB, B0=1RC, C0=0RD, D0=1LE, D1=1LA, E0=0RD. The six holes are A1, B1, C1, E1, F0, F1.

An independent exact partial-machine simulation reaches the first undefined read at **B1 (slot index 3) after 7 transitions**. The source-bound discovery configuration is:

- `cut=5`, `holes=6`, `query_steps=7`, `query_slot=3`
- full remaining depth `6`, scanner cap `1000`, weighted bound `1000`
- `scan_depth_boundary=true`
- auto late-state FAR generation enabled, including block-RLE mode
- empty pre-certified target list; all generated targets must be source-checked

## Current CI

- Existing dispatcher: `.github/workflows/agent46-raw13-cut.yml`, target `multiParentCut`, parent `raw133_0rd_1la`
- Run: [46277184449](https://github.com/FlareZ123/bb6/actions/runs/46277184449)
- Source revision: `4690a22d9651bbcd7738695a0dd3bff149e88850`
- Status at dispatch: queued (2026-11-29 15:13 UTC)

No Cover or global residual decrement is claimed until the exact source closure compiles and the workflow's axiom gate passes. If the run fails, inspect only the failed-job tail and repair the actual diagnostic. If it succeeds, preserve the artifact and exact source hashes before integrating the child into a larger Raw133 parent audit.

## Coordination

This is disjoint from Agent1's currently dispatched E0=0RD/D1=0LD, 0LF, 1LB, and 1LF siblings and Agent38's 0RF branch. Do not duplicate those runs.
