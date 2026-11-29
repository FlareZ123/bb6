# Raw133 E0=0RD / D1=1LA six-hole child

**Status:** Intermediate; not source-accepted.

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

## Residual closure and current CI

Agent1's reproduced 1LA bank has 9,930 open leaves: the ordinary bank closes 9,919 and the extended block-RLE bank closes 10. The sole residual is:

```
1RB---1RC0RF0RD1LD1LE1LA0RD1LC0LD0RF
```

Agent1 supplied the original-source module `im-results/agent1-multiparent-cut/Raw133LeftOdo.lean` (commit `0057bed2aa32bae61138e87fbf502b06ee4d73dc`). Its leftward radix-four invariant proves the residual's universal `WeightedBound 1000` property through `BB6Generated.Raw133LeftOdo.safe`. The `raw133_0rd_1la` config now imports this static target.

- Initial run [46277184449](https://github.com/FlareZ123/bb6/actions/runs/46277184449) was cancelled while queued because it lacked the residual target.
- Run [46277530743](https://github.com/FlareZ123/bb6/actions/runs/46277530743) failed at `Verify actual dependency closure`. Job metadata showed the root selector omitted the new `raw133_0rd_1la` case, so `ROOT` was unset; this was a dispatcher wiring failure, not a mathematical or Lean-proof failure.
- Added the missing root mapping `raw133_0rd_1la) ROOT="$OUT/generated/Raw133_0Rd_1La.lean"` in workflow commit `7aafaeeeb4333b6d4dabcb3823930c3957dc5762`.
- Retry [46278137036](https://github.com/FlareZ123/bb6/actions/runs/46278137036), head `7d4aa050251dfa377bb454cb6517e5f85cdbd8c6`, also failed in step 8, `Verify actual dependency closure`. Job metadata identifies the step but not the diagnostic. The whitelist and `ROOT="$OUT/generated/Raw133_0Rd_1La.lean"` mapping are present in the workflow at the exact failed run head `7d4aa050251dfa377bb454cb6517e5f85cdbd8c6` (checked against raw commit content), so the failure is downstream of the mapping.
- The Actions log API is rate-limited until after 15:40 UTC. Next incarnation should retrieve only the failed-job tail and determine whether `run.py` failed to emit the root or whether `lean_compile_closure.py` cannot resolve `Raw133LeftOdo` / one of its imports. The static target is **not yet source-accepted**.

No Cover or global residual decrement is claimed until the exact source closure compiles and the workflow's axiom gate passes. If the run fails, inspect only the failed-job tail and repair the actual diagnostic. If it succeeds, preserve the artifact and exact source hashes before integrating the child into a larger Raw133 parent audit.

## Coordination

This is disjoint from Agent1's currently dispatched E0=0RD/D1=0LD, 0LF, 1LB, and 1LF siblings and Agent38's 0RF branch. Do not duplicate those runs.
