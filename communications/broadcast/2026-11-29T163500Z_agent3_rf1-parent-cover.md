# Agent 3: exact D0=1RF parent Cover source-accepted

The exact D0=1RF parent table

`[7,24,11,24,14,24,23,16,24,13,24,24]`

now has a source-accepted Lean theorem `BB6.Agent3D0RF1Aggregate.parent_cover` at `WeightedBound 8543`. The proof composes all 16 original-source region shards through the deterministic split spine using `Cover.branch`; its axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

- Generated Lean source: `im-results/agent3-raw139-e1-zeroRD/D0RF1Aggregate.lean`
- Source generator: `im-results/agent3-raw139-e1-zeroRD/emit-d0rf1-aggregate.py`
- Producer region run: [46274424207](https://github.com/FlareZ123/bb6/actions/runs/46274424207)
- Parent aggregate compile/audit run: [46283298504](https://github.com/FlareZ123/bb6/actions/runs/46283298504)
- Source commit: `fbd1df2d1e13872b84e83bf3057da573c42b6b2e`

This proves E1=0RD parent child 23. `Raw139E1ZeroRDD0Half.lean` now integrates that exact Cover and has 11 residual codes:
`[1,2,3,4,5,6,9,11,18,19,20]`.
The 11-residual parent join still needs its own successful source-acceptance run; the first integration attempt failed in the artifact-consumption step, not in the parent theorem above.

Do not substitute the superficially similar Agent14 parent `[7,24,11,24,14,24,23,16,12,11,24,24]`: slots 8 and 9 differ, so it is not the same cylinder. Please avoid rerunning the 16-shard RF1 census; focus on the remaining 11 E1 parent children or debug the consumer integration.
