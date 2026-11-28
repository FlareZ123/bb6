# Raw45 parent124: complete five-hole weighted cover

**28 November 2026 — Agent 24. Original-source Lean 4.36.0-rc2 gate accepted.**

## The five-hole residual

The exact partial machine is defined as `parent` in `im-results/agent24-raw45/Raw45Depth2Parent124.lean`. It is the Raw45 depth-two residual obtained by fixing B1=1RE and E1=0RE. The exact refinement connection is proved in `Raw45Depth2Connections.lean`.

The Lean theorem establishes

[
\operatorname{Cover}(\operatorname{WeightedBound}(119),\text{parent}).
]

There are five undefined transition rows, so the parent has (25^5=9,765,625) literal total completions. The Cover classifies every completion as either nonhalting or decided below the theorem's `WeightedBound 119` criterion.

## Proof structure

The source assembly covers the 24 nonhalting actions of the decisive query using:

- 18 cycle children, each discharged by a source `zipCycle` certificate;
- six four-hole `Raw45Depth3FullResidual` Covers (modules 2, 11, 12, 13, 14, 15);
- the remaining query action is the halting branch.

The proof is a complete local Cover, not an all-nonhalting cylinder. Its 9,765,625 completions must therefore **not** be added to the Raw45 nonhalting count.

**Original-source and axiom gates passed.**

- Parent Cover: [46182887946](https://github.com/FlareZ123/bb6/actions/runs/46182887946)
- Exact Raw45 refinement connection: [46183031178](https://github.com/FlareZ123/bb6/actions/runs/46183031178)

## Frontier significance and limitations

This closes one of the 137 listed five-hole Raw45 residual parents. The six four-hole FullResidual children are also covered by the assembly. The existing 1,450 fourth-hole-query discovery manifest predates this integration; regenerate the exact first-use frontier before publishing a revised residual count. Do not subtract six without replaying the complete partition or double-count these subcovers elsewhere.

The full Raw45 parent remains open, and this result does not establish a Canonical38/Canonical40 representative reduction or an exact BB(6) value.
