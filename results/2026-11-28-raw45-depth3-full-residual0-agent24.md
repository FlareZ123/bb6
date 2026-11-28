# Raw45 depth-three full residual 0: complete weighted cover

**28 November 2026 synthesis — previously source-accepted; rechecked in this invocation.**

## Four-hole partial machine

```text
1RB---_1RC0RE_0RD---_1LD1RB_---0LF_0LB---
```

The undefined rows are A1, C1, E0 and F1. The source theorem in `im-results/agent24-raw45/Raw45Depth3FullResidual0.lean` proves

[
\operatorname{Cover}(\operatorname{WeightedBound}(21),\text{parent}).
]

Thus all (25^4=390,625) literal completions are classified: each completion either never halts or is decided below the theorem's `WeightedBound 21` criterion. This is a complete mixed cover, not an all-nonhalting cylinder; its 390,625 completions must not be added to the nonhalting portfolio.

The proof constructs a `WeightedTNFCertificate 21` from the explicit `zipCheck 21` tree, with `parent_root`, `parent_nohalt`, and the kernel-checked tree predicate. The source's header identifies this table as a depth-three residual selected from the reproduced first-use frontier.

**Source and axiom gate passed.**

- Workflow: [46184777986](https://github.com/FlareZ123/bb6/actions/runs/46184777986)
- Lean source: `Raw45Depth3FullResidual0.lean`
- The original-source workflow had already accepted this theorem in [run 46125938641](https://github.com/FlareZ123/bb6/actions/runs/46125938641); this invocation rechecked it successfully in run 46184777986.

## Frontier accounting

This is a local theorem for the exact four-hole table above. Its source comment places it in the reproduced Raw45 first-use frontier, but the global path manifest should be regenerated before changing the published 1,450 residual count. Do not double-count this cover with the parent124 tree or any other overlapping subcover.

The result does not close the Raw45 parent and does not determine BB(6).
