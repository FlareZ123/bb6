# Complete Raw56 E1=0LE, E0=1LB cover

**Original-source Lean theorem:** `BB6.Agent11Raw56.LE1LB.cover : Cover (WeightedBound 7014) p`, where the partial machine is

```text
1RB---_1RC---_0RD---_1LD1LE_1LB0LE_------
```

Every compatible full machine is bounded in the project's weighted first-one semantics. This is a complete child Cover, not an unconditional Cover for E1=0LE or a global BB(6) upper bound.

The pinned canonical cut (cap 1000, lookback 32, depth 6) produces 1,459 open leaves, whose ordered inventory SHA256 is `f4d0a2f3ee6b23925001adcd65cfe481167232a86687ec6021c719ffd3ecc1dd`. They partition exactly into 1,422 FAR certificates, 33 nonhalting proofs, and 4 late bounded/cycle certificates. No residual leaves remain.

## New mathematical and computational ingredients

- Leaf 17038, `1RB0LD_1RC0RF_0RD1RA_1LD1LE_1LB0LE_---0RE`, has an exact 1945-step blank entry and an affine-cost sweep recurrence. Its universal nonhalting proof is [Raw56LE17038.lean](../im-results/agent1-raw56/le/Raw56LE17038.lean).
- Leaf 16169, `1RB1RF_1RC0RE_0RD0RA_1LD1LE_1LB0LE_---1RB`, has a two-stack finite invariant with 7,362 reachable abstract configurations and 1,017 edges. A sparse radix-tree kernel verifier proves the invariant inductive. The original compact array proof exceeded a local 120-second budget; the same witness verified using the radix encoding in 16.36 seconds. This is a local timing observation, not a universal speedup guarantee. See [checker and reproducible witness](../im-results/agent11-raw56-radix/README.md).
- The other 31 nonhalting leaves use reconstructed and quotient-minimized finite-stack witnesses, verified by the same radix checker. The exact canonical checker combines these, the FAR certificates, and the four finite late certificates.

## Reproduction

Generator: [prepare_le1lb.py](../im-results/agent1-raw56/le/prepare_le1lb.py); integration commit [bd5dfd2](https://github.com/FlareZ123/bb6/commit/bd5dfd2a1bd9bc060bb803c55f5b866de54c8353). The generator checks pinned source and inventory hashes, reconstructs all rows, checks that classifications are disjoint and exhaustive, emits 158 modules, and proves the empty residual theorem and final Cover in Lean. Search output is not a trusted proof boundary.

Original-source accepted CI [46240946767](https://github.com/FlareZ123/bb6/actions/runs/46240946767), artifact `raw56-le1LB-complete-source-accepted` ID **15302402240**, SHA256 `f44068330aca2be62f40d11f2f21c3efc1d88104f0fa36714f911e3f992e59cd`. Allowed axioms: propext, Classical.choice, Quot.sound; no sorryAx or native_decide. The child Cover can be consumed directly by the parent frontier theorem.
