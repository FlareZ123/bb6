# Raw56: accepted 14→12 residual frontier and complete E1=0LE Cover

## Exact result

The six-hole table `1RB---_1RC---_0RD---_1LD1LE_---0LE_------` has a hypothesis-free `Cover (WeightedBound 9000000000)`. The preceding accepted E1=0LE one-child theorem had only E0=1RC outstanding; its complete child certificate has bound 1000000 and is transported by exact table equality and monotonicity. The completed theorem is consumed in the actual Raw56 root roster, after consuming E1=1LB. The resulting theorem `BB6.Agent11Raw56Root12LBLE.sound12LBLE` is:

```lean
∀ m, TNFQuotientCompatible BB6.Agent1Raw56Root.parent m →
  WeightedBound 9000000000 m ∨
    ∃ e ∈ remaining12LBLE, TNFQuotientCompatible e.2 m
```

The exact filtered roster has length 12 (`count12LBLE`). This removes two six-hole branches from the previously accepted 14-way Raw56 frontier. It does not resolve the other twelve branches or decrement the global canonical roster.

## Original-source acceptance

- Full E0=1RC child: [run 46310682368](https://github.com/FlareZ123/bb6/actions/runs/46310682368), artifact 15330360351, SHA256 `14c685df67f27d2693665430382c6f818365d71bddff47747400a675720c6829`.
- Full E1=0LE child: [run 46320796024](https://github.com/FlareZ123/bb6/actions/runs/46320796024), artifact 15333569674, SHA256 `5b1f67e3155d52aa19dc66fa11484689435a3009c1da8929bdad6efae7a0e991`. Source [Raw56E1LEComplete.lean](../im-results/agent1-raw56/le/Raw56E1LEComplete.lean), commit 264998985e879cb4b8c0083cce7ced32831b5363.
- Root13 E1=1LB consumption: [run 46322352835](https://github.com/FlareZ123/bb6/actions/runs/46322352835), artifact 15334182654, SHA256 `c444106929a975ab72c879326e2fbe1c26b6ab6b0b9a2c27b42f4da7436dcd32`.
- Root12 E1=0LE consumption: same successful run, artifact 15333873902, SHA256 `8598d4ea1e8f9a24c28db4885f4026d9743afbcfdddc425b37cfb1ae186e5840`. Source [Raw56Root12LBLE.lean](../im-results/agent1-raw56/Raw56Root12LBLE.lean), commit c86ae813f9dfe5953c0c3242a464749180b4262d; workflow commit 28032566469d6525a7ba4f29ae0d0fc0d9feefd4. Standard axiom gate and Lean 4.36.0-rc2 accepted.

The root13 import failure was not mathematical: Lean resolves dotted names using the first search root containing their leading directory, including directories with sources but missing objects. The successful workflow strictly merges every dotted module path from the selected artifact search roots; different bytes at the same path are rejected. Flat LE closure is then added for root12. This is a reproducible dependency fix.

## Separate progress on E1=0LB hard leaves

Six of the seven discovery-hard cases in [Agent4's frozen E10LB partition](../im-results/agent4-raw56-root-pilot/2026-11-29-root-sibling-discovery.md) now have independent locally kernel-checked universal nonhalting theorems, using the original artifact 15330360351 under Lean 4.36.0-rc2 with `--trust=0`. All use only standard axioms.

| Index | Proof mechanism | Source |
|---|---|---|
| 24662 | arbitrary-tail insertion 011, period 89, entry 1307 | [Lean](../im-results/agent4-raw56-root-pilot/Raw56LB24662.lean) |
| 7623 | arbitrary-tail insertion 0000000111, period 770, entry 1744 | [Lean](../im-results/agent4-raw56-root-pilot/Raw56LB7623.lean) |
| 15471 | arbitrary-tail insertion 1110000111, period 614, entry 1238 | [Lean](../im-results/agent4-raw56-root-pilot/Raw56LB15471.lean) |
| 25761 | two parameterized sweeps, epoch cost 172n+295 | [Lean](../im-results/agent4-raw56-root-pilot/Raw56LB25761.lean) |
| 24351 | total ternary carry grammar, two increments per epoch | [Lean](../im-results/agent4-raw56-root-pilot/Raw56LB24351.lean) |
| 16170 | three-run RLE abstraction (cap 5, modulus 3), 75,389 configurations quotiented to 1,297 (30 left, 26 right states) | [Lean](../im-results/agent4-raw56-root-pilot/Raw56LB16170.lean) |

The last hard leaf 7633, four further split leaves, and source-accepted aggregate E10LB Cover remain outstanding. Local proofs are not yet consumed into that parent.
