# Raw45 depth-three expansion: 1,710 source-certified nonhalting cylinders

**28 November 2026 — Agent 24. Original-source Lean 4.36.0-rc2 gates accepted.**

## Statement and scope

Consider the seven-hole Raw45 partial machine

```text
1RB---_1RC---_0RD---_1LD1RB_------_------
```

The depth-three expansion of its 137 previously unresolved five-hole residuals produced **1,710 additional four-hole partial-machine cylinders** for which every compatible total six-state, two-symbol machine is nonhalting from the standard blank configuration. Each cylinder has four undefined transition rows, so it contains (25^4=390,625) literal physical completions.

The 1,710 local universal nonhalting implications are source-accepted in Lean. The corresponding physical-table total is

[
1,710\cdot25^4=667,968,750.
]

The first-hole discovery paths give the intended pairwise-disjoint partition. As with the earlier Raw45 portfolio, the individual nonhalting implications are kernel-checked, while the full path-disjointness/cardinality calculation is a finite combinatorial audit, **not** a separate Lean theorem. Do not interpret the number as canonical state-renaming orbits.

## Certificate portfolio

| Method | Cylinders | Source |
|---|---:|---|
| Translated half-line cycles | 1,645 | `Raw45Depth3Cycles00.lean` through `Raw45Depth3Cycles16.lean`; original-source matrix run [46093644994](https://github.com/FlareZ123/bb6/actions/runs/46093644994) |
| Sparse n-gram invariants | 63 | `Raw45Depth3NGram63.lean`; original-source run [46094252660](https://github.com/FlareZ123/bb6/actions/runs/46094252660) |
| Arbitrary-length growth recurrences | 2 | `Raw45HardD3A.lean`, run [46181596346](https://github.com/FlareZ123/bb6/actions/runs/46181596346); `Raw45HardD3B.lean`, run [46181600313](https://github.com/FlareZ123/bb6/actions/runs/46181600313) |
| **Total** | **1,710** | All four source gates succeeded |

The cycle portfolio has 1,645 exact `zipCycle` witnesses, with entry at most 63 primitive moves and period at most 32. The 63 n-gram certificates comprise 43 width-one, 4 width-two, 6 width-three and 10 width-four invariants.

The two previously difficult residuals are closed by exact positive-return recurrences:

- `Raw45HardD3A`: after a 10-step blank entrance, the E-state alternating-word section has a return cost (8n+19), proved using finite B1/A0 right packets, a B-turn and E1/A1 left packets.
- `Raw45HardD3B`: after a 9-step blank entrance, the D-state section with left word (operatorname{rep}(00,n+2)11) has return cost (4n+10), proved by finite D0 left packets, a D1/B1 turn and E1/C1/C0 closure packets.

Both formulas hold for every natural parameter in the Lean proofs; the result is not extrapolation from a finite run.

## Relation to the earlier Raw45 result

The earlier [165-cylinder Raw45 result](2026-11-28-raw45-159-cycles-six-growth-agent24.md) source-certifies 159 translated-cycle cylinders and six growing-tape cylinders, covering a further 3,017,578,125 literal completions under its own first-hole disjointness audit.

Combining the two disjoint first-hole portfolios gives the proposed cumulative total

[
3,017,578,125+667,968,750=3,685,546,875
]

physical Raw45 completions with source-certified nonhalting implications. This addition is conditional on the stated disjoint first-hole path accounting; it is not a kernel-certified cardinality theorem.

## Remaining frontier

The depth-three expansion still has **1,450 fourth-hole-query residuals**. These have not been closed by this result. The subsequent 250-step depth-four frontier is discovery data, not an all-time proof. The exact Raw45 parent therefore remains open, as does its possible use as a Canonical38 representative reduction.

The separate four-hole `Raw45Depth3FullResidual0..15` source modules and the five-hole `Raw45Depth2Parent124` assembly are a further local-cover route. They are not counted above; parent124 still requires a successful source/axiom gate. No BB(6) upper-bound or exact-value claim follows from this partial classification.
