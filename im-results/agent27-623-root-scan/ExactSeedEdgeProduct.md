# Exact-seed correction-only S-window product for machine #623

**Status:** finite exact diagnostic, not an all-time invariant or a nonhalting proof.

The previous edge-aligned plan identified the correction-only buffer \(B=34\ell_S+122\) and 84 non-rank-one suffixes, but had not joined those suffixes to the authentic reset seed. This product performs that join for the complete available edge trace.

## Exact replay

The product covers the 9,968 transitions \(D_{33}\to D_{34}\) through \(D_{10000}\to D_{10001}\), and target windows \(D_{34},\ldots,D_{10001}\). It reconstructs the blank-root orbit and each target S-window using exact BigInt arithmetic, checks the generated low-boundary and low/high extension records against Agent 48's edge data, runs the 736-state reset-output DFA, maps its output label into the 66-state paired-carry closure, and propagates the exact suffix.

| Check | Result |
|---|---:|
| Target windows | 9,968 |
| Edge/extension mismatches | 0 |
| Windows without a reset | 0 |
| Missing exact seed mappings | 0 |
| Exact carry outside the universal image | 0 |
| Window word length | 7–16 |
| First reset witness length | 3–12 |

The exact root trace uses all **66** states of the paired-carry closure as final states; the reset labels use all 54 seed states (IDs 0–53) and 175 of the 186 output labels. Thus neither the paired-carry closure nor the reset-seed set can be reduced by simply pruning states that never occur on this trace. The closure table supplies transitions for every one of its 66 states on all nine input symbols.

The universal image-rank distribution is:

| Rank | Windows |
|---:|---:|
| 1 | 9,884 |
| 2 | 61 |
| 3 | 10 |
| 4 | 5 |
| 5 | 1 |
| 7 | 1 |
| 8 | 3 |
| 66 | 3 |

The 84 rank-greater-than-one windows match **exactly** the previously recorded correction-only 84-index set. For every one of those windows, the reset label identifies an exact seed and the actual suffix yields one exact paired carry state. The actual state is always contained in the universal image.

Crucially, rank-greater-than-one does not always imply ambiguity in the branch that the root actually takes: **21 of the 84** exceptions have a singleton active-branch projection; **63** still have multiple active-branch states. Across all 9,968 windows, 9,905 have singleton active-branch projection.

The 21 rank-greater-than-one exceptions whose active branch is nevertheless unique are:

| Source transition | Active branch | Exact active branch state ID |
|---:|:---:|---:|
| 55 | L | 7 |
| 76 | R | 77 |
| 80 | L | 82 |
| 82 | L | 162 |
| 90 | L | 137 |
| 113 | L | 82 |
| 117 | R | 218 |
| 120 | L | 212 |
| 133 | L | 57 |
| 144 | L | 187 |
| 161 | L | 132 |
| 181 | L | 32 |
| 208 | L | 7 |
| 385 | L | 107 |
| 425 | R | 218 |
| 444 | L | 57 |
| 563 | L | 87 |
| 570 | R | 248 |
| 761 | L | 137 |
| 763 | L | 132 |
| 1347 | L | 57 |

The three rank-66 cases are source transitions 69 (L projection size 18), 93 (R projection size 36), and 236 (L projection size 18). These are the maximal universal-image failures in this trace; the authentic reset seed and exact final paired state are still identified in each case.

The remaining 63 active-ambiguous source transitions are
`33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 48, 50, 51, 57, 62, 64, 66, 69, 72, 77, 79, 83, 84, 88, 92, 93, 94, 95, 96, 109, 110, 119, 124, 149, 151, 163, 177, 191, 228, 233, 235, 236, 241, 282, 297, 310, 324, 335, 344, 352, 367, 368, 442, 456, 652, 705, 1095, 2248, 3873, 5579, 8539`.
Their active-projection sizes are: 47 cases of size 2 (12 L, 35 R), 10 R cases of size 3, 3 R cases of size 4, 2 L cases of size 18, and 1 R case of size 36. Across those projections there are 49 numeric state IDs (54 branch-qualified IDs); the exact active states actually selected by the root occupy 34 numeric IDs (35 branch-qualified IDs). This finite compression is a useful target for the next branch-specific transition proof, but it is not itself a closure theorem.

## What the product does and does not close

The observed transition graph has these exact statistics:

| Product key | Distinct observed states | Branching states | Maximum outdegree |
|---|---:|---:|---:|
| Edge phase + reset label | 8,890 | 914 | 6 |
| Edge phase + reset label + exact final carry | 9,936 | 32 | 2 |
| Previous key + low-boundary outputs + low/high extensions | 9,968 | 0 | 1 |

The final row is a deterministic chain over this finite trace, not a closed finite-state invariant: all 9,968 observed product states are distinct. Adding the exact boundary outputs removes the observed branching but does not produce a repeated state or prove an all-time transition law. The alternative drain-statistics-mod-9 key also removes observed branching but likewise has 9,968 distinct states.

A sharper ablation identifies the exact boundary data needed to resolve the 32 collisions:

| Added to phase + label + exact carry | Distinct nodes | Branching nodes |
|---|---:|---:|
| Low-boundary output codes only | 9,964 | 4 |
| Low-extension record only | 9,963 | 5 |
| High-extension record only | 9,936 | 32 |
| Low-boundary codes + low-extension record | 9,968 | 0 |
| Low-boundary codes + high-extension record | 9,964 | 4 |

Thus the high extension is irrelevant to these observed collisions. The four residual collisions after adding low-boundary codes are exactly:

| Repeated product key | Source transitions | Low-extension records |
|---|---|---|
| `174|4|5|[3]` | 2835, 6463 | `[7,4,0,0,0,0,1,1]`, `[4,1,0,0,0,0,1,1]` |
| `596|37|6|[3]` | 4002, 9891 | `[6,6,0,0,0,0,2,0]`, `[7,6,0,0,0,0,2,0]` |
| `57|32|2|[4]` | 4154, 9435 | `[5,8,0,0,-1,0,2,2]`, `[8,2,0,0,0,0,2,2]` |
| `492|0|11|[1]` | 6401, 8664 | `[0,0,0,0,0,0,2,0]`, `[7,6,0,0,0,0,2,0]` |

Each low-extension record is `[inputPairCode, outputPairCode, carryInX, carryInY, carryOutX, carryOutY, previousX, previousY]`. This gives a precise finite boundary interface for the next transducer proof; it still does not show that the observed 9,968-state chain closes for all future steps.

Thus the immediate ambiguity in the earlier phase/seed product was largely missing exact carry and boundary information. The remaining mathematical task is not to confuse the 84 universal failures with unknown authentic carries; it is to derive a root-history invariant or a genuinely closed transition on a smaller abstraction, especially for the 63 cases with non-singleton active-branch projection.

## Reproduction and data

Run from the repository root:

```sh
node im-results/agent27-623-root-scan/build_exact_seed_edge_product.js
```

The script checks the known 84-index set and all edge/extension alignments before writing [ExactSeedEdgeProduct.json](ExactSeedEdgeProduct.json). The JSON stores the per-window phase, reset label, exact seed, exact final paired-carry state, universal rank, active projection, and boundary data.

**Interpretation boundary:** this is a reproducible finite-prefix computation. It does not prove reset closure for future windows, exclude the remaining 63 active-branch ambiguities, or establish nonhalting of machine #623.
