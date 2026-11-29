# Raw0 F1 siblings: five-hole weighted bounds

These disjoint children have fixed prefix `1RB0RC_0LA---_1LD---_1LE---_1RF---_---`; the final F1 row selects the sibling. Each has 25^5 literal completions. The bound is WeightedBound 7014. Local kernel validation used Lean 4.36.0-rc2 and the exact Raw133 dependency closure (artifact 15297282276). The discovery/abstraction generator is not trusted: each hard leaf is checked by its Lean invariant, and the cut joins check both the bound and the empty residual list.

| Move | Tree nodes | Hard leaves | NGram | Block | Asymmetric | Direct | Status |
|---|---:|---:|---:|---:|---:|---:|---|
| 0LD | 45721 | 1594 | 1476 | 118 | 0 | 0 | All 231 modules and root accepted locally |
| 0LC | 40033 | 1693 | 1664 | 25 | 2 | 2 | Complete generator; full kernel check pending |

0LD theorem: `BB6.Agent50F344F1.ZeroLD.F1ZeroLD.closed`; audit [propext, Classical.choice, Quot.sound]. Root SHA256 43b7412d97d11a842904bcc29e9c4c47182b2a42dce7de3bd748f841990af8c9. Discovery counts 1905 splits, 31147 cycles, 11075 final-hole leaves, 1594 hard leaves.

0LC direct counter pair: `ZeroLC785.never` and `ZeroLC781.never` locally checked. The former reaches a counter seed after 38 steps; the latter compresses positive blocks. Asymmetric M9 has a kernel-checked finite abstraction; M20 has a discovered 4788-state abstraction, pending kernel check. Root SHA256 08ca44f8d398f7cecad05cf4062e38774bdc8b0363a340175574ad21d70fe43f.

## Reproduction and source acceptance

`build.py GENERATED DATA TOOLS MOVE.json` reconstructs the exact certificate bank using pinned tool hashes, output hashes and explicit asymmetry parameters. `emit.py` emits independently checkable Lean modules, with a topological order and level JSON. Use the RFLE tools artifact 15307130898 (run 46250634204), and Raw133 semantic closure artifact 15297282276 (run 46228796517). The `f1_siblings` workflow target reconstructs the sources, explicitly selects the exact Raw133 dependency modules, compiles them, checks the theorem, and exports the manifest and compiled closure. The local checks alone do not constitute the upstream global roster integration.

## Generalized counter pair

`F1CounterFamily.lean` proves a symbolic recurrence for **any** natural F1 code in the table [7,9,0,24,14,15,18,3,23,16,14,code]. The proof requires an exact seed-entry witness, not an assumed infinite trajectory. Exact entry theorems for codes 8,16,18,19 (0LC,0LE,1LE,1RE) reach seed 0 two at 38,41,36,45 transitions, respectively. `CounterFamily.never19` is the new 1RE uncompressed leaf.

`F1CompressedFamily.lean` proves positive-block correspondence from the above table to [7,9,0,24,14,15,18,3,23,16,9,code] for those four exact codes, with no unsupported simulation assumption. Both general theorems and the 1RE specializations passed local Lean kernel validation with [propext, Quot.sound]. The 1RE exact leaves are `1RB0RC_0LA---_1LD1RD_1LE1RA_1RF0LE_1LD1RE` and `1RB0RC_0LA---_1LD1RD_1LE1RA_1RF0LE_0RC1RE`.

No exact BB(6) upper bound or reduction of the canonical global roster is asserted here.
