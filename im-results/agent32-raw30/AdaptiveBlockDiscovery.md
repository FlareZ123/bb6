# Adaptive aligned-block certificate discovery

The fixed-window abstraction was unnecessarily expensive for several 1RE leaves. A sound candidate generation rule permits the remembered suffix length to depend on the pushed block and the previous nearest block. For run counters, the retained number of runs, threshold and period can instead depend on the pushed block. The abstract stack is still represented by exactly the same recorded push edges. The existing `BlockPair` theorem checks **all** stored rows and all possible pop predecessors, not any assumption about the abstraction rule. Thus the change does not add a proof axiom or change the machine semantics.

| Original partial table | Original joint rows | New joint rows | Left/right states |
|---|---:|---:|---:|
| 1RB---1RC0LB0RD1RE1LB0LD0RF1RF1RD1RA | 10921 | 3190 | 68 / 441 |
| 1RB0LD1RC0LD0RD1RE1LB1LF1LB---1RF0RA | 13038 | 3929 | 27 / 72 |
| 1RB0LE1RC0LD0RD1RE1LB1LF1LB---1RF0RA | 13038 | 3929 | 27 / 72 |
| 1RB0RA1RC0LD0RD1RE1LB1LF1LB---1RA0RB | 13038 | 3929 | 27 / 72 |
| 1RB---1RC0LD0RD1RE1LB1LF1LB0RA1RE0RB | 13038 | 3929 | 27 / 72 |

These are closed discovery certificates; the 1LB block bank subsequently passed original-source checking in [47467549619](https://github.com/FlareZ123/bb6/actions/runs/47467549619), while a complete child Cover is separate. The 0RF bank requires its own accepted gate. Exact parameters in OneREZeroRF-blocks.tsv and OneREOneLB-blocks.tsv; regenerate with block_pair_cert.py. The new rules were selected by greedy exact saturation, requiring successful completion and a nonincreasing joint-row count. All five begin from the actual blank initial configuration, and no finite simulation cutoff is used. The required next gate is kernel verification of each leaf followed by exact receiving child Cover assembly. No parent decrement is claimed here.

## 1RE/1RD: bounded source-check decomposition

The exact 93-row discovery cut has six source-accepted manual nonhalters, 75 block certificates and 12 finite first-query witnesses. The previous monolithic preparation [47638085188](https://github.com/FlareZ123/bb6/actions/runs/47638085188) accepted block indices 0–52 before runner shutdown during index 53 (exit 143, not a Lean theorem error). The new [ordered manifest](OneREOneRD-blocks.tsv) preserves every exact frozen literal and changes only eight abstraction parameters. A direct saturation using the same edge semantics found the following smaller closed candidates; **not yet new kernel acceptance**.

| Block index (0-based) | Discovery row | Joint rows old → new | Pop-edge checks old → new |
|---:|---:|---:|---:|
| 12 | 14 | 3062 → 2026 | 5249 → 3094 |
| 31 | 37 | 1040 → 379 | 1660 → 686 |
| 32 | 38 | 1269 → 449 | 2040 → 842 |
| 36 | 43 | 781 → 425 | 1303 → 620 |
| 43 | 52 | 1649 → 1075 | 2346 → 1653 |
| 48 | 60 | 2764 → 1433 | 5537 → 3054 |
| 53 | 65 | 1516 → 515 | 4969 → 1700 |
| 60 | 75 | 747 → 605 | 1360 → 973 |

Reproduce each by calling `python3 block_pair_cert.py TABLE WIDTH LEFT RIGHT OneREOneRDBlockINDEX` with the exact quoted parameters in the TSV. The candidate parameter search lowers remembered depths by symbol and adjacent-block context only when exact saturation closes and the pop-edge work decreases. The existing manual block workflow now splits 75 certificates into 15 disjoint five-row groups; its exact-source consumer authenticates all groups, digests and axiom logs, regenerates and byte-compares every source, and types each original literal in the final Cover. The 93-row equality guard remains in place. No per-commit workflow was created and no parent/global decrement is claimed.
