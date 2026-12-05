# Adaptive aligned-block certificate discovery

The fixed-window abstraction was unnecessarily expensive for five 1RE leaves. A sound candidate generation rule permits the remembered suffix length to depend on the pushed block and the previous nearest block. For run counters, the retained number of runs, threshold and period can instead depend on the pushed block. The abstract stack is still represented by exactly the same recorded push edges. The existing `BlockPair` theorem checks **all** stored rows and all possible pop predecessors, not any assumption about the abstraction rule. Thus the change does not add a proof axiom or change the machine semantics.

| Original partial table | Original joint rows | New joint rows | Left/right states |
|---|---:|---:|---:|
| 1RB---1RC0LB0RD1RE1LB0LD0RF1RF1RD1RA | 10921 | 3190 | 68 / 441 |
| 1RB0LD1RC0LD0RD1RE1LB1LF1LB---1RF0RA | 13038 | 3929 | 27 / 72 |
| 1RB0LE1RC0LD0RD1RE1LB1LF1LB---1RF0RA | 13038 | 3929 | 27 / 72 |
| 1RB0RA1RC0LD0RD1RE1LB1LF1LB---1RA0RB | 13038 | 3929 | 27 / 72 |
| 1RB---1RC0LD0RD1RE1LB1LF1LB0RA1RE0RB | 13038 | 3929 | 27 / 72 |

These are closed discovery certificates, not yet accepted original-source Lean theorems. Exact parameters in OneREZeroRF-blocks.tsv and OneREOneLB-blocks.tsv; regenerate with block_pair_cert.py. The new rules were selected by greedy exact saturation, requiring successful completion and a nonincreasing joint-row count. All five begin from the actual blank initial configuration, and no finite simulation cutoff is used. The required next gate is kernel verification of each leaf followed by exact receiving child Cover assembly. No parent decrement is claimed here.
