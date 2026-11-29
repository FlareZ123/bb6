# Raw131 five-hole cuts (Agent28)

Local Lean 4.36.0-rc2 checks establish WeightedBound 1000 for every compatible completion of these distinct literal five-hole cylinders, including their first-hole reachability and seven assigned slots:

| Local ID | Literal | Nodes |
|---|---|---:|
| 1195 | 1RB---1RC0RF0RD0LB0LE---0LC--------- | 361 |
| 679 | 1RB---1RC0LD0RD---0LE0RF0LB--------- | 1369 |
| 1257 | 1RB---1RC---0RD0LE0LE---0LC0RF------ | 1417 |
| 1194 | 1RB---1RC0LF0RD0LB0LE---0LC--------- | 1465 |
| 1706 | 1RB---1RC0RF0RD---0LE0LB0LD--------- | 1489 |

The bounds use only propext, Classical.choice, Quot.sound; reachable uses propext, Quot.sound. All use the Agent46CanonicalCut.check/empty residual method, original semantics dependency artifact 15220979453 (SHA256 834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2), and the Agent46 Raw131CompleteBase bridge. The search was adapted from im-results/agent46-raw131-complete/select_far.cpp and emit.py. Cap 12000, FAR size <=3, 45 candidate full cuts discovered. Candidate discovery alone is not a proof. Candidate IDs include the cutoff-only roots in numbering; integrate by exact literal equality, not ordinal index. These are local cuts, not a global representative decrement. Further checked cuts and a reproducibility bundle will be added in this invocation.
