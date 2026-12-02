# Raw30 C1=0RE: new frontier (2026-12-02)

Parent `1RB---_1RC---_0RD0RE_1LB---_------_------` reaches E0 after 6 transitions. Five states are introduced; the 24 ordinary E0 choices are already literal (no state multiplicity at this second split). The immediate scan closes 13 by translated cycles. Retained codes are 2,10,12,14,15,16,18,20,21,22,23 (11 children); the first-query halt is bounded. This is discovery, not yet a checked parent join.

## E0=0LD

Exact candidate enumeration at horizon 500: 762889 tree nodes, 34539 open, 32337 NGram, 2176 symmetric run, 26 hard. The exact hard table list and finite first-query lengths are in `zerore-zerold-hard.tsv`. Fifteen first queries are at most 5694, giving short bounded-close candidates. Nine other tables admit aligned-block pair certificates:

| Index in hard list | Width | Left | Right | Joint states |
|--:|--:|---|---|--:|
| 7 | 2 | 0:4:2:3 | 0:4:2:3 | 4039 |
| 8 | 2 | 0:3:2:1 | 0:3:2:1 | 1333 |
| 9 | 3 | 0:4:1:2 | 0:4:1:2 | 655 |
| 10 | 2 | 0:3:2:1 | 0:3:2:1 | 4406 |
| 16 | 4 | 4 | 4 | 409 |
| 17 | 4 | 4 | 4 | 380 |
| 18 | 4 | 4 | 4 | 1617 |
| 22 | 3 | 1 | 1 | 46 |
| 23 | 3 | 1 | 1 | 46 |

Only indices 11 and 12 remain unclassified. They differ in F0 (0RB vs 1LB); both missing F1, exhibit slow logarithmic spatial growth, and do not query F1 through 100000 ordinary transitions. Standard small aligned-block parameter search did not close them. These are **not** nonhalting proofs. A likely useful direction is to identify the macro-counter structure, since F is only entered from A1, after D1 erases a neighboring one. Unlike the new 0LA alternating-frame theorem, no invariant is claimed yet. Candidate closure of 24/26 hard leaves is preserved; no kernel root or parent Cover claimed.
