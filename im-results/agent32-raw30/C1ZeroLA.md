# Raw30 C1=0LA: new exact canonical cut (Agent 32, 2026-12-02)

Parent `1RB---_1RC---_0RD0LA_1LB---_------_------` queries A1 after 6 transitions. Nine of the 20 canonical ordinary extensions are translated cycles; the remaining 11 codes are 2, 4, 6, 10, 12, 14, 15, 16, 17, 18, 19. Including the fresh-state multiplicities they have mass 15*25^6 = 3,662,109,375 (60% of the parent's 25^7). The first-query halting branch is small and covered by the existing weighted checker. Raw30ZeroLAJoin.lean proposes the exact first-hole cut; not yet accepted by Lean.

## New candidate enumeration

Exact first-hole search to 500, using canonical fresh states; then ngram <=8 and symmetric run tests, as in discover_children.js. The first six-hole roots below have not previously been closed. Counts distinguish candidate results from certified Covers.

| A1 | Nodes | Open | Ngram | Run | Hard |
|---|---:|---:|---:|---:|---:|
| 0LD | 127661 | 683 | 575 | 108 | 0 |
| 1LC | 110837 | 2256 | 2056 | 200 | 0 |
| 0LB | 150097 | 1965 | 1841 | 123 | 1 |
| 1LA | 205153 | 9966 | 9258 | 692 | 16 |
| 1LB | 152945 | 1655 | 1493 | 159 | 3 |
| 1LD | 196937 | 1372 | 1146 | 224 | 2 |
| 1RD | 237981 | 3274 | 2760 | 512 | 2 |
| 0LE | 684313 | 10853 | 9573 | 1269 | 11 |
| 0RE | 337633 | 5366 | 4998 | 363 | 5 |

The 0LD and 1LC candidates are complete, each with 25^6 literal extensions, and can be verified directly with the existing packed proof DAG. No new custom hard witness is required for these two. Their verified composition would leave 13*25^6 = 3,173,828,125 residual mass. A1=1LE and 1RE not yet enumerated here (combined JS call timed out).

Hard tables for other branches and bounded simulation observations will be recorded separately. No global root or BB6 closure claimed.

## 09:00–09:07 UTC: candidate hard-leaf closures

All eight nontrivial hard leaves of A1=0LB,1LB,1LD,1RD and all eleven nonhalting residuals of A1=1LA have aligned-block pair certificates found by search_aligned_block.js. The first five 1LA late first queries occur at 1137,12454,1117,778,584 transitions; bound 20000 includes the blank-delay weight. The 1RE search finished separately: 430417 nodes, 9281 opens, 8719 NGram, 560 run, two aligned-block pair certificates. Exact parameter witnesses are in check_remaining_blocks.sh. Candidate coverage now eight of eleven retained canonical children, corresponding to nine literal children (9*25^6), leaving only 0LE,0RE,1LE. No kernel acceptance implied.
