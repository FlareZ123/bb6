# Raw132 E0=0RF / F0=1LD

**Intermediate result: complete candidate cover at weighted bound 20000; original-source Lean gate not yet run.** This six-hole cylinder is disjoint from the previously assigned F0=1LA, 0LF, 1LC and 1LE cylinders. The exact parent is `1RB---1RC---0RD---0RE---0RF---1LD---`, with 25^6 = 244,140,625 literal completions. It has E1 as its first unknown query at step 7. Seventeen ordinary E1 children are immediate side cycles; the other seven are E1=0LF,1LA,1LB,1LC,1LE,1LF,1RF. The halt branch is handled by the weighted cut checker.

## New candidate classification

An exact-cons-word JavaScript port of the repository's [side scanner](../agent32-linear-side-cycle/side_scan.hpp), using the same q/write/direction recursion order and 10000-step horizon, produced 217897 nodes: 162628 cycle, 41993 last-hole, 9079 split, 4197 open. Maximum initially detected last-hole query 1836. The fixed blank-start chain visits every state, so the reachable-state closure shortcut cannot change these partial-tree counts while a hole remains.

The open leaves have 4041 NGram candidates at k≤10, 150 ordinary run/block candidates, five extended block candidates, and one delayed last-hole query. All discovery here is candidate evidence. The source checker, not the scanner, establishes the universal proof.

| E1 | Cycles | Last-hole | Splits | Open before certificate search |
|---|---:|---:|---:|---:|
| 0LF | 25450 | 5442 | 1365 | 504 |
| 1LA | 27253 | 7302 | 1525 | 521 |
| 1LB | 25700 | 5811 | 1391 | 483 |
| 1LC | 8816 | 2219 | 486 | 144 |
| 1LE | 9281 | 2236 | 514 | 306 |
| 1LF | 42346 | 12821 | 2479 | 1851 |
| 1RF | 23765 | 6162 | 1318 | 388 |

NGram successes by k=1…10: 2598,935,348,92,45,9,9,3,2,0. The exact NGram misses and independent run/block parameters are in `ngram-misses.tsv` and `run-candidates.tsv`.

### Hard leaves

Five ordinary-search misses are resolved at the candidate level by extended symmetric block-stack abstractions. The parameters (k,width,threshold,modulus,alignment) and full reached relation sizes are recorded in [extended-run.tsv](extended-run.tsv); every ID is pinned to its exact literal machine in [hard-leaves.tsv](hard-leaves.tsv). The existing bitset checker minimizes and validates the five hard relations in separate modules, using the same source already checked for RFLA.

The last miss (2069) is not a nonhalting candidate. Its literal table is `1RB0LB1RC0LA0RD0RA0RE0LA0RF1LF1LD---`. Direct exact blank-start simulation reaches the sole hole F1 at primitive step 18078 (head −58, 140 ones). It never queried this hole earlier. If the missing transition is halt, its score is bounded by this query plus the halt transition and weighted normalization overhead; otherwise the completed table has no halt transition. The existing last-hole checker must establish that trace and the bound. [patch_discovery.py](patch_discovery.py) changes only this exact unresolved row to the last-hole candidate, leaving all other stable IDs intact. This motivates the safe proposed bound 20000 instead of 3000.

## Reproduction and trust boundary

Use the existing shared manual `raw132-branch` profile, root `im-results/agent47-raw132-rfld/Raw132RFLD.lean`. [prepare_rfld.sh](prepare_rfld.sh) regenerates the cut using the accepted Raw133 scanner artifact, validates the exact open-table identities, independently reconstructs the NGram/run witnesses, patches the one exact late query, and emits separate child roots plus the checked parent join via [emit_rfld.py](emit_rfld.py). It reuses the previously source-accepted Raw13/Raw30 dependencies and the checked BitsetBiDFA theorem, all at the existing pinned toolchain. The source wrapper targets `BB6.Agent20Raw132RFLD.exact_cover`, with literal code vector `[7,24,11,24,13,24,17,24,21,24,14,24]`. A passing source/axiom gate is still necessary. There is no unconditional parent, global roster decrement, or exact BB(6) result yet.

The earlier two branch pipelines (RFLA and RF0LF) are independent; their queued gates must not be relaunched.
