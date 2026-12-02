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

## Alternating-frame counter (two remaining 0LE tables)

Tables `1RB0LE1RC0RF0RD0LA1LB---1LA1LE0RA0LE` and `1RB0LE1RC0RF0RD0LA1LB---1LA1LE0RA1LF` differ only in F1. From blank the first epoch takes 16/18 steps respectively and enters state A at the leftmost blank of a frame of copies of 0101, followed by a finite word in 000,001,010 and blank tail. Write the tape starting at the head (scanned 0); for n>=1 and finite suffix T of three-bit digits the exact epoch is

- (0101)^n (010)^k 001 T -> (0101)^(n+1) (001)^k 000 T;
- (0101)^n (010)^k 000 T -> (0101)^(n+1) (001)^k 010 T.

An all-010 finite suffix has a first implicit 000, so a turn always occurs. Right frame sweep transfers 0101 to 1100, 8 steps per block; right digit sweep transfers 010 to 100, 3 steps per digit. The two turn cases cost 6 and 10; the reverse sweeps transfer 100 into a 001 digit (7/9 steps), and 1100 into a 0101 frame block (8/10 steps); left-edge expansion costs 6/8. All local rules use arbitrary untouched tails. The frame grows by one every epoch and the digit language is preserved, proving unbounded live prefixes for every completion of D1. Lean source Raw30ZeroLAZeroLECounter.lean includes the two variants and the finite-digit induction (pending kernel gate).

## 09:21 UTC: all retained canonical children candidate-complete

The final three roots now have no unclassified leaves: A1=0LE has nine aligned-block invariants and two alternating-frame proofs; A1=0RE has four aligned-block invariants (including width 10) and one late query at 864; A1=1LE has 1,211,017 tree nodes, 25,307 open leaves, 22,238 ngram and 2,994 run certificates, then 49 aligned-block invariants and 26 late queries at most 2,350 steps. All 75 final tables are in zerola-onele-hard.txt. The 1LE bound is 20,000, other new children 2,000. The manifests in check_remaining_blocks.sh integrate these witnesses with the packed kernel workflow. This is candidate completeness for the entire 25^7 parent (11 retained canonical codes, 9 cycle codes, halting case); not a claim of full kernel closure.

## 09:35 UTC: kernel-accepted nonhalting source theorems

Run [46850378188](https://github.com/FlareZ123/bb6/actions/runs/46850378188) prints `BB6.Agent32Raw30ZeroLAZeroLECounter.V0.never` and `.V1.never` with axioms `[propext, Quot.sound]`, after successful compilation of the module. The overall run failed only on the following independent parent join's missing FastCut import. Both 0LD and 1LC root child gates are green and installed in zerola-accepted.tsv. Parent composition is still pending, not accepted; the first attempt failed on filename case, fixed in this revision.

## 09:41 UTC: exact parent composition accepted

Run [46852683757](https://github.com/FlareZ123/bb6/actions/runs/46852683757) successfully checked the exact first-query cut and the two installed child Covers. Its conditional theorem leaves nine canonical choices, representing 13 × 25^6 = 3,173,828,125 literal completions, 52% of the 0LA parent. This is a genuine checked residual partition, not a full closure. All nine missing child candidates are committed and their source gates have been dispatched. The two alternating-frame nonhalters, including the balanced-ternary arithmetic interpretation and exact epoch costs, are now described in [the research result](../../results/2026-12-02-raw30-alternating-frame-counter-agent32.md).
