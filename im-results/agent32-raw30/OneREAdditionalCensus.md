# OneRE additional E0 children: first full candidate census

The first E0 query is at ordinary step 6 in C1=1RE. There are 24 exact choices, with current TNF cutoff 5. Ten are immediate side cycles (0LC,0RA,0RB,0RC,0RD,0RE,1RA,1RB,1RC,1RE). Fourteen nontrivial branches, including the four F introductions. Five children (0LE,1LC,1LE,0LD,0LB) have source-accepted Covers, all consumed in the exact parent composition 47467425451; nine E0 codes remain. See [C1OneRE.md](C1OneRE.md). The eleven new branches were scanned locally with 500 ordinary moves, then asymmetric NGram lengths 1..8 (cap10000) and symmetric run/block candidates (cap3000) as in run_fast.cpp. Remaining exact tables were scanned to 200000 moves. These are discovery counts, NOT a kernel-accepted cut.

| E0 | cut nodes | open | NGram | run/block | hard | late first-hole | late side-cycle | still open |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0LA | 602041 | 23437 | 20694 | 2686 | 57 | 29 | 6 | 22 |
| 0LB | 495073 | 24821 | 23641 | 1157 | 23 | 11 | 3 | 9 |
| 0LD | 566809 | 22374 | 20522 | 1811 | 41 | 27 | 9 | 5 |
| 1LA | 1066513 | 36295 | 32121 | 4070 | 104 | 46 | 13 | 45 |
| 1LB | 624625 | 29649 | 27513 | 2075 | 61 | 26 | 14 | 21 |
| 1LD | 890521 | 39996 | 36765 | 3158 | 73 | 42 | 11 | 20 |
| 1RD | 725209 | 35387 | 32868 | 2426 | 93 | 12 | 17 | 64 |
| 0LF | 770881 | 40197 | 38111 | 2041 | 45 | 24 | 6 | 15 |
| 0RF | 467641 | 21958 | 21220 | 673 | 65 | 31 | 16 | 18 |
| 1LF | 1248241 | 64188 | 60723 | 3332 | 133 | 43 | 21 | 69 |
| 1RF | 646417 | 32649 | 31291 | 1292 | 66 | 25 | 7 | 34 |
| total | 8103971 | 370951 | 345469 | 24721 | 761 | 316 | 123 | 322 |

The local optimized scanner uses exact canonical semi-infinite binary word IDs, not probabilistic hashes. OneRECensus.py is a reproduction driver based on the repository's existing production side scanner and the same combined saturation search; outputs candidate lists and exact late witnesses. The local run used separate optimized C++ implementations of the same operations. The driver has not been run end-to-end; use the actual generated lists, not the numerical counts as proof premises. No proof mass follows from a discovery count. The 0LD branch has five hard survivors, all source-accepted unbounded theorems (R0/R2 newly accepted in runs 47312066837 and 47313126153). Six late multi-hole rows have complete candidate splits; corrected child assembly prepared. See OneREZeroLD.md. 0LD and 0LB are now completely source-accepted. 0RF,1LB and 0LF have all residual candidate witnesses and are undergoing exact source gates. Six further branches require their exact hard lists and proof closure; the 500-step count is not a proof. Do not rediscover the 500-step frontier without using the exact saved root and these parameters.

OneREZeroLDR3 passed source-connected Lean gate [47305115838](https://github.com/FlareZ123/bb6/actions/runs/47305115838) at 903017dcdc2eea03ff28d1f39c44412d2a03330c.
