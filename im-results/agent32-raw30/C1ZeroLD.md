# Raw30 / C1=0LD branch (not 0LB/B1=0LD)

The exact first-query join is checked in run 46413993396. D1 is first queried at step 6. Eleven immediate side-cycle choices close; nine canonical children remain, with E choices weighted twice. The join accepts child Covers at bound 20000. Two complete child Covers (0LB and 1LB) are accepted in zeroLD-accepted.tsv, runs 46411714111 and 46411720966, at bound 2000. This is a conditional reduction, not a global roster decrement.

## New exact nonhalting theorem

Table 1RB1RE1RC1LE0RD0LD1LB1RD1LC1RF---0RA has F0 undefined. Raw30ZeroLDOneRDGrowth.lean proves universal nonhalting for every compatible completion; source 5f593e1a055e2a3547489235bb184516fd242793, run 46413615408, theorem BB6.Agent32Raw30ZeroLDOneRDGrowth.never, axioms propext and Quot.sound. Entry at step 52. Exact recurrence (u,v) -> (v+1,u) with positive cost (8*(2v+1)+22)*(3u)+(8*(2v+1)+22+3*(2u+1)+18). A second hard 1RD leaf has a candidate width-12 complement-run certificate (2781 rows rather than prior 8902); new full run 46416119349.

## Remaining child progress at 12:15 UTC

- 0LA: full gate 46411706927.
- 1LA: exact late split of the two-hole table, 397217 nodes, 5997 open, 5033 ngram, 941 run, nine block and fourteen late closes; bound 20000; run 46414415053.
- 0LE: 529225 nodes, 7327 open, 6826 ngram, 493 run, six block and two late; run 46416387799.
- 0RE: 265969 nodes, 5005 ngram, 244 run, eight block and two late; run 46413009355.
- 1RE: 394273 nodes, 8658 open, 8135 ngram, 511 run; 12 hard leaves below, eleven classified at discovery level. No accepted Cover yet.
- 1LE: unscanned as of this checkpoint.

### 1RE hard leaves (candidate evidence only)

```
1RB1LF1RC0RB0RD0LD1LB1RE0LA---1LA0LC late555
1RB0LB1RC0LC0RD0LD1LB1RE1LA1RF1RB--- 3 2 4
1RB0LE1RC0RF0RD0LD1LB1RE1LA0LC0RA--- UNRESOLVED
1RB0LF1RC---0RD0LD1LB1RE1LA1RB0LA0RC 4 3 4
1RB---1RC0LF0RD0LD1LB1RE1RD0RA0RA0LB 4 3 4
1RB0LB1RC1LF0RD0LD1LB1RE1RD---0RF1RA 2 3 3
1RB---1RC0RB0RD0LD1LB1RE0LE1LF1LA1LD late973
1RB1RA1RC0LC0RD0LD1LB1RE0RF---1LD0RA 3 0:4:2:4 0:3:2:4
1RB1RC1RC0LC0RD0LD1LB1RE0RF---1LD1RA late952
1RB0LC1RC---0RD0LD1LB1RE0RF0RE1LF0LA late612
1RB---1RC0LC0RD0LD1LB1RE1LF1RA---0LB 3 2 4
1RB0RC1RC0RA0RD0LD1LB1RE1LF---1LA0LF late6003
```

The unresolved F1-hole machine has observed seed F0 configuration left 001, right 10001 at t=20; later right 1(0001)^k for k=4 at t=121, 9 at t=596, 173 at t=251371. No hole query in 20M simulated steps. This is not a proof. Symmetric aligned ngrams through width 9 and equal/complement run-block variants through width 8 did not resolve it; broad asymmetric search timed out. Prefer deriving its exact macro dynamics to repeating that search.

## 1LE discovery completed at 12:19 UTC

Counts: 958561 nodes (15913 open, 196543 last-hole, 685785 cycles, 20380 state closures, 39940 splits), 14605 ngram, 1274 run, 34 hard. 33/34 now have discovery-level candidates: nine late single-hole halts, 24 aligned certificates. The sole remaining hard table is `1RB---1RC0LC0RD0LD1LB1LE1RF0LB0RA1RF`. Its A1 query was not reached in 10M raw steps. Tape is a variable-gap sweep pattern, with right runs of zeros separated by 1, left runs of ones separated by 0. This is not a proof.

```
1RB1LD1RC1LA0RD0LD1LB1LE1RF0RA---0RE late5039
1RB---1RC0LC0RD0LD1LB1LE1RF0LB0RA1RF UNRESOLVED
1RB0LE1RC0LF0RD0LD1LB1LE0RA0LB1LC--- late561
1RB1LE1RC0RF0RD0LD1LB1LE1LA0LC---0RB 3 4 4
1RB1RE1RC0LF0RD0LD1LB1LE1RA0LC---0RA 5 4 4
1RB1RE1RC1LF0RD0LD1LB1LE1RA0LC---0RA late919
1RB1RB1RC0RF0RD0LD1LB1LE1RA1LD---0RC late852
1RB1LB1RC0LF0RD0LD1LB1LE1RF1LD---0RA late1568
1RB0LC1RC0LF0RD0LD1LB1LE1RF1LD---0RA late1654
1RB0LE1RC1LA0RD0LD1LB1LE1RF1LD---0RB 8 0:4:2:1 0:4:2:1
1RB1LF1RC1RA0RD0LD1LB1LE0RA0LE1LE--- 2 1 1
1RB---1RC1LF0RD0LD1LB1LE0RA0LE1RA1RF 3 1 1
1RB---1RC1RF0RD0LD1LB1LE0RA0LE1RA--- 3 1 1
1RB---1RC1RF0RD0LD1LB1LE0RA0LE1LB1RA 3 1 1
1RB---1RC1RF0RD0LD1LB1LE0RA0LE1LD1RA 3 1 1
1RB---1RC1RF0RD0LD1LB1LE0RA0LE1RD1RA 4 1 1
1RB---1RC1RF0RD0LD1LB1LE0RA0LE1RD1RB 3 1 1
1RB---1RC1RF0RD0LD1LB1LE0RB0LE1RA--- 3 2 1
1RB---1RC1RF0RD0LD1LB1LE0RB0LE1LB1RA 3 2 1
1RB---1RC1RF0RD0LD1LB1LE0RB0LE1LD1RA 3 2 1
1RB---1RC1RF0RD0LD1LB1LE0RB0LE1RD1RA 4 1 1
1RB---1RC0RF0RD0LD1LB1LE1RB0LE1RD1RA late613
1RB---1RC1RF0RD0LD1LB1LE0LF0LE1RA0RA 3 2 2
1RB---1RC1LF0RD0LD1LB1LE0RF0LE1RA1RF 3 1 1
1RB---1RC1RF0RD0LD1LB1LE0RF0LE1RA--- 3 1 1
1RB0RB1RC---0RD0LD1LB1LE1LF0LE1RA1RF 2 1:4:2:1 1:4:2:1
1RB---1RC0LD0RD0LD1LB1LE1RF0LE1LB0RA 4 3 4
1RB---1RC0LD0RD0LD1LB1LE1RF0LE1LC0RA 4 3 4
1RB0RD1RC1RB0RD0LD1LB1LE1LA0LF---0LA late15111
1RB1RE1RC1RA0RD0LD1LB1LE0RA0LF---1LA late1007
1RB---1RC1RA0RD0LD1LB1LE1LE0LF0RA0LF 2 1 1
1RB---1RC1RA0RD0LD1LB1LE1LF0LF0RA0LF 2 1 1
1RB---1RC1RE0RD0LD1LB1LE1RA0LF0RA0LF 3 1 1
1RB---1RC1RE0RD0LD1LB1LE1RA0LF0RE0LF 3 1 1
```

0LA full gate 46411706927 succeeded at 12:17, artifact 15378240558, digest f0c56c55cb673348a3cb523fc092cf536a48b28e25ecf260565edc4e7ccd33d6. Three children now accepted at bound 2000. New parent composition dispatched from 75d1baca40012eadf427c42def88294b2cce3a12.

## 12:29 UTC update

The 1LE holdout is now candidate-classified: width 3, asymmetric equal-run blocks L=0:6:3:3, R=0:8:2:3, 2250 joint states. Thus all 34 hard leaves have candidates (25 block + 9 late). Integrated manifest and child scanner at a81dc7afcdb6aa0e0e2bfd7907088cb84415e91d, gate 46418342517, bound 20000. The earlier UNRESOLVED marker in the 1LE list is superseded by this candidate. All nine nontrivial 0LD children have been scanned, eight discovery-complete, only 1RE has one remaining hard table.

Three accepted children compose at bound 20000 in run 46417629318 (source 75d1baca40012eadf427c42def88294b2cce3a12), six canonical children remain, literal residual mass 10*25^6 = 2,441,406,250 (40% of 0LD). Neither the remaining candidates nor the conditional composition remove Raw30 from the top-level roster.

1RD width-12 full run 46416119349 was killed by runner shutdown during the 2781-row block proof, not a reported theorem error. New emitter splits large rowsCheck reductions into 16-row ranges, final proof combines checked chunks with List.all_append; source 4817898bfaa278d21053d7c30d7da9cb47cc1e07, run 46417942256. This is an experimental proof-engineering change, not yet validated at this update.

For final 1RE table 1RB0LE1RC0RF0RD0LD1LB1RE1LA0LC0RA---, F0-return traces show left outward tape typically 01^a(001^b)*, with a mostly 1..4 and tail b mostly 2 or 4. Right outward tape is isolated ones separated by 1..3 zeros. Naive product of these regular constraints is NOT inductive: e.g. L=0100110011111111100111111, R=000101000101 gives adjacent right ones after 22 steps. Joint phase/gap constraints are required. Search with wider asymmetric aligned run blocks and new variable-length (ones-run,zeros-run) token compression did not find a certificate within bounded trials. Do not treat this observation as a proof.
