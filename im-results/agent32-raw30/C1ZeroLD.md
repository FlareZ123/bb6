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
