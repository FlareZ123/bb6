# 1LF row 91: four checked and fourteen additional inductive D1 subbranches

Frozen discovery row 91: `1RB0LC1RC0LB0RD0RE1LB---1LF1RA1LB---`. The blank machine first queries D1 at 1452. The two holes D1/F1 cannot be treated as a one-hole late halter. Split D1 into 25 choices; immediate halt is bounded, D1=0LE,1LE reach F1 at 1454 and 0RF,1RF at 1453. The other 20 survive 2,000,000 primitive steps in the partial table (not evidence of nonhalting on its own).

- D1=1LC: exact 2-step cycle returning to D with L=1(0111)^10, R=11011 at seed 1452.
- D1=0RD: seed 1940 D(10T,empty), T=00111011101110111011101110111011101110111011101110111. Arbitrary suffix X gives D(10X,empty) -> D(1001X,empty) in 10 steps.
- D1=0LD or 0LF: shared sweep recurrence. Define D_n=D(1(0111)^(n+1),11011), M_n=A(0101111(0111)^n,11011). The blank seed at 1452 is D_9. D_n -> M_n in 34+16n and M_n -> D_(n+1) in 42+16n; total 76+32n. The two variable sweeps transfer 0111 blocks left-to-right as 0011 blocks (12 steps each with right 000 guard), and back right-to-left (4 steps each with left 010111 and right 011 guards). Every finite prefix/tail kernel is proved definitionally in the Lean module. Both variants use identical sweep costs because D0 and F0 agree. Thus all four exact subbranches avoid F1 indefinitely.

The four original-source proofs passed Lean in run 47103701246 (100 literal completions).

## Fourteen additional affine-return witnesses

Write D(N,R) for D with left/current word 1(0111)^N and right word R. In each following row, the witness gives D(N,R) -> D(N+d,R) in A*(N-1)+B primitive steps for every N>=1. The source generator LF91Sweep.js aligns the N=1 and N=2 trajectories and checks the arbitrary-tail kernels, then emits original-source Lean proofs using Agent46AutoPump. The return is an inductive proof candidate, not an extrapolation from two sample clocks.

| D1 | R | d | A | B | blank seed (time,N) |
|---|---|---:|---:|---:|---|
|0LA|11011|8|176|1172|1452,10|
|0LC|11011|8|176|1180|1452,10|
|0RA|11011|8|176|1186|1452,10|
|0RE|11011|8|176|1188|1452,10|
|1LB|11011|8|176|1178|1452,10|
|1RA|11011|8|176|1182|1452,10|
|1RB|11011|8|176|1176|1452,10|
|1RC|11011|8|176|1182|1452,10|
|1RD|11011|8|176|1172|1452,10|
|0RB|11011|6|112|722|1452,10|
|0RC|1011|4|48|266|1698,12|
|1LA|11011|7|144|874|1452,10|
|1RE|1011|5|80|396|2580,15|
|0LB|11011|17|352|3972|1452,10|

All fourteen symbolic certificates generated successfully. Exact source generator df22d87029a3c0a111cdb3ed0c4b7a066cd78303; four focused original-source Lean checks dispatched at workflow/source 60cf546ff15ef771e44454e2e7666ceb37dcc34f. Acceptance pending. These would account for another 350 literal completions, leaving D1=1LD and 1LF, four later F1 queries and immediate halt. No complete parent Cover claimed.
