# 1LF row 91: four resolved D1 subbranches

Frozen discovery row 91: `1RB0LC1RC0LB0RD0RE1LB---1LF1RA1LB---`. The blank machine first queries D1 at 1452. The two holes D1/F1 cannot be treated as a one-hole late halter. Split D1 into 25 choices; immediate halt is bounded, D1=0LE,1LE reach F1 at 1454 and 0RF,1RF at 1453. The other 20 survive 2,000,000 primitive steps in the partial table (not evidence of nonhalting on its own).

- D1=1LC: exact 2-step cycle returning to D with L=1(0111)^10, R=11011 at seed 1452.
- D1=0RD: seed 1940 D(10T,empty), T=00111011101110111011101110111011101110111011101110111. Arbitrary suffix X gives D(10X,empty) -> D(1001X,empty) in 10 steps.
- D1=0LD or 0LF: shared sweep recurrence. Define D_n=D(1(0111)^(n+1),11011), M_n=A(0101111(0111)^n,11011). The blank seed at 1452 is D_9. D_n -> M_n in 34+16n and M_n -> D_(n+1) in 42+16n; total 76+32n. The two variable sweeps transfer 0111 blocks left-to-right as 0011 blocks (12 steps each with right 000 guard), and back right-to-left (4 steps each with left 010111 and right 011 guards). Every finite prefix/tail kernel is proved definitionally in the Lean module. Both variants use identical sweep costs because D0 and F0 agree. Thus all four exact subbranches avoid F1 indefinitely.

The original-source Lean check is pending. Four one-hole child cylinders total 100 literal completions of row 91. After acceptance, 16 other nonhalting/late subbranches still require classification; exact four later F1 queries and the D1 halt must be retained. No parent Cover claimed.
