# Raw134 E0=0RF / F0=0LF — complete discovery candidate

Exact table 1RB---1RC---0RD---1RE---0RF---0LF---, six holes, cut 6, F1 query at 7. Parent adapter compiled locally against accepted original-source artifact 15296881829. At horizon 1200: 4873 open, 41461 last-hole, 159747 cycle, 8960 splits. At 2000: 4855 open, 41462 last-hole, 159764 cycle, 8960 splits. The otherwise unresolved one-hole table 1RB0LA1RC1RD0RD---1RE0RC0RF1RA0LF1LA reaches C1 at step 1359. At horizon 2000, using 1200 for late-state entry discovery, basic descriptor bank yields 3445 FAR, 1404 late-state and six exceptions. All six admit block-RLE FAR: 

- 1RB1LB1RC0LA0RD1RD1RE---0RF1RB0LF1LA: (2,1,1,2)
- 1RB0LA1RC1LB0RD0LA1RE1RA0RF---0LF1LA: (4,2,2,1)
- 1RB0LA1RC1LB0RD1LD1RE1RA0RF---0LF1LA: (4,2,2,1)
- 1RB0LA1RC1LB0RD1RF1RE1RA0RF---0LF1LA: (4,2,2,1)
- 1RB0LA1RC1RD0RD---1RE0RD0RF1RA0LF1LA: (4,4,3,1)
- 1RB1LE1RC1RD0RD---1RE0LA0RF0LD0LF1LA: (3,4,1,4)

This is a complete discovery candidate, not an accepted theorem. Reproduce with run.py raw134rf_0lf OUT, weighted bound 3000; source gate must check zero frontier and standard axioms. No parent/global decrement.
