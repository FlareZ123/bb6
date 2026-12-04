# Raw30 C1=1RE, E0=1LE — exact hard frontier

The existing first-query scanner gives 512065 nodes: 9654 open, 102232 bounded, 369703 side cycles, 9140 closed, 21336 split. Of the 9654 open leaves, 9144 are ngram and 503 symmetric candidates. The seven hard residuals are indexed in scanner order below. All contain exactly one hole. The scanner output is discovery, not a checked Cover.

| Row | Literal | Status |
|---|---|---|
| 0 | `1RB1LA1RC0RF0RD1RE1LB0LB1LE0LA---0RE` | open |
| 1 | `1RB0LA1RC1LA0RD1RE1LB1RF1LE0LB0RA---` | exact opaque-tail pump candidate |
| 2 | `1RB---1RC0LC0RD1RE1LB0RF1LE0LF0LB0RA` | open |
| 3 | `1RB1RE1RC1RA0RD1RE1LB---1LE0LF0RA1LF` | ternary return invariant under investigation |
| 4 | `1RB1RE1RC1RA0RD1RE1LB---1LE0LF0RB1LF` | ternary return invariant under investigation |
| 5 | `1RB---1RC0LB0RD1RE1LB0LD1LE0RF0RA1RD` | exact opaque-tail pump candidate |
| 6 | `1RB0LA1RC---0RD1RE1LB1RA1LE1LF1RA0LC` | exact opaque-tail pump candidate |

## Three new unbounded witnesses

Use the nearest-first zipper, left includes current cell, right excludes it. For each row the authentic blank run reaches (q,L,P T) after s steps. The identical p-step transition maps (q,L,P X) to (q,L,P W X) for arbitrary suffix X. The replay refuses any query of opaque X; therefore the step sequence is independent of its value and length. Induction gives defined runs through times s+np, avoiding the missing transition in every completion.

| Row | s | p | q | L | P | W | T |
|---|---:|---:|---|---|---|---|---|
| 1 | 813 | 510 | A | 1111011111011 | 000101 | 001001000100 | 00100100010011 |
| 5 | 1197 | 372 | B | 11111111100111100111 | empty | 100010 | 000100010100000100010 |
| 6 | 348 | 357 | A | 111111111 | 0000000 | 0000000011111 | 0000000011111 |

The exact replay and generated Lean proofs are in OneREOneLEPumps.js and Raw30OneREOneLEPumps.lean. Open-term reductions use blocks of eight transitions, following the LF124 timeout repair. Source acceptance is pending; these three witnesses do not by themselves establish the parent Cover. Existing OneREZeroLECounter has separately passed its source gate (47276840120).
