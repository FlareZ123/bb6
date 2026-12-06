# OneLA row 33: late first query, not a nonhalter

Literal 1RB1LC1RC1RF0RD1RE1LB1RD1LA1LE---0RB, unique missing F0. Exact simulator first queries F0 at primitive time 1767826. Lean 4.36.0-rc2 with copied exact zipper definitions verifies the compressed run, including firstHole.

Nearest-first E-section has empty right list and left word 01110 1^n (01)^m 1. Seed at time 26 is (n,m)=(1,2). For m>=1 the first bounce transforms (1,m) to (6,m) in 23 steps. For n>=2,m>=2, the next bounce is (n,m)->(n+7,m-1), in 2n+27 steps. For n>=2,m=1 a final sweep reaches E with empty left and unary right length n+8 in n+14 steps. Thus a phase starting at (1,m) has end right length 7m+7. If odd, the B/F sweep returns to (1,(7m+6)/2) in 7m+15 steps; if even it reaches F0 in 7m+10 steps.

| m | Section time | Unary-right length | Unary-right time |
|---:|---:|---:|---:|
| 2 | 26 | 21 | 115 |
| 10 | 144 | 77 | 1105 |
| 38 | 1190 | 273 | 12259 |
| 136 | 12540 | 959 | 145423 |
| 479 | 146390 | 3360 | 1764463 |

Final even sweep cost 3363; query at 1767826. The proof uses inductive sweeps and exact recurrence, not a 1.7M-step kernel reduction. The original source wrapper establishes that all halting completions halt at that exact time (moving completions are total); terminal delay <=5, hence WeightedBound 24000000 and Cover. This wrapper awaits original-source CI.
