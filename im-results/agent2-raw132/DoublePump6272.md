# 6272: affine double pump, exact unbounded certificate

Literal: `1RB1RE_1RC1LB_0RD0LF_0RE1LE_1LC1RA_---0LB` (D1=1LE, F0 hole).

**Paper-level nonhalting proof, independently executable symbolic certificate. Not yet Lean/source-accepted.**

Let C(a,b) have state A, left ray (nearest first, excluding current)
`100 1^5 0 1^a 00 1^b 0 1111`, and right ray (including current) `000111`, with blank outside these rays. For every even a>=8 and every b>=8,
```
C(a,b) --(8a+246 steps, head displacement +10)--> C(a+6,b+4).
```
The finite exact blank-root entry is C(38,42) at step 22391 and absolute head 63 (93 ones). Thus every n>=0 reaches C(38+6n,42+4n) at step
`22391 + 550n + 24n(n-1)` and head `63+10n`. The time diverges and F0 is never queried. All fillings of F0 have the same infinite orbit.

## Proof of the return

Write S(k) for B1 repeated k times, and P(k) for (A1 E1) repeated k times. By the literal table, B1 writes 1 and moves left preserving B; A1 and E1 write 1 and move right, alternating A and E. Therefore each sweep is exact on a sufficiently long all-one ray. Write p=(a-2)/2, U=`B0 C1 F1 B0 C0 D0 E1`, V=`A0 B0 C0 D0 E0 C0 D1 E0 C0 D1 E0 C1 F1`.

The following are exact compressed query words. Each row begins where the preceding row ended, with the original C(a,b) as input. All labels denote state and read symbol, not instructions selected by an external controller.

| Phase | Query word | Duration | End head relative to start |
|---|---|---:|---:|
|1| A0 B0 C0 D1 E0 C1 F1 B1 B0 C1 F1 B0 C0 D0 E0 C0 D1 E0 C0 D1 E0 C1 F1 S(4) B0 C1 F1 S(a) U | a+37 | -a-7 |
|2| P(p) A0 B0 C1 F1 S(a) U | 2a+9 | -a-6 |
|3| same as 2 | 2a+9 | -a-5 |
|4| same as 2 | 2a+9 | -a-4 |
|5| P(p) A0 B0 C0 D0 E1 | a+3 | -1 |
|6| P(1) A0 S(5) U | 15 | 0 |
|7| P(3) V S(7) U | 33 | 1 |
|8| P(2) A1 E0 C1 F1 S(4) U | 19 | 2 |
|9| P(1) A0 B0 C1 F1 S(4) U | 17 | 3 |
|10| P(1) A0 B0 C0 D1 E0 C1 F1 S(3) U | 19 | 4 |
|11| A1 E0 C1 F1 B0 C0 D0 E1 | 8 | 6 |
|12| A0 S(3) U | 11 | 7 |
|13| P(2) V S(5) U | 29 | 8 |
|14| P(1) A1 E0 C1 F1 S(2) U | 15 | 9 |
|15| A0 B0 C1 F1 S(2) U | 13 | 10 |

For an unbounded algebraic check of the table, substitute a=8+2u, b=8+v, u,v>=0. Encode every finite run length as an integer coefficient vector (c,d,e) denoting c+du+ev. Keep the current bit separate, and canonicalize each nearest-first ray by merging equal adjacent runs and omitting terminal zero runs. The checker `check_double_pump.cjs` verifies every ordinary query by comparing its state/bit to the actual zipper and updating one cell. A pop of a run of length N either removes it when N-1 is the zero vector, or subtracts one when N-1 has positive constant and nonnegative other coefficients. An empty ray reads zero. These conditions imply the claimed operation for every u,v>=0, not just sampled u,v. For a sweep of k ones (2k for P), put the current one back on the forward ray, subtract the sweep length from the leading all-one run with the same zero-or-positive test, pop the new current bit, and prepend exactly the swept number of ones on the opposite ray. The literal self-loop/alternating-loop identities above justify this compressed step by induction. All arithmetic on coefficients is exact small-integer arithmetic.

The script checks 218 ordinary/compressed operations, using only these rules. It finishes in A0 with the left ray equal coefficient-by-coefficient to C(a+6,b+4), right ray unchanged, head displacement (10,0,0) and time (310,16,0)=8a+246. The parameter updates preserve the domain. The finite entry is checked by a separate primitive sparse-tape interpreter, which compares the complete set of nonblank positions. Running `node check_double_pump.cjs` reproduces both checks. No bound on a,b or the number of returns is used in the proof. The checker is not a trusted Lean theorem; porting the compressed sweep identities and the entry into the established source Cover path remains necessary.

## Integration

This completes the five remaining paper-level mathematical residuals identified in Agent 2's 2026-12-03 continuation: 923, 1106, 2485, 2552 (D1=0LE), and 6272 (D1=1LE). Earlier papers cover 2551 and 7170. Other established modules, packed root joins, and Lean acceptance must be handled independently. Do not equate paper closure of these literals with a certified parent Cover or with global BB(6) resolution.
