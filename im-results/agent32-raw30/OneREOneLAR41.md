# OneLA row 41: fixed-anchor binary counter

Literal 1RB0LD1RC---0RD1RE1LB1LF1LA1RE0RF1RA. The unique hole is B1. The seed at primitive time 28 has C with nearest-first left list 1111101110 and empty right list.

For any finite right list R, the same C left word returns with right list inc(R), the least-significant-first binary increment, in 20+4*lead(R) primitive steps. The left word is unchanged at each return. The E sweep consumes k=lead(R) ones; E0 writes the first zero as one and goes left. The A,D,F three-step eraser reduces the left run by one and prepends a zero on the right, exactly k+3 iterations. Four steps recover A with fixed left word 0101110, then five steps consume three padding zeros and restore C. The total is 1+k+1+3(k+3)+4+5=20+4k, including blank extension.

Raw30OneREOneLAR41.lean proves each scan, exact return, seed, positive clock and indefinite iteration. Local recurrence/iteration checked with Lean 4.36.0-rc2 and copied exact zipper definitions; original-source CI gate pending. This removes one manual hard literal once accepted, not a parent cover.
