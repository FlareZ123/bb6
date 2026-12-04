# Symbolic tail-pop family

An exact finite-parameter theorem for the H041 terminal-event map, based on the verified prefix rewrites and the same coefficientwise guard checking as Cycle15.md. No sampling of the independent large gaps is used.

For each r in {7,8,9,10,14,20}, fix b in 0..16. Start in V_r(a)=B A^a0 ... B A^a(r-1) 3 with a(r-1)=b, a0>=10^6*4^(r-1), ai>=32*4^(r-1-i)+100 for 1<=i<r-1. The next b+3 terminal events consist of b+1 odd-three, one stop-three, and one odd-two; their successor is odd-three. All old gaps a1,...,a(r-2) survive as an exact trailing block:
```
a_i' = a_i - (4b+6)*4^(r-2-i).
```
The old last gap is removed. The new leading block is a finite list of explicit affine polynomials in a0 (returned by the checker); it is not asserted to satisfy the original cycle bounds.

For example r=7,b=0 gives new prefix [49144,a0-6142] followed by the five surviving nonleading gaps; r=7,b=13 gives new prefix [3*a0+95555860] followed by the survivors. The tail decrement is an exact uniform rate, independent of those gap magnitudes.

Run tailpop.py to certify each fixed dimension and every small b using independent nonnegative symbolic variables, with uncertain comparisons rejected. All 102 cases across the six dimensions succeeded locally. This is complementary to the 15-cycle countdown, not a universal-in-r proof. The 15-cycle with the smaller last-gap lower bound 17 also passed at r=9; a general threshold reduction needs its own certificates. The main obstacle remains the interaction of more than one deficient gap and the return to a separated cycle after an internal collision.

See [CollisionShield.md](CollisionShield.md) for a dimension-independent mathematical local shield, which explains why separated trailing gaps survive many leading collisions.
