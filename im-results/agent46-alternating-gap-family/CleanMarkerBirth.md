# Clean-prefix marker births and minimum-age ancestry

## Scope and notation
Canonical gap words; the root is 202. The nine alternating-gap maps and the last-write barrier are as in this directory. Let P=203V with V nonempty, and B_a=20 3^a P, a>=1. A tracked occurrence is fresh when its initial 2 is not copied. A cut-safe return stops its rewrite before the cut immediately preceding P, reaches absorbing unchanged COPY, and copies P and everything after it. This is not a physical end-of-input assumption.

## Exact clean-prefix source grammar (six standard variants)
For a fresh noninitial P in an output 20 Q P W (even) or Q P W (odd), Q in {3,4}*, the last-write barrier forces the first-copy cut after j=1,2,3 symbols of P. The source is U J P[j:] W, with
- U in A=(3 | 2 1*2 | 2 1*00)*, adding 11 for 1LA.
- Token map tau: 3 -> 11, 2 1^k2 -> 1^(k+3), 2 1^k00 -> 1^(k+1)2, 11 -> 11 (1LA only).
- w=tau(U) even, w=1 tau(U) odd. E maps 3->11, 4->12.
- j=1, 0RE/1LB: J=13, Q=Q'3, w=E(Q').
- j=1, 0RB: J=11, Q=Q'3, w=E(Q')1.
- j=2, all six: J=4 with w11=E(Q)1, or J=2 1^k3 with w1^(k+3)=E(Q)1.
- j=2, 1LA additionally: J=12, w11=E(Q)1.
- j=3, all six: J=2 1^k04, w1^(k+1)=E(Q).
- j=3, 1RA additionally: J=14, w=E(Q).

This is exhaustive: complete pre-marker decoder pairs must be 11 or 12 (pairs starting 2 emit 21 or 22). Inspection of the terminal residual and pending token gives exactly the listed exits, verified by the complete finite grammar product in clean-marker-birth.js. The 12 parity/variant products contain 2,632 tested transitions. Each 4 in Q requires one 2 1^k00 loop; Q=3* excludes them. All consumed gaps are <=4.

## Arbitrary-counter birth-age theorem
Suppose P is born on return r, and is subsequently unchanged through k odd returns, then on return r+k+1 a fresh outer B_a is produced in an even output 20 Q B_a W, Q in {3,4}*. This means P is tracked unchanged through the final return as well.

Compute D from the first-copy image with both parities, taking right quotients by the first j=1,2,3 symbols of P (and adding empty context for a distinguished initial P). This is a regular overapproximation of the contexts X before P at its birth. Normalize initial 3s using the exact leading-3 transport identity. Define V_0=norm(D), V_(i+1)=V_i union norm(image_odd_cut_safe(V_i)). Annotate the even return with copied symbols (only absorbing unchanged COPY, not the 1LB increment). Target U_j requires output 20 (3|4)* 20 3^a ending at the cut, with the first j symbols of the second marker noncopied and the rest copied, a>=1. Disjointness V_i intersect U_j proves no age k<=i. The H>=5 abstraction is sound by the high-gap decrement bound; all other operations are exact regular operations. There is no bound on a, Q or W. The fixed-19 result in clean-marker-birth.js is generalized here.

First nonempty abstract intersection by cut j (dash means none through 30):
- 0RA: —, 10, 23
- 1RA: —, 10, 0
- 0RE: —, 10, 23
- 1LB: —, 10, 23
- 0RB: —, 2, 23
- 1LA: —, 1, 12
- 1LC: —, 0, 0
- 0LC: —, 0, 1
- 0LE: —, 0, 4

Thus for 0RA, 0RE, 1LB, k>=10. For these three, at k=10 only cut j=2 is possible. The entire normalized birth-context language with ten odd cut-safe returns followed by the target even return is exactly
  20 3^3 4 3^(a+2)  or  20 3^2 21 3^(a+3), a>=1.
The code computes ten backward preimages, intersects each with the appropriate V_i, and checks both DFA differences against these two unary rays are empty (13-state DFA). The exponent parameter is fixed by the following direct affine trace. Since each starts 203, additional leading 3s at birth would make that earlier marker noninitial and forbid the later fresh P by the last-write barrier. Consequently P is born at an even output and the context is exactly the displayed form, not just its normalization.

With L=a+2 the first branch's normalized trace, including start, is:
  20 333 4 3^L
  202 33 4 3^L
  201 33 4 3^L
  200 33 4 3^L
  21 33 20 3^L
  20 3 20 3^L
  202 20 3^L
  201 20 3^L
  200 20 3^L
  21 20 2 3^(L-1)
  2 3^(L-1).
The second branch merges at step four. Leading increments 1,1,1,1,2,1,1,1,1,3 sum to 13. Final even return adds 1 and yields 20 3^14 20 3^a P W. Therefore age ten cannot yield a funded B lift (m>=99), regardless of a. This trace is algebraic on the unary runs; 36 concrete diagnostics additionally check it.

Odd-born P cannot yield the target until k>=11 in the trio. If P is even-born and a=19, retaining unnormalized leading counts and requiring Q=3^m, m>=99, the first abstract hits are k=16,16,12 for 0RA,0RE,1LB respectively. These are lower bounds, not evidence that the first hits are reachable.

## Authentic-root restrictions
For the dirty P=20333343, the descending range invariant R_d of inverse-exact-range.js (or inverse-even.js for 1LB) excludes the second minimum-age family for ALL a>=1 at depth 10. For the first family, depth 60 excludes the following a in the tested interval 1..45:
- 0RA: 1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44; surviving in interval: 45
- 0RE: 1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44; surviving in interval: 45
- 1LB: 1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44; surviving in interval: 45
These are all-time root exclusions, not finite-horizon simulations. In particular a=19 is excluded in both branches for all three variants. The known dirty halting prefix B_19 cannot be freshly born at age ten in these clean-lift circumstances on the authentic orbit. Older P, dirty Q, and other kinds of ancestry remain unresolved.

## Reproduction and limits
Run node clean-marker-birth.js and node marker-age-parametric.js from this directory. JSON receipts give finite product counts and shortest abstract witnesses. The latter are not authentic root witnesses. This is canonical-level mathematics, not a new Lean acceptance or a decision of any of the nine holdouts. Failed exploratory additive tape-invariant and bounded backward-closure searches did not establish impossibility of stronger invariants.
