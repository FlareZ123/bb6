# Uniform rigidity of bounded-defect boundary excursions

**Intermediate theorem, not a closure of q0 or #429.** For the exact q0 macro trace of Q0RankBarrier, put x_0=3y and x_5=p-3y. Both are strictly positive inside the cone, sum to p, and contract exactly by 16 on their corresponding pure digit. For a connector w of length c, the coefficient pair B,C for target side t satisfies

    16^c x_t(end) = x_t(start) + B p + C,
    0 <= B < 16^c, 0 <= C <= 7cB.

The coefficients are obtained by chronological radix-16 convolution of the one-step terms 3d,3off(d) (low) or 15-3d,16cost(d)-3off(d) (high). The constant 7 is necessary for the simple uniform bound: low/five has 96/15 > 6. Switching the coordinate from the start side to the target side replaces B by B+1 and x by -x. After a subsequent pure run of length n,

    16^(c+n) z = B A + sigma x + B q + C,

where p=A+q and sigma is +/-1. If |q|<=W, 0<x<=S, 0<=C<=KB, n>=R, c+R is in the radix divisibility range of A, and W+S+K<16^R, the signed residual is a multiple of 16^(c+R) of smaller absolute magnitude. Therefore it vanishes *exactly*:

    sigma x+Bq+C=0,
    16^(c+n) z=B A,
    B>0, |q|<=S+K.

This is stronger than a congruence. In particular two such seam ranks cannot differ by 3R or more if 2(S+K)<3R. With A=a*16^k, W=12k+11, R=k-h, S=(a+1)*16^h, K=7h, the explicit sufficient scale threshold is

    k >= 2(a+1)16^h + 16h + 32.

At or beyond it, no strict q0 trace in that band contains a contiguous factor of three pure runs (each either 0 or 5, each of length at least k-h), connected by two arbitrary words each of length at most h. This includes the architecture of the known scale-117 counterexample, though the conservative bound itself is larger than 117 for a=23,h=2. The proof covers variable h as well, e.g. defects growing logarithmically slowly enough that the displayed inequality holds.

The two Lean modules BoundaryRunRigidity.lean and Q0BoundaryRigidity.lean were compiled locally in 4.36.0-rc2 against verbatim relevant declarations from Q0MacroCore.lean and Q0RankBarrier.lean (Digit, transition definitions, interior_step and Trace; no added axioms or stubs). All exported principal declarations report only propext, Classical.choice, Quot.sound. Full repository import-closure verification is separate. The main theorem is BB429Q0Macro.RankBarrier.Boundary.near_power_triple_no_go.

Next step: exploit the exact seam equations to classify all bounded-defect triple excursions below this threshold without scanning exponentially large initial ranks; investigate whether every long surviving strip must have one of these architectures. Arbitrary aperiodic crossing words remain open.
