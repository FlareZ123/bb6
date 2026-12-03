# Third affine coordinate excludes all two-positive primitive valuation words

**Theorem (3 December 2026; paper proof plus the exact finite certificate).** An infinite successful reset trajectory of #746 cannot have an eventually periodic full token itinerary whose primitive valuation word contains at most two positive entries. The positive valuations and all intervening zero-run lengths are unrestricted, as is the repetition factor between the valuation word and full-token word. The one-positive case is [GroupedPositiveGaps.md](GroupedPositiveGaps.md); the b>=2 two-positive case is [TwoPositiveDouble.md](TwoPositiveDouble.md). The new argument closes the entire remaining b=1 family, including arbitrarily imbalanced zero runs. It is not a blank-root decision or Cover: itineraries with three or more positive phases and aperiodic itineraries remain open.

The key is an **absolute** third-coordinate congruence at a single primitive period, rather than the relative gamma-difference congruence used for b>=2. It forces a large divisor into two explicit, nonzero, much smaller beta phase expressions. Combined with the previous beta cancellation bound, this gives a uniform effective cutoff. The existing [length-free order-gcd exhaustion](TwoPositiveNearBalancedZeros.md) eliminates all totals below that cutoff; no larger census is needed.

## 1. Exact grouped three-coordinate composition

Use [PeriodicRigidity.md](PeriodicRigidity.md) and [PeriodicBetaSearch.md](PeriodicBetaSearch.md). Rotate a hypothetical primitive word to (0^m,u,0^n,v) with 0<u<=v, b=1. Put s=u+v, Z=m+n, lambda=log2(3/2), D=delta_u+delta_v, H=2^D-1. Let

    C1=2^(m+1)-1, C2=2^(n+1)-1,
    P1=2^(u+m+1), P2=2^(v+n+1),
    R1=3^u, R2=3^v,
    P=P1 P2, R=R1 R2, F=P-R, V=|F|,
    M=max(P,R), eta=V/M.

F is nonzero and coprime to 6. The grouped transitions, starting at level k and then k+delta_u, follow from the exact reset recurrence

    2^(a+1) X' = 3^a (X+16*2^k+2*k+5).

A block of m zero tokens has no level increase; composing its affine map and the following positive token gives

    P1 X1 = R1 (X0+C1(16*2^k+2*k+5)),
    P2 X0' = R2 (X1+C2(16*2^(k+delta_u)+2*(k+delta_u)+5)).

At each phase write X=alpha_i 2^k+2y_i k+gamma_i, with normalized slope alpha_i/16=n_i/q, and beta half-coordinate y_i=p_i/r. All coefficients are the exact affine particular solution supplied by integer periodic rigidity. The common q,r are reduced, odd and coprime to 3. Let Lc=lcm(q,r). Since X is integral at a phase boundary, gamma_i has denominator dividing Lc. The second-coordinate equations are

    P1 y1 = R1 (y0+C1),
    P2 y0 = R2 (y1+C2),
    F y0 = U = R2(R1 C1+P1 C2).

Composing the two original grouped equations, the constant term (other than the affine state's gamma) is 5U+2 delta_u R2 P1 C2. Comparing constant coefficients at the phase-0 return gives

    F gamma0 = 5U+2 delta_u R2 P1 C2 - 2 P D y0.

Substitute the beta cycle equation P2 y0=R2(y1+C2), and U=F y0. The exact cancellation is

    F (gamma0-5 y0) = -2 P1 R2 (D y1+delta_v C2).          (A)

Cyclically exchanging the groups gives the corresponding equation

    F (gamma1-5 y1) = -2 P2 R1 (D y0+delta_u C1).          (B)

These identities retain the actual level increments. Ignoring the affine constant term loses this constraint.

## 2. Absolute gamma divisibility

Multiplying (A) and (B) by Lc gives integral expressions. Since F is coprime to 2 and 3, we obtain

    V | (Lc/r)(D p1+delta_v C2 r),
    V | (Lc/r)(D p0+delta_u C1 r).

The known first-difference identity is

    q/gcd(q,H)=r/gcd(r,D)=e.

Write q=e q0, r=e r0, with q0|H and r0|D. Then Lc/r=q0/gcd(q0,r0) divides H. It follows that

    V/gcd(V,H) | D p1+delta_v C2 r,
    V/gcd(V,H) | D p0+delta_u C1 r.                       (C)

Both right sides are nonzero. If F>0 both y_i are positive. If F<0, the explicit beta cycle formulas give y0<-C1 and y1<-C2: their numerator magnitudes exceed R C_i, and V=R-P<R. As delta_i<=D, the expressions in (C) are strictly negative in that case. No sign hypothesis on P-R is needed.

The two divisibility tests (C) are new necessary conditions for an arbitrary two-positive b=1 period, beyond both slope/second-coordinate caps. They follow from absolute gamma integrality, not from heuristic proximity or the repeated-word gamma difference.

## 3. Uniform effective exclusion of every imbalance

The exact beta formulas give the same bounds as [TwoPositiveNearBalancedZeros.md](TwoPositiveNearBalancedZeros.md):

    |y0| < (2^(m+1)+2^(lambda v))/eta,
    |y1| < (2^(n+1)+2^(lambda u))/eta.

Apply (C) to the second positive phase, noting V/gcd(V,H)>=V/H and r|D H:

    M eta/H <= |D p1+delta_v C2 r|
             <= D r (|y1|+C2)
             < D r (2^(n+2)+2^(lambda u))/eta.

With D<=s and H<4*2^(lambda s), this yields

    M eta^2 < 80 s^2 2^(2 lambda s+max(n,lambda u)).

The other cyclic phase gives the same inequality with (m,v). Define x=u/s, y=m/s, z=n/s, t=y+z and

    B=max(1-lambda,1-2lambda+t).

Since M>=2^(s max(1+lambda,1+t)), both inequalities are

    eta^2 < 80 s^2 2^(s(max(z,lambda x)-B)),
    eta^2 < 80 s^2 2^(s(max(y,lambda(1-x))-B)).           (D)

Now use the exact bound lambda<0.585, 0<x<=0.5. If z<=B-0.01, the first inequality has exponent at most -s/100, because lambda x<=0.2925 and B>=0.415. Otherwise z>B-0.01, so

    y=t-z < t-B+0.01 <= 2lambda-1+0.01 < 0.18.

If x>=0.32 then lambda(1-x)<=0.585*0.68=0.3978<B-0.01, and the second inequality in (D) has exponent at most -s/100.

If x<0.32 instead, the previous beta gcd cancellation bound (equation (2) of [TwoPositiveNearBalancedZeros.md](TwoPositiveNearBalancedZeros.md)) applies without its later balance assumption:

    eta < 32 s 2^(s max(E1,E2)),
    E1=(1+lambda)x+y-W, E2=x+t-W,
    W=max(1,1-lambda+t).

Here E1<1.585*0.32+0.18-1=-0.3128 and E2<=x+lambda-1<-0.095. This covers the only remaining case.

Consequently, in every possible parameter region, either eta^2<80s^2 2^(-s/100), or eta<32s 2^(-0.095s). Both imply the stronger convenient uniform estimate

    eta < 32 s 2^(-s/200)                                (E)

and in particular eta<32s 2^(-s/250), without **any** condition on |m-n|.

The existing effective cutoff argument (Matveev for rational powers 2,3; exact continued-fraction approximant; exact nearest-power comparisons) in [TwoPositiveNearBalancedZeros.md](TwoPositiveNearBalancedZeros.md) takes the weaker bound eta<32s 2^(-s/250) to s<8514. Its exact finite exclusion covers arbitrary zero runs, not merely balanced ones: all 17,023 (s,D) aggregates, 22 order-gcd survivors, 1770 Z checks and 18 final beta denominators, with zero possible words. Reuse that certificate unchanged. This excludes every remaining b=1 two-positive family.

## 4. General grouped constant-coordinate identity

The algebra is not confined to two groups. For t positive groups with preceding zero runs, let P_i,R_i,C_i and delta_i have the same meaning, use zero-based indices, and set

    w_i=(product_{j<i} P_j)(product_{j>=i} R_j),
    T_i=w_i y_i (0<=i<t), T_t=P y0,
    Delta_i=sum_{j<i} delta_j.

The beta equations give T_(i+1)-T_i=w_i C_i. Thus summation by parts in the exact constant coefficient (W=5U+2 sum Delta_i w_i C_i) gives

    (P-R)(gamma0-5y0)
       = -2 sum_{i=1}^t delta_(i-1) T_i.                 (F)

In particular, for every cyclic phase and every primitive full period, V=|P-R| divides (Lc/r) times sum_{i=1}^t delta_(i-1) w_i p_i (with w_t=P,p_t=p0), so V/gcd(V,H) divides the same integer sum. Powers of 2 and 3 common to that sum may be canceled. With t=2 it simplifies to (A)-(C); for larger t the task is to exploit additional cancellation or choose cyclic phases to keep the residual small. For repeated primitive valuation words one should also use the sharper relative gamma constraints in [RepeatedGammaDenominator.md](RepeatedGammaDenominator.md).

## Scope and evidence

All reductions above are exact paper mathematics over the existing reset/source arithmetic. The finite tail is a previously executed exact BigInt certificate; the new absolute gamma algebra is not yet a Lean-checked theorem. No authentic blank-root itinerary is asserted to be periodic, nor is the fatal-index cutoff advanced. This proves an all-parameter obstruction for the complete two-positive primitive valuation class and identifies a third-coordinate tool for larger sparse families. The next frontier is t>=3 or nonperiodic root-specific reachability.
