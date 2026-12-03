# Equal zero runs in a two-positive-phase valuation word are impossible

**Theorem (paper + exact integer census, 3 December 2026).** There is no infinite successful periodic full-token itinerary of #746 whose primitive valuation word is cyclically (0^w,u,0^w,v), with w>=0 and u,v>0. All three parameters are unrestricted, including the length of the zero runs. If u=v the primitive word has one positive phase, already excluded in [GroupedPositiveGaps.md](GroupedPositiveGaps.md); if u!=v we may assume u<v by rotation. The nontrivial repetition factors b>=2 are excluded in [TwoPositiveRepeat.md](TwoPositiveRepeat.md) and [TwoPositiveDouble.md](TwoPositiveDouble.md), so it suffices to treat b=1.

The stronger [absolute third-coordinate theorem](TwoPositiveAbsoluteGamma.md) now excludes unequal intervening zero runs as well. This result, like the two repetition exclusions, is paper mathematics plus exact integer calculations, not a Lean theorem, blank-root verdict, or Cover.

## 1. Uniform beta cancellation bound

Let s=u+v, L0=2w+2, P=2^(s+L0), R=3^s, V=|P-R|, M=max(P,R), eta=V/M. Let D be the period level increment, H=2^D-1, q the slope denominator, r the beta/2 denominator. The prior exact periodic-rigidity conditions give

    q | (P 2^D-R), q | H^2, r | D H,
    0<D<=s,  lambda s<D<lambda s+2, lambda=log2(3/2).

The last strict upper bound counts just the two positive increments; zeros contribute zero. Put C=2^(w+1)-1, P1=2^(u+w+1), P2=2^(v+w+1).
The cyclic beta numerator at the first phase is 3^v C(3^u+P1), so

    r=V/g, g=gcd(V,C(3^u+P1)).

Cyclic rotation gives the same reduced denominator and hence the same cancellation factor, with u replaced by v. Consequently

    g/gcd(g,C) | 3^u+P1,
    g/gcd(g,C) | 3^v+P2.

In the unit group modulo g/gcd(g,C), x=3/2 satisfies x^u=x^v=-2^(w+1). Thus x^(v-u)=1 and this divisor divides the nonzero integer 3^(v-u)-2^(v-u). We have

    g < 2^(w+1) 3^(v-u),
    g < 8 max(3^u 2^w, 2^(u+2w)).

Split at u=s/3. If u<=s/3, the second inequality bounds both terms with u replaced by s/3. Otherwise v-u=s-2u<s/3 and the first inequality suffices. Uniformly,

    g < 8 max(3^(s/3) 2^w, 2^(s/3+2w)).                 (1)

This uses the exact equal zero-run cancellation, not a bound on either zero run.

## 2. A positive exponential margin independent of w

Multiply the two terms in (1) by 2^(lambda s)=(3/2)^s.
For the second,

    2^(lambda s+s/3+2w)=P 2^((lambda-2/3)s-2)
                        < M 2^(-s/15-2),

since 3^5<2^8 implies lambda<3/5. For the first, P<=M implies 2^w<=sqrt(M)/2^(s/2+1). Divide by M and use sqrt(M)>=3^(s/2):

    3^(s/3) 2^w 2^(lambda s)/M
        <= 3^(5s/6)/2^(3s/2+1)
        < 2^(-s/6-1),

again using log2 3<8/5. In particular g*2^(lambda s)<8 M*2^(-s/15).
Since r|D H and D<=s, H<2^D<2^(lambda s+2), we obtain

    M eta = g r < 32 s M 2^(-s/15),
    2^(s/15) eta < 32 s.                               (2)

The uniform exponential margin is what makes the finite calculation effective even with arbitrarily long zero runs.

## 3. Effective cutoff on s

At the start of either zero run, the integer slope deficit q-n is positive and less than q/2. Under each zero reset it halves and remains a positive even integer. Thus 2^(w+1) divides the starting deficit, implying q>2^(w+2). As q|H^2, q<2^(2D), so w<=2D-3 and L0<4s. The exponents in P/R are therefore at most 5s.

Use exactly the two-logarithm bound and certified approximant in [TwoPositiveDouble.md](TwoPositiveDouble.md). Matveev gives eta>exp(-10^9(1+ln(5s))). Taking logs of (2) forces s<10^16: ln2/15>0.04, and at s=10^16 the linear lower bound exceeds ln32+ln s+10^9(1+ln(5s)); the right side divided by s decreases thereafter. The certified rational approximant for log2 3 (denominator q0=130441933147714940>10^16) then gives eta>2^-59 for every such s.

By (2), 2^(s/15)<2^64 s, hence

    2^s < 2^960 s^15.

At s=1200 the reverse inequality holds, and 2*1200^15>1201^15 propagates the reverse for every greater s by monotonicity of the ratio (1+1/s)^15. Thus **s<1200**. Both last integer comparisons are asserted by the companion script. No enumeration at the logarithmic-form bound is needed.

## 4. Exact exhaustion

For s=3,...,1199, D is one of the two integers starting at floor(log2(3^s))-s+1, also D<=s. For each, check w=0,...,2D-3. Form

    Q=2^(s+2w+2+D)-3^s,
    cap=gcd(Q,(2^D-1)^2).

Three exact lower bounds on q are necessary:

* q^2 > 2^(s+D), by the grouped gap product with b=1,t=2.
* q > 2^(w+2), as above.
* q > 3^ceil(s/2), because a cyclic successor slope numerator is a positive multiple of 3^max(u,v) and less than q.

Since q|cap, any possible period requires cap to satisfy all three strict inequalities. The exact BigInt script [two_positive_equal_zeros.mjs](two_positive_equal_zeros.mjs) checks **1,683,286** aggregates and none satisfy the three inequalities. No enumeration of u,v, increments or starting levels is needed. Expected output is [two_positive_equal_zeros.json](two_positive_equal_zeros.json).

Together with the previous b>=2 exclusions, this closes every equal-zero-run two-positive primitive valuation family. The analytic estimate and rational reductions remain written proofs; the integer census is not kernel-checked. The new absolute gamma theorem handles arbitrary unequal zero runs separately. No claim is made about aperiodic trajectories or the actual blank-root orbit.
