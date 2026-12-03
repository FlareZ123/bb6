# Effective near-balanced zero-run exclusion and order-gcd sieve for #746

**Result (3 December 2026; paper theorem and exact BigInt exhaustion).** No infinite successful full-token periodic reset trajectory of #746 has a primitive valuation word cyclically `(0^m,u,0^n,v)`, with two positive entries, if either

* the total positive valuation s=u+v is less than 8514 (arbitrary zero runs), or
* 50 |m-n| <= s (arbitrary positive valuations and zero-run sizes).

The earlier [repetition exclusions](TwoPositiveDouble.md) reduce every two-positive primitive valuation word to b=1; the one-positive case is already excluded. The stronger [absolute third-coordinate theorem](TwoPositiveAbsoluteGamma.md) now excludes the remaining imbalanced family too; the length-free finite certificate here remains its final exhaustion. The key new general-purpose sieve reduces the aggregate search to (A,D), independent of the total length L, for any number of positive phases. No actual blank-root decision, Cover, or new fatal-index cutoff is claimed.

## 1. Order-gcd sieve: remove the length variable

Use the [periodic rigidity](PeriodicRigidity.md) and [grouped positive-gap theorem](GroupedPositiveGaps.md). Let A,D,L be the full-period valuation sum, level increment and length; let t be the number of positive entries in the primitive valuation word of length L0, repeated b times. Put

    H=2^D-1, Q=2^(A+L+D)-3^A,
    K=gcd(H,3^(A D)-1).

The reduced slope denominator q divides Q and H^2. With g0=gcd(Q,H), prime valuations give q|g0^2. Modulo g0 we have 3^A=2^(A+L+D) and 2^D=1. Raising the first equality to the Dth power gives g0|3^(A D)-1. Hence

    q | K^2,
    2^(A+(b-1)L0+D) < K^(2t).                         (1)

The last inequality is the grouped gap product after canceling 2^L0. In particular this exact test needs no L enumeration and computes K by modular powering modulo the D-bit H. For b=1,t=2,A=s it requires K^4>2^(s+D). Unlike the non-effective S-unit finiteness argument, (1) is directly executable; it is not an unbounded gcd upper estimate.

## 2. Two independent beta denominator lower bounds

Assume b=1, rotate to u<=v, with m zeros before u and n before v. Write s=u+v, Z=m+n, d=|m-n|, lambda=log2(3/2), P=2^(s+Z+2), R=3^s, M=max(P,R), V=|P-R|, eta=V/M. All are positive except potentially Z,d, which may be zero. The known strict slope conditions imply

    lambda s < D < lambda s+2, 0<D<=s,
    r | D H, hence r < 4 s 2^(lambda s),

where r is the reduced denominator of the second coordinate y=beta/2. For C1=2^(m+1)-1, C2=2^(n+1)-1, P1=2^(u+m+1), P2=2^(v+n+1), R1=3^u, R2=3^v, the grouped beta cycle at its two post-positive boundaries is

    y0=R2(R1 C1+P1 C2)/(P-R),
    y1=R1(R2 C2+P2 C1)/(P-R).

Thus g=V/r divides J=R1 C1+P1 C2 (V is coprime to 3), and

    g < 8 max(2^((1+lambda)u+m),2^(u+Z)).

Since M>=2^(s+max(Z,lambda s)), multiply by r/M. Set x=u/s, t0=Z/s, h=d/s, W=max(1,1-lambda+t0). This yields

    eta < 32 s 2^(s max(E1,E2)),
    E1=(1+lambda)x+m/s-W,
    E2=x+t0-W.                                         (2)

A different bound uses the two beta phase numerators p0=r y0 and p1=r y1. Both are nonzero odd integers, have the same sign, and are divisible by 3^u. They are distinct: equality at these two distinct phase boundaries would force equality of every future valuation by the deterministic beta update a=v2(|p+r|)-1, contrary to primitive valuation period. A zero run of length j halves p-r j times, leaving a nonzero even integer; thus 2^(m+1)|p0-r and 2^(n+1)|p1-r. Their difference is a nonzero multiple of 2^(min(m,n)+1)3^u. Meanwhile the displayed exact cycle formulas give

    |y0| < (2^(m+1)+(3/2)^v)/eta,
    |y1| < (2^(n+1)+(3/2)^u)/eta.

For example, R/M<=1 and R2 P1/M<=R2/P2, and C2<2^(n+1); the second bound is cyclic. Since both p have the same sign,

    2^(min(m,n)+1)3^u <= |p0-p1| < max(|p0|,|p1|).

Divide and use r<4 s 2^(lambda s), dropping the extra factor 1/2 in the second term for a safe bound:

    eta < 8 s 2^(s max(F1,F2)),
    F1=lambda+h-(1+lambda)x,
    F2=2lambda-(1+2lambda)x-(t0-h)/2.                  (3)

This two-prime separation is the new complement to the gcd cancellation bound. It works for unequal positive valuations as well as unequal zero runs.

## 3. Uniform exponential margin when 50 d<=s

Use lambda<117/200=0.585 (exact integer comparison 3^200<2^317), h<=0.02 and 0<x<=0.5. We prove that either both E's or both F's are <=-0.004=-1/250. All displayed terminating decimals in this argument are exact rationals.

If x<=0.411, then for every t0>=0,

    E1 <= (1+lambda)x+(lambda+h)/2-1
       <= 1.585*0.411+0.3025-1 = -0.046065,
    E2 <= x+lambda-1 <= -0.004.

The first maximum over t0 occurs at t0=lambda: the piecewise-linear expression increases with slope 1/2 before that point and decreases with slope -1/2 after. If x>=0.411, then

    F1 <= 0.585*(1-x)+0.02-x <= -0.046435.

If F2<=-0.004, (3) suffices. Otherwise F2>-0.004, and since 2lambda-(1+2lambda)x increases with lambda for x<=0.5,

    t0/2 < 1.184-2.17x.
    E1 <= 1.585x+(t0+0.02)/2-1
       < 0.194-0.585x <= -0.046435,
    E2 <= x+t0-1 < 1.368-3.34x <= -0.00474.

Together (2) and (3) prove the uniform necessary inequality

    eta < 32 s 2^(-s/250).                               (4)

There is no bound on either individual zero-run length in this reasoning.

## 4. Effective cutoff on s

At a slope zero-run boundary q-numerator is positive, less than q/2, divisible by 2^(m+1), so q>2^(m+2) and similarly for n. Since q|H^2, m,n<=2D-3; thus Z<=4D-6 and s+Z+2<5s.

Use the same explicit rational two-logarithm specialization of Matveev as [TwoPositiveDouble.md](TwoPositiveDouble.md): eta>exp(-10^9(1+ln(5s))). Taking logs in (4) shows s<10^16: ln2/250>0.002, and at s=10^16 the linear lower bound exceeds ln32+ln s+10^9(1+ln(5s)); the latter divided by s is decreasing thereafter.

The companion script certifies the rational approximant p/q0 to log2(3), with p=206745572560704147, q0=130441933147714940, gcd(p,q0)=1, q0>10^16, q0<2^57, and 2*10^16*|q0 log2(3)-p|<1. For 0<s<10^16 and any integer N, sp-Nq0 is a nonzero integer, so |s log2(3)-N|>1/(2q0). Thus eta=1-2^(-|s log2(3)-N|)>1/(4q0)>2^-59, using 1-2^-t>=min(t/2,1/2). Here N=s+Z+2.

Equation (4) implies 2^s<2^16000 s^250; the reverse holds at s=19564 and propagates because 2*19564^250>19565^250. Therefore s<19564. For every integer 1<=s<19564, the smallest possible eta over all integer N occurs at floor(log2(3^s)) or the next integer. Both choices satisfy eta>2^-16 by exact integer comparisons in the script. Now (4) implies 2^s<2^5250 s^250. The reverse holds at 8514 and propagates in the same way. This proves s<8514.

## 5. Exact exhaustion, even without the zero-balance restriction

For all 2<=s<8514, use the two possible D starting at bitlength(3^s)-s, subject to D<=s. Apply (1). There are 17,023 pairs and only 22 survivors, all with s<=120. For each survivor take every integer 0<=Z<=4D-6. With C=gcd(Q,H^2) and V=|P-R|, necessary lower bounds are

    C^2>2^(s+D), C>3^ceil(s/2), C>2^(ceil(Z/2)+2).

The first is the grouped gap product, the second is a positive slope numerator divisible by 3^max(u,v), the third is the longest zero-run gap. Replace C by the greatest joint cap qMax from [JointDenominatorCaps.md](JointDenominatorCaps.md), using uncancelled V and companion rMax:

    T=gcd(C/gcd(C,H), V/gcd(V,D)),
    qMax=gcd(C,H*T), rMax=gcd(V,D*T).

After 1770 Z checks, exactly one aggregate remains, (s,D,Z,qMax,rMax)=(12,9,13,3577,7). For it, enumerate all positive u,v with u+v=s, nonnegative m,n with m+n=Z, retaining qMax>3^max(u,v) and qMax>2^(max(m,n)+2). For each of the 18 ordered possibilities, the exact beta denominator V/gcd(V,R2*(R1*C1+P1*C2)) does not divide rMax=7. No candidate survives.

This proves the finite-range exclusion independently of (4), for arbitrary zero-run imbalance. Combining with (4) excludes every near-balanced family as stated. Reproduce with `node two_positive_near_balanced.mjs`; the script prints stage counts and order-filter survivors. The execution used exact BigInt modular powers and gcds, not floating-point logarithms. The analytic/source-to-rational implications are written proofs, not new Lean acceptance. Local shell/Python returned ClientError before execution in this invocation; the JavaScript tool was used for the integer computations.

**Current status:** the [absolute third-coordinate theorem](TwoPositiveAbsoluteGamma.md) removes the balance restriction, using this finite certificate unchanged. Equation (1) applies even to words with more positive phases and is a substantially cheaper aggregate test than a full length census. Aperiodic root trajectories remain untouched.
