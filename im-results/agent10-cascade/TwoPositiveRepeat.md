# Effective repetition bound for exactly two positive valuation phases

**Theorem (paper + exact integer census).** A successful infinite periodic full-token itinerary of #746 whose primitive valuation word contains exactly two positive valuations has repetition factor b at most 2. Both valuations and both intervening zero-run lengths are unrestricted. This strengthens the bound b<=7 in [GroupedPositiveGaps.md](GroupedPositiveGaps.md). The companion [third-coordinate theorem](TwoPositiveDouble.md) additionally excludes b=2, and the [absolute third-coordinate theorem](TwoPositiveAbsoluteGamma.md) excludes b=1 with arbitrary zero runs; the no-zero case was separately excluded in [AlternatingValuationPeriod.md](AlternatingValuationPeriod.md). No root verdict, Cover, or fatal-index cutoff is claimed.

## Setup

Write the primitive valuation word cyclically as (0^m,u,0^n,v), with positive u,v and m,n>=0; primitivity excludes simultaneous equality u=v and m=n. Put s=u+v, Z=m+n, L0=Z+2, A=bs, L=bL0. By the prior grouped bound it suffices to exclude 3<=b<=7. Use the exact normalized slope recurrence and second-coordinate denominator of [PeriodicBetaSearch.md](PeriodicBetaSearch.md) and [PeriodicRigidity.md](PeriodicRigidity.md). Write

    Q=2^(A+L+D)-3^A, H=2^D-1, V=|2^(s+L0)-3^s|.

Here q>1 is the reduced common slope denominator, r is the reduced second-coordinate denominator, q|Q, q|H^2, r|V, q/gcd(q,H)=r/gcd(r,D), and q<=rH. Also 0<D<=A. Put lambda=log2(3/2). Strict slope bands give D>A lambda (multiply the slope ratios over the full period), and each positive token has increment delta in {floor(a lambda),floor(a lambda)+1}, with delta>=1 and delta<a lambda+1. Therefore D<A lambda+2b.

At positive phase 1 write C1=2^(m+1)-1, and at phase 2 C2=2^(n+1)-1. The grouped slope map is z' = 3^a(z+C_i)/2^(a+1+zero_run+delta). The previous circular-gap construction yields exactly two additive events on a single cycle of 2b grouped steps. Rotate the names of the phases to make the two successive segments have odd lengths P1=2p+1, P2=2j+1, p+j=b-1, p<=j. When p=j also arrange u<=v. The segment valuation totals and zero counts are

    A1=(p+1)u+pv,  A2=ju+(j+1)v,
    Z1=(p+1)m+pn,  Z2=jm+(j+1)n.

Thus A1+A2=A, A2>=A1, d=A2-A1>=0. Let B_i be the total binary exponent of segment i, T_i=2^B_i, R_i=3^A_i. Since delta-a lambda is strictly between -1 and 1, each grouped factor T/R is strictly between 2^zero_run and 2^(zero_run+2). Consequently

    2^Zi < Ti/Ri < 2^(Zi+2Pi).                         (1)

The exact two gap equations are

    T1 N1=R1(N0+C1 q),  T2 N0=R2(N1+C2 q),

with 0<N0,N1<q. Eliminating N1 gives Q N0=R2(R1 C1+T1 C2)q. Since Q is coprime to 6, put g=gcd(Q,R1 C1+T1 C2); then Q<=gq. Moreover g divides R2 C2+T2 C1, by multiplying this expression by T1 and using T1 T2=R1 R2 modulo g. From Q>(2^L-1)3^A>=2^(L-1)3^A, q<=rH<r2^D and D<A lambda+2b we obtain

    2^(A+bZ-1) < g r.                                  (2)

## An effective cubic gcd bound

By (1),

    g <= R1 C1+T1 C2 < 3^A1 * 2^((p+1)Z+4p+4).         (3)

Indeed Z1+n=(p+1)Z; both summands are strictly below 3^A1 times 2^((p+1)Z+4p+3).

Let c0=gcd(C1,C2), C_i'=C_i/c0 and g'=g/gcd(g,c0). The number g' divides both reduced sums and is coprime to 2,3,C1',C2'. The last two assertions follow from coprimality of C1',C2' and either sum relation. Dividing the two sum congruences in the group of units modulo g' gives a divisor relation:

* If B2>=B1, g' divides E=2^(B2-B1) C1'^2-3^d C2'^2.
* Otherwise g' divides E=C1'^2-2^(B1-B2)3^d C2'^2.

We need E nonzero, including when A1=A2. If p<j, the second segment contains every phase occurrence count in the first plus at least two additional positive groups. Matched groups differ in their binary exponent by at most one (their increment is one of two consecutive values), and each extra group contributes at least three. Since P1<=5 for p<j and b<=7, B2>B1. The two terms in E have opposite parity.

If p=j, b=2p+1 is odd. Order the b distinct slopes at each grouped phase by increasing value, with index 0,...,b-1. Let r_i count the high-increment group at phase i, using the common two candidate increments floor(a lambda),floor(a lambda)+1 (including empty or full high group). The cyclic permutation from phase i to the next rotates the indices by r_i modulo b; a high increment occurs exactly on wrap, when the index plus r_i is >=b. The boundary gap has associated endpoint index b-1 at both additive events. From event 1 to event 2 there are p complete pairs plus phase 1, so p(r1+r2)+r1=0 modulo b. Since 2p=b-1, r1=r2 modulo b. If either is 0 or b, both rotations are zero, contradicting the single cycle with b>1. Otherwise r1=r2=r in [1,b-1]. Each length-b segment contains exactly r wraps: the total index displacement before reducing modulo b is br and its endpoints have the same index. Hence the high-bit counts cancel between the segments, and

    B2-B1=(v-u)+(n-m)+floor(v lambda)-floor(u lambda).

If E=0 then by parity B2=B1 and C1/C2=3^(d/2), now d=v-u. If d=0, equality forces m=n and u=v, contrary to primitive valuation length. If d>0 then m>n, and C1/C2>2^(m-n); since 3<4, m-n<d. The displayed expression for B2-B1 is positive, contradiction. This proves E!=0 in all cases.

Use g<=c0*g'<=c0*|E|, C_i'<2^(zero_run_i+1)/c0, and |X-Y|<=max(X,Y). For p<j the positive B difference satisfies 2^(B2-B1)<3^d 2^(Z2-Z1+2P2). The exponent after multiplying C1'^2 is at most Z2-Z1+2P2+2m+2=(j-p+1)Z+4j+4; the other term fits the same bound. Therefore

    g < 3^d 2^((j-p+1)Z+4j+4)     (p<j).

For p=j, either sign of the B difference gives g < 3^d 2^(2Z+4j+4): for a nonnegative difference use Z2-Z1=n-m as above, and for a negative one use 2^(B1-B2)3^d<2^(Z1-Z2+2P1). The terms without the difference fit too. Combining with the square of (3), 2A1+d=A, and p<=j, gives the uniform bound

    g^3 < 3^A 2^((b+3)Z+6b+6).

Use the cube of (2) to eliminate g:

    2^(3A+(2b-3)Z) < 2^(6b+9) 3^A r^3.                 (4)

## An additional quartic bound for b=3

The only remaining case not bounded by (4) alone will be b=3 and 3^s>2^(s+L0). We prove a stronger inequality for every b=3. In the unit group modulo g', the sum congruences give T1/R1=-C1'/C2', T2/R2=-C2'/C1'. Take the first to the power j+1 and divide by the second to power p. The determinant (j+1)A1-p A2=3u, and similarly (j+1)Z1-p Z2=3m. With E0=(j+1)B1-p B2 the odd sign exponent j+1-p=3-2p gives

    2^E0 = -3^(3u)(C1'/C2')^3   (mod g').

If E0>=0, g' divides the positive integer 2^E0 C2'^3+3^(3u)C1'^3; if E0<0 multiply by 2^(-E0), obtaining a positive integer again. Equation (1) gives

    2^(3m-2p P2)<2^E0/3^(3u)<2^(3m+2(j+1)P1).

The absolute extra exponents here are at most 12 for b=3. Multiplying the positive divisor by c0, and bounding each C_i'^3 by 2^(3 zero_run_i+3)/c0^3, yields g<2^(3Z+16)3^(3u). Interchanging phases and using the other determinant yields the same bound with v. For b=3, (3) and the difference bounds also give g<2^(3Z+16)3^A1 and g<2^(3Z+16)3^d. Let e=min(A1,d,3u,3v). If p=0, A1=u and min(u,3v)<=3s/4. If p=j=1 then d=v-u and min(d,3u)<=3s/4. Thus 4e<=3s and

    g^4<2^(12Z+64)3^(3s).
    2^(12s)<2^68 3^(3s)r^4                             (5)

by the fourth power of (2). All these arguments use only rational/integer inequalities; logarithms describe the exact inequalities involving powers of 2 and 3.

## Explicit finite exhaustion

We have r|V. When 3^s>2^(s+L0), (4) implies

    (8^b/3^(b+3))^s 2^((2b-3)Z)<2^(6b+9).

When 3^s<2^(s+L0), use r<2^(s+L0) instead:

    (8^(b-1)/3^b)^s 2^((2b-6)Z)<2^(6b+15).

For b>=4, both base ratios exceed 1, giving independent bounds on s and Z. For b=3 with positive beta denominator sign, the s bound still holds and Z<=3s-3 follows from A+(b-1)L0<3D<=3A. For b=3 with negative sign, (5) gives 2^(12s)<2^68 3^(7s), hence s<=75, and L0<s follows from 2^(s+L0)<3^s<2^(2s), so Z<=s suffices. Comparing integer powers gives the following inclusive (s,Z) upper bounds:

| b | 2^(s+L0)>3^s | 2^(s+L0)<3^s |
|---|---|---|
| 3 | (26,75) | (75,75) |
| 4 | (14,19) | (36,6) |
| 5 | (11,11) | (16,5) |
| 6 | (9,8) | (12,4) |
| 7 | (8,7) | (9,4) |

Each cutoff can be checked by one exact power comparison at the next integer and monotonicity of the relevant base. There is no equality case since s>=2.

For each tuple (b,s,Z), D is among the 2b integers starting at floor(log2(3^A))-A+1, subject to D<=A. This follows from A lambda<D<A lambda+2b. Filter first by A+(b-1)L0<3D. Set

    cap=gcd(Q,H^2),
    scap=cap/gcd(cap,H),
    rcap=gcd(V,D*scap),
    qcap=min(cap,rcap*H).

Indeed q|cap, so q/gcd(q,H)|scap by prime valuations, and r/gcd(r,D)=q/gcd(q,H) gives r|D*scap. It follows that r<=rcap and q<=qcap. The prior grouped gap inequality then requires 2^(A+L+D)<2^L0*qcap^2.

[The reproducible exact BigInt census](two_positive_repeat.mjs) checks all ranges above, including Z=0, and certifies zero surviving aggregates; the full statistics are [here](two_positive_repeat.json). In fact every aggregate is rejected already by the grouped gap inequality with qcap, so (4) and (5) are needed to bound the search, not to filter inside it. No list of individual token words or approximations to log2 is involved.

Thus b>=3 is impossible. The bound b<=2 is effective uniformly in both valuations and zero-run lengths. The companion theorem reduces this further to b=1. The separate absolute third-coordinate theorem closes arbitrary two-positive primitive valuation words; none of these results by itself implies anything about aperiodic trajectories. The proof and census are not kernel-checked at this checkpoint.
