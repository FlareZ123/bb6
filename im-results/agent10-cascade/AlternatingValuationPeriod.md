# No periodic reset itinerary with primitive valuation period two

**Result.** No infinite successful eventually periodic full token itinerary of Cascade #746 has primitive valuation word of length two, regardless of the repetition factor of the full token word. This rules out all two-phase valuation periods, including distinct positive valuations of arbitrary size. With [EventuallyConstantValuation.md](EventuallyConstantValuation.md), it also excludes every eventually alternating valuation sequence with at most one split-capable phase, without assuming eventual periodicity of the full tokens. The new [robust component-graph theorem](AlternatingValuationTrap.md) removes that assumption for every distinct two-split pair with valuations <=4096, and proves a sharp finite-block length law.

The geometric gap construction and connection to the source arithmetic are paper proofs. The exponential cutoffs, combination bounds and complete finite searches are kernel-checked in [AlternatingValuationPeriod.lean](AlternatingValuationPeriod.lean) (Lean 4.36.0-rc2; both finite computations are axiom-free). No authentic blank-root classification is claimed.

## Reduction to two additive events

Use the notation of [GroupedPositiveGaps.md](GroupedPositiveGaps.md) and [PeriodicBetaSearch.md](PeriodicBetaSearch.md). A primitive full period with primitive valuation word (u,v), u<v, has length L=2b. If u=0, the grouped one-positive exclusion applies; assume 0<u<v. The grouped two-positive bound gives b<=7. The existing length-two and length-four results exclude b=1,2.

Write s=u+v, A=bs, D=sum(delta), H=2^D-1, Q=2^(A+L+D)-3^A, with slope denominator q>1 and second-coordinate denominator r. The strict slope band gives

    3^A < 2^(A+D),    2^(A+L+D) < 3^(A+L),    0<D<=A.

Moreover q|Q, q|H^2, q/gcd(q,H)=r/gcd(r,D), so q<=rH and r|DH. Because the second coordinate has primitive valuation period two, its denominator is

    r = V/gcd(V,3^u+2^(u+1)),     V=abs(2^(s+2)-3^s).

Indeed the cycle numerator is 3^v(3^u+2^(u+1)) and gcd(V,3)=1. For s>=3, V<=3^s, hence r<=3^s.

Apply the circular gap construction of GroupedPositiveGaps with no zero tokens. There are exactly two additive events, one at the u phase and one at the v phase, in a single indexed gap cycle of length 2b. The segments from the two events to their successors have odd lengths 2p+1 and 2j+1, with p+j=b-1. Choose the first to start at u. The valuation sums are

    A1=(p+1)u+pv,     A2=ju+(j+1)v,     A1+A2=A.

Let B1,B2 be the corresponding binary exponents, T_i=2^B_i, R_i=3^A_i. Each slope multiplier is in (1/4,2/3) since both input and output slopes are strictly in (1/2,1). In particular R_i<T_i<4^(segment length)*R_i, and 0<B_i-A_i log2(3)<2*(segment length).

The two gap equations, for positive integer gap numerators N0,N1, are

    T1*N1=R1*(N0+q),    T2*N0=R2*(N1+q).

Eliminating N1 gives Q*N0=R2*(R1+T1)*q. Since Q is coprime to 6, putting g=gcd(Q,R1+T1) gives Q<=gq. Also g divides R2+T2: multiply the second sum by T1 and use T1*T2=R1*R2 modulo g and T1=-R1 modulo g. Thus both T_i=-R_i modulo g.

## A uniform cubic gcd bound

The two A_i are distinct: their difference is (p-j)s+u-v, where 0<v-u<s. Set t=min(A1,A2), d=abs(A1-A2)>0, so A=2t+d. Put C=2^(4b+1).

Since g divides T_i+R_i, at the smaller valuation sum g<=C*3^t. To get an independent bound, relabel the two segments so A2>A1. If B2>=B1, division by units modulo g shows that g divides 2^(B2-B1)-3^d, a nonzero integer. The ratio T2/T1<4^(2b)*3^d bounds its absolute value by C*3^d. If B2<B1, g divides 2^(B1-B2)*3^d-1, again nonzero; the ratio T1/T2<4^(2b) gives the same bound. Consequently

    g^3 <= C^3*3^A.                                         (1)

The slope product gives Q>3^A, and H<2^D<3^(A+L)/2^(A+L). Thus

    3^A < Q <= gq <= grH < g*3^s*3^(A+L)/2^(A+L),

or 2^(bs+2b)<g*3^(s+2b). Cubing and applying (1) gives

    2^(6b)*(2^(3b))^s < 2^(3*(4b+1))*3^(6b)*(3^(b+3))^s.   (2)

For b=4,5,6,7 the left exponential base exceeds the right. At s=72,35,26,22 respectively the reverse weak inequality holds. Multiplication by the respective bases propagates that reverse inequality to every greater s. The exact cutoff checks and tail induction are Lean theorems cutoff_other and exp_tail.

## Three repetitions: the extra determinant bound

For b=3 use the original labeling of the segments. Their count determinant is b, since (p+1)(j+1)-pj=p+j+1=b. Thus (j+1)A1-p A2=3u. Let E=(j+1)B1-p B2, a possibly negative integer. Combining the two unit congruences gives 2^E= +/- 3^(3u) modulo g. By the strict multiplier bounds, |E-3u log2(3)|<36: each coefficient is at most 3 and the segment lengths sum to 6. If E>=0 then g divides the nonzero integer 2^E minus or plus 3^(3u). If E<0, multiplying by 2^(-E) shows g divides 1 minus or plus 2^(-E)*3^(3u), again nonzero. Both absolute values are bounded by C'=2^37 times 3^(3u).

Together with the previous two bounds (C<=C'), g<=C'*3^e for e=min(t,d,3u). For segment lengths 1 and 5, t is either u or v; if t=u then 4t<=3s, and if t=v then min(v,3u)<=3s/4 by splitting at u=s/4. For lengths 3 and 3, d=v-u=s-2u, and min(d,3u)<=3s/4 by the same split. In all cases 4e<=3s. Hence g^4<=2^148*3^(3s), and raising 2^(3s+6)<g*3^(s+6) to the fourth power gives

    2^24*(2^12)^s < 2^148*3^24*(3^7)^s.

The reverse holds for s>=179, by the same exponential propagation. This bound is kernel-checked in cutoff3; cubic_gap_bound and quartic_gap_bound also check the exponent combination steps.

## Exact remaining finite problem

Use b=3..7, s strictly below the corresponding cutoff, and u=1..s-1, v=s-u>u. Write dmin=floor(log2(3^A))+1-A. The strict product inequalities force dmin<=D<dmin+2b because 3^(2b)<2^(4b). This range is certified in D_range. Require the product inequalities, D<=A, gcd(Q,H^2)>1, and r|DH. The complete aggregate check reduces all candidates to these thirteen (b,u,v,D):

    (3,1,2,8), (3,1,3,8),
    (4,1,2,8),
    (5,1,2,12), (5,1,3,16), (5,1,7,28),
    (6,1,2,12), (6,1,2,15), (6,1,2,16), (6,1,3,16),
    (7,1,2,16), (7,1,2,20), (7,1,3,24).

For each, enumerate all alternating token lists beginning at u, using 0<=delta<=a and the necessary strict-band inequalities 3*3^a<2^(a+2+delta), 2^(a+delta)<2*3^a. For each token list compute the exact rational fixed point of its affine composition, require sum(delta)=D, every cyclic fixed point strictly in (1/2,1), and reduced q>1 dividing H^2. None survive. Both aggregate_checked and final_checked are axiom-free kernel computations; aggregate_survivor and excludes connect the finite lists to the arbitrary-input arithmetic assumptions. The affine composition calculation is the same one as in FourTokenPeriod.lean.

Together with the grouped bound b<=7 and the length-two and length-four exclusions, this eliminates every periodic full token itinerary with primitive valuation period two. The full-token proof alone does not eliminate eventual alternating valuation sequences with two split-capable phases; the separate robust component-graph result supplies that bridge through valuation 4096, not for unbounded pairs. It does not show that the authentic #746 reset sequence is periodic, and does not decide the original blank-tape machine.

## Reproduction

Run Lean 4.36.0-rc2 directly on AlternatingValuationPeriod.lean. The nine printed axiom reports contain only propext, Classical.choice and Quot.sound, and the two finite computations have no axioms. The geometric and modular gap reductions above remain written mathematical proofs, not a fully source-linked Lean theorem.
