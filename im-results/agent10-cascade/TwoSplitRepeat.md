# At most two actual split phases force repetition at most four

**Theorem (3 December 2026; elementary paper proof).** Suppose a successful infinite periodic reset itinerary of #746 has a primitive valuation word repeated b times in its primitive full token word. If exactly two valuation phases actually split (use two different level increments among their b occurrences), then b is either 3 or 4. All valuation magnitudes, zero runs, numbers of uniform positive phases and lengths of intervening uniform portions are arbitrary. Together with [OneSplitRepeat.md](OneSplitRepeat.md), this gives b<=4 for at most two actual split phases. No authentic blank-root decision or Cover is asserted.

## 1. Two affine blocks and their cyclic gap segments

Use [PeriodicRigidity.md](PeriodicRigidity.md), [GroupedPositiveGaps.md](GroupedPositiveGaps.md), [OneSplitRepeat.md](OneSplitRepeat.md). Put s=sum a over the primitive valuation word, L0=its length, S=s+L0, lambda=log2(3/2), P=2^S, R=3^s, M=max(P,R), H=2^D-1, Q=2^(b S+D)-3^(b s), and q,r the common reduced slope and beta/2 denominators. Thus

    0<D<=b s, b lambda s<D<b lambda S,
    q | Q, q | H^2, q<=r H, r | |P-R|, r<M.

The two actual splits have positive valuations at least 2: a=0 has increment 0 and a=1 increment 1 throughout the strict slope band (1/2,1). Hence s>=4, L0>=2, S>=6.

Rotate to just after one split. The primitive valuation word is the concatenation of two nonempty blocks, each ending at an actual split and otherwise uniform. For block i=1,2, write s_i,L_i,S_i=s_i+L_i for its valuation sum, length and unnormalized binary exponent; d_i for its sum of smaller (or uniform) level increments; B_i=S_i+d_i; R_i=3^s_i. Set d0=d_1+d_2 and B=B_1+B_2=S+d0. The composed normalized slope map of the block is

    z' = (R_i z+C_i)/2^(B_i+epsilon),

where epsilon is 0 for the low branch and 1 for the high branch. The integer C_i is positive and odd: composition of the low token word gives C_i=sum_j 3^(s_i-A_j) 2^E_j, where A_j,E_j are the valuation and normalized binary exponent before token j. The initial term is odd and all remaining terms even. The high bit of the final token affects only the total denominator. Because the low branch is realized, some z>1/2 gives R_i z+C_i<2^B_i, and hence C_i<2^B_i, R_i<2^(B_i+1).

Order the b distinct slopes at each block boundary. Let h_i in {1,...,b-1} be the number of high-branch inputs at block i. This block rotates the indices by h_i modulo b; epsilon=1 exactly on wrap. Put h=(h_1+h_2) mod b. The full word is primitive, so its permutation is one b-cycle, gcd(b,h)=1, and D=b d0+h_1+h_2, d0<lambda S. In particular b=2 is impossible: both h_i would be 1 and the rotation would be zero.

Use positive circular gaps between ordered slopes, with numerator 0<N<q. As in the previous one-split proof, an ordinary gap multiplies by its associated endpoint's multiplier R_i/2^(B_i+epsilon), including on a seam crossing. The single boundary gap at a block phase instead has map N'=(R_i N+C_i q)/2^(B_i+1). This follows by subtraction of the low/high block maps with the factor 2 at a circular boundary; every actual split has both groups, so the boundary gap's associated largest endpoint is high. All intervening uniform token maps have already been included in the affine constant. This is why the number of additive events is **two**, not the number of positive valuations.

The indexed gaps form one cycle of 2b block steps. Rotate the block names so that the consecutive additive-event segments have lengths 2p+1 and 2j+1, p+j=b-1 and p<=j. The first segment begins with block 1 and ends immediately before the additive event of block 2. Its total wrap count is w1=(p(h1+h2)+h1)/b, an integer because the starting and ending index is b-1. Similarly w2=(j(h1+h2)+h2)/b. Thus

    E1=p B+B1+w1, E2=j B+B2+w2,
    A1=p s+s1, A2=j s+s2,
    2^E1 N1=3^A1 N0+3^(p s) C1 q,
    2^E2 N0=3^A2 N1+3^(j s) C2 q.                       (1)

These identities apply to arbitrary uniform portions, not merely zero runs.

## 2. Long ordinary chains eliminate unbalanced large repetitions

After the first additive step of either segment, its remaining 2p or 2j steps are ordinary and consist of p or j full copies of the primitive word, rotated to the other block boundary. Each copy has at least floor(D/b) total increments: its total high bits are either floor((h1+h2)/b) or ceil((h1+h2)/b). A chain of k ordinary copies has binary exponent at least k(S+floor(D/b)). Its endpoints are positive integer gap numerators below q and its ternary multiplier is odd. Exact divisibility gives

    2^(k(S+floor(D/b))) < q < 2^D M,   k=max(p,j).       (2)

Write w=log2 M=max(S,(1+lambda)s). Then w<=max(S,(1+lambda)(S-2)) and (2) implies

    [k-(b-k)lambda] S - k h/b < w,                       (3)

using D<b lambda S and D mod b=h. Use 1/2<lambda<117/200=.585, from 2^3<3^2 and 3^200<2^317.

* Even b>=8: k>=b/2, so the left side exceeds (b/2)(1-lambda)S-(b-1)/2. At b=8 this exceeds 1.66 S-3.5, greater than both S and 1.585(S-2) for S>=6. Increasing b by two only increases the bound (by at least .415 S-1>0). Impossible.
* Odd b>=5, unbalanced p<j: k>=(b+1)/2. Even using the weaker penalty k in place of k h/b, the left side exceeds (3-2lambda)S-3>1.83 S-3 at b=5. This exceeds both possible bounds on w for S>=6. Again the bound increases with b. Impossible.
* Even b=6, unbalanced j-p>=3: k>=4. The left side exceeds (4-2lambda)S-4>2.83 S-4>w.
* Even b=4, unbalanced j-p>=3: k=3. The left side exceeds (3-lambda)S-3>2.415 S-3>w.

Only balanced odd repetitions and the almost-balanced even b=6 case can remain among b>=5. For b=4 only (p,j)=(1,2) can remain.

## 3. Two exact small resultants

Eliminate N1 in (1). Since Q=2^(E1+E2)-3^(b s) is coprime to 6, put

    X=3^(p s+s2) C1+2^E1 C2,
    Y=3^(j s+s1) C2+2^E2 C1,
    g=gcd(Q,X).

Then Q | g q, g | Y (multiply X by 2^E2 modulo Q and cancel the common power of 3), and subtracting the two congruences after appropriate multiplication gives

    g | 2^E2 3^(p s+s2) C1^2 - 2^E1 3^(j s+s1) C2^2.  (4)

Every common power of 2 and 3 can be canceled. Also Q>2^(b S+D-1), q<r 2^D, hence

    g r>2^(b S-1),                                      (5)

since D>b lambda s and L0>=2.

**Balanced odd case p=j.** Here b=2p+1. The wrap congruence gives h1=h2 (multiply p(h1+h2)+h1=0 mod b by two and use 2p=b-1), so w1=w2. Cancelling common powers in (4) gives the integer resultant of 2^B2 3^s2 C1^2 - 2^B1 3^s1 C2^2 after division by 2^min(B1,B2) 3^min(s1,s2).

If nonzero its absolute value is less than 2^(2B+1). For example when B2>=B1 and s2>=s1 the first term after cancellation is less than 2^(B1+B2)3^(s2-s1)<2^(B1+2B2+1), the second less than 2^(2B2). When B2>=B1 and s1>s2 the second is instead less than 2^(2B2+B1+1); the other orders follow by interchanging blocks. Here we used the exact low-branch bound R_i<2^(B_i+1). The zero case is impossible by section 4.

Consequently g<2^(2B+1). If M=P, then (5), B<(1+lambda)S and r<M imply b S-1 < (3+2lambda) S+1, impossible for b>=5 and S>=6. If M=R, using s<=S-2 gives b S-1 < 3(1+lambda)S+1-2(1+lambda), also impossible for b>=5. This excludes every balanced odd b>=5 without a finite search or logarithmic-form bound.

**Almost-balanced even case j=p+1.** This includes b=6 with (p,j)=(2,3). Since both w_i are integers, w2-w1=2h2/b must be 1, so h2=b/2. Then E2-E1=2B2+1 and (p s+s2)-(j s+s1)=-2s1. Equation (4) reduces to the nonzero integer

    g | 2^(2B2+1) C1^2 - 3^(2s1) C2^2.                (6)

It is nonzero by opposite parity, and both positive terms are less than 2^(2B+2), using R1<2^(B1+1). Thus g<2^(2B+2). Equation (5) with r<M<=2^((1+lambda)S) implies b S-1<3(1+lambda)S+2, impossible for b=6, S>=6. This also supplies a precise necessary resultant for the remaining b=4 case.

## 4. No zero slope resultant: affine-word injectivity

In the balanced odd case, a zero resultant forces B1=B2 by parity of the odd C_i, and C2/C1=rho where rho^2=3^(s2-s1). Since rho is positive rational, s2-s1 is even and rho is an integral power of 3. Also h1=h2=h* with gcd(h*,b)=1 because b is odd and gcd(2h*,b)=1.

Let z0_i,z1_i be the sorted slopes before blocks 1,2 respectively. On the common index rotation i->i+h*, the high-bit decision epsilon_i is the same at both phases. If the resultant were zero, the maps after scaling the second phase by rho would be identical:

    rho z1_(i+h*) = f_i(z0_i),
    z0_(i+h*) = f_i(rho z1_i),
    f_i(x)=(rho R1 x+rho C1)/2^(B1+epsilon_i).

Their signed difference is multiplied by a strictly negative factor at each index step. After b steps (odd) it returns to itself, hence is zero. Thus z0_i=rho z1_i. Both slopes belong to (1/2,1); the only integral power of 3 compatible with their ratio is rho=1. It follows that s1=s2, B1=B2, C1=C2.

Equality of these affine compositions implies equality of the *low token words*, not just of their maps. For a strict-band token (a,delta) its exponent e=a+1+delta determines a and delta uniquely. Indeed

    lambda(a+1)-1 < delta < lambda a+1,

from z'=(3/2)^a(z+1)/2^(1+delta) and 1/2<z,z'<1. Therefore

    a+1+floor(lambda(a+1)) <= e <= a+2+floor(lambda a).

The integer exponent intervals of successive a are disjoint because 2lambda>1. (The upper bound is harmlessly loose at a=0.) For a word of total valuation s, normalized exponent B and constant C, the exact expansion is C=sum_j 3^(s-A_j) 2^E_j. If C=3^s there is just one token, whose exponent is B. Otherwise v2(C-3^s) is exactly the first exponent e, since the first term of the nonempty suffix is odd. Decode its (a,delta), replace C by (C-3^s)/2^e, s by s-a and B by B-e, and repeat. Positive exponents ensure termination. Thus (s,B,C) is injective on nonempty feasible strict-band token words.

The low branch of each split block really occurs, so this injectivity applies to both low block words. Equal (s_i,B_i,C_i) means identical token words and in particular identical valuation words. But their concatenation was the **primitive** valuation word, impossible. This eliminates the zero-resultant exception without a genericity assumption or a finite bound on the valuations.

## 5. Conclusion and reusable obstructions

Every b>=5 has been eliminated, b=2 is impossible with two actual splits, and b=1 has no actual split. Thus exactly two actual split phases require b in {3,4}. In b=3 the two high counts must be equal (otherwise their sum is 0 modulo 3); thus (p,j)=(1,1). In b=4 necessarily (p,j)=(1,2), h2=2 and h1 in {1,3}. The two exact resultants in (4) and (6) and the long ordinary-chain divisibility are useful for these remaining cases. The new affine-word injectivity also applies to arbitrary feasible strict-band compositions and can remove exact-cancellation exceptions elsewhere.

More generally, for c actual split phases, group all uniform portions into c blocks ending in a split. The same gap argument gives one indexed cycle with c additive events. Each segment starting at block i satisfies 2^E | (R_i N+C_i q) < 2^(B_i+1) q. Multiplication gives

    2^(bS+D) < 2^(S+d0+c) q^c,

where d0 is the sum of all minimum increments in the primitive valuation word. This inequality depends on actual split count, not the number of positive phases or the primitive length.

All proofs here are paper arithmetic over established periodic rigidity and cyclic-order model. No external logarithmic-form theorem, finite search, Lean compilation or authentic-root extrapolation is needed for this new repetition bound. The original source-to-rational and gap-order reductions remain paper-level.
