# One actual split phase forces repetition factor at most two

**Theorem (3 December 2026, paper and exact finite integer census).** Consider any successful infinite periodic full-token itinerary of #746 with a primitive valuation word of length L0 and total positive valuation s>0, repeated b times in the full token period. The valuations, word length, zero-run lengths and number of positive phases are all unrestricted. If at most one phase of the primitive valuation word uses two distinct level increments among its b occurrences, then b<=2. No split phase forces b=1. In the case of exactly one split phase the third affine coordinate supplies a new denominator condition for arbitrary b. The further [arbitrary-split denominator theorem](RepeatedGammaDenominator.md) extends the gamma-difference identity to every repeated valuation word using cumulative rotation residues and a weighted numerator J. The present result substantially generalizes the two-positive b=2 mechanism of [TwoPositiveDouble.md](TwoPositiveDouble.md).

In particular, for a valuation word with at most one split-capable phase in the sense of [EventuallyConstantValuation.md](EventuallyConstantValuation.md), any eventual infinite occurrence forces eventual full-token periodicity by that theorem, and the full-token period is at most twice the primitive valuation word. This is a restriction on possible periods, not a proof that every such valuation word is impossible. No root verdict or Cover follows.

## 1. Common block map and the rotation

Use the normalized slope and affine rigidity equations of [PeriodicRigidity.md](PeriodicRigidity.md), [PeriodicValuationGaps.md](PeriodicValuationGaps.md) and [PeriodicBetaSearch.md](PeriodicBetaSearch.md). Let A=bs be the total valuation, D the total level increment, H=2^D-1, and

    S=s+L0, P=2^S, R=3^s, Q=P^b 2^D-R^b.
    q=den(alpha/16), r=den(beta/2).
    q | Q, q | H^2, q/gcd(q,H)=r/gcd(r,D), r | |P-R|.

In particular q<=rH and r|DH. At each valuation phase there are b distinct slopes with common odd denominator q, all strictly between 1/2 and 1. Equal slopes would force equal future full tokens and contradict the full word's primitivity. Every phase preserves cyclic order; if it uses two consecutive increments its high group maps before its low group, and if it is uniform it preserves linear order. With no split, the permutation after one valuation word is the identity, so b=1.

Suppose b>=2 and there is exactly one split phase. Choose the valuation-word boundary just after that phase. Every token within the next L0 tokens has the same increment across all b trajectories, except the final one. Let d be the sum of the increments with the smaller final increment, and h be the number of slopes using the larger one, 1<=h<b. Write D=bd+h. Order slopes at this boundary by increasing value, with index i=0,...,b-1. The block permutation is rotation by h; the high bit epsilon_i is 1 iff i+h>=b. The permutation is one b-cycle, so gcd(b,h)=1.

All b blocks have the same exact affine map before adjusting the next level:

    P x' = R x + K 2^k + 2U k + W,   U>0.

The common second coordinate is beta=2U/(P-R). The increment of this block from index i is d+epsilon_i. Thus the ideal slope map is

    z'=(R z+C)/2^(S+d+epsilon_i),

with constant C=K/16, the same for every i. In all bounds below, d<=s and d<lambda s+t<=lambda s+L0, where t is the number of positive valuations in the primitive word, lambda=log2(3/2). These follow by summing the individual increment bounds, including zero increments for a=0.

## 2. A long chain of ordinary slope gaps

Use circular gaps exactly as in [GroupedPositiveGaps.md](GroupedPositiveGaps.md): ordinary adjacent differences and boundary gap 2z_min-z_max, each a positive integer numerator over q with numerator strictly less than q. The common block map has only one seam and the associated endpoints rotate by h. An ordinary gap scales by the multiplier at its lower endpoint, including when it crosses the seam and becomes the new circular gap. The sole boundary gap (associated endpoint b-1) has an additive event, with high bit 1. This follows by subtraction of the affine block map; for a seam-crossing ordinary gap the new expression uses twice the high-group output minus the low-group output, cancelling the constant exactly.

The gap cycle is a single b-cycle. Starting immediately after its sole additive event, follow the remaining b-1 ordinary steps. Let N0,N1 be the positive integer gap numerators at the beginning and end of this chain. The sum of the high bits along these steps is h-1. Therefore

    2^((b-1)(S+d)+h-1) N1 = R^(b-1) N0.

Since R is odd, the binary factor divides N0; since the binary factor is coprime to R, R^(b-1) divides N1. Both numerators are strictly below q. We have the two bounds

    q > 2^((b-1)(S+d)+h-1),     q > R^(b-1).            (1)

Using q<=rH<max(P,R)2^D gives

    2^((b-1)S-d-1) < max(P,R).                         (2)

If max(P,R)=P, (2) forces (b-2)S<d+1<=s+1, impossible for b>=3 since S>=s+1. If max(P,R)=R, (2) forces (b-1)S-d-1<log2(R)<2s; for b>=4 the left side is at least 2s+2, again impossible. Thus **every b>=4 is excluded immediately**, and b=3 requires P<R.

## 3. Third-coordinate gap denominator for arbitrary repetition b

The constant affine coefficients gamma_i satisfy

    P gamma_(i+h) = R gamma_i+W-P beta(d+epsilon_i),

with indices modulo b. Introduce the *signed* ordinary differences f_i=gamma_(i+1)-gamma_i, including the circular difference gamma_0-gamma_(b-1) (not the doubled circular slope gap). Then

    P f_(i+h)=R f_i-P beta(epsilon_(i+1)-epsilon_i).

The forcing difference is zero except +1 at i0=b-h-1 and -1 at i1=b-1. Moreover i0+h=i1, so these two forced steps are consecutive along the rotation. Compose the full b-step difference cycle starting at i0:

    (P^b-R^b) f_i0
        = -P beta R^(b-1)+P^2 beta R^(b-2)
        = 2P U R^(b-2).

Since P^b-R^b is odd and coprime to 3, the reduced denominator is

    W_b = |P^b-R^b|/gcd(|P^b-R^b|,U).

Each gamma_i denominator divides lcm(q,r), because actual x values and levels are integers in the affine particular solution. Hence W_b divides lcm(q,r). In fact a stronger necessary divisibility follows:

    W_b | b D H.                                      (3)

To prove this, fix a prime ell dividing W_b. If ell does not divide P-R, the r denominator has no ell factor. Thus v_ell(W_b)<=v_ell(q)<=v_ell(H), where the last inequality follows from the first-difference denominator identity q/gcd(q,H)=r/gcd(r,D). If ell divides P-R, then ell is odd and does not divide P R. The elementary odd-prime lifting-the-exponent identity gives v_ell(P^b-R^b)=v_ell(P-R)+v_ell(b). Since r=|P-R|/gcd(|P-R|,U), we have v_ell(W_b)<=v_ell(r)+v_ell(b)<=v_ell(DH)+v_ell(b). This proves (3). For b=2 the b factor is irrelevant as W_b is odd; for b=3 it is irrelevant as W_b is coprime to 3. This recovers the earlier gamma_h-gamma_l condition without any restriction on the number of positive phases.

## 4. A uniform bound on U and the remaining b=3 case

Group the primitive valuation word into its t zero runs m_i followed by positive a_i, with sum a_i=s, sum(m_i+1)=L0. Then

    P_i=2^(a_i+m_i+1), R_i=3^a_i, C_i=2^(m_i+1)-1,
    U=sum_i (prod_(j>=i) R_j) C_i (prod_(j<i) P_j).

Let A_prefix be the sum of valuations before i, and M_suffix the sum of m_j+1 after i. The ith summand divided by RP/2^s is strictly less than (2/3)^A_prefix 2^(-M_suffix), which is at most 2^(-(t-i)). Sum the geometric bound to obtain

    U < 2 R P/2^s.                                     (4)

No number of phases or zero-run bound appears in this estimate.

For b=3, we already know R>P. Equation (2) gives 2S-d-1<log2 R=(1+lambda)s. Using d<lambda s+L0 and S=s+L0, this implies

    L0 < (2lambda-1)s+1 < s/5+1,

where lambda<3/5 follows from 3^5<2^8. Also D=3d+h<3lambda s+3L0+2. With eta=1-P/R>0, equations (3) and (4) yield

    R^3 eta <= R^3-P^3 <= gcd(R^3-P^3,U) * 3D H
                  < 2 R P/2^s * 3D 2^D,
    R^2 eta < 6D 2^(L0+D) <= 18s 2^(L0+D).

Now L0+D<(9/5)s+4L0+2<(13/5)s+6. Since R^2=9^s>2^(3s),

    2^(2s/5) eta < 1152s.

For s>=7, lambda>1/2 and L0<s/5+1 imply L0-lambda s<1-3s/10<-1. Thus eta=1-2^(L0-lambda s)>1/2, so 2^(2s/5)<2304s. At s=64 the reverse inequality holds (2^128>2304^5*64^5), and 4*64^5>65^5 propagates it to every larger s, by the monotone ratio (1+1/s)^5. Therefore **s<64**. Unlike the double-repetition two-positive theorem, no external logarithmic-form bound is needed.

## 5. Exact b=3 exhaustion

Check s=1,...,63, L0>=1 with 5L0<s+5 and P<R. D ranges over the 3L0 consecutive integers starting at floor(log2(3^(3s)))-3s+1, subject to D<=3s and h=D mod 3 in {1,2}; this is valid because 3lambda s<D<3lambda s+3t<=3lambda s+3L0. Set d=floor(D/3), Q=2^(3(s+L0)+D)-3^(3s), cap=gcd(Q,(2^D-1)^2).

By (1), cap must strictly exceed both 2^(2(s+L0+d)+h-1) and 3^(2s). The complete exact integer script [one_split_repeat.mjs](one_split_repeat.mjs) checks **4,184** aggregate cases, and none pass the two necessary lower bounds. No enumeration of the valuation word or split branch positions is required.

This proves b<=2 for every periodic full-token itinerary with at most one actual split phase, including arbitrary primitive valuation word length, arbitrarily many positive valuations and arbitrary zero runs. The proof is at the paper level, with exact BigInt checks of the elementary cutoff and aggregate exhaustion. No Lean compilation or source-linked all-time root decision is claimed. In the special case of two positive phases, [TwoPositiveDouble.md](TwoPositiveDouble.md) also excludes b=2; for general words with one split phase, b=2 remains to be classified.
