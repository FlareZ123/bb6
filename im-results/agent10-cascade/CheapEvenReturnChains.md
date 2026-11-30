# Uniform four-gap bound for cheap even-return chains (#746)

**Status:** elementary paper proof, extending [LongOddEvenReturn.md](LongOddEvenReturn.md) and the earlier sharp one-odd [AlternatingEvenReturnRigidity.md](AlternatingEvenReturnRigidity.md). No claim of root nonhalting, a new global Cover, or a longer authentic finite cutoff.

## Theorem

Consider consecutive successful even level exits, beginning with an even entry at level J>=32. Each gap starts with the first subsequent odd exit and ends with the next successful even exit. Call the gap *cheap* when its additional odd-exit weights satisfy the strict inequality

    (J+2)^2 W (U+v)(2v+1)<2^J,
    W=prod_{additional odd exits} 2^(m+2)3^t,
    v=2L+5, U=max(3(J+2)^2,6v),

where L is the last odd child level immediately before the closing even block. The depth of that final even block is uncharged.

**No five consecutive gaps can all be cheap.** In particular any infinite successful trajectory with infinitely many high even exits has infinitely many gaps in which the preceding odd exits alone consume the above precision budget, regardless of final even-block depth. This conclusion does not assert that the actual blank-root trajectory has infinitely many even exits.

## 1. Exact cheap-gap parameters

By the long-gap theorem a cheap gap has either one or two odd exits. Index the gaps by i=0,1,..., and write:

- J_i: initial even-entry level.
- s_i,m_i: first odd exit valuation and same-level depth.
- epsilon_i in {0,1}: number of additional odd exits.
- Delta_i: level increase at the first odd exit.
- d_i=J_(i+1)-J_i=Delta_i+1+epsilon_i, with 2<=d_i<=s_i+3+epsilon_i<=s_i+4.
- v_i=2J_(i+1)+3 (the closing seam), w_i=v_i+6epsilon_i.
- T_i=v3(w_i), so T_i>=s_i+1+epsilon_i.

For a one-odd return, the cheap resonance is b0=v_i. Section 2 of AlternatingEvenReturnRigidity.md establishes m_i=1,s_i=0 or m_i=0,s_i>=1. In the former case J_i=1 mod 3, Delta_i=1. In the latter case 3^(s_i+1) divides v_i. For a two-odd return, LongOddEvenReturn.md proves m_i=0, the second odd exit has depth and valuation both zero, and b0=(v_i+6)/3; consequently 3^(s_i+2) divides v_i+6. Thus in both cases the displayed bound on T_i holds.

In particular every closing seam v_i is divisible by 3. Hence J_(i+1)=0 mod 3, and all gaps after the first have m_i=0: the only one-odd alternative m=1,s=0 requires J=1 mod 3. For all i>=1, d_i is a positive multiple of 3.

The first-odd decomposition has C=3^(s+1)(2^(m+2)-1), a=J+1-m-s. Put M=2^(J+Delta+4-a). Under cheapness the small positive first residue b0 satisfies b0+2(J+Delta)+5<2^a (by the prefix budget). The lower source band implies C>=M/2; C is odd while M/2 is even, so C>M/2. For a one-odd return the final odd deficit core is D=M-C>0. For a two-odd return it is D=5M-3C>0, since the second update multiplies the high coefficient by 3 after adding M, decreases the exponent by 2, and advances one level. Both cores are odd. At closing resonance the entire positive deficit is 2^A D with A=a for one odd or A=a-2 for two odd. As the even reset halves the deficit, its final normalized narrow-band deficit is 2^(e+1)D with a unique e>=0 satisfying

    v_i/2 < 2^e_i D_i <= v_i.                          (A)

The next even-entry deficit parameter is delta_(i+1)=1+2^e_i D_i.

Uniformly for both types,

    0<D_i<=10*3^T_i.                                  (B)

Indeed one odd gives D<C<=7*3^T (the exceptional C=21 case included); two odd gives D<10C and C=3^(s+2)<=3^T. No effective logarithmic-form estimates are needed.

## 2. Unified adjacent binary congruence

For all i>=0, the next gap has m_(i+1)=0. Its first-odd offset c is given by

    2c=2J_(i+1)+5-delta_(i+1)=v_i+1-2^e_i D_i.

If the next gap has one odd, c=2^s_(i+1) v_(i+1)/3^(s_(i+1)+1). If it has two, c=2^s_(i+1) (v_(i+1)+6)/3^(s_(i+1)+2). Therefore in both cases

    v_i+1=2^e_i D_i+
      2^(s_(i+1)+1) w_(i+1)/3^(s_(i+1)+1+epsilon_(i+1)).       (C)

The quotient is an integer. Meanwhile the shifted ternary seams satisfy

    w_(i+1)-w_i=2(d_(i+1)+3(epsilon_(i+1)-epsilon_i)).          (D)

A zero difference is possible only for a two-odd gap followed by a one-odd gap with d=3. There cannot be two consecutive zero differences.

## 3. After two gaps the first odd valuation is at least two

For i>=1, a one-odd gap of s=0 is impossible by the m classification and J_i=0 mod3. A one-odd gap of s=1 has m=0 and Delta=1: its first child has high part 27*2^J and the small residue cannot cross the band seam. Hence d=2, impossible.

A two-odd gap with s=0 or 1 has Delta=1 by the same first child band (C=9 or 27), so d=3. Its shifted seam w_i=v_(i-1)+12 is divisible by 9. Thus v_(i-1)=6 mod9. But any preceding two-odd gap has v_(i-1)=3 mod9, and a preceding one-odd gap with s>=1 has v_(i-1)=0 mod9. The only remaining predecessor is a one-odd gap with s=0, which can only be gap 0. We conclude

    s_i>=2 for every i>=2.                             (E)

## 4. Ternary growth on every nonzero shifted seam transition

For an adjacent transition into a gap with s=s_(i+1)>=2, the right side of (D) divided by 2 has absolute value at most s+7. If it is nonzero, this is strictly less than 3^(s+1+epsilon_(i+1)).

If T_i>=s+1+epsilon_(i+1), both w_i and w_(i+1) are divisible by this latter power, a contradiction. Thus on a nonzero transition T_i<s+1+epsilon_(i+1), T_(i+1)>T_i, and divisibility of both shifted seams by 3^T_i gives

    s_(i+1)>=3^T_i-7,
    T_(i+1)>=3^T_i-6.                                 (F)

On a zero transition the actual valuations T are equal. This uses actual valuations of the shifted seams, not just the lower bounds supplied by the source odd valuation; using only the lower bounds would lose the information at a zero transition.

## 5. Two adjacent transitions with a nonzero second one are impossible in the tail

Take three consecutive gaps i-1,i,i+1 with i>=2. By (E) both s_i and s_(i+1) are at least two. Suppose the second shifted seam transition is nonzero. Write T=T_i>=3 and R=T_(i+1). The first transition gives T_(i-1)<=T. The second gives R>=3^T-6>=21 by (F).

Since w_(i+1)>=3^R, v_(i+1)>=3^R-6. With d_i<=T+3 and d_(i+1)<=R+3,

    v_(i-1),v_i >= 3^R-6-2(T+R+6)
                 >= 3^R-4R-18 > 3^R/2.

The last inequality holds for R>=21 by elementary exponential domination. By (A),(B),

    2^e_(i-1), 2^e_i > 3^(R-T)/40 > 2(T+3) >= 2d_i.

For the middle inequality, R-T>=3^T-T-6>=18 for T>=3, and 3^(3^T-T-6)>80(T+3), first at T=3 and then by monotonic growth.

Let B0=v2(2d_i)+1. The preceding bounds imply e_(i-1),e_i>=B0. Moreover s_i+1>=B0: if s_i=2 or3, then d_i is a positive multiple of 3 bounded by s_i+4, so d_i is 3 or 6, and B0<=3. For s_i>=4, 2^(s_i+1)>2(s_i+4)>=2d_i. Finally s_(i+1)+1>=3^T-6>=T>=s_i+1>=B0. Apply (C) at the two adjacent transitions to conclude

    2^B0 divides v_(i-1)+1,
    2^B0 divides v_i+1.

Subtracting implies 2^B0 divides v_i-v_(i-1)=2d_i, contrary to the definition of B0. Thus the second transition must have been zero.

If there were five consecutive cheap gaps, their indices would be 0,1,2,3,4. Applying this result with i=2 and i=3 would force both transitions 2->3 and 3->4 to be zero. By (D) consecutive zeros are impossible. This proves the stated uniform four-gap bound.

## Consequence for the original research program

The high-level reset language admits no infinite trajectory of cheap even gaps, even if one allows arbitrarily many odd exits per gap a priori. If infinitely many even exits occur, every block of five gaps contains at least one expensive odd segment. The earlier sharp no-three-consecutive-one-odd result is recovered in spirit but does not alone imply this mixed-gap conclusion. The new bound is not claimed sharp. It still leaves the possibilities of an eventual all-odd trajectory or an infinite sequence of expensive gaps, so cannot by itself decide #746.
