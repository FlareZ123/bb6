# Three-odd gaps between even exits require large preceding precision loss (#746)

**Status:** the exact three-or-more odd-exit budget obstruction (G), including the genuine even-entry/source adapter, is kernel-checked in [LongOddEvenReturn.lean](LongOddEvenReturn.lean) and [EvenReturnBudget.lean](EvenReturnBudget.lean): [CI 46363099719](https://github.com/FlareZ123/bb6/actions/runs/46363099719), pinned 424876eaca2e34391dba8e0b2531091f6cb0f9ab. The exact one- and two-odd cheap gap parameter classifications are now also kernel-checked in [ShortOddEvenReturn.lean](ShortOddEvenReturn.lean), [CI 46364688676](https://github.com/FlareZ123/bb6/actions/runs/46364688676) at 4f9c45309f3859f4a6fd3f048f95689386d6db26. The logarithmic corollary and sharp two-odd family are paper mathematics. No root decision or Cover.

## Exact result

Begin with any genuine even level exit entering level J>=32. Its first following level exit is odd, by the existing no-consecutive-even result. Let that first odd exit have same-level depth m and valuation s, and let x0=2^a C0+b0 be its positive-coordinate decomposition from [AllValuationEvenParentFatalExclusion.md](../agent7-746-bitsweep/AllValuationEvenParentFatalExclusion.md):
 
    a=J+1-m-s, C0=3^(s+1)(2^(m+2)-1),
    b0=3^(s+1)c/2^s>0,
    2^J <= (J+2)^2 2^a, b0<=3(J+2)^2.

Suppose r additional consecutive successful odd level exits lead to entry level k, with m_i,t_i their respective same-level depths and odd valuations. Put

    H=sum_i(m_i+t_i+2),
    W=prod_i 2^(m_i+2)3^t_i,
    v=2k+5, U=max(3(J+2)^2,6v).

If this entry admits a successful even level exit after **any** same-level reset block, and r>=2 (at least three odd level exits between the two even exits), then

    2^J <= (J+2)^2 W (U+v)(2v+1).                    (G)

The length of the final even block is not in W. In particular, uniformly as J tends to infinity,

    H >= J/log_2(3) - O(log J),

whenever H=O(J); if H/J is unbounded this lower bound is automatic. Indeed k<=J+log_2(J+2)+2+H and log_2 W<=H log_2 3. This is qualitatively stronger than the earlier D1, which needed to count the possibly very long final even block.

## Proof

Assume the strict reverse of (G). It implies W(U+v)(2v+1)<2^a. Every prefix of the odd streak has smaller H_i,W_i. The exact positive numerator recurrence from [OddStreakPrecisionBudget.md](../agent7-746-bitsweep/OddStreakPrecisionBudget.md) gives, at every intermediate level k_i,

    2^H_i x_i = 2^a C_i+B_i, 0<B_i<=W_i U, 2^H_i<=W_i,
    B_(i+1)=3^(t_i+1)(B_i+2^H_i(2^n_i-1)v_i),
    n_i=m_i+1>=1, v_i=2k_i+5.

Here 3 divides B_i. The budget ensures H_i<a and divisibility of B_i by 2^H_i, so b_i=B_i/2^H_i is positive integral and

    x_i=2^(a-H_i)C_i+b_i,
    (b_i+v_i)(2v_i+1)<2^(a-H_i),
    b_(i+1)=(3/2)^(t_i+1)(2^(-n_i)b_i+(1-2^(-n_i))v_i).       (R)

These are exact equalities; no asymptotic or statistical assumption on the prepared orbit. The level cap gives v_(i+1)<=v_i+2t_i+4 and v_i>=2J+7>=71.

For all t>=0 and v>=32,

    9*3^t*v >= 8*2^t*(v+2t+4).

At t=0 this is v>=32. Induction follows from 3(v+2t+4)>=2(v+2t+6). Since n>=1 and b>0, (R) implies

    b_next >= (3/4)(3/2)^t*v >= (2/3)v_next.           (L1)

If additionally b>=2v/3, the convex combination inside (R) is at least 5v/6: the minimum occurs at n=1 when b<v, while for b>=v it is at least v. Hence

    b_next >= (5/4)(3/2)^t*v > v_next,                 (L2)

using the same displayed power inequality. Thus after two or more additional odd level exits the final b is strictly larger than v, since each step preserves the weaker L1 bound and the next strengthens it to L2.

But any successful even return under the strict budget requires the exact primary resonance b=v by the narrow deficit-band argument in [QuantitativeExitSeparation.md](QuantitativeExitSeparation.md), section 4. Namely x+2^n q=2^(k+4)+v with v<q<=2v, so reducing modulo 2^(a-H) gives b+2^n q congruent to v. If b differs from v and n>=a-H, the congruence is impossible since both residues are smaller than the modulus. If n<a-H, then 2^n divides v-b and is at most |v-b|; the positive difference b+2^n q-v is smaller than (b+v)(2v+1)<2^(a-H), again impossible. Contradiction. This proves (G).

## Exact two-odd resonance under the cheap budget

If r=1 and a successful even return occurs under the strict budget, b1=v1. Necessarily the second odd exit has n=1 and t=0. Indeed n>=2 gives b1>=(9/8)(3/2)^t v0>v1, using the power inequality above and v0>32 (strict inequality at t=0 and propagated in t). For t>=1 and n>=1, b1>=(9/8)(3/2)^(t-1) v0>v1: at t=1 the needed v0>48 holds (v0>=71), and induction again works. So n=1,t=0. That exit advances exactly one level, since its odd parameter P is between 6*2^k+1 and 8*2^k-1 and output 3P is strictly inside the level-(k+1) band.

Consequently b1=(3/4)(b0+v0)=v0+2, or

    b0=(v0+8)/3,  v0=2k0+5.

As b0 is divisible by 3, v0=1 mod 9. More precisely 3^(s+2) divides v0+8. The initial even-entry depth m must be zero: if m>=1 then c>=(J+3)/2, b0>=3(J+3)/2, while b0=(2k0+13)/3<=(2J+2s+17)/3; the stronger lower bound b0>=(3/2)^s*3(J+3)/2 exceeds the upper for all s>=0 by induction. This is a sharp prepared-history restriction, not an invariant asserted for the actual blank orbit.

## Prepared two-odd examples (sharpness)

For every J>=33 with J=6 mod 9, set

    c=(2J+15)/9, delta=2J+5-2c,
    h=4*2^J+J-delta.

Then c is positive odd, delta is odd and J+3<=delta<=2J+4. Thus h is a genuine even entry from a level-(J-1) predecessor (the predecessor formula in AlternatingEvenReturnRigidity.md). Its first odd exit has m=s=0 and

    a=J+1, C0=9, b0=3c=(2J+15)/3,
    x0=9*2^(J+1)+b0, k0=J+1.

The second odd exit has m=t=0: the deficit q=(2^(k0+4)+v0-x0)/2 is odd because (v0-b0)/2=(v0-4)/3 is odd, and its P=(2^(k0+4)+v0-q)/2 is odd because q=3v0 mod 4. Thus x1=(3/4)(x0+2^(k0+4)+v0) equals

    x1=75*2^(J-1)+(2J+9), k1=J+2.

Indeed C1=3(9+16)=75, and the positive deficit at level k1 is

    2^(J-1)(128-75)=53*2^(J-1).

Since 53<=2J+9, the next exit is even, after J-1-floor(log2(2(2J+9)/53)) resets. The strict budget holds for all sufficiently large J (W=4 and U polynomial). These examples are genuine prepared E-O-O-E histories and show that three, rather than two, odd exits is the sharp threshold in the long-gap theorem.

The blank-root cutoff 50,000 and Canonical37 roster are unchanged.
