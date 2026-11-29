# Rigidity and finite length of alternating even–odd–even returns in #746

**Status:** new elementary paper theorem over the exact source reset equations; not yet a kernel-checked original-machine theorem. It strengthens the known no-two-consecutive-even-level-exits result: E-O-E and E-O-E-O-E are genuinely possible at arbitrarily large prepared levels, but **E-O-E-O-E-O-E is impossible** once the first even entry is at level J>=32. This is a restriction on prepared trajectories as well as the authentic trajectory, not a blank-root decision.

## 1. Exact characterization of a one-odd even return

Let a genuine even level exit enter level J>=32. Write the height deficit D0=8*2^J+J-h. The source even-entry theorem gives

    D0=4*2^J+delta, J+3<=delta<=2J+4.

The next level exit is odd (existing no-consecutive-even theorem). Let m be the number of same-level even resets before that odd exit, t the odd valuation, e=delta/2^m odd and c=J+(5-e)/2. The exact first-odd-child decomposition in Agent7's [AllValuationEvenParentFatalExclusion.md](../agent7-746-bitsweep/AllValuationEvenParentFatalExclusion.md) is

    t=v2(c), 2^t<=J+2,
    x=2^a C+b,
    a=J+1-m-t, C=3^(t+1)(2^(m+2)-1), b=3^(t+1)c/2^t.

Here C is positive odd, 3 divides C,b, b>0, a>0, and Q=2^a>16(J+2)^3. Let L be the odd child level, v=2L+5. Then J+1<=L<=2J, L<=J+t+2, and b<=3(J+2)^2.

At the child level the positive coordinate deficit is

    Z=16*2^L+v-x=Q(M-C)+(v-b),
    M=2^(L+4-a).

The exact even reset at this level halves Z. Since x is odd, Z is even. Write Z=2^w D with D positive odd, w>=1. A same-level even run ends with an even level exit if and only if D<=v: while at level L, an even step is possible exactly while the current deficit is divisible by 4, and the level changes exactly when the new deficit is <=2v. If D>v, the last reachable even-run deficit 2D is still >2v and the next reset is odd. If D<=v, the trajectory crosses the next level before or at that point. Direct fatality at the odd child is already excluded by the first-odd theorem.

If b!=v, then 0<|v-b|<Q, w=v2(v-b)<a and 2^w<=|v-b|. Since M is even and C odd, M-C is odd; positivity of Z and |v-b|<Q imply M-C>=1. Therefore

    D >= (Q-|v-b|)/|v-b| > v,

where the strict inequality follows from Q>16(J+2)^3>=|v-b|(v+1). Hence an E-O-E return is possible only in the **exact primary resonance** b=v. In that case Z=2^a(M-C), so it is possible precisely when

    b=v, 1<=M-C<=v.                              (1)

In particular 3^(t+1) divides v, since c/2^t is an integer. The odd part M-C is a unit mod 3 because C is divisible by 3 and M is a power of 2, whereas v is divisible by 3. Thus M-C cannot equal v and the following even exit cannot be fatal.

This criterion concerns *all* one-odd even returns from genuine even entries, not just final fatal exits.

## 2. Only two possible types of resonance

For J>=32, the condition b=v forces either

    m=1, t=0;             or            m=0, t>=1.        (2)

Indeed m>=2 implies e<= (2J+4)/4=(J+2)/2, so c>= (3J+8)/4. Then b>=3c>= (9J+24)/4; in fact b>=3*(3/2)^t*(3J+8)/4, while v<=2J+2t+9. At t=0 the lower bound exceeds the upper for J>12. As t increases by one, the lower bound is multiplied by 3/2, and the upper increases by 2; the lower remains larger. Thus m>=2 is impossible. For m=1, c>=(J+3)/2; if t>=1 then b>=9(J+3)/4 > 2J+2t+9 at t=1 for J>=32, and the same growth comparison excludes larger t. For m=0,t=0, delta>=J+3 gives c<=(J+2)/2, so b<=3(J+2)/2<2J+7<=v. This proves (2).

For m=1,t=0, one obtains a=J, C=21 and L=J+1 from the t=0 child band. Hence v=2J+7, c=v/3, e=(2J+1)/3, delta=2e, M=32, D=M-C=11. Resonance is possible exactly for J=1 mod 3; for all J>=32 in that class the delta interval, e odd, c odd and D<=v are satisfied.

For m=0,t>=1, a=J+1-t, C=3^(t+2), and (1) selects the corresponding exact child level L and divisibility 3^(t+1)|2L+5. The formula for delta is

    delta=2J+5 - 2^(t+1)*(2L+5)/3^(t+1).

The exact entry-band and D<=v constraints must still be enforced. No claim that every choice of t satisfies them is made.

## 3. The next even-entry deficit

At resonance let D=M-C (positive odd <=v). The current child deficit is 2^a D. If the following even exit occurs after n>=1 even resets (including the exit), put ell=a-n. It is the unique integer satisfying

    v < 2^ell D <= 2v, ell>=1.

Equivalently ell=floor(log2(2v/D)). The child at the new level J'=L+1 is y=16*2^L+v-2^ell D. Its height deficit has the next exact even-entry form

    8*2^J'+J'-(y-5)/2 = 4*2^J'+delta',
    delta'=1+2^(ell-1)*D.                         (3)

This is an explicit low-dimensional return map for all one-odd even returns, with the long same-level even run eliminated. It includes the integer parity conditions: ell>=2 makes delta' odd (so the next m'=0); ell=1 makes delta' even.

## 4. Consecutive one-odd returns force strictly increasing valuations

Consider any finite or infinite chain of one-odd even returns starting from an even entry J_0>=32. For the i-th return let J_i be the even-entry source level, L_i the odd child level, t_i its odd valuation, and Delta_i=L_i-J_i>=1. Then J_(i+1)=L_i+1 and every v_i=2L_i+5 is divisible by 3^(t_i+1).

For two successive returns,

    v_(i+1)-v_i = 2(Delta_(i+1)+1).

Hence

    3^(min(t_i,t_(i+1))+1) | Delta_(i+1)+1.        (4)

Also Delta_(i+1)<=t_(i+1)+2, and if t_(i+1)=0 then Delta_(i+1)=1 (exact t=0 child band). Thus t_(i+1)=0 is impossible, as (4) would require 3|2. If 1<=t_(i+1)<=t_i, (4) would imply

    3^(t_(i+1)+1) <= t_(i+1)+3,

false for every positive integer t_(i+1). Therefore

    t_(i+1)>t_i,
    t_(i+1)>=3^(t_i+1)-3.                         (5)

The second inequality follows from (4) and the level-gap upper bound. When t_i=0 the strict inequality still gives an increase; for all t_i>=1, (5) is exponential growth. This deduction does not require the m,t classification in section 2, only the necessary resonance and source level gap.

In particular, if there are i+1 returns indexed 0,...,i, then i<=t_i and

    3^(t_i+1) <= v_i
      = v_0+2 sum_(j=1)^i(Delta_j+1)
      <= v_0+2i(t_i+3)
      <= v_0+2t_i(t_i+3).                         (6)

For fixed initial v_0, (6) bounds t_i effectively. It fails for all sufficiently large integers t_i because the exponential dominates the quadratic. The strict increase alone proves that the alternating chain is finite. Together with (5), the number of successive one-odd even returns is at most an iterated-logarithmic function of v_0. An explicit computable length bound is obtained by choosing an integer U such that 3^(U+1)>v_0+2U(U+3) and the inequality persists for all larger integers (e.g. U>=3 suffices for monotonic domination once true), then iterating s -> max(s+1,3^(s+1)-3) from s=t_0 until s>=U. No orbit simulation is needed.

Since every high-level even exit is followed by an odd exit, this proves that an infinite successful reset trajectory with infinitely many even level exits must have **infinitely many gaps containing at least two odd level exits**. It rules out all eventually strictly alternating E/O level itineraries, regardless of same-level run depths.

## 5. Stronger theorem: three consecutive one-odd even returns are impossible

Suppose there are three consecutive returns, indexed i=0,1,2. Write T_i=t_i+1, d_i=Delta_i+1 and e_i=ell_i-1, so v_(i+1)=v_i+2d_(i+1) and

    v_i/2 < 2^e_i D_i <= v_i,       D_i=M_i-C_i.

By (5), t_1>t_0 and t_2>t_1. In fact t_1>=2. If t_1=1, section 2 forces m_1=0, so its resonant child is x=27*2^J1+v_1, which lies at L_1=J_1+1: v_1<=2J_1+11 and J_1>=32 make the upper seam at 32*2^J1-2J_1-7 strictly larger. Thus d_1=2, contradicting the divisibility by 3 in (4). We have

    T_1>=3, T_2>=3^T_1-2, d_i<=T_i+2.

Moreover d_1<2^(T_1-1). For T_1>=4 use d_1<=T_1+2<2^(T_1-1). For T_1=3 we have t_1=2,m_1=0 and x=81*2^(J_1-1)+v_1, which is at L_1=J_1+2 (the exact lower and upper bands follow from J_1>=32). Hence d_1=3<4.

The next resonant entry after either of the first two returns has positive valuation and therefore m_(i+1)=0 by (2). Combining its exact c-formula and (3) gives a crucial **binary congruence**:

    v_i+1 = 2^e_i D_i + 2^T_(i+1) * (v_(i+1)/3^T_(i+1)),   i=0,1.     (7)

Indeed the next c satisfies 2c=2J_(i+1)+5-delta' = v_i+1-2^e_i D_i, and b=v_(i+1) forces c=2^t_(i+1)v_(i+1)/3^T_(i+1).

Both e_0 and e_1 must be large because the third odd valuation is large. At any resonance, x=2^a C+v in the source band of L, with Q=2^a>2v. The lower band implies Q(C-M/2)>=-2v+2; since M/2 is an even integer and C is odd, C>M/2, so D=M-C<C. By (2), C=21 if m=1,t=0, and C=3^(T+1) otherwise. Thus

    D_0,D_1 <= 7*3^T_1.

Since v_2>=3^T_2 and d_i<=T_i+2,

    v_0,v_1 >= 3^T_2 - 2(T_1+T_2+4) > 3^T_2/2.

The last inequality follows from T_2>=25 and T_1<T_2, by exponential domination of 4T_2+8. Consequently

    2^e_i > v_i/(2D_i) > 3^(T_2-T_1)/28 > 2d_1,  i=0,1.

For the last inequality, T_2-T_1>=3^T_1-T_1-2>=T_1+3 for T_1>=3, and 3^(T_1+3)>56(T_1+2)>=56d_1, by the base T_1=3 and induction.

Let B=v2(2d_1)+1. From d_1<2^(T_1-1) we have B<=T_1<T_2; from 2^e_i>2d_1 we have e_i>=B. Thus (7) implies

    2^B | v_0+1,       2^B | v_1+1.

Subtracting forces 2^B | v_1-v_0=2d_1, contrary to the definition of B. **There cannot be three consecutive one-odd even returns at any J_0>=32.** No logarithmic-form theorem or finite cutoff is required.

In particular the exact high-level exit language forbids both EE and EOEOEOE. Among any three consecutive gaps between high-level even exits, at least one contains two or more odd exits. This is stronger than the iterated-log growth bound in section 4.

## 6. Infinite prepared examples establish sharpness

For every J>=32, J=1 mod 3, take delta=(4J+2)/3, h=4*2^J+J-delta. It is a genuine even entry: the predecessor H=4*2^J+J-2delta+1 lies in the strict level-(J-1) source band, H+J-1 is even, and its even reset is h. The delta interval holds directly for J>=7.

Here m=1, c=(2J+7)/3 is odd, t=0, and the odd child at L=J+1 has coordinate

    x=21*2^J+2J+7,
    16*2^L+2L+5-x=11*2^J.

Thus the next level exit is even, after J-floor(log2(2(2J+7)/11)) even resets. This is a genuine E-O-E pattern with a same-level run of length J-O(log J). The final even child is nonfatal since D=11!=2J+7. The family is prepared, not asserted to arise from the blank root.

Two consecutive one-odd returns are also attainable. Take any integer s>=0 and set

    e=13+18s, n=(11*2^e+5)/19,
    v_0=27n-6, J=(v_0-7)/2.

The quotient n is a positive odd integer: 2^13=3 mod19, 2^18=1 mod19, and 11*3+5=38. Then v_0 is odd, divisible by 3, and J=1 mod3. At s=0, J=64024; all larger s give larger J. Use the prepared m=1,t=0 family above, whose first D_0=11. Since

    11*2^e=19n-5, v_0=27n-6,

we have v_0/2<11*2^e<v_0, so the next even-entry delta is 1+11*2^e=19n-4. The next level is J'=J+2, with 2J'+5=v_0+2=27n-4. Its delta is odd, so m'=0, and 2c'=2J'+5-delta'=8n. Thus c'=4n has t'=2; its child at L'=J'+2 has b'=27n=v_0+6=2L'+5. Its large coefficient C'=81 and M'=128 give D'=47<=v', so the next even exit occurs. All entry-band constraints follow from the preceding genuine exit, and all the displayed valuations and child bands are exact. This yields infinitely many prepared EOEOE patterns. The maximum of **two consecutive one-odd returns** is therefore sharp, even with unbounded levels and same-level run lengths.

These examples are prepared histories, not claimed authentic blank-root histories.

## Scope

The sharp forbidden-pattern theorem is independent of the real and p-adic logarithmic-form estimates used elsewhere in the dossier. All arithmetic after the source even-entry decomposition is elementary, so the return-map and growth theorem are suitable for a source-connected Lean proof. It does not rule out aperiodic trajectories or arbitrarily long odd streaks; the original-source fatal-index cutoff 50,000 and the global Canonical37 frontier are unchanged.
