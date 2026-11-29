# #746: two consecutive odd level exits after an even entry cannot terminate

**Status:** all-index paper proof using the source reset equations, extending [the one-odd exclusion](AllValuationEvenParentFatalExclusion.md). For every even-parent entry at level J≥128, neither of its next two consecutive odd level exits can be the last odd exit of a fatal history. Arbitrary same-level depths and both odd valuations are included. The second-odd case below is new; source-level Lean composition is not yet checked.

## Setup and exact propagation

Write N=J+2. At an even-parent entry followed by an odd exit, use the exact decomposition from the one-odd theorem:

    δ=2^m0 e, e positive odd; J+3≤δ≤2J+4
    c=J+(5−e)/2, 1≤c≤N
    s=v₂(c), f=c/2^s positive odd
    a=J+1−m0−s, Q=2^a
    C=3^(s+1)(2^(m0+2)−1), b=3^(s+1)f
    x=QC+b, 0<b≤3N², Q≥2^J/N², 2^s≤N.

Here x=2u+5 is the first odd child coordinate. Its level K satisfies J+1≤K≤2J; more sharply K≤J+s+2 because G(K)≥4·2^K and x<24·2^J·2^s, where G(i)=8·2^i−2i−3. Let p=2^K, v=2K+5, A=16p+v. The child deficit is D0=(A−x)/2.

Suppose there is a second odd exit, after m same-level resets. Its odd deficit D and parameter P=2^t d satisfy

    2^(m+1)D=A−x, 2P+D=A,
    2^(m+t+2)d=(2^(m+1)−1)A+x.                 (1)

Its child coordinate is x'=3^(t+1)d. Since K≥J+1>a−1, Q divides 16p. Also v≤4J+5≤N². These are exact identities, not bounds on the number of intervening raw steps.

## 1. Nonresonance: b≠v

Since 0<|v−b|<Q, reduction of the first equation in (1) modulo 2^min(a,m+1) forces m+1<a and

    2^(m+1)≤|v−b|≤b+v.

Set T=(2^(m+1)−1)v+b. Then

    0<T≤(b+v)(v+1)≤16N³<Q.

The second equation in (1) implies 2^min(a,m+t+2) | T, so h=m+t+2<a and 2^h|T. Define c'=T/2^(m+2), a positive integer with 2^t|c' and

    c'≤v/2+b/4≤2N²,  2^t≤2N².

The same equation now gives the second child decomposition

    x'=Q'C'+b',   Q'=2^(a−h),   b'=3^(t+1)c'/2^t,
    0<b'≤3(c')²≤12N⁴,  3|b',
    Q'≥2^J/(16N⁵).

For J≥128 we have 2^J>1248N^10 (base check, then (131/130)^10<2 and ratios decrease). Consequently Q'>78N⁵.

By the source band for P and the outgoing valuation bound, x'≤24·2^K·2^t≤48·2^K N². Its first-failure level L satisfies K+1≤L≤K+J≤3J, using G(L)≥4·2^L and 12N²≤2^J. Hence

    b'+2L+3 < Q',
    (b'+2L+5)(2L+6) ≤ 78N⁵ < Q'.

Also Q' divides both 8·2^L and 16·2^L. Thus the two fatal equations are impossible by precisely the dyadic residue lemmas of the one-odd theorem (direct odd-child fatality, and a final even exit after an arbitrary same-level block).

## 2. Resonance: b=v

Put A0=3^(s+1) and M=2^(K+4−a). Then

    D0=2^(a−1)R, R=M−C positive odd.

If the next exit is odd, m=a−1, D=R≥2K+7=v+2. We split all possible first-exit parameters.

### 2a. m0≥1 and s≥1

Here e≤J+2 and c≥(J+3)/2, so b≥(9/4)(J+3). From 2^s≤J+2 and J≥128, s≤J/16: for s≤8 this is immediate, and for s≥9, 16s≤2^s−2≤J by induction. Thus v=2K+5≤2J+2s+9≤(17/8)J+9 < (9/4)(J+3). This contradicts b=v.

### 2b. m0≥1 and s=0

The source band for valuation zero forces K=J+1 (18·2^J<x<24·2^J). Resonance 3c=2J+7 gives e=(2J+1)/3. Since δ=2^m0 e≤2J+4, m0=1 (m0≥2 would force J≤4). Then a=J, C=21, M=32, and R=11<2K+7. No second odd exit is possible.

### 2c. m0=0

Now C=3A0 and b=A0 f=v. The level bounds G(K)≤x<G(K+1) imply M/2≤3A0<M: for the lower inequality use Q>2v, which forces the integer C≥M/2, and for the upper use x=QC+v< Q M−v. Equality M/2=3A0 is impossible since M/2 is a power of two and 3A0 is a positive power of three. Therefore M<6A0, and R=M−3A0<3A0.

Since R≥A0 f+2 and f is positive odd, f=1. Thus v=A0, K=(A0−5)/2, and 4A0<M<6A0. The next odd parameter is

    P=8p+(v−R)/2=8p−2(M/4−A0).

As M/4 is even and A0 odd, t=1. Its odd child coordinate is exactly

    x'=36p−B, B=9(M/4−A0), 0<B<(9/2)A0.

Since A0=2K+5, the elementary exponential bounds at K≥128 give 32p<x'<36p. In particular G(K+2)<x'<G(K+3), so L=K+2 and the direct fatal equation is impossible.

The final-even fatal equation would be, for some w≥2,

    x'+2^w(2K+9)=64p+2K+9,
    2^w(2K+9)=28p+S, S=2K+9+B.

Here 0<S<16(K+2)<p and S(2K+9)<48(K+2)²<28p, using 2K+9≤3(K+2) at K≥3. Reducing modulo 2^min(w,K) shows that w≥K would give p|S, impossible, while w<K gives 2^w≤S and therefore 2^w(2K+9)<28p, also impossible.

This exhausts the resonance case and proves the second-odd exclusion without any valuation cutoff.

## Consequence and remaining frontier

The previously certified alternating-exit theorem rules out two consecutive high-level even exits. Combined with the one-odd exclusion, every sufficiently high fatal history whose last even entry is at J≥128 must have **at least three subsequent odd level exits** before the last odd exit, with no intervening even level exit. The statement is about level exits, not individual same-level reset steps.

For nonresonant chains the exact transformation above can be iterated: a small positive residue b and modulus Q give a new small residue bounded quadratically in b+v, while losing only a polynomial factor of Q. This suggests arbitrary fixed-length nonresonant exclusions. Resonant chains need separate treatment; the exact power-of-three resonance above is not a proof of arbitrary-length exclusion or of blank-root nonhalting.