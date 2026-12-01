# F321: affine near-Far offsets have no periodic resonance

Agent 2, 2026-12-01. Paper theorem using the exact virtual inverse correspondence of [MovingTargetVirtualExact.lean](../agent31-f321-reset-history/MovingTargetVirtualExact.lean) and the finite-denominator-assisted [VirtualAperiodicity.md](VirtualAperiodicity.md). Not yet kernel-accepted. In contrast with arbitrary affine producer rays (Agent31's [AffineRayResonance.md](../agent31-f321-reset-history/AffineRayResonance.md)), the near-Far strip considered here has no positive, phase-compatible periodic resonance.

Let phi=(1+sqrt(5))/2 and alpha=log_2(phi). Fix an integer slope m>=0. For K>=2 and B>=0, consider pairs (k,b) with 0<=k<=K, |b|<=B, s=mk+b>=0, s=0 mod 3. Restrict to those satisfying the source producer strip, i.e. 7A+42k+58=2^(24k+25), D+2s=3A+1 and A+1<=D.

**Theorem.** The number of pairs in this range for which (A,D) occurs on the authentic source orbit is O_m((B+1) K^alpha). In particular for every fixed affine offset, the admissible producer parameters have density zero. The same holds for the union of offsets |b|<=K^beta whenever beta<1-alpha, at any fixed slope m. This does not imply absence of every producer, nor an orbit decision.

A stronger quantitative version: for absolute constants C1,C2, the pair count is at most

    C1 (B+1) K^alpha
    + C1 K^alpha (B+m+1)^(1-alpha) * 2^[C2 (m+12)^alpha].

Consequently the union over 0<=m<=c(log K)^(1/alpha) and |b|<=K^beta still has density zero for a sufficiently small positive c depending on beta<1-alpha. All bounds count parameter pairs/triples, not machines.

## 1. Congruence and the coefficient-controlled code

A source visit implies a legal virtual path crossing weight L<=24k+18, by the exact source bridge. The initial virtual coordinates are

    x=42k+44,
    y=14(m+9)k+146+14b,
    N=x+y=14(m+12)k+190+14b.

Every H increases N by 7 and divides y by 2, every F increases N by 42 and maps y to (y+3N+168)/4. For a word of weight p, let Q be its low-to-high binary code (H=0,F=11), J its affine constant as in VirtualAperiodicity.md. Exact iteration gives

    2^p y' = y+QN+7J
            = 14 C k + 146+190Q+14(1+Q)b+7J,
    C=(m+9)+(m+12)Q.

J is even: each F adds (3S+24)2^i, where i is preceding weight and S preceding cost. At i=0, S=0; at i>0 the power of 2 supplies evenness. Thus integrality forces

    7 C k + 7(1+Q)b + 73+95Q+7J/2 = 0 mod 2^(p-1).       (*)

For m even, C is odd, so every word determines one k residue for each b. For m odd, d=m+12 is odd and a=m+9=d-3 is even. The condition v2(C)>=j forces the first j bits of Q to equal the first j digits of -a/d in Z_2. Write r/q=a/d in reduced form. Then q is odd, 0<r<q and the digit expansion of -r/q is purely periodic, with period t=ord_q(2): its repeating low-to-high word is the t-bit encoding of r(2^t-1)/q. It starts with 0 since a is even. If j>=1, C even also implies Q even, so 1+Q is odd.

## 2. Bound on feasible coefficient agreement

For any witness word let v=min(v2(C),p-1). For each full prefix of weight i<=v, its code Q_i agrees with Q modulo 2^i. Hence 2^i divides (m+9)+(m+12)Q_i. The slope of its virtual y-coordinate is the integer 14[(m+9)+(m+12)Q_i]/2^i. Its virtual x-slope is also integral because the rank slope 14(m+12) is unchanged.

Choose a nonnegative reference parameter k0 with s0=mk0+b>=0 and s0=0 mod 3. Existence follows from the witnessed k; if no residue class exists there are no eligible pairs. For m=0 choose k0=0; for m>0 take the least nonnegative integer >=max(0,ceil(-b/m)) in the required residue class modulo 3 (or the least such integer when all residues work). Then k0<=max(0,ceil(-b/m))+2 and s0<=max(0,b)+3m. In particular its starting rank N0 is at most C0(B+m+1) for an absolute constant C0 (e.g. C0=1000).

Every full prefix of weight i<=v that is integral at k is integral at k0: the difference of the endpoint coordinates is the corresponding integer slope times k-k0. Starting coordinates at k0 are positive and all rational virtual maps preserve positivity. Endpoint integrality at every full prefix ensures each division guard, since H has output y/2 and F has output x/4. The extra parity phase is not needed here. Also y0=126k0+146+14s0 is nonzero modulo 3.

If the purely periodic coefficient code is not an infinite concatenation of H=0,F=11, an odd run of ones ends within its first two periods, so v<2t. If it is such a concatenation, its first period starts with zero and can be tiled without crossing the boundary. All full periods among the first v bits of the witness word therefore form a legal repeated virtual word at k0. Set n=floor(v/t) and let S be the period rank cost in units of seven; S<=3t. For n>=2, the quantitative repetition theorem gives

    2^[t(n-2)] <= 2(N0+14S).

It follows that

    v < 3t + log2(2(N0+42t)).

The same loose bound holds for n<2 and for an illegal periodic code. In particular, for fixed m, v<=log2(B+1)+C_m. This is a finite uniform bound on the coefficient valuation relevant to counting, not a bound on the total weight of a general path. Crucially, arbitrary affine rays may have intercept resonance, whereas here any such indefinitely integral period would be an infinite positive virtual path with y nonzero mod 3, forbidden by VirtualAperiodicity.md.

## 3. Sublinear dependence on the slope denominator

For m odd put ell=ceil(log2 q). In the first v agreeing bits, every length-ell substring has even interior runs of ones. Removing at most one 1 at each boundary gives a tile string 0/11. There are at most 4 F_(ell+1) <=4 phi^ell such strings (F is Fibonacci, F_0=0,F_1=1). The reversed strings from consecutive positions in the purely periodic expansion are the binary prefixes of rotations of r/q. Rotations at distinct positions modulo t have distinct numerators over q; their spacing is at least 1/q>=2^-ell, so cannot share a half-open dyadic interval of length 2^-ell. Consequently, with A_ell=4 F_(ell+1),

    min(t,max(0,v-ell+1)) <= A_ell.

If t>A_ell, this gives v<=A_ell+ell-1. Otherwise apply Section 2 with t<=A_ell. Since q<=m+12 and N0<=1000(B+m+1), the result in both cases is

    v <= log2(B+m+1) + C (m+12)^alpha

for an absolute C. (The additional log2(m+12) and constants are absorbed in the second term.) The even-m case has v=0.

## 4. Counting the words and pairs jointly

Choose the least positive even L with 2^L>K, so 2^L<=4K. Exclude the O(log K) small k with 24k+18<L from the counting argument, allowing all 2B+1 offsets for them. Every remaining genuine visit has a first-crossing word of weight p=L or L+1. The number of words at a fixed weight p is F_(p+1)=O(phi^p).

For each word, the modulus in (*) is M=2^(p-1)>=2^(L-1)>K/2. If v=0, each b has at most three k in [0,K]. If v>=1 then 1+Q is odd: reducing (*) modulo 2^v gives one b residue, hence at most (2B+1)/2^v+1 eligible b. For each such b, the linear congruence in k has 2^v solutions modulo M and at most 3*2^v solutions in [0,K]. This includes v=p-1, where the equation may constrain only b. Thus the number of pairs for a word is O(B+1+2^v).

For each j>=1, the words whose v>=j share the prescribed first j bits. The number of completions to weight p is O(phi^(p-j)): the prefix either ends on a tile boundary or has one forced residual 1 of an F tile. In the bound below include only words that actually have at least one eligible integral witness; Section 2 applies uniformly to each such word with |b|<=B. Let V be the maximum v among these words (zero if there are none). Summing by valuation layers yields

    sum_w 2^v
      <= O(phi^p) + sum_(j=1)^V 2^(j-1) O(phi^(p-j))
      = O(phi^p (2/phi)^V).

For fixed m, Section 2 gives (2/phi)^V=O_m((B+1)^(1-alpha)), bounded by O_m(B+1). The two crossing weights and the small-k allowance therefore give O_m((B+1) K^alpha) pairs. For varying m, Section 3 instead yields the stronger explicit bound in the theorem statement after enlarging the absolute constants. Summing over polylogarithmically many m<=c(log K)^(1/alpha) adds only polylog factors. Choose c so C2 c^alpha (with log taken in base 2) is smaller than the positive margin 1-alpha-beta(1-alpha); then both exponents are strictly below 1. The small-k allowance is absorbed since log K=O(K^alpha).

## 5. Source scope and next use

The theorem uses only necessary integrality of a finite exact virtual prefix. It therefore applies regardless of the number or length of preceding source epochs or Far moves. The positive reference trick removes the resonance exception on this entire family, including odd slopes with legal rational binary periods. It preserves the same growing-intercept exponent beta<1-alpha as the fixed-slope rational ray result, without enumerating every intercept separately or requiring uniform bounded intercept valuations.

This is a source-specific sparsity theorem, not a proof that the actual source avoids the surviving sparse parameters. It does not settle offsets of exponential size (general MiddleOdd), nor FarOne at every k. The quantitative nonperiodicity input contains an explicit finite computation, not a Lean theorem. Do not treat this paper proof as a new accepted source Cover.