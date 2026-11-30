# Quantitative separation of high-valuation events and even returns in #746

**Status:** new paper theorem, non-effective where the rational p-adic Subspace Theorem is used; elementary for the even-entry direction. The exact terminal even-deficit band in [TernarySuffixSource.lean](TernarySuffixSource.lean) passed the focused pinned original-source [CI 46359049292](https://github.com/FlareZ123/bb6/actions/runs/46359049292), source commit `cd2a425a7cec0541de5efd5aa006d0a7c57759ba`. The following strengthened numerical inequalities are not themselves kernel-checked. No blank-root decision or global Cover follows.

## 1. Height-budget sparse dyadic lemma

This strengthens lemma (S) in [SublinearFatalValuations.md](SublinearFatalValuations.md#1-sparse-dyadic-sum-lemma). Suppose along K→∞ a nonzero integer Z has a representation

    Z = sum_{i=1}^m c_i 2^(e_i),    e_i≥0,
    e_i=O(K),    log max(1,|c_i|)=O(K),

with fixed m. All constants in O may depend on the family. Then, uniformly on any such bounded family,

    v3(Z) log 3 ≤ sum_i log max(1,|c_i|) + o(K).          (S*)

Proof by induction on the number of nonzero summands. For one summand the assertion is immediate. If false, choose a sequence along which the left side exceeds the sum of logs by at least epsilon K, with epsilon>0 fixed. Pass to a subsequence with fixed support. Put X_i=c_i 2^e_i. At infinity and 2 use the coordinate forms, and at 3 use the independent forms sum_i X_i, X_2,...,X_m. As in (S), the product of their absolute values is at most exp(-epsilon K), since |X_i|∞ |X_i|₂≤|c_i| and |X_i|₃≤1. The maximum integer norm is exp(O(K)); hence the rational p-adic Subspace Theorem gives finitely many proper rational subspaces containing these vectors. On an infinite subsequence choose a fixed nonzero integer linear dependence sum_i d_i X_i=0. For d_j≠0,

    d_j Z = sum_{i≠j}(d_j-d_i)c_i 2^e_i.

The left side is nonzero; the new coefficients have a total logarithmic budget at most the old budget plus O(1) (fixed multipliers, and one term removed). Multiplying Z by d_j changes v3 by O(1). The inductive hypothesis contradicts the same fixed positive linear excess. This proves (S*), including cancellation or repeated exponents. The formulation with primitive integer vectors is equivalent here: dividing by the common gcd can only decrease the product of local forms, while also decreasing the maximum norm. No uniform *effective* error term is asserted.

## 2. Explicit asymptotic lower bound on cost before any even level exit

Use the aggregate exact envelope (B) of [TernarySuffixBudget.md](TernarySuffixBudget.md):

    2^H x = d 3^(T+S)+B 2^K+C,
    K≤k≤K+H, H=N+S,
    0≤C≤3^S 2^N v(k),   v(k)=2k+5.

Here x0=d3^T is the initial level-K coordinate, d positive, T=v3(x0), and N,S are the sums of n=m+1 and a=t+1 for odd exits (a=0 for even). All subsequent completed successful level exits are allowed. Consider a family K→∞ with H=O(K); if H/K is unbounded, the linear lower bounds below are automatic along that subsequence. Write lambda=log₂3.

A next even level exit, after n additional same-level/exit resets, has the exact source band

    x+2^n q=Q(k), Q(k)=2^(k+4)+v(k), v(k)<q≤2v(k).

Therefore

    d 3^(T+S)=D 2^K-q 2^(H+n)+U,
    0<D=2^(H+k+4-K)-B≤2^(H+k+4-K),
    U=2^H v(k)-C.

The dyadic exponents are O(K), including H+n because 2^n q<Q(k). The coefficient logarithmic heights in base 2 satisfy

    log₂ max(1,D)≤H+k-K+4,
    log₂ max(1,q)=O(log K),
    log₂ max(1,|U|)≤N+lambda S+O(log K),

where 2^H≤2^N3^S. Apply (S*) and divide by log 2:

    lambda(T+S) ≤ H+k-K+N+lambda S+o(K).

The S contribution cancels exactly, giving the stronger necessary inequality

    lambda T ≤ H+N+(k-K)+o(K).                         (Q1)

Direct fatality gives the same bound by the two-term identity with the positive remainder C+2^H(2k+3) in place of U. Since N≤H and k-K≤H, in either case

    H ≥ (lambda/3) T-o(K).                             (Q2)

In particular for T≥eta K the limiting lower bound on H/K is at least eta log₂(3)/3, rather than merely some unspecified positive delta(eta). The next even exit's potentially huge depth n is not charged to H. The stronger (Q1) is preferable for actual paths: accumulated odd valuation counts only once through H and the level advance, not as additional ternary coefficient height.

## 3. Joint tradeoff for the next odd exit (including its same-level depth)

For the next odd exit at level k, after n=m+1 same-level/exit depth, let P=2^t d1 be its exact parameter in [6*2^k+1,8*2^k-1]. The source deficit identities, as in [ResonanceStreakLogarithmicBound.md](ResonanceStreakLogarithmicBound.md), are

    x+2^n q=Q(k), q positive odd,
    2P+q=Q(k).

Consequently q=v(k)+2^(t+1)c with c=(8*2^k-P)/2^t a positive integer (since t≤k). As 2^n q<Q(k)<2^(k+5), one has n+t≤k+3, and c<2^(k+4-n-t). Substitution compresses the entire path to four dyadic monomials:

    d 3^(T+S) = D 2^K-v(k)2^(H+n)
                  -c 2^(H+n+t+1)+U,
    D=2^(H+k+4-K)-B, U=2^H v(k)-C.

All exponents are O(K); D is allowed either sign, but |D|≤2^(H+k+5-K) since B2^K≤2^H x<2^H Q(k). Thus by (S*) the extra coefficient cost is at most k+4-n-t+O(log K). Cancellation of lambda S again yields

    n+t ≤ k-lambda T + H+N+(k-K)+o(K).                 (Q3)

This is a quantitative combined depth/valuation constraint, not just exclusion of near-maximal n or t. In particular if the initial entry is the child of an odd reset of source level J and valuation t0, its strict source band implies

    K=J+(lambda-1)t0+O(1),    T≥t0+1.

Indeed x0=3*(3/2)^t0 P0 with P0 between 6*2^J and 8*2^J, and the level bands bound x0/2^K between positive absolute constants. For any subsequent successful chain of cost H=o(J), (Q3) gives

    t0+n+t ≤ J+o(J).

This also applies to consecutive odd exits by taking H=0, and remains valid with a growing number of intervening cheap mixed exits. At near-maximal t0=J-o(J) both n and t are o(J). No assumption about d1 being a bounded-height integer was needed.

## 4. Elementary reverse direction: from an even entry to a high odd valuation

Let a genuine even level exit enter level J≥512. Its first following odd exit has s≤log₂(J+2) and positive-residue decomposition x0=2^a C0+b0, with a≤J+1, 2^a≥2^J/(J+2)^2, b0≤3(J+2)^2, C0 odd and divisible by 3, 0<b0 divisible by 3. This is the exact first-child construction in Agent 7's [AllValuationEvenParentFatalExclusion.md](../agent7-746-bitsweep/AllValuationEvenParentFatalExclusion.md). Follow r further consecutive odd exits with aggregate H=sum(m_i+t_i+2). Let k,x be the resulting entry; set L=ceil(log₂(J+2)).

For H≤J/10, the exact positive envelope in [OddStreakPrecisionBudget.md](../agent7-746-bitsweep/OddStreakPrecisionBudget.md) gives

    x=2^A C+b, A=a-H≥J-2L-H>0,
    k≤J+L+2+H≤2J,
    0<b≤2^H max(3(J+2)^2,6v(k))=2^H*3(J+2)^2.

The exponent A≤k+3, and C is odd and divisible by 3: inductively each numerator update multiplies the old odd C by an odd power of 3 after adding a multiple of 2, since the initial a≤J+1 and every source level exceeds J. Also 3|b. Put v=2k+5, R=2^(k+4-A), and Z=Q(k)-x=2^A(R-C)+v-b. Here b+v≤4(J+2)^2 2^H, v≤(J+2)^2, and

    (b+v)(2v+1) < 2^(H+4L+4) < 2^A,

since 2H+6L+4<J for J≥512 and H≤J/10 (the inequality holds at 512 and is preserved as J grows, e.g. L≤log₂(J+2)+1).

### Next successful even level exit

If b≠v, the deficit equation Z=2^n q with v<q≤2v gives n<A and 2^n≤|b-v|, by reducing modulo 2^min(n,A). Hence the positive integer b+2^n q-v is divisible by 2^A but is smaller than (b+v)(2v+1)<2^A, impossible. So **any even return under the cheap preceding budget requires exact primary resonance b=v**. At resonance Z=2^A(R-C) with R-C positive odd. Thus n=A-v2(q), and v2(q)≤log₂(2v)≤2L+1. The even-return total cost satisfies

    H+n ≥ a-2L-1 ≥ J-4L-1.                           (D1)

Also 3|v, so k≡2 (mod 3) and the new even-entry level k+1 is divisible by 3. The odd core R-C is a 3-adic unit, so q is not divisible by 3. This generalizes the one-odd primary-resonance criterion in [AlternatingEvenReturnRigidity.md](AlternatingEvenReturnRigidity.md) to arbitrarily many prior odd exits with small aggregate cost. There is no claim that even returns are always impossible: the known prepared one-odd resonant families satisfy (D1).

### Next successful odd level exit

Let n=m+1 and q=Z/2^n be its positive odd deficit. The exact source identities are those in section 3. If b≠v, n<A and 2^n≤|b-v| as above. The odd equation gives

    2^(n+t+1)d1 = x+(2^n-1)Q(k).

Its residue modulo 2^A is the positive integer b+(2^n-1)v, bounded above by (b+v)(v+1)<2^(H+4L+4)<2^A. Therefore n+t+1 is its 2-adic valuation, and t<H+4L+4.

If b=v, then n=A exactly, since R-C is odd and q is odd. The deficit q<2^(k+5-A), and the strict parameter band gives 0<(q-v)/2=8*2^k-P<2^(k+1). Thus t=v2((q-v)/2)≤log₂((q-v)/2)<k+4-A≤2H+3L+6. Both cases imply

    t ≤ 2H+4L+4.                                      (D2)

(The resonance bound is no larger because L≥2.) Consequently any outgoing valuation that is a positive fraction of J requires linear preceding cost, **even if the same-level depth of the high-valuation exit is uncharged**. If H>J/10 there is already linear preceding cost. The first odd exit itself has s≤L.

These bounds together show a two-sided necessary separation: large fractional odd valuations are linearly expensive to reach from an even entry, and are linearly expensive to leave towards an even return or fatality. The bounds permit indefinitely accumulating cost; they do not supply a global Lyapunov function or resolve the authentic orbit. Existing #746 blank-root cutoff 50,000 and Canonical37 roster are unchanged.
