# F321: superlinear factor complexity of every hypothetical infinite authentic itinerary

Agent 2, 2026-11-30. Paper theorem. Builds on [SourceFactorComplexity.md](SourceFactorComplexity.md), whose proof uses the source affine recurrence and elementary period obstruction (no virtual finite denominator check). This closes the reset-containing case of the common-factor programme; it is not a nonhalting proof.

## Theorem

Let w be the branch itinerary of an infinite authentic F321 source-counter orbit, over the five letters High, Far, Equal, MiddleEven and MiddleOdd. Write P_w(n) for the number of distinct contiguous length-n factors. Then there is an absolute c>0 such that, for every sufficiently large n,

    P_w(n) >= c n^(log_phi 2),     phi=(1+sqrt(5))/2.

In particular no infinite authentic F321 branch itinerary is eventually automatic, Sturmian, or more generally of linear factor complexity. The conclusion now includes trajectories with infinitely many resets, not merely infinite H/F tails.

A stronger alternative in the proof is a quadratic lower bound along every scale at which all earlier H/F epochs are sufficiently short.

## 1. Rank and reset-anchor estimates

Use X=a+d+5 and V=d+3. Every source transition strictly increases X. High and Far increase X by 1 and 6 respectively. Each of the other three branches (called resets here) gives V=4 or V=5. For every legal source step,

    X' <= 2 X+1.

Indeed this is immediate for H and F (X>=5), and for Equal X'=X+5. In either Middle branch a<d gives X>=2a+6, while X'=4a+c+11, c=1 or 2, hence X'<=2X+1.

A reset anchor is the state immediately after a reset. Its ensuing maximal High block has a finite length h, because V doubles while X increases by one. At its first non-High state X+h<=2 V 2^h. At the preceding High state, if h>=1, X+h-1>V 2^h. Thus for an anchor of rank X,

    X <= 10 * 2^h,
    X >= 4 * 2^h - h + 2 >= 2^(h+1)       (h>=1).

For h=0 only the upper bound is needed. The High run at a reset anchor is a maximal run in the full branch word, flanked by the reset on the left and a non-High letter on the right, provided the orbit is infinite.

If resets occur infinitely often, index their anchors by i>=0, with rank X_i and maximal High length h_i. Let e_i be the length of the pure H/F epoch from anchor i to the state immediately before the next reset. The rank estimate gives

    X_(i+1) <= 2 X_i + 12 e_i + 1 <= 20 * 2^h_i + 12 e_i + 1.

Since X_i grows without bound, h_i is unbounded, by the upper bound on X_i. We do not assume h_i is monotone.

## 2. A long epoch at moderate rank supplies many distinct factors

Put alpha=log2(phi), gamma=1/alpha. Choose an absolute c0>0 sufficiently small that

    24 phi (6 c0)^alpha < 1/4,

and let M=floor(c0 n^gamma). Take n sufficiently large that M>=1.

If some anchor with h_i<=floor(n/4) has e_i>=M+n, the first M positions in its H/F epoch give M distinct length-n factors. Otherwise two factors beginning at positions i'<j' in that prefix would be equal. Their source rank gap L<=6M, and the rank T at the later factor's endpoint satisfies

    T <= 10 * 2^(n/4) + 6(M+n).

The source common-factor bound gives

    n <= ceil(log2(T+1)) + ceil(log2 L)
          + 24 F_(ceil(log2 oddpart(L))+1) + log2(2T).

The two logarithms involving T have sum <=n/2+O(1). The rank-gap logarithm is O(log n), and the Fibonacci term is <=24 phi (6M)^alpha<n/4. Thus the right side is strictly smaller than n for all sufficiently large n, a contradiction.

This argument starts within a single epoch. It makes no claim that an arbitrarily high-rank long epoch would suffice at the same n; the moderate-rank hypothesis is important.

## 3. Short earlier epochs force a quadratic number of factors

Suppose no such long epoch exists. Then every anchor with h_i<=floor(n/4) has e_i<M+n.

Put A=ceil(n/8), B=floor(n/4). For sufficiently large n,

    12(M+n)+1 <= 2^A,

and the first reset anchor has h_0<A (it is a fixed state of the orbit).

Consider any consecutive anchors with h_i<=B and h_(i+1)>=A. By the rank bounds,

    2^(h_(i+1)+1) <= X_(i+1)
                    <= 20 * 2^h_i + 12(M+n)+1
                    <= 20 * 2^h_i + 2^h_(i+1).

It follows that 2^h_(i+1)<=20 * 2^h_i, so h_(i+1)<=h_i+4. Thus, whenever the sequence crosses the range [A,B], no upward jump into or out of this range skips more than three intermediate integers. Arbitrary downward motion does not help skip any values: take the successive strict running maxima until the first index with h>B. Those maxima that enter [A,B] or leave it have gaps at most 4. In particular at least floor((B-A+1)/4)-1 distinct values h in [A,B] occur.

For each such h choose one full maximal High run of length h, at branch-word position t_h (zero-based). The bound X_{t_h}+1 <= 2^t_h (X_seed+1) follows from X'<=2X+1. Since X_{t_h}>=2^(h+1), this gives t_h>=h+1-log2(X_seed+1). Therefore, for all sufficiently large n, t_h>=floor(n/16).

For every r in {1,...,floor(n/16)}, take the length-n factor starting at t_h-r. It exists since the orbit is infinite; it contains the full H run plus both non-H flanks because r>=1 and r+h<n. The pair (h,r) identifies a maximal H run of length h starting at position r inside that factor.

One length-n word can realize at most floor(n/A)<=8 distinct such pairs: all its fully flanked H runs of length at least A are disjoint, and the pair is exactly the length and start position of one such run. Thus

    P_w(n) >= (floor((B-A+1)/4)-1) * floor(n/16) / 8
           = Omega(n^2).

No assumption of a unique longest run in a factor is needed; bounded multiplicity suffices.

## 4. Combine the cases

If the infinite itinerary has only finitely many resets, its H/F-only tail has the factor-complexity lower bound from SourceFactorComplexity.md. If it has infinitely many resets, either section 2 or section 3 applies at every sufficiently large n. Both yield P_w(n)>=c n^gamma after reducing the absolute constant c if necessary. Finite prefixes do not affect the lower bound.

The proof is based solely on the exact source branches, source period obstruction, integer rank estimates and counting distinct factors. It imposes a necessary condition on any infinite authentic source trajectory, not its existence. It rules out a broad family of low-complexity infinite-word certificates but leaves higher-complexity trajectories unresolved.

## Further use

At any n, section 2 detects long H/F stretches while the rank is below exponential scale 2^(n/4); section 3 instead counts the variable-length reset High runs. A source orbit described by a finite-state transducer with an automatic branch itinerary cannot be an infinite authentic orbit, even if its reset pattern is not periodic. The theorem does not rule out more general transducers or arithmetic acceleration schemes whose itineraries have superlinear complexity.
