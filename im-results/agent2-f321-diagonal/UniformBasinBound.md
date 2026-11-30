# F321: uniform reset-basin sparsity via scale-local interpolation

Agent 2, 2026-11-30. **Paper proof, not yet Lean-certified.** This strengthens the existing BasinDensity / GrowingResetBasin counting argument. It does not decide the authentic orbit.

Let phi=(1+sqrt(5))/2, alpha=log_2(phi), beta=1-alpha. For integer k>=2 let D_j(k) count pairs (R,c), 0<=R<=2^k, c in {1,2}, whose deterministic F321 source orbit hits the terminal diagonal after at most j reset moves (Equal or Middle). Far is not counted as a reset in this definition, even if it happens to land at small second coordinate. There is an absolute constant K, independent of j and k, such that

    1+D_j(k) <= K * 2^[k(1-beta^(j+1))].

Consequently the fraction of these anchors that halt within j resets is O(2^[-k beta^(j+1)]), uniformly in j. In particular this tends to zero whenever k beta^(j+1) tends to infinity, including j <= (1-epsilon) log_(1/beta) k for fixed epsilon>0. The critical logarithmic coefficient is 1/log_2(1/beta) approximately 0.585 (in units log_2 k). There is no factor polynomial in k raised to the number of resets.

## 1. Source map and leading High scale

Use coordinates X=a+d+5 and V=d+3. H acts by (X+1,2V) and F by (X+6,4V-3X+6). Both are exact on their guarded domains. The terminal condition is X=2V, and valid states satisfy 3<=V<=X-2. Assign weighted lengths 1 to H and 2 to F, so any word of weighted length m increases X by at most 3m.

Take an anchor (R,c) and the maximal leading H block of length h before its first non-H event. For a finite terminal/reset path this block exists. Its endpoint has V=(c+3)2^h and X=R+c+5+h. Since the H guard is X>=2V+1, maximality gives X<=2V<=10*2^h. Thus R<=10*2^h. Also h<=k for R<=2^k and k>=2: validity at the end of the leading H block implies 4*2^h<=2^k+5+h; this fails at h=k+1 and remains false for larger h. This is the key to summing over h geometrically, rather than paying a factor k+1 at every reset.

## 2. Counting with fixed leading scale

Fix h and c. After stripping the maximal H block, the H/F tail is empty or starts with F. It ends at a terminal or at the next reset input. Set N_h=2^h. Fix a cutoff 2<=m<=h (handle h=0,1 by the trivial R<=10N_h count).

Long tails: take the shortest prefix of weighted length at least m; its weight is m or m+1. For two candidate anchors differing by positive Delta R, their X coordinates differ by Delta R and V coordinates agree just before the first F. After that F the difference in V is -3 Delta R; subsequent H/F letters amplify its absolute magnitude by at least their homogeneous multiplier (2 or 4), because every F adds another -3 Delta R. Hence the difference in V at the prefix endpoint is at least 3*2^(m-2)*Delta R. Both endpoint V values are positive and at most X<=10N_h+3(m+1). As m<=h and h>=2, the diameter of possible initial R values for this prefix is <= C N_h 2^(-m), for an absolute constant C. Counting integers introduces a +1 absorbed since m<=h. There are O(phi^m) possible first-crossing prefixes: words of fixed weight n are counted by Fibonacci F_(n+1), and the crossing weights are m,m+1. Therefore all long tails together contain at most C' phi^m N_h 2^(-m) starting anchors. This does NOT require a bound on the remaining word or on its final target.

Short tails: for each fixed word w of weight <m, terminal occurrence determines at most one R. Indeed X increases strictly with R while V is nonincreasing in R, so X=2V has at most one solution. For a fixed reset type and target pair, the same uniqueness holds because a=X-V-2 increases strictly with R, and the outgoing first counter is either 2a+4 (Equal) or 4a+6 (Middle). The second counter of the target is 1 or 2. There are only constantly many reset types and O(phi^m) short words. At the short endpoint X<=2^k+7+k+3k<=5*2^k for k>=2 (4k+7<=4*2^k). For either reset type the output first counter is <=2X (the Middle guard d>a implies 4a+6<=2X). Thus the reset target has R'<=16*2^k. If T is an arbitrary set of target anchors, it suffices to count t=|T intersect ([0,16*2^k] x {1,2})|. The number of short preimages for this fixed h,c is <= C'' phi^m t. Infinite T is permitted, since only this truncated target count enters the short-tail estimate.

Combining the long and short estimates, the preimage count at fixed h,c is <= C_1 phi^m (N_h 2^(-m)+t) for 2<=m<=h. Use t0=max(1,t). When t0>=N_h, the trivial bound 10N_h+1 is <=11N_h^alpha t0^beta. Otherwise choose m=max(2,floor(log_2(N_h/t0))) (<=h). Then phi^m<=phi^2 (N_h/t0)^alpha, and N_h 2^(-m)<=2t0. For h<=1 the trivial count also satisfies a constant multiple of this estimate. In all cases the preimage count is bounded by

    C_2 2^(alpha h) t0^beta.

Sum over h=0,...,k and both c values: the geometric series gives

    # one-reset preimages in the anchor box <= C_3 2^(alpha k) (max(1,t))^beta.

Here a one-reset preimage means an anchor whose first reset exists and returns to T, with no earlier terminal. In particular this controls the full unbounded tail length, not only bounded simulation.

For immediate terminal anchors apply the same long-tail argument with m=h and the short-terminal uniqueness. For h>=2 it gives O(phi^h) candidates, and the small h cases are finite. Summing geometrically shows D_0(k)<=C_4 2^(alpha k).

## 3. Uniform iteration without accumulating polynomial factors

Put E_j(k)=1+D_j(k). Every terminal trajectory within j+1 resets either is already an immediate terminal trajectory, or its first reset lands in the j-reset basin. The one-reset estimate with t=D_j(k+4) yields, with an absolute C>=1 enlarged to absorb the immediate-terminal estimate,

    E_0(k) <= C 2^(alpha k),
    E_(j+1)(k) <= C 2^(alpha k) E_j(k+4)^beta.

Let e_j(k)=log_2 E_j(k). Iterating this inequality gives

    e_j(k) <= sum_{i=0}^j beta^i [log_2 C + alpha(k+4i)]
             <= k(1-beta^(j+1)) + (log_2 C)/alpha + 4 beta/alpha.

We used alpha=1-beta and the convergent geometric first-moment series. Exponentiating yields the stated result with K=C^(1/alpha)*2^(4 beta/alpha). This is independent of j, including j growing with k.

## 4. Optional complete-boundary version

The same proof works if Far moves landing at d=1 or 2 are additionally counted as resets, with all intermediate H/F moves required to avoid small-second boundary returns. The first non-H strip still has the same scale bound. The additional reset output 4a+6 is strictly increasing in a, with 4a+6<=2X on the Far guard. Prefix/terminal counting is unchanged or decreases under the additional restrictions. This gives a corresponding uniform estimate for the complete history convention of Agent 31.

## 5. Limits and next step

This is a density bound on *prepared* anchors, not a proof that the genuine anchor sequence avoids the basin. A particular deterministic orbit can enter a sparse set. Moreover the allowed reset budget remains logarithmic in the binary length, not arbitrary. It does not resolve F321, alter the holdout list, or improve the certified global upper bound. The useful next step is to combine scale-local interpolation with an independently proved bound on the number of resets remaining before a hypothetical terminal, or obtain an arithmetic exclusion of the sparse candidate anchors along the actual orbit.

For formalization, reuse the exact WordRun and prefix gap lemmas in WordDangerCount/WordExactThreshold, the short-reset injectivity in EpochBasinBound, and the existing Fibonacci counting. The missing lemmas are scale-local counting, an integer-rational exponent surrogate (e.g. phi^10<2^7), and a geometric summation that preserves a uniform constant across reset iterations. No local Lean execution was available in this invocation; this is an analytic proof to be independently checked.
