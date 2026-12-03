# Eventual valuation constancy is impossible for an infinite #746 reset orbit

**Status:** new all-time paper theorem, not a Lean theorem or a decision of the blank-root orbit. Uses the exact source reset recurrence and the earlier constant-valuation periodic-token exclusion in [PeriodicValuationGaps.md](PeriodicValuationGaps.md), plus a published rotation-number theorem. It does not assume the level increments periodic. More generally, an eventually periodic valuation word with at least one positive entry and at most one split-capable phase per period forces an eventually periodic full token word.

## 1. Exact vanishing-perturbation reduction

Use the source-exact centered variable (x=2h+5), level (k), and successful reset token ((a,delta)), with (age0), (delta=k'-kge0). The exact reset relation is

    2^(a+1) x' = 3^a (x + 16*2^k + 2*k + 5).

The strict source band for a nonfatal entry is (G(k)<x<G(k+1)), where (G(k)=8*2^k-2*k-3). Define the normalized real variable

    z = (x + 2*k + 3)/(16*2^k).

Then (1/2<z<1). Direct substitution gives, without dropping any source term,

    z' = [3^a/2^(a+1+delta)] (z+1) + e,
    e = [2*3^a/2^(a+1) + 2*k' + 3]/(16*2^k').

An infinite successful orbit has (k	oinfty), because exact reset heights strictly increase and each bounded level interval has finitely many integer heights. For a bounded valuation word, therefore, (e>0) and (e	o0) uniformly on the tail. The increments are bounded (e.g. by the existing source level-cap lemma), and no ideal-map approximation is used to infer finite source transitions.

For each fixed a, put

    d_a = floor(log_2((3/2)^a)),  c_a = 3^a/2^(a+1+d_a).

For a>0, (1/2<c_a<1), and (c_a=2/3) is impossible by unique factorization. The limiting normalization map on ([1/2,1)) is:

* If (c_a>2/3), one branch (zmapsto(c_a/2)(z+1)), with (delta=d_a+1).
* If (1/2<c_a<2/3), two branches, with multiplier (c_a) below the seam (s_a=1/c_a-1) and (c_a/2) at and above it; the increments are (d_a,d_a+1).
* If a=0, one branch (zmapsto(z+1)/2) with (delta=0).

Call the second case **split-capable**. The first and third cases have no interior seam. Every actual orbit with fixed bounded a has limiting transitions in the following closed relation, not necessarily in the single-valued map:

    z,z' in [1/2,1], delta >= 0,
    z' = (3^a/2^(a+1+delta))(z+1).

It includes both one-sided seam values and, for a=0, the extra endpoint transition from 1 to 1/2. All its multipliers are positive and at most 2/3. For an eventually periodic a-word, augment each point by its phase modulo the valuation period; then this relation has compact graph on the finite union of closed intervals.

## 2. Boundary cycles are arithmetically impossible

Suppose a nonempty closed-relation cycle traverses at least one positive valuation. Write its total valuation (A>0), total binary exponent (B=sum(a+1+delta)>0). Composing around the cycle, starting at any phase, gives

    (2^B - 3^A) z = M

with integer (M>0). In particular the denominator of every cyclic coordinate in lowest terms is odd and coprime to 3. Thus no coordinate is 1/2. A coordinate 1 immediately after a positive valuation is also impossible: from (2^{a+1+delta}z'=3^a(z+1)), clearing the preceding denominator coprime to 3 gives a contradiction modulo 3 if (z'=1). If a=0 and (z'=1), then (z+1=2^{1+delta}) implies (delta=0,z=1). Tracing backwards through any zeros reaches a positive valuation and the same contradiction. Consequently **every closed-relation cycle with positive valuation sum avoids both endpoints**, and also every interior seam (a seam sends its coordinate to an endpoint).

Consider a periodic valuation word with at least one positive entry. Each finite phase has finitely many singular points (the endpoints and, when split-capable, its interior seam). Any repetition of a phase-labeled singular point along a closed-relation path would give a closed-relation cycle visiting an endpoint, by the previous paragraph. Its length is a multiple of the valuation period, hence its valuation sum is positive. Thus every infinite closed-relation path visits the singular set only finitely often. After its last singular visit it is an ordinary trajectory of the phase-periodic single-valued ideal maps. This argument is needed because a convergence claim only for the single-valued map does not, by itself, control the exact source perturbations.

## 3. Periodic ideal forcing with at most one split-capable phase

Assume a period with at least one positive entry and at most one split-capable phase. Rotate the phases to place that phase last, if it exists. All preceding ideal maps are affine contractions carrying ([1/2,1)) into itself. Their composition followed by the last map has at most one interior seam. If it has none, the return map is one affine contraction, with a closed-band fixed point; Section 2 excludes boundary fixed cycles, including any intermediate phase endpoint.

If the return map has a genuine interior seam, use (u=2z-1in[0,1)). It has exactly the shape

    f(u) = lambda*u + b0                    if 0 <= u < eta,
           (lambda/2)*(u-eta)             if eta <= u < 1,
    eta = (1-b0)/lambda in (0,1).

Here the first branch tends to 1 and the second starts at 0, (0<lambda<1), (1-lambda<b0<1), and all parameters are rational. This is the family of Gaivão, Laurent and Nogueira, [Rotation number of 2-interval piecewise affine maps](https://doi.org/10.1007/s00010-024-01064-2), Aequationes Mathematicae 99 (2025), Definition 2.1, with their parameters ((lambda,mu,a,b,c)=(lambda,1/2,b0,1,0)). Their hypotheses hold: (0<lambda<1), (lambdamu<1), (b-blambda<b0<b-clambda), and ((1-lambda)(c-mu b)<(1-mu)b0) (negative left side, positive right side). Corollary 5.3 gives rational rotation number, and Theorem 5.5(2)-(3) gives a finite omega-limit set for every initial point: either a genuine cycle, or the exceptional upper plateau endpoint case whose finite limit set contains 1.

The exceptional endpoint alternative is impossible here. For completeness, if an orbit of a closed finite-branch relation on a compact space has a finite omega-limit set, every point of that set belongs to some cycle of the closed relation. Indeed the orbit's distance to the finite limit set tends to zero; assign each sufficiently late point its nearest limit-set label. Every label occurs infinitely often. Every label-pair occurring infinitely often is a true relation edge by compactness/closedness. Discard a finite prefix to remove all label-pairs occurring only finitely often. Between two visits of any label there is now a closed relation cycle through that label. In our application, a finite omega-limit set for the return phase implies a finite omega-limit set for all phases, because intermediate phase maps have finitely many one-sided limits at each point. Apply the argument to the phase-labeled relation of Section 1. A limit set containing a return-phase endpoint would contradict Section 2. Hence the ordinary ideal return map has a genuine attracting cycle, with all intermediate phases strict and off-seam. The one-affine-branch case has the same conclusion by its elementary contraction.

Every closed-relation orbit eventually follows an ordinary ideal trajectory by Section 2. It therefore approaches this genuine phase cycle. No theorem about general multi-interval rational contractions is being assumed.

## 4. Robust transfer from the ideal dynamics to the actual integer orbit

Let (C) be the finite phase-labeled attracting cycle just obtained. Each of its points is strictly separated from the phase singular set. Pick pairwise disjoint neighborhoods of radius (r>0) around the distinct points within each phase, with closures entirely in the appropriate branch interiors and in the strict band. The correct branch maps each such neighborhood into the next with Lipschitz constant at most 2/3. All other branches have output outside the closed band at that cycle point, so by decreasing r there is a uniform positive separation for every wrong branch throughout these neighborhoods. For sufficiently small source error, a true transition starting in one of these neighborhoods must take the correct branch and land in the next neighborhood. Thus their union U traps every sufficiently late actual trajectory once entered, with a periodic sequence of full tokens.

Every infinite closed-relation path enters U by Section 3. In fact there is a uniform bound T on the length of a closed-relation path staying outside U: otherwise compactness of the complement and closedness of the graph give, by successive subsequences (or the finite intersection property), an infinite such path. The same bound in the following asymptotic sense holds for true source paths: if infinitely many arbitrarily late T-step segments avoided U, select a subsequence of their phase labels, bounded increments and all normalized coordinates. The errors tend to zero; the limit is a closed-relation T-step segment in the closed complement of U, a contradiction. Therefore an infinite true source orbit with this valuation period eventually enters U and thereafter follows its periodic branch sequence. In particular **its full tokens (a,delta) are eventually periodic**, not merely its ideal slope or average increment.

## 5. Exclusion of constant valuation, and scope

If the eventual valuation is a positive constant, its period has length one and at most one split-capable phase. Section 4 forces eventual periodicity of the full token word with that same constant valuation. The all-parameter constant-valuation periodic-token exclusion of [PeriodicValuationGaps.md](PeriodicValuationGaps.md), section 3, then contradicts the exact source orbit. Its hypotheses apply to any periodic suffix, not only to a periodic word beginning at the blank root: the denominator obstruction derives from infinitely many integer points along the repeated word. The total level increase of such a word is positive because an infinite successful orbit has unbounded levels.

If the eventual valuation is zero, every reset in the tail is even. By strict height growth the levels are unbounded, hence infinitely many even level exits occur. The existing original-source [no-consecutive-even-level-exits theorem](../agent7-746-bitsweep/SweepAlternatingExits.lean) forbids two successive such exits from sufficiently high levels, even with arbitrarily many same-level resets. This also is impossible.

**Therefore every infinite successful reset trajectory has infinitely many changes of valuation.** This includes all prepared integer starts, not only the genuine blank root. For a general eventually periodic valuation word with at most one split-capable phase, we obtain the full-token periodicity reduction, but an independent full-token exclusion is still needed for that word. In particular this does not assert that every eventually periodic valuation word is impossible. A periodic forcing with several split-capable phases can have several breakpoints in its return map; the cited two-interval theorem cannot simply be applied to that composition.

The theorem removes a larger asymptotic itinerary class than the earlier full-token constant-valuation theorem (which assumed the very level-increment periodicity established here). It is a necessary condition on hypothetical infinite survival, not a proof of survival. It neither predicts the genuine orbit's valuations nor excludes fatality at any new index. The separate accepted source certificate through fatal index 1,554,323 remains the finite root result. 


**Sharper one-split consequence:** [OneSplitRepeat.md](OneSplitRepeat.md) proves that a periodic full-token itinerary with at most one actual split phase has repetition factor at most two, independent of primitive valuation word length and magnitude. Thus the one-split eventual-periodicity theorem bounds the eventual full-token period by twice the primitive valuation period (paper proof + exact integer census, no root decision).
