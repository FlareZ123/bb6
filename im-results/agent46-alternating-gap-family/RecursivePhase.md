# Total exact recursive first-phase evaluation, arbitrary simultaneous deficits

**Theorem (canonical level, all nine variants).** For every finite natural gap word G, the first odd phase has an exact recursive compressed trace algorithm. It returns the first even output or undefined F1 query, with exact primitive count and F0 multiplicities, or the finite prefix to the explicit infinite ray 3^n20. The algorithm also supports an arbitrary natural odd-return cap and signed borrowing credit, giving the maximal legal prefix with random access to every intermediate word, clock and prefix maximum. There is no assumption of a recursively funded inner stack, bounded depth, positive counters, monotone child deficits, or a terminal tag from the former six-tag domain. This is a total *prepared-phase* algorithm, not a proof of the authentic repeated-even recurrence.

The implementation is recursive-phase.js; test-recursive-phase.js reproduces the diagnostics. Its arithmetic on RLE counts, costs and times is BigInt. The mathematical termination theorem presupposes the established paper-level rank and local canonical identities. The actual JS runtime still has finite stack/memory; no unrestricted source Lean acceptance is claimed.

## Exact recursion

At current G after r odd outputs, write n=ell(G) for leading 3s, L for remaining optional odd cap, and R=B-3r+n for remaining optional signed credit B. Null means unbounded. Check L=0 first and R<1 next. Thus the credit convention is exactly that of CreditTrace: before each query positive, after an odd output nonnegative. Return cap/credit without making an unauthorized transition.

* If normalized G=20, the exact common ray S(3^n20)=3^(n+1)20 costs 35+10n with no gate. If both bounds are absent, this is a genuine infinite-ray decision. Otherwise perform k=min(L,floor(R/2)), using unbounded semantics when one is null. The complete trace has clock k(35+10n)+5k(k-1).
* If G=3^n20 3^m U, m>=1, where U has no leading 3, recursively query U with child credit m and odd cap min(floor(L/5),floor(R/9)). Every returned k odd child outputs are liftable by the signed-credit lemma, including endpoint credit zero. The enclosing trace is exactly 5k odd outputs and adds 6k leading threes, so its own credit drops 9k. If remaining child credit is positive, optionally append d<=3 ordinary countdowns, limited by remaining outer cap and floor((R-9k)/2). Use the random-access wrap of CreditTrace.md for the entire 5k+d trace. If the child is terminal, no speculative child terminal is included: the actual parent query is taken only after the remaining countdowns. The same mechanism works if the child has reached a credit cutoff, including a nonmonotone credit profile.
* A positive gap g following 20 admits k<=g ordinary countdowns (bounded further by L and floor(R/2)), exact cost k(35+10n)+5k(k-1). This strictly advances whenever a legal positive k exists.
* Otherwise take exactly one counted canonical query. An even output or F1 ends the phase. An odd output violating the endpoint credit is not executed; otherwise append a one-step trace and continue.

Each appended trace is a genuine prefix, with checked exact seam. The conjunction of the cap and positive-before/nonnegative-after guards proves that no macro overruns either bound. If a legal macro is unavailable, the next direct query or countdown is exact, so the algorithm cannot return a spurious credit cutoff. The result concatenates genuine pieces; the terminal query is separate from the odd trace. This handles arbitrarily many successive collisions without assuming a fixed finite collision table. Speculative recursive queries on suffixes do not add gates or costs unless their successful odd outputs are actually lifted.

## Termination: rank decreases also on recursion

The existing nonnegative normalized rank of OddRank.md (six standard variants) or OddRankExtended.md (three extended variants) decreases at each successful odd return except the exact normalized 20 ray. A macro with positive length therefore strictly decreases that rank if it begins outside the ray. The ray is detected explicitly; its bounded prefixes have closed clocks. It remains to justify the recursive suffix calls, not just the while loop.

For normalized U not starting in 3 and m>=1, the standard bigram rank obeys

    rank(20 3^m U) - rank(U) >= 9m+9.

The initial prefix contributes 8+11+9(m-1); replacing the first-symbol or empty-end contribution of U can reduce this by at most 1.

The extended trigram rank obeys

    rank(20 3^m U) - rank(U) >= 521+792(m-1).

The high-gap mass terms cancel. The difference depends only on the first two clamped symbols of U (or the explicit short-word end markers), because after those symbols both histories are identical. The finite check considers U empty, single symbols, and pairs, first symbol in {0,1,2,4,5}, second in {0,...,5}. For m=1,2,3,4 the minimum differences are 521,1313,2105,2897, attained at U=4. Beyond m=2 each added 3 adds W(3,3,3)=792, as seen directly from the fixed nonnegative trigram table. High values >=5 are represented by 5 with canceled excess. Hence every recursive suffix call is strictly smaller in the same variant's rank. Induction on this natural rank, with the explicit ray branch and strictly decreasing odd steps, proves termination of the unbounded algorithm. A diagnostic call budget is optional and is not part of this theorem.

## New unbounded ray-wrapper law

For all nine variants, m=2k+e (e in {0,1}), the first event from 20 3^m20 is even, with

    endpoint = 20 3^(6+3m) 2
    odd returns = 5k+4+2e
    total successful returns = 5k+5+2e
    primitive cost = 160k^2+(449+130e)k+291+220e
    peak credit = 9k+8+3e
    last odd leading count = 6k+5+3e
    final even cost = 60k+87+30e.

Indeed the child ray has D_j=2j+1 and signed endpoint condition D_j<=m+1; exactly k synchronized blocks are possible. Their cost is k(10m+289)+140k(k-1). The residual word is 3^(6k)2020 if e=0 or 3^(6k)20320 if e=1. The normalized even residual has four odd moves followed by even, exact costs 35,45,59,65,87, and leading counts 0,1,2,3,5. The odd residual has six odd moves and then even, costs 35,45,55,89,79,91,117, leading counts 0,1,2,3,4,7,8. All steps use common no-gate branches. Adding the leading-run surcharge 60k per residual query proves the clock and peak formulas. In particular a prepared infinite ray can be extinguished by an arbitrary finite wrapper; it is unsound to propagate nonhalting simply because a child ray was found.

## Diagnostics

1,800 deterministic dirty-stack/arbitrary-word queries, 19,656 intermediate-state comparisons, 8 explicit ray stops, 40 cap stops, 153 credit stops, and 982 lifted blocks (counts are macro invocations). All intermediate exact configurations, clocks, gate multiplicities, and final peak were compared with direct canonical stepping. All 54 ray-wrapper checks, including 80-digit counters, used at most six direct queries. A further 144 depth-growing multiple-deficit phases (16 per variant, slack 10^80; every third wrapper deliberately underfunded by half of the exact peak) completed with at most 95 direct queries each. The largest completed phase had 42,394,161,739 odd returns. These checks complement the rank and exact local identities; they are not a sampled proof of universal correctness.

## Remaining root problem

Every individual first phase is now computationally and mathematically reduced to the exact recursive evaluator, without the earlier ordinary-budget hypotheses. What remains is an all-time invariant or certified finite stopping result for the iteration of even endpoints from authentic 202. The finite direct-call complexity is not yet a uniform bound small enough to decide that iteration. The all-time dirty base-cylinder exclusion in DoubleCollision.md does not extend automatically to its unbounded lifted ancestors. No literal decision, score-B Cover, or Canonical37 decrement is claimed.
