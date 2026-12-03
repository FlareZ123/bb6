# Exact joint denominator caps without factorization

**3 December 2026 — paper lemma and exact integer tests.** This strengthens the aggregate sieve in [PeriodicBetaSearch.md](PeriodicBetaSearch.md) and the repeated-word filter in [RepeatedGammaDenominator.md](RepeatedGammaDenominator.md). It is not a blank-root certificate.

Let C,V,H,D be positive integers, and seek positive integers q,r satisfying

    q | C,  r | V,  q/gcd(q,H)=r/gcd(r,D).

Set

    t = gcd(C/gcd(C,H), V/gcd(V,D)),
    qMax = gcd(C,H*t),
    rMax = gcd(V,D*t).

**Theorem.** Every admissible pair divides (qMax,rMax) componentwise, and (qMax,rMax) itself is admissible. Hence this is the unique greatest pair in the product divisibility order, not merely a numerical upper bound.

Proof: for a prime p write c,v,h,d for its exponents in C,V,H,D. An admissible pair with exponents x,y has common excess e=max(x-h,0)=max(y-d,0). Thus e<=min(max(c-h,0),max(v-d,0))=v_p(t). Since x<=c and x<=h+v_p(t), x<=v_p(qMax), and similarly y<=v_p(rMax). Conversely max(min(c,h+v_p(t))-h,0)=v_p(t), and likewise on the r side, so the pair attains exactly the required shared excess. This works independently at every prime and proves the theorem without requiring factorization in the implementation.

If r is already specified exactly, put V=r. If rMax differs from r, there is no admissible q at all; otherwise qMax is the greatest compatible q. Symmetrically for fixed q. If both are exact, still check the equality itself. If any additional denominator W must divide lcm(q,r), then W|lcm(qMax,rMax) is necessary. For the relaxed problem with variable q,r, it is also sufficient for the existence of an admissible pair satisfying this extra condition, because the greatest pair is admissible. Restrictions such as q>1 and prescribed exact r may be incorporated by testing the greatest pair before the additional arithmetic filters.

For #746, in the notation of the general gamma filter,

    H=2^D-1, C=gcd(P^b*2^D-R^b,H^2),
    V=|P-R|/gcd(|P-R|,U).

Here V is the exact beta denominator, so rMax=V is mandatory. The gamma obstruction W_b|lcm(qMax,V) is then usable before computing an exact slope or enumerating a full token word. In particular qMax=1 immediately excludes a candidate. The module period_gamma_filter.mjs now incorporates these tests. For an aggregate where the primitive valuation word is not yet known, use V=|P-R|, the uncancelled beta denominator. The same theorem works for b=1 as well.

Independent exhaustive arithmetic test: for every 1<=C,V<=40, 1<=H<=12, 1<=D<=8, enumerate all divisor pairs, check they divide the computed greatest pair, and check the greatest pair has the same common excess and matches the maximum feasible q and r. All 153,600 cases passed; qMax was strictly smaller than the older numerical bound min(C,H*gcd(V,D*C/gcd(C,H))) in 110,549 cases. These arbitrary positive integers are algebra tests, not physical #746 examples. A separate restricted aggregate census with b=1, 2<=D<=22, D<=A<=2D, 1<=L<=A(2D-2), the two strict slope product inequalities and C>1 had 18,546 cases, of which 39 strictly improved the old numeric bound; none thereby reduced qMax to 1. This is a more precise sieve, not a new exclusion of any actual orbit. No Lean compilation claimed.

The key next mathematical issue remains a root-specific all-time exclusion; periodic restrictions alone cannot decide an aperiodic authentic run. This exact gcd lemma should replace looser caps when pursuing remaining primitive two-positive words with unequal zero runs, or general repeated-word exclusions.
