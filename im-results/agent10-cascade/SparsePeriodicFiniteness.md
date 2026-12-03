# Subspace-theorem finiteness for sparse periodic #746 reset words

**Claim (paper proof, 29 November 2026).** For every fixed integer T >= 1 there are only finitely many possible primitive full token periods of an infinite successful #746 reset itinerary whose primitive valuation word has at most T positive entries. This is uniform over valuation magnitudes, zero-run lengths and the repetition factor between the valuation word and full token word. The proof uses the Corvaja–Zannier S-unit gcd theorem and the existing exact periodic-rigidity and grouped-gap reductions. The finiteness is non-effective as presented; it does not enumerate or eliminate the exceptional words, prove an authentic blank-root verdict, or decrease the global Canonical37 roster. It is a new paper-level implication of the earlier arithmetic, not a new kernel-checked original-machine theorem.

## 1. Period data and a sparse-word lower bound on a gcd

Use the notation of [PeriodicRigidity.md](PeriodicRigidity.md), [PeriodicValuationGaps.md](PeriodicValuationGaps.md), and [GroupedPositiveGaps.md](GroupedPositiveGaps.md). A primitive full period of length L has valuations a_i >= 0, sweep increments delta_i >= 0, totals A = sum a_i and D = sum delta_i > 0. In particular D <= A. Its primitive valuation word has length L0, contains t >= 1 positive entries and is repeated b times, so L = b L0. Define

    M = A + L + D,
    Q = 2^M - 3^A > 0,
    H = 2^D - 1,
    g = gcd(Q,H).

The normalized slope z_i = n_i/q has a fixed reduced odd denominator q > 1, with gcd(q,6)=1, q/2 < n_i < q, and every n_i odd. The exact necessary denominator conditions are q | Q and q | H^2. Hence

    q | g^2.                                               (1)

Indeed at each prime, min(v(Q),2v(H)) <= 2 min(v(Q),v(H)).

The grouped positive-token gap theorem gives

    2^M < 2^L0 q^t.                                        (2)

A zero valuation forces delta = 0 and n'=(n+q)/2. For a zero run of length m immediately before a positive token, the initial positive gap q-n is divisible by 2^(m+1), since the gap after m halvings is still a positive even integer. This remains true for m=0. Consequently

    2^(m+1) <= q-n < q.

Sum the m+1 counts over the t positive-token blocks of a primitive valuation word (using any one occurrence of each block in the full token cycle). They sum to L0, so multiplication gives 2^L0 < q^t. Combining with (1) and (2) yields the exact necessary inequality

    2^M < q^(2t) <= g^(4t).                                 (3)

This is the key bridge: the number of positive entries in the *primitive valuation word*, not the number of positive entries of its full repetition, controls the required gcd. In particular it does not depend on b.

## 2. A uniform subexponential gcd theorem

Let Gamma be the fixed finitely generated group of pairs of positive rational S-units supported on primes 2 and 3. Take

    u = 2^M / 3^A,       v = 2^D.

These elements are multiplicatively independent: u^i v^j = 1 forces -Ai=0 by the 3-adic valuation, hence i=0, and then Dj=0 implies j=0. Here A >= D > 0. For the logarithmic absolute rational height, h(u)=M log 2 because Q>0 and the numerator and denominator of u are coprime. Also h(v)=D log 2 <= h(u).

Apply Corollary 1, equation (1.3), of Pietro Corvaja and Umberto Zannier, *A lower bound for the height of a rational function at S-unit points*, Monatsh. Math. 144 (2005), 203–224, [arXiv:math/0311030v2, p. 2](https://arxiv.org/pdf/math/0311030). In the rational case it gives, for every epsilon>0 and all but finitely many multiplicatively independent pairs in Gamma,

    sum over places w of min(0, log max(|u-1|_w, |v-1|_w))
       > -epsilon * max(h(u),h(v)).

For every prime ell dividing g, ell does not divide 6 (Q is odd and coprime to 3). Thus the ell-adic valuation of u-1 is v_ell(Q), while that of v-1 is v_ell(H). The contribution of these primes to the displayed sum is exactly -log g. All other terms are nonpositive. Therefore

    log g < epsilon * M log 2                               (4)

outside a finite exceptional set. Equivalently, g < 2^(epsilon M). This uses the rational S-unit theorem, not the weaker integer theorem for fixed bases raised to a common exponent.

The pair (u,v) determines (A,M,D) by its prime valuations, and then L=M-A-D. Therefore the finitely many exceptional pairs correspond to finitely many integer period-parameter triples. The use of multiplicative independence is essential; A=0 or D=0 is not allowed in the periodic rigidity setting.

## 3. Finiteness theorem and quantitative consequences

Fix T >= 1 and suppose t <= T. Use epsilon=1/(4T) in (4). For every nonexceptional pair,

    g^(4t) < 2^(tM/T) <= 2^M,

contradicting (3). Only finitely many parameter triples can remain. For any fixed triple, there are finitely many words: length L is fixed, each a_i <= A and each delta_i <= D (in fact delta_i <= a_i). This proves finiteness of the full words, even when b, the number of zero entries and individual valuations were initially unrestricted.

More generally, along any sequence of hypothetical valid primitive full periods with M tending to infinity,

    log_2 g / M -> 0,
    log_2 q / M -> 0,
    t -> infinity.

The first follows directly from (4), the second from (1), and the third from M < 2t log_2 q. Also the largest individual valuation a_max satisfies 3^a_max <= n_next < q by the slope update (the factor after removal of the binary denominator is a positive integer). Hence a_max/M -> 0. The largest zero-run length m_max likewise has m_max+1 < log_2 q, so m_max/M -> 0. These conclusions hold for unbounded families of words, not for successive tokens of one aperiodic orbit.

The immediate finite-word filter is (3), which is entirely exact and does not require computing a logarithm or invoking the external theorem during a search. The external theorem is used only to rule out an unbounded exceptional parameter family for fixed T.

## 4. What this closes and what it does not

Earlier [GroupedPositiveGaps.md](GroupedPositiveGaps.md) explicitly excludes t=1 and proves b<=7 for t=2; [TwoPositiveRepeat.md](TwoPositiveRepeat.md) strengthens that to b<=2 effectively (paper proof + exact integer census), and [TwoPositiveDouble.md](TwoPositiveDouble.md) excludes b=2 as well, leaving only the all-size b=1 family with unequal zero runs unresolved (the equal-zero-run family is excluded in [TwoPositiveEqualZeros.md](TwoPositiveEqualZeros.md)). The new result gives **finiteness for every fixed t**, including arbitrary valuation magnitudes and zero-run lengths, but does not improve those explicit numerical exclusions. In particular it implies that a hypothetical unbounded family of valid four-token or five-token periods is impossible, yet does not supply an effective total-valuation cutoff for their full exhaustion. The D<=80 computation remains the previous finite explicit exclusion.

The Subspace Theorem is used through the published corollary. No effective bound for its finite exceptional set is claimed. The grouped-gap geometry and source-to-rational periodic rigidity are existing paper reductions, and this note has not been independently reviewed or source-formalized. An infinite *aperiodic* #746 reset orbit is untouched. No conclusion about the actual remaining fatal-index reachability problem or BB(6) maximality follows. A useful next target is an effective replacement for (4) on the constrained triple family, or a root-specific argument that forces a bounded number of primitive positive valuations.
