# Third-coordinate denominator for arbitrary repeated valuation words

**New general necessary condition (3 December 2026).** The adjacent gamma-difference mechanism of [OneSplitRepeat.md](OneSplitRepeat.md) extends to *every* repeated primitive valuation word, with any number of actual split phases. The resulting integer J can be computed directly from the primitive valuation word and the count of high-increment occurrences at each phase, without solving for the gamma coordinates or enumerating the order of the individual token occurrences. Its reduced denominator must divide lcm(q,r) and b D H. This is a new exact candidate filter and algebraic reduction, not a sufficient periodicity certificate or a blank-root decision.

## 1. Phase rotations give a staircase of offsets

Use [PeriodicRigidity.md](PeriodicRigidity.md) and [PeriodicBetaSearch.md](PeriodicBetaSearch.md). Let the primitive valuation word be (a_0,...,a_(L0-1)), s=sum a_j>0, repeated b>=2 times in the primitive full token word. At each valuation phase there are b distinct slopes in (1/2,1) of common reduced denominator q. Let d_j be the minimum realized level increment at phase j. All realized increments are d_j or d_j+1 by the strict slope band; let h_j count the higher ones (zero if uniform). The phase preserves cyclic order and rotates the b increasing slope indices by h_j, with high bit 1 exactly when the index plus h_j reaches b.

Define prefix sums

    A_j=sum_(l<j) a_l,
    E_j=sum_(l<j) d_l,
    T_j=sum_(l<j) h_l.

Use T=sum h_j, h=T mod b, d=sum d_j+floor(T/b), D=bd+h. The primitive full-period permutation is one b-cycle, so gcd(h,b)=1 and 1<=h<b. If the starting slope at phase zero has index i, then its phase-j index and cumulative level offset are exactly

    index_j(i)=(i+T_j) mod b,
    offset_j(i)=E_j+floor((i+T_j)/b).

Indeed the high bits count wraps, which telescope over the phase rotations. This implies that the cumulative block increment is d+epsilon_i where epsilon_i=1 iff i+h>=b, even if the block contains multiple split phases. At an intermediate phase the offset is a base value plus one indicator of a suffix of the ordered indices.

## 2. Compute the weighted integer J

Put P=2^(s+L0), R=3^s, V=P-R, V_b=P^b-R^b. For each token j define its usual affine-composition weight

    w_j=3^(s-A_j) 2^(A_j+j), U=sum_j w_j.

The second-coordinate recurrence over one primitive valuation word is y'=(R y+U)/P, y=beta/2, so beta=2U/V. This is independent of every level increment. The exact x map for the trajectory starting at slope index i has the form

    P x' = R x + K_i 2^k +2U k+W_i,
    W_i=5U+2 sum_j w_j offset_j(i).

Let r_j=T_j mod b. Define ell_j to be the unique element of {1,...,b} satisfying ell_j h = r_j modulo b (ell_j=b when r_j=0). Set

    J = sum_j w_j P^(b-ell_j) R^(ell_j-1).              (1)

All quantities in (1) are positive integers. The inverse of h modulo b is the only inverse required. In particular J depends on the counts h_j, not the detailed ordering of full-token occurrences. It is not necessary to compute any rational fixed point to obtain J.

## 3. Exact gamma difference

The affine constants satisfy

    P gamma_(i+h) = R gamma_i+W_i-P beta(d+epsilon_i).

All slope indices are cyclic modulo b. Write f_i=gamma_(i+1)-gamma_i, including the signed ordinary difference f_(b-1)=gamma_0-gamma_(b-1) (not the doubled circular slope gap). Then

    P f_(i+h)=R f_i + W_(i+1)-W_i
                         -P beta(epsilon_(i+1)-epsilon_i).

For a weight w_j with nonzero r_j, the staircase difference contributes +2w_j at i=b-r_j-1 and -2w_j at i=b-1. Starting the b-step difference cycle at i=b-1, these two events occur at step b-ell_j and step zero. Their composed numerator contribution is

    2w_j [P^(b-ell_j) R^(ell_j-1)-R^(b-1)].

For r_j=0 the contribution is zero, which is exactly this expression with ell_j=b. Thus the total W contribution is 2(J-U R^(b-1)). The epsilon difference contributes +P beta at the initial boundary and -P beta at step b-1, because the two events are consecutive across the cyclic wrap. Its composed contribution is

    P beta(R^(b-1)-P^(b-1))
       = -2U [T_b-R^(b-1)],
    T_b=(P^b-R^b)/(P-R)=sum_(k=0)^(b-1) P^(b-1-k) R^k.

Adding both contributions yields

    V_b f_(b-1)=2(J-U T_b),
    gamma_0-gamma_(b-1)+beta = 2J/V_b.                 (2)

The use of signed differences in (2) is essential. The source affine coefficients and their common beta are exact, and (2) is an identity of rational numbers for the proposed periodic token orbit.

## 4. General denominator obstruction

Let r be the reduced denominator of beta/2 (also of beta, since its denominator is odd), q the reduced slope denominator, H=2^D-1. Earlier rigidity gives q|H^2, r=|V|/gcd(|V|,U), q/gcd(q,H)=r/gcd(r,D), so r|DH.

For a genuine infinite integer itinerary each gamma_i denominator divides lcm(q,r), since x and k are integers and alpha=16z has denominator q. As V_b is odd and coprime to 3, equation (2) gives the exact necessary condition

    W_b = |V_b|/gcd(|V_b|,J) | lcm(q,r).               (3)

Moreover

    W_b | b D H.                                     (4)

For a prime ell not dividing V, r has no ell factor and (3) implies v_ell(W_b)<=v_ell(q)<=v_ell(H), the latter by the first-difference identity. For ell|V, all P,R are congruent modulo V and are units, so J=R^(b-1) U modulo V. Thus min(v_ell(V),v_ell(J))=min(v_ell(V),v_ell(U)). Odd-prime LTE yields v_ell(V_b)=v_ell(V)+v_ell(b), whence v_ell(W_b)<=v_ell(r)+v_ell(b)<=v_ell(bDH). This proves (4). In fact b can be replaced by its part supported on primes dividing V; for b=2 or 3 the factor b is unnecessary.

Condition (3) is also equivalent to all *relative* gamma differences at this valuation phase having denominators dividing lcm(q,r), once the proposed exact periodic affine orbit is given. One direction is (2). Conversely (3) implies that the boundary f_(b-1) has denominator dividing lcm(q,r), since beta does. The adjacent difference recurrence propagates the same odd-prime denominator cap around the full rotation, because P is a power of two and W differences are integers. All gamma denominators in a rational periodic affine solution are odd (solve the block cycle with denominator V_b and the odd beta denominator); therefore no factor of 2 appears in any difference. Summing adjacent differences gives all relative differences. This does **not** check the absolute gamma denominator at one phase, or the actual integer-congruence alignment at a starting level. Those remain separate necessary conditions.

## 5. Specializations and direct use

* One actual split phase: choose boundary just after that phase; every prefix residue r_j is zero, so J=R^(b-1)U. Equation (4) reduces to the [OneSplitRepeat.md](OneSplitRepeat.md) denominator. The companion theorem already excludes every b>=3 in this family.
* Double repetition with arbitrarily many split phases: h=1, and J=R U_0+P U_1, where U_0 and U_1 sum the weights for prefix residues 0 and 1 respectively. At primes of P+R, J equals R(U_0-U_1) modulo P+R. Thus (3) forces (P+R)/gcd(P+R,U_0-U_1) to divide H, generalizing the one-split b=2 denominator to a **signed beta numerator**. The number of actual split phases is odd. The sign of each weight alternates at successive split phases.

The reusable exact JavaScript module [period_gamma_filter.mjs](period_gamma_filter.mjs) implements (1), (3), (4) and the phase-rotation constraints. It accepts a primitive valuation vector, the minimum realized increments and high counts per phase, and optional exact q,r. The [exact joint denominator cap](JointDenominatorCaps.md) now sharpens the filter even when q has not been computed: it enforces compatibility with the known exact beta denominator and tests W_b against the greatest compatible slope denominator. It does not claim that a candidate satisfying the filter is realizable. Its independent exact algebra regression solves the full b-step scaled gamma recurrence explicitly on 1,177 synthetic admissible rotation examples, including arbitrary multiple split phases, and checks (2) with cleared denominators; zero failures. These are arithmetic tests, not simulations of the real #746 orbit. Run the module directly with Node.js to reproduce that regression. The underlying result is paper mathematics and has not been Lean-formalized.

The complementary [absolute gamma theorem](TwoPositiveAbsoluteGamma.md) closes the entire two-positive primitive family including b=1, and [the two-split slope resultant](TwoSplitRepeat.md) gives b<=4 whenever at most two phases actually split. The open issue is using signed/weighted denominator cancellation with more splits, and closing the remaining b=3,4 two-split cases. No new authentic-root verdict, fatal-index cutoff or global Cover follows.
