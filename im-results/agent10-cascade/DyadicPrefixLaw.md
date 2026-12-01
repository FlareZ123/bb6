# Sharp bit-prefix law and conditional renewal for #746

**Status (1 December 2026): deterministic paper theorem, not a blank-root decision.** This strengthens [FiniteBlockValuationLaw.md](FiniteBlockValuationLaw.md) in three ways: linear instead of quadratic itinerary complexity, relative-error estimates for arbitrary *partial* valuation prefixes, and exact conditional renewal on odd-spaced progressions. The independent census [dyadic_prefix_law.mjs](dyadic_prefix_law.mjs) checked 55 progressions, 13,752 prepared starts, 15,376 binary prefixes (including incomplete valuations), and 37,229 forced itinerary intervals. Maximum observed itinerary count in this census was 8; a separate sharp 12-reset word had exactly 13 itineraries. The new comparison and ranking lemmas are in [PreparedWordCount.lean](PreparedWordCount.lean); the probability/counting argument below is paper-level.

## 1. Linear itinerary complexity at every level

Use the original-source reset formula in [PeriodicReset.lean](PeriodicReset.lean). Write

    G(k)=8*2^k-2k-3,  Q(k)=16*2^k+2k+5.
    k(x)=unique j with G(j)<=x<G(j+1).
    T_a(x)=3^a*(x+Q(k(x)))/2^(a+1).

The forced maps are defined for real x>=G(0), including a virtual extension at gates and nonintegral intermediate states. They are strictly increasing because Q and the gate sequence are strictly increasing. The exact identities

    G(j+1)=2G(j)+2j+1 > 2G(j),
    Q(j+1)=2Q(j)-2j-3 < 2Q(j)

give a comparison stronger than the two-consecutive-increment bound.

Let x<=y be two arbitrary starting points in the same level band k. The input band gives

    y < G(k+1)=2G(k)+2k+1 <= 2x+2k+1.
    y+Q(k)<2(x+Q(k)).

Thus after the first forced reset their ordered values satisfy y'<2x'. Suppose at any subsequent step x<=y<2x and their levels are j<=l. Since x<G(j+1), the bound y<2G(j+1)<G(j+2) forces l<=j+1. Consequently Q(l)<=2Q(j), and

    T_a(y) < 2 T_a(x)

for every a>=0. This proves that the range of each subsequent level coordinate, over the *entire* original band, has integer width at most one. All levels are nondecreasing as functions of the initial x (not just along one trajectory).

For a fixed length-r forced word, order the distinct level itinerary vectors by the initial x. Each change increases at least one of the r subsequent level coordinates; each coordinate can increase only once. Therefore there are at most **r+1** itinerary intervals. This holds for every initial level k>=0 and every valuation word, with no bound on its total exponent. It also holds on every subset of an initial band.

The count is sharp for real forced trajectories and for the forced partition of odd integer starts. Put v=2k+5. For the word of r zeros, until the first level change the forced values are

    x_i=Q(k)-(Q(k)-x_0)/2^i.

The threshold for crossing G(k+1)=Q(k)-2v at reset i is x_0>=Q(k)-2^(i+1)*v. If 2^(r+1)*v<Q(k)-G(k), the r thresholds lie strictly inside the initial band and are distinct odd integers. A starting value at G(k) has not yet crossed by reset r, so the factor-two lemma prevents any other start from reaching k+2 by then. Each threshold creates a distinct itinerary; all r+1 intervals contain odd integers. This proves sharpness (without asserting those forced zero valuations are genuine at every such start).

## 2. Arbitrary binary prefixes, including incomplete valuations

Start uniformly from any nonempty finite progression

    x_0 = b+2q*n,   0<=n<N,

with b odd, q positive odd, all points in one level-k band. This includes any contiguous portion of a fixed odd residue class, for instance a progression of points divisible by 3^T. No relation between q and k is needed.

At every virtual integer reset encode a valuation a as a zeros followed by a one. This produces an infinite binary stream even if a fatal gate is encountered, because the virtual integer reset is defined there and remains positive. For an arbitrary length-B binary word s write it uniquely as r complete valuation codes followed by t trailing zeros:

    s = 0^a_0 1 ... 0^a_(r-1) 1 0^t,
    H=sum(a_i+1), B=H+t.

On a forced itinerary of the r complete resets, the exact affine relation is

    2^H*x_r = P*x_0+C, P=3^A, A=sum(a_i),

with integer C fixed by the itinerary. The requirement that x_r is odd integral and that the next valuation is >=t is exactly

    P*x_0+C+2^H*Q(j_r) = 0 (mod 2^(B+1)).                 (1)

For t=0 this only requires x_r odd integral. In general (1) ensures integer x_r and oddness since Q(j_r) is odd; it also ensures divisibility of x_r+Q(j_r) by 2^(t+1). The earlier exact valuations follow because the forced intermediate coordinates are dyadic rationals forward from integer x_0 and ternary rationals backward from odd integer x_r; their denominators must therefore be one. Backward propagation of oddness then forces the exact prescribed valuations. Conversely the actual prefix implies (1).

Substitute x_0=b+2q*n into (1). Its constant term is even: for r=0 this is b+Q(k), and for r>0 the affine constant C is odd by induction. After dividing by two, the coefficient qP of n is odd. Hence on each itinerary interval there is exactly one residue of n modulo 2^B. If the interval has M progression indices, its count differs from M/2^B by strictly less than one (or is exact at B=0). Summation over the at most r+1 intervals proves the **pointwise binary-prefix law**

    |Pr(s)-2^(-B)| <= (r+1)/N <= (B+1)/N.                 (2)

The prefix s can end in arbitrarily many zeros; no final full valuation or upper bound on the next valuation is required. The completed valuation-word theorem is now |Pr(w)-2^(-H)|<=(r+1)/N, including words with H arbitrarily large.

## 3. Sharp information horizon and relative error

Let U_B be uniform on all length-B binary words and P_B the law from the progression. Equation (2) gives

    dTV(P_B,U_B) <= min(1,(B+1)*2^(B-1)/N).
    dTV(P_B,U_B) >= max(0,1-N/2^B).

The lower bound holds because the support of P_B contains at most N words. Write S=log2 N. For every fixed epsilon>0, the distance tends exponentially to zero when B<=(1-epsilon)S as N tends to infinity, and tends exponentially to one when B>=(1+epsilon)S. This is a sharp entropy horizon in *consumed binary bits*, avoiding the binomial tail that arose for a fixed number of full resets.

More strongly, for every nonempty event E of binary prefixes,

    |Pr(E)/U_B(E)-1| <= (B+1)*2^B/N.                      (3)

This is a multiplicative approximation even for exponentially rare events. It permits arbitrary stopping rules depending only on the first B bits, without requiring the event to have probability bounded away from zero. The same proof applies to variable-length prefix-free events with lengths at most B by extending all cylinders to length B.

## 4. Exact conditional renewal (finite entropy, not a random root)

Condition the initial progression on a specified completed valuation word and a specified exact level itinerary, provided the event has positive mass. With H,A as above, (1) for t=0 selects one residue class of n modulo 2^H in one interval. Thus the remaining initial indices form a finite progression, and their exact current coordinates form a finite progression of step

    (P/2^H)*(2q*2^H)=2q*3^A,

within the specified final level band. Uniform conditioning on the prefix and itinerary makes these current coordinates uniform, because the affine map is injective. The odd part q*3^A of their spacing is irrelevant to the dyadic inverse, so **(2)–(3) apply again to the suffix with N replaced by the exact surviving cohort size M**.

In particular, for a full initial band restricted to an odd residue modulo q, N is asymptotic to 4*2^k/q whenever q=o(2^k). Conditioning on divisibility by 3^T, or on exact nonzero unit residue modulo 3^(T+1), leaves an exponential cohort if T<=(1/log2(3)-epsilon)k. The horizon in bits is then log2 N = k-T log2(3)+O(1). For exact ternary valuation, one may condition on the two nonzero unit classes separately; the mixture of the two uniform laws satisfies the same estimate with the smaller cohort size. If q is large enough that N is small, the law makes no typicality claim.

The renewal is exact for an ensemble after an arbitrary prescribed prefix; no assumption of independence between its past and future level itineraries is used. It emphatically does not provide renewed entropy to a single deterministic initial condition. As M shrinks to one the approximation is necessarily vacuous.

## 5. Hazard bound under a deterministic bit budget

At any prefix with H<=B completed bits and A total valuation, the current coordinates on one itinerary and compatible initial residue are spaced by 2q*3^A. A direct fatal gate admits at most one point. For an even level exit, the necessary pre-exit strip at level j is

    16*2^j-3(2j+5) <= x < 16*2^j-(2j+5),

of width 2v with v=2j+5. It admits at most 1+v/(q*3^A) points, so the combined count on this itinerary is at most 2+v/(q*3^A). Each forced level increases by at most a+1 at every k>=0: G(j)>=5*2^j (by 2j+3<=3*2^j), and T_a(x)<16*2^j*(3/2)^a<5*2^(j+a+2). Levels also never decrease, since x<Q(j) and T_a(x)>= (x+Q(j))/2>x. Hence j<=k+H<=k+B.

For m>=1, the words of total completed bits H=m correspond to the 2^(m-1) positive compositions of m. If A=m-r, weighting each word by 3^(-A) gives exactly (4/3)^(m-1), since every internal gap in the m bits can either end a code (weight 1) or continue it (weight 1/3). Include the empty word. Summing to B yields 2^B words and total weight 3*(4/3)^B-2. With the linear itinerary bound, the number of initial points that encounter either hazard at any prefix with completed-bit count H<=B is at most

    (B+1) * [ 2*2^B + (2(k+B)+5)/q * (3*(4/3)^B-2) ].    (4)

For **direct fatality alone**, the simpler bound is (B+1)*2^B. These estimates count even exits also at the last state before or at the bit budget, regardless of whether the following reset would consume more bits; this only enlarges the union-bound event. Dividing by N gives the prepared probability. Virtual and actual paths agree up to the first direct fatality. The bound removes the extraneous k factor from the leading 2^B term of the earlier hazard estimate, and exhibits the benefit of large odd spacing in conditional cohorts.

## 6. Reproduction and limits

Run `node dyadic_prefix_law.mjs` in this directory. The test compares independent direct virtual bit streams with exact forced affine interval and modular progression counts for every B-bit string in each selected cohort. It uses integer arithmetic even for the hazard bound. It includes all levels 0 through 10, q in {1,3,5,9,27}, arbitrary trimmed offsets, and an independent sharp linear-itinerary witness at k=20. Observed: 55 cohorts; 13,752 starts; 15,376 prefix words; 37,229 intervals; 870 sampled hazard occurrences across the different cohorts (not a probability estimate); sharp forced witness 13 intervals for length 12.

The mathematical mechanism is a super-doubling gate scale and a sub-doubling seam scale, not a random-residue heuristic. It is valuable for precise finite-prefix search design and impossibility of indefinitely refreshing an iid approximation for a fixed finite ensemble. **It does not show that the authentic #746 root avoids any rare event.** No Cover, all-time nonhalting certificate, or unconditional BB(6) decision is claimed.
