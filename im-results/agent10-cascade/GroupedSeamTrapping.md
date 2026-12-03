# Eventual two-positive valuation exclusion with grouped seam separation

**Theorem (3 December 2026; paper proof).** Let W=(0^m,u,0^n,v) be a primitive periodic valuation word of #746 with u,v>=1 and arbitrary m,n>=0. Define its two exact ideal grouped maps as in section 1. No infinite genuine successful reset trajectory (rooted or prepared) can have eventual valuation word W if either grouped map is uniform, or if both split and the seam of either lies in the closed gap omitted by the other's image. No assumption of periodic level increments is made. For every such fixed word, the maximal genuine prepared block following W at level k has length

    L0 k/(s+L0) + O_W(log(k+2)),

where L0=m+n+2, s=u+v, with an upper additive error bounded by a constant depending only on W. The criterion is entirely rational and covers unbounded valuations and zero runs. It is not a blank-root decision or Cover.

The recent [complete two-positive full-token exclusion](TwoPositiveAbsoluteGamma.md) is essential: it rules out every strict periodic full-token word induced by W, regardless of zero runs or repetition. The new issue is forcing that periodicity under the exact vanishing perturbation, rather than assuming it.

## 1. Exact grouped ideal maps

Use [EventuallyConstantValuation.md](EventuallyConstantValuation.md), [AlternatingValuationTrap.md](AlternatingValuationTrap.md), [FiniteBlockValuationLaw.md](FiniteBlockValuationLaw.md). At a successful nonfatal source entry X,k let z=(X+2k+3)/(16*2^k). The exact normalized update for valuation a and increment delta is

    z'=3^a(z+1)/2^(a+1+delta)+e,
    e=[2*3^a/2^(a+1)+2k'+3]/(16*2^k'),
    1/2<z,z'<1.

For bounded valuations, e tends uniformly to zero as k tends to infinity, also on finite blocks. An infinite successful orbit has unbounded, nondecreasing levels. The limiting phase-labeled relation on the closed band is the same recurrence with e=0 and any natural delta giving a closed-band output. As proved in EventuallyConstantValuation.md, every closed-relation cycle through a positive valuation avoids both endpoints and every interior seam: its cyclic coordinates have odd denominators coprime to 3, 1/2 is impossible, and 1 traces back through zero tokens to an impossible positive-valuation predecessor. Thus every infinite closed-relation path visits the finite phase-labeled singular set only finitely often. After its last singular visit it follows the ordinary ideal maps. This also handles the exceptional endpoint branch of a zero token.

An ideal zero token is z->(z+1)/2. For a group of m zeros followed by a>0, put

    lambda=log2(3/2), d=floor(lambda a),
    C=2^(m+1)-1, c=3^a/2^(a+m+1+d).

Its ordinary grouped map on 1/2<z<1 is f(z)=c(z+C) if c(z+C)<1, and f(z)=c(z+C)/2 if c(z+C)>1. Indeed the undivided grouped output is between 1/2 and 2, and c(C+1)=3^a/2^(a+d) lies strictly between 1 and 2. Equality at the seam is treated by the closed relation. A group is uniform precisely when c(C+1/2)>1 (equality impossible by parity), in which case every ordinary point uses the high branch. Otherwise its seam sigma=1/c-C lies strictly in (1/2,1) and it splits.

This is an exact rational criterion, computable using bitlength(3^a)-1-a for d. In the split case the grouped low multiplier c is less than 2/3; in the uniform case the realized high multiplier c/2 is less than 1/2. In both cases c<2^-m. In particular a sufficient unbounded uniformity condition is

    2^(m+2) >= 3^a.

For c(C+1/2)>1 is equivalent to 3^a-2^(a+d)>3^a/2^(m+2); the left side is a positive integer, and equality of the original band comparison is impossible. A sharper exact test uses the actual integer difference 3^a-2^(a+d). Thus even a split-capable individual positive token can become uniform after its preceding zeros.

## 2. At most one effective grouped seam

Suppose one of the two groups is uniform. Rotate the word to put that group first. Its ordinary ideal map is affine with rational coefficients and strictly contracting; the return map followed by the other group has at most one seam. If it has no interior seam it is a single affine contraction. Its closed-band fixed point must be strict at every intermediate phase by the boundary-cycle exclusion above.

If there is an interior seam, the return map has exactly the two-interval form used in EventuallyConstantValuation.md: in u0=2z-1 coordinates the low branch is A*u0+B, the high branch (A/2)*(u0-eta), eta=(1-B)/A in (0,1), with rational parameters and 0<A<1. The left limit at the seam is 1 and the right limit 0; consequently 1-A<B<1. The published Gaivao--Laurent--Nogueira rational rotation-number theorem and finite omega-limit conclusion apply exactly as in that earlier note. Exceptional limit sets containing an endpoint are impossible here, by the same finite-limit-set closed-relation cycle argument. Every ordinary return trajectory therefore approaches a finite strict cycle; the phase-labeled intermediate cycle is also strict.

An infinite closed-relation path eventually follows an ordinary trajectory by section 1, so it too approaches the finite attracting phase cycle. The robust transfer in section 4 forces eventual full-token periodicity of any genuine source orbit with this eventual valuation word. That contradicts TwoPositiveAbsoluteGamma.md. The theorem includes all words with at most one individually split-capable positive phase, but also words with two such phases whose preceding zeros remove one grouped seam.

## 3. Two split groups with a separated seam

Suppose both grouped maps split, with parameters (c_i,sigma_i). Put l_i=sigma_i-1/2 and r_i=1-sigma_i; both are positive and l_i+r_i=1/2. Their closed image pieces are exactly

    bottom_i=[1/2, 1/2+(c_i/2)r_i],
    top_i=[1-c_i l_i, 1].

The omitted gap is nonempty because c_i<=2/3. Assume after rotation that sigma_2 lies in the closed gap between bottom_1 and top_1, i.e.

    1/2+(c_1/2)r_1 <= sigma_2 <= 1-c_1 l_1.           (1)

On the strict band, group 1's low branch then feeds group 2's high branch, and group 1's high branch feeds group 2's low branch, including when a gap endpoint equals sigma_2 (the extreme image endpoint is not attained on the ordinary strict domain). The return map F=f_2 o f_1 has two ordinary affine branches of the same contraction multiplier c_1 c_2/2. Crucially its jump at sigma_1 is **upward**, not a normalization wrap:

    F(sigma_1-)=1/2+(c_2/2)r_2,
    F(sigma_1+)=1-c_2 l_2,
    F(sigma_1+)-F(sigma_1-)=1/2-c_2 sigma_2/2>0.

Therefore F is order preserving on the ordinary domain. Every trajectory avoiding singularities is monotone from its first comparison F(z) versus z: applying an order-preserving map preserves that comparison, and the band is bounded. Its limit z* gives a closed-relation return fixed point by compactness, including limits at a seam or band endpoint. But the latter cannot occur, since a closed cycle containing any singular point is impossible by section 1. Thus the limit is a strict fixed point, with both intermediate group paths strict. There are at most two such fixed points, one per affine branch. No rotation-number theorem is needed for this separated-seam family.

Every infinite closed-relation path visits singularities only finitely many times, so eventually is an ordinary trajectory and approaches one of this finite set of strict phase cycles. The robust transfer below again forces eventual periodic full tokens (indeed b=1 in this case), contradicted by TwoPositiveAbsoluteGamma.md.

## 4. Robust transfer and sharp finite-block length

In either covered case, let C* be the finite union of strict phase-labeled limit cycles just described. Choose sufficiently small disjoint neighborhoods of their points at each phase, with closures entirely in the correct branch interiors and in the strict band. The correct ideal branch contracts by at most 2/3, and wrong branches have outputs separated from the closed band at the cycle points. Thus with sufficiently small source error the neighborhoods trap genuine paths and force the corresponding full token cycle. Every infinite closed-relation path enters this union. Compactness of the closed band and closed relation gives a uniform finite T for entry: otherwise arbitrarily long paths outside the open union give an infinite path outside by a diagonal compactness argument. The same bound holds for all sufficiently late genuine finite source paths, since a sequence of counterexample T-step paths at levels tending to infinity has a closed-relation limit with errors tending to zero. This argument covers all starting phases, and also a finite periodic pattern that has not yet been assumed to repeat forever.

If the source continues W indefinitely, it eventually follows a periodic full token word, a contradiction as above. For a finite block following W, after at most T tokens it follows one of finitely many strict ideal cycles as long as W continues. For each such full cycle of length p, total denominator expenditure H=p(s+L0)/L0 and level increment D>0, use the exact integer residual argument of AlternatingValuationTrap.md, section 4. In detail the exact affine particular solution f(k)=alpha*2^k+beta*k+gamma has odd rational denominators; after clearing a fixed odd denominator the integer residual Y satisfies 2^H Y_next=3^A Y. A nonzero initial residual with magnitude at most 2^(k1+c_W) can survive n complete cycles only if nH<=k1+c_W. Here k1<=k+C_W by the bounded preperiod and source level-cap lemma.

The zero-residual case cannot survive two complete cycles: three odd integral period endpoints would, by the three-boundary congruence recurrence in PeriodicCertificate.lean, give all future odd integral endpoints and integral intermediate tokens. Strict ideal slopes ensure the source bands eventually hold, hence this yields an infinite genuine prepared full-token periodic suffix with primitive valuation word W, excluded by TwoPositiveAbsoluteGamma.md. (The same argument is written in AlternatingValuationTrap.md and is independent of the particular pattern.) Thus the maximal number of tokens following W is at most L0*k/(s+L0)+O_W(1).

For the matching lower bound, take r=L0*floor((k-4 ceil(log2(k+2)))/(s+L0)) tokens of the forced valuation word, for large k. The total binary denominator H_r<=k-4 ceil(log2(k+2)), and r<=k. By FiniteBlockValuationLaw.md the virtual prepared trajectories partition into at most 1+r(r+1)/2 affine level itineraries. The odd-integrality congruence selects at least (4*2^k-1)/2^H_r minus this number of starting odd coordinates. Each itinerary has fixed intermediate levels and strictly increasing affine intermediate coordinates, so at most one start per itinerary per phase hits a fatal gate. At most (r+1)(1+r(r+1)/2) compatible starts can be fatal anywhere through the final coordinate. The congruence count exceeds that polynomial for sufficiently large k. Hence some genuine prepared start realizes the whole forced word without fatality. This gives L0*k/(s+L0)-O_W(log(k+2)), as claimed. The lower bound needs no trapping hypothesis.

## 5. Exact geometry of the remaining two-seam family

If neither uniformity nor separated-seam test applies, each seam must lie strictly inside one of the other's extreme image intervals. They cannot occupy opposite sides. For instance sigma_2 in bottom_1 implies l_2<(c_1/2)r_1, while sigma_1 in top_2 implies r_1<c_2 l_2; their product would give 1<c_1 c_2/2, impossible. The other opposite-side case is symmetric.

Thus every uncovered two-positive pattern has **both seams near the lower endpoint**, or **both near the upper endpoint**. The restrictions can be evaluated directly without any simulation:

* Lower/lower: l_1<(c_2/2)r_2<c_2/4<2^(-n-2) and l_2<2^(-m-2). But l_1=(2^(a+m+d+2)-(2C+1)3^a)/(2*3^a) with a=u, and its positive numerator is odd, so l_1>=1/(2*3^u). Hence 2^(n+1)<3^u and 2^(m+1)<3^v.
* Upper/upper: r_1<c_2 l_2<c_2/2<2^(-n-1), and similarly r_2<2^(-m-1). The exact seam identity is r_1=2^(m+1)(1-2^(u+d_u)/3^u)>=2^(m+1)/3^u. Consequently 2^(m+n+2)<min(3^u,3^v). More sharply both nearest-power distances eta_a=1-2^(a+d_a)/3^a satisfy eta_a<2^(-m-n-2). The explicit rational two-logarithm bound already used in TwoPositiveNearBalancedZeros.md therefore forces m+n=O(log(min(u,v)+1)) in this upper/upper family, with an effective but large constant. The exact inequalities are stronger practical tests.

These remaining same-side families are not claimed excluded. The finite robust component-graph method of AlternatingValuationTrap.md may resolve individual cases, but its universal termination remains unproved. This theorem closes unbounded additional eventual valuation classes without a larger finite census and explicitly localizes what is left. It remains paper mathematics over source recurrence and prior periodic exclusion, not a new Lean acceptance, fatal-index cutoff, or unconditional Cover.
