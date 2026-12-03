# Sharp alternating-valuation run law and robust two-phase trapping for #746

**Result (3 December 2026).** For any distinct fixed valuations a,b >= 0 with max(a,b)<=4096, no infinite successful reset trajectory can have eventual valuation word (a,b) repeated. This also holds without a magnitude bound whenever at most one phase is split-capable. More quantitatively, if L_{a,b}(k) is the maximum length of a genuine alternating-valuation block starting at any valid prepared level-k entry (either initial phase), then, for these pairs,

    L_{a,b}(k) = 2k/(a+b+2) + O_{a,b}(log(k+2)),

with an upper error bounded by a constant depending only on the pair. The lower bound holds for every pair of fixed valuations. This is a paper theorem plus exact integer computation, not a Lean theorem, blank-root decision, fatal-index cutoff extension or Cover.

The previous [AlternatingValuationPeriod.md](AlternatingValuationPeriod.md) excludes every primitive two-phase valuation period **provided the full tokens are periodic**. [EventuallyConstantValuation.md](EventuallyConstantValuation.md) supplies robust periodic trapping when at most one phase is split-capable. The genuinely new part here is a general finite, error-tolerant component-graph criterion for periodic forcing with multiple split phases, its complete two-split census through valuation 4096, and the sharp finite-block length result even in the zero-residual case.

## 1. Exact recurrence and permitted branches

As in EventuallyConstantValuation.md, write x=2h+5, G(k)=8*2^k-2*k-3 and z=(x+2k+3)/(16*2^k). A genuine successful nonfatal transition with token (a,delta) has z,z' in (1/2,1) and

    z' = [3^a/2^(a+1+delta)]*(z+1) + e,
    e = [2*3^a/2^(a+1)+2*k'+3]/(16*2^k').

Here e>0 and, for bounded a and k' tending to infinity, e tends to zero uniformly. For each fixed finite set of valuations and each epsilon>0 there is a uniform level beyond which 0<=e<=epsilon, also on finite blocks. Genuine levels never decrease. Along any infinite successful orbit they tend to infinity by strict height growth.

For a>0 define d=floor(log2(3^a))-a and c=3^a/2^(a+1+d), so 1/2<c<1. The split-capable condition is 3c<2. Equality is impossible. In that case and for |e|<=1/8, only delta=d or d+1 can send any point of the closed band into the band: delta<=d-1 gives unperturbed output >=3c>3/2, while delta>=d+2 gives output <=c/2<1/3. Thus both candidates have multipliers c,c/2; no branch is dropped even at a seam or an endpoint. Zero valuation and non-split phases are covered by the earlier one-split theorem for the relevant two-phase words.

## 2. A finite robust component-graph certificate

Let M=2^p, and represent a union U of closed intervals in [1/2,1] by its maximal connected components with endpoints integer multiples of 1/M. Choose the grid error bound epsilon=1/M. For each allowed multiplier r choose integers C_- and C_+ with C_-/M<=r<=C_+/M (the exact floor and ceiling). For a component [l/M,h/M] define its candidate interval for this branch to have endpoints, in grid units,

    lower = max(M/2, floor(C_-*(l+M)/M)-1),
    upper = min(M, ceil(C_+*(h+M)/M)+1).

Discard it if lower>upper. These intervals enclose every true branch output in the closed band for **any** error in [-1/M,1/M]. Take their union, merging intersecting intervals. Denote the resulting operator F_a. It is monotone under set inclusion: each component of a smaller finite closed union lies in a single component of the larger one, and the branch bounds are monotone in the two endpoints.

Starting U_0=[1/2,1], set V_i=F_a(U_i), U_(i+1)=F_b(V_i). By monotonicity U_(i+1) is contained in U_i, and V_(i+1) in V_i. Suppose some i has the following checkable property:

* Every component of U_i has exactly one nonempty branch interval under F_a.
* Every component of V_i has exactly one nonempty branch interval under F_b.

An empty image already excludes any infinite continuation. Otherwise the unique branch interval is connected, and lies in one component of V_i or U_i respectively (for the second phase use U_(i+1) subset U_i). Hence the two finite lists of components form a deterministic, phase-labelled graph with a unique next vertex and increment at each vertex. Any genuine sufficiently high alternating block enters this graph after 2i transitions, and for as long as it continues its full tokens follow the graph. Every infinite path in a finite deterministic graph is eventually periodic. This conclusion requires neither convergence to a single ideal orbit nor any genericity assumption on parameters, and tolerates all allowed errors independently.

The construction applies unchanged to an arbitrary finite periodic valuation word: propagate the successive phase images, verify uniqueness of every branch on every component, and use nesting on return to the first phase. It is a sound certificate, not a claimed terminating algorithm for every word. To exclude a valuation word one still needs a theorem excluding all full token cycles induced by its graph, or can test those individual cycles by exact periodic rigidity.

For the sharp finite-block theorem below, any cycle of this graph traversing a positive valuation has a strict ideal slope cycle. Indeed the ideal affine branch maps each component into the next (the zero-error case). The product of its slopes is less than one for split phases. Its fixed point belongs to the closed component cycle, by the interval mapping property. As proved in EventuallyConstantValuation.md, any closed-relation cycle of positive valuation sum avoids endpoints and seams: its slope denominators are odd and coprime to 3; 1/2 is impossible and a coordinate 1 would trace backwards through zero valuations to an impossible positive-valuation predecessor. The cycle has D>0 by the strict slope product (or directly d>=1 for the two split phases). The older one-split robust trap also has these properties.

## 3. Complete integer census

Run `node alternating_valuation_trap.mjs 4096`. The coefficient floor/ceiling computations use exact BigInt powers of 3 and 2. At p=24 all intermediate Number integers are strictly below 2^49 (C_+<=M and l+M<=2M); all divisions are by a power of two, so floor and ceiling are exact. Unresolved pairs are recomputed with arbitrary-precision integers at p=96, not counted as exclusions until the deterministic graph test succeeds.

Among valuations 1..4096 there are 1,700 split-capable ones. All C(1700,2)=1,444,150 distinct unordered split pairs were checked. Either starting phase is covered by rotating an alternating suffix. The 24-bit enclosure certified 1,444,086 pairs, with i<=8 and at most 24 total components in U_i,V_i. The remaining 64 all passed the 96-bit enclosure, with i<=9 and at most 24 total components. No pair remains. The exact combined output is in [alternating_valuation_trap.json](alternating_valuation_trap.json). There is no assumption of random residues, numerical approximate orbit convergence, or numerical non-occurrence of a seam.

For every covered distinct pair, any infinite genuine trajectory with eventual alternating valuations must therefore have an eventually periodic full token word. Its primitive valuation word has length two. This contradicts the existing all-parameter theorem in AlternatingValuationPeriod.md. When one valuation is zero the grouped one-positive theorem also applies. Equal pairs were already excluded by EventuallyConstantValuation.md. In particular any infinite successful trajectory that is eventually alternating with two split-capable distinct valuations would require at least one of them to exceed 4096. This is an all-time exclusion for each of the finitely specified valuation patterns, not a finite simulation of the authentic orbit.

## 4. General precision bound, including the zero residual

Fix a covered pair. For sufficiently large starting level k, the robust graph (or the earlier one-split trap) gives a bounded preperiod of at most T tokens before a genuine alternating block follows a periodic full word w for as long as it continues. In the graph case T can be taken as 2i plus the number of vertices; there are finitely many possible cycle words and rotations. All their strict ideal slopes have just been justified. If the alternating block is shorter than T, it is harmless. By the source level cap, the level k1 at entry into the periodic part is at most k+(max(a,b)+1)T.

Let p_w be the length of one full word, H=sum(a_i+1)=p_w*(a+b+2)/2, A=sum a_i, and D=sum delta_i>0. As in [ConstantValuationRuns.md](ConstantValuationRuns.md), exact composition has integer coefficients S,T0,U:

    P*x_next=R*x+S*2^k+T0*k+U,   P=2^H, R=3^A.

Its rational particular solution f(k)=alpha*2^k+beta*k+gamma has

    alpha=S/(P*2^D-R),
    beta=T0/(P-R),
    gamma=(U-P*beta*D)/(P-R).

All denominators are odd and the first is positive by the strict ideal cycle. Clear denominators by a fixed positive odd M_w. For n complete consecutive repetitions, the integer residual y_j=M_w*(x_j-f(k1+jD)) satisfies P*y_(j+1)=R*y_j. Hence 2^(H*n) divides y_0. There is a computable word-specific b_w with |y_0|<=2^(k1+b_w), by the source band and k1<=2^k1. If y_0!=0, this bounds n*H<=k1+b_w.

**The zero-residual exception cannot persist for two complete repetitions.** If y_0=0 and n>=2, the three endpoint heights f(k1),f(k1+D),f(k1+2D) are odd integers. With the odd denominator M_w, their numerators have the form L*G^j+B*j+C, G=2^D. The characteristic recurrence with coefficients (G+2), -(2G+1), G preserves the congruence M_w mod 2M_w because the coefficients sum to 1. Hence every future period endpoint is odd integral. Inside each word the exact rational recurrences give denominators powers of 2 forwards and powers of 3 backwards, so every intermediate value is integral and is odd by the single-token equation. The strict ideal slopes imply all source bands and natural-height conditions eventually hold, as their positive exponential terms dominate the linear terms. Thus the rational particular solution would yield an infinite genuine prepared suffix with periodic full tokens and the same two-phase valuation word. This contradicts AlternatingValuationPeriod.md. This argument generalizes the zero-residual treatment from a fixed denominator obstruction to **any** known excluded periodic full word with a strict ideal cycle, and uses the three-boundary congruence lemma in PeriodicCertificate.lean.

Consequently any sufficiently long alternating block has nonzero residual once two full cycle repetitions have occurred. Its length is at most T+p_w+(k1+b_w)*p_w/H; short blocks add at most 2p_w to a pair-specific constant. Maximizing over the finitely many trap cycles and rotations proves

    L_{a,b}(k) <= 2k/(a+b+2) + C_{a,b}

for sufficiently large k. For the finite graph certificate all constants are effective: the graph, T, cycle words, rational particular solutions, residual bounds and a level with e<=1/M are obtained by finite exact arithmetic. For at-most-one-split pairs the compact uniform trap of EventuallyConstantValuation.md supplies the same upper conclusion.

## 5. Matching lower bound for all fixed pairs

This direction does not require the trap or any exclusion theorem. Fix either initial phase and let r=2*floor((k-4*ceil(log2(k+2)))/(a+b+2)), for large enough k that r>=0. The forced alternating word has total denominator H=r*(a+b+2)/2<=k-4*ceil(log2(k+2)) and r<=k. By [FiniteBlockValuationLaw.md](FiniteBlockValuationLaw.md), its virtual prepared trajectories partition into at most L_r=1+r(r+1)/2 affine level itineraries, and the number of compatible initial odd coordinates is at least N_k/2^H-L_r, where N_k=4*2^k-1. Odd integrality at the endpoint suffices for the full forced valuation word.

Within each itinerary, each intermediate coordinate is strictly increasing affine in the start, and its level is fixed. At most one starting point can hit the fatal gate at any given intermediate phase. Thus at most (r+1)*L_r compatible starts can be fatal anywhere through the final coordinate. Since N_k/2^H >= 3*(k+2)^4 > (r+2)*L_r, at least one compatible start has no fatality. It realizes the complete r-token genuine alternating block. This proves

    L_{a,b}(k) >= 2k/(a+b+2) - O_{a,b}(log(k+2)).

In fact the same argument applies to any prescribed periodic valuation word of mean denominator expenditure H0/p0, choosing a whole number of periods with total H<=k-4*ceil(log2(k+2)). Together with the general finite-graph/zero-residual upper argument this gives the sharp asymptotic coefficient p0/H0 for any such word whose robust graph and exclusion of its cycles are established.

## 6. Boundary and next step

The new result constrains hypothetical infinite trajectories of #746 and gives a sharp quantitative restriction on long alternating patterns, independent of the actual start. It does not show that the authentic trajectory is eventually alternating, nor rule out aperiodic valuations, arbitrary large two-split pairs, or other periodic words. No fatal index is newly certified unreachable; the source-accepted root cutoff remains 1,554,323. The exact finite enclosure and its correctness argument have not been kernel-checked. The local shell/Python service was unavailable; the integer census ran in the JavaScript tool. A useful next mathematical target is an effective universal characterization of the two-phase exceptional parameter set, or applying the graph/precision argument to a source-connected rooted obstruction rather than simply extending the valuation cap.
