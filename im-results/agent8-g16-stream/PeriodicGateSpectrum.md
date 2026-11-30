# G16: exact all-periodic-response gate spectrum and compressed target seek

**Status:** new paper-level exact theorem for the ordinary G16 model. The two previously inconclusive fixed-depth robust-response lifts (to depth 2 and depth 3) are now excluded by explicit exact arithmetic, not a wider tolerance test. The compressed oracle has 82,000 bounded-map comparisons, 247,595 target-seek comparisons, and 3,000 independent periodic-power classifications. No new all-depth root invariant, source-machine Cover or global BB(6) decrement is claimed.

This strengthens Agent27's [five-wide periodic response exclusion](../agent27-g16-carry-stream/FixedDepthFlux.md). Rather than include all values within five of one chosen periodic trajectory, use the exact two/three possible outgoing state values at an active output.

## 1. Exact outgoing spectrum

Use grouped active parameters s (passive mass since the preceding input carry plus the signed carry offset), with s>=0 on the ordinary causal streams under consideration. An input carry group has mass s+6. The ordinary transformation is f_s(a)=floor((a+s)/2)+(2 if even, 5 if odd); an outgoing carry occurs iff a+s is even. For the returning lower-envelope path from [PeriodicCarryMultiplicity.md](PeriodicCarryMultiplicity.md), set

    L_j = ceil((L_(j-1)+s_j)/2)+2,
    p_j = (L_(j-1)+s_j) mod 2.

Every phase maps the five ranks 0,...,4 bijectively to the next five ranks, by r -> (3r+2p_j) mod5. If p_j=0, outgoing carries originate at ranks 0,2,4, whose new ranks are 0,1,2. If p_j=1, they originate at 1,3, whose new ranks are 0,1. Thus the exact set of possible post-carry ordinary states across all periodic responses is

    L_j, L_j+1, ..., L_j+2-p_j.

In the integral steady-roster exception there is one extra state L+5 at the boundary. Its trajectory is the all-odd fixed endpoint and never emits a carry, so it contributes no other state. Every rank in the displayed spectrum is attained by some periodic response, since the returning five-state envelope is permuted, and this holds at every prescribed period number n (the starting rank can depend on n).

Let q_j be the parent hypothetical gate at input carry phase j in one period. The parent's collapsed gate increases by the grouped mass: q_j=q_(j-1)+s_j+6. By flux conservation the child's hypothetical gate at an outgoing carry is q_j minus its post-carry ordinary digit. Put B_j=q_j-L_j. The envelope equation gives the exact difference identity

    B_j-B_(j-1) = L_j+2-p_j.

Consequently the child gates possible across all steady response choices at that phase are the consecutive integers

    I_j = [B_j-(2-p_j), B_j]
        = [B_(j-1)+L_j, B_j].

This is a set equality, not just a width-five enclosure. It has two or three elements and is at the end of a strictly increasing chunk. The chunks partition (B_0,B_0+S], where S is the total input period mass, because L_k=L_0 and q_k=q_0+S. The union of intervals in one period has exactly sum_j(3-p_j) elements, at most 3k. Across all future periods the exact union is the same interval set translated by nS, n>=0. This last assertion quantifies over all possible periodic response choices, not a fixed selected state. For a fixed selected state the relevant phase cycle may instead return after m periods.

No assertion is made for transient ordinary states. Their outputs need separate finite checks.

## 2. Complete power-of-two criterion for the all-state union

For a genuine periodically returning causal prefix, conserved flux gives S=8 times elapsed period length. The earlier G16 phase-order theorem gives S=2^a 5^b. Write g=2^a. For an integer H in (B_0,B_0+S], its progression H+nS contains an arbitrarily large positive power of two iff

    g divides H, and (b=0 or 5 does not divide H/g).

Necessity follows by reduction modulo g and, when b>0, modulo 5. For sufficiency, 2 generates the units modulo 5^b: its order mod5 is 4, and the binomial theorem gives v5(2^(4*5^j)-1)=j+1 inductively, since v5(16-1)=1. Thus its order is exactly 4*5^(b-1), the number of units. Choose infinitely many exponents e>=a with 2^(e-a) congruent to H/g modulo 5^b; sufficiently large powers yield n>=0. The b=0 case is immediate.

Therefore an exact high-power exclusion checks the interval union only at the multiples of g in one base period, omitting multiples whose quotient is divisible by 5 when b>0. There are exactly 5^b candidate multiples before that omission, independent of the number of carry phases. The remaining small powers 2^e with e<a must be checked separately. For any such power P>B_0, take the unique H=P-floor((P-B_0-1)/S)*S in (B_0,B_0+S]; this has nonnegative progression index, and membership of H in the interval union is equivalent to membership of P in the future union. Powers <=B_0 are impossible.

Thus the method gives a necessary-and-sufficient arithmetic test for whether *any* periodic response can produce a hypothetical power gate, not merely a sufficient high-valuation window test. A positive result is not proof of an authentic G16 hit: it might select another response, or occur after the actual dynamic top has already split.

For a fixed modulus g, the exact spectrum forbids at most 3k offset residues (instead of the earlier worst-case 11k from an arbitrary +/-5 envelope). When b=0, the phase intervals are disjoint mod S and this count is exact with the p_j correction. Offset-density bounds do not certify the one authentic offset.

## 3. Exact target seek without expanding a period

Represent the grouped word by a concatenation DAG. A node stores active length, mass, and its bounded scalar envelope map G_W(L), on 0<=L<=M. Pick M>=max_j(s_j+4), which is an invariant cap because g_s(M)<=M. Each leaf is ceil((L+s+4)/2); the composition is ceil((L+B)/2^N), hence is monotone with unit jumps at equally spaced integer thresholds. Represent it by four fields: output at zero, threshold count, first threshold, threshold stride. Normalize unused or single-threshold spacing to one.

For U followed by V, the new output endpoints are V(U(0)), V(U(M)). Its thresholds are exactly the thresholds of V in (U(0),U(M)] pulled back through U's increasing staircase. The first is obtained by two threshold lookups, and if at least two survive the stride is the product of the two original strides. This gives exact composition with constant-size records even when 2^N itself is not representable within the cap. This is the scalar-envelope specialization of [Agent20's bounded staircase work](../agent20-g16-bounded-silent/README.md).

Find the lower fixed envelope L_0 by bisection for the least x with G_W(x)<=x. This exists by the cap and equals a fixed point: G_W(x)-x is nonincreasing with successive differences zero or minus one. For a nonempty word it is positive at zero and nonpositive at M. This yields the lower fixed envelope without forming the huge weighted sum W.

Given a target H in (B_0,B_0+S], at a node U followed by V compute

    L_mid=G_U(L),
    B_mid=B+mass(U)+L-L_mid.

If H<=B_mid, descend U; otherwise descend V with these new starting values. The chunk monotonicity ensures exactly one leaf can contain H; at that leaf compare it with B_j-(2-p_j). The seek takes at most depth(DAG)+1 node visits and uses constant many bounded envelope lookups and exact mass operations per visit. There is no need to evaluate every carry phase or materialize all m periodic responses.

If 5^b is small relative to carry count, query every eligible high-power residue using this seek rather than scanning the period. If 5^b is large, the direct phase-spectrum scan remains a useful alternative. This is an exact algorithmic trade-off, not a claim that every authentic driver has a short grammar.

## 4. Resolve the two earlier inconclusive lifts

The exact [Agent27 robust window receipt](../agent27-g16-carry-stream/fixed-depth-window-68.json) has 66 positive lifts out of 68; its only inconclusive cases are child depths 2 and 3, with minimum circular distances 1 and 5. Here are direct stronger exclusions, covering all steady response choices on those authentic parent drivers.

**Child depth 2.** Base period has grouped s=2, mass S=8, returning minimum L=6. The collapsed root value 19 gives q_0=17, B_0=11, and the first input carry gate q_1=25. The possible outgoing ordinary states are 6,7,8, so the possible child gates in one period are exactly 17,18,19. None is a multiple of 8, and there is no smaller power greater than B_0. All their forward translates by 8 avoid powers.

**Child depth 3.** The actual first ordinary state 9 under the constant base follows the four-cycle 9 ->10 ->8 ->7 ->9. It emits, in order, passive mass 7, carry mass 10, carry mass 9, passive mass 6. The first authentic top carry is at t=2 with Q=25, creating collapsed upper mass 27 at that time. From just after this carry the next two grouped parameters are s=3 (carry mass 9) and s=17 (carry mass 10 plus passive masses 6 and 7), with S=32. The lower fixed envelope is 17 ->12 ->17; q_0=25, q_1=34, q_2=57. Hence B_0=8, and the exact possible gate intervals are [20,22] and [39,40]. The sole high-power residue representative in (8,40] is 32 and is absent. The only smaller power greater than 8 is 16, also absent. All future period translates are excluded.

This closes the robust steady-response criterion at both exceptional lifts, without changing the authentic dynamic-orbit quantifier. In conjunction with the previously reported 66 positive lifts, every one of the first 68 consecutive lifts now has a fixed-driver high-power robustness exclusion (conditional on the existing exact driver computations for the other 66). This does **not** close the all-depth induction.

## 5. Reproduction

Run `node periodic-spectrum.cjs`. The checker implements the bounded scalar map, interval seek, and complete periodic power criterion in exact BigInt arithmetic. The deterministic tests compare against independently expanded direct maps, all integer phase-target positions for small words, and direct power enumeration for periodic masses 2^a5^b with b<=2. Results: 82,000 bounded-map checks, 247,595 seek checks, 3,000 periodic classifications (1,196 positive and 1,804 negative); both exact first-lift exclusions pass. A synthetic DAG of 2^4096 copies of the constant s=2 carry has one eligible target and is excluded in 4,097 node visits, without expanding the word. Its initial offset is chosen above the small-power threshold; it is a compression example, not an authentic G16 orbit result.

Next proof edge: connect this exact phase-spectrum query to the compressed source-certified carry streams and derive an invariant for the actual offset under future births. The existing all-time problem remains unresolved.
