# Quadratic binary factor complexity of infinite signed inverse trajectories

**Theorem (original signed-source model, kernel checked in pinned CI).** Every infinite safe compressed signed block trajectory has a consecutive digit-clock tail whose binary itinerary has factor complexity P(n)>n²/4096 for every sufficiently large n. In particular this holds for hypothetical infinite raw inverse trajectories from the actual signed branch-29 feeder (29-32c,55-64c), c≥4. The theorem excludes all itineraries of subquadratic factor complexity, including eventually periodic and automatic binary words. It does not prove that an infinite trajectory exists, rule out higher complexity trajectories, certify authentic blank ancestry, close branch-29, or decide BB(6).

The exact statement is [DigitSourceComplexity.lean](DigitSourceComplexity.lean), theorems `source_quadratic_factor_complexity` and `feeder_raw_quadratic_factor_complexity`; the stronger finite-separation theorem is [DigitComplexity.lean](DigitComplexity.lean). Local Lean 4.36.0-rc2 compiled the entire actual dependency chain from reconstructed SignedDrift.lean, with every printed axiom profile a subset of propext, Classical.choice, Quot.sound. No temporary interface axioms were used for this final proof chain. The separate earlier arbitrary-period pair-orbit theorem passed pinned CI [46245684919](https://github.com/FlareZ123/bb6/actions/runs/46245684919); the full expanded source-complexity and unrestricted pair-bridge CI [46248780298](https://github.com/FlareZ123/bb6/actions/runs/46248780298) also passed at revision 95e0e69eb5c4d5437151ba769cc012896ead985b. The q0 theorem in [Q0FactorComplexity.md](Q0FactorComplexity.md) is a related separate strict-interior model; neither theorem is claimed as an external novelty priority without review.

## Exact digit clock

In the safe region u>0, D≥2, D≠4, start at an even-D position. Standalone F changes D parity; odd D forces F, so combine two successive standalone F blocks into digit f. The other digits e,s are EF,SF. Let r=(6u+D)/2. The three exact rules have form

    4u' = u + b r + c,
    r' = r + a,

with (b,c,a) respectively (0,0,3), (1,4,5), (1,10,7). Interior is u>0, 3u<r, r≠3u+2. Digit e requires odd u,r; digit s requires even u,r; f requires even u. All rank costs are odd, so rank parity flips every digit. The binary mark b distinguishes f from a pair. At fixed starting parity the marks determine all typed digits. The source proof [SignedBlockNat.lean](SignedBlockNat.lean) and [SignedDigitClock.lean](SignedDigitClock.lean) constructs all successive positions without skipping any raw compressed blocks after the selected tail start.

## 1. Finite periodic bound

Let a finite digit path of length N have every rank ≤P, choose t with 2P<4^t, and suppose its marks have period p>0. Then N<4p+t. For all-zero marks, u shrinks by 4 each time, so N<t. For all-one marks write z=r-3u. At each pair input z≥4 (integrality and excluded z=2). The e/s rules give 4z'=z+8 or z-2, so 4(z'-3)≤z-3 while there is a next pair input. Thus N≤t.

In the mixed case extend the p-word periodically and select its least period k≤p. Take an even typed period q=k if k is even, q=2k otherwise. Assume N≥2q+t. The rank difference L=r_q-r_0 stays constant on shifts q wherever the typed paths match. With s_i=u_(i+q)-u_i, the recurrence is 4s_(i+1)=s_i+L b_i. Consequently its shift difference satisfies 4(s_(i+q+1)-s_(i+1))=s_(i+q)-s_i. Iterating t steps proves divisibility of s_q-s_0 by 4^t. Its absolute value is ≤2P, forcing zero. If q=2k, the repeated binary forcing and contraction show s_k=s_0 as well: multiplying the k-step shift difference by 4^k takes it to its own negative.

Since every input digit fixes u parity, each s_i on the cycle is even; L is even by even q. Set v=s/2 and K=L/2>0. Closure and nonnegative forcing imply v≥0. The closed mixed binary cycle has 0<3v<K: positivity propagates from a mark 1, and positivity of K-3v propagates from a mark 0. Reverse uniqueness follows because 4v'=v+Kb places the two input intervals [0,K/3] and [K,4K/3] apart. Equal phases would force equal preceding binary marks all the way around, violating minimality of k. Hence k distinct integer states lie in (0,K/12) ∪ (K/4,K/3), of capacity floor((K-1)/6). But K≤6k: even k has L≤7k; odd k has paired rank costs at most 12 per primitive digit. Contradiction. This proof is [DigitFinitePeriod.lean](DigitFinitePeriod.lean), using [DigitCycle.lean](DigitCycle.lean), [DigitPeriodBound.lean](DigitPeriodBound.lean) and the established [PeriodicGridPacking.lean](PeriodicGridPacking.lean).

## 2. Common-factor bound

Suppose two finite typed paths of common length N have distinct starting ranks r0<s0, gap L=s0-r0, and ranks bounded by P, with 2P<4^t. Define integer difference z_i=v_i-u_i. The forcing cancels offsets, giving

    4 z_(i+1)=z_i+L b_i.

Rank gap is constant. Both z_i and L-3z_i satisfy f_i≤4 f_(i+1) and start strictly above -P; after t digits both are nonnegative by integer divisibility/inequality. Thus 0≤3z_i≤L for t≤i≤N.

For an arbitrary history depth h, each of 2^h binary histories maps the weak cone to an interval of width L/(3*4^h). It contains at most floor(L/(3*4^h))+1 integers. Write B=2^h(floor(L/(3*4^h))+1). If N≥t+h+B, B+1 ending states in [N-B,N] force a repeated difference z_a=z_c with a<c and c-a≤B. Reverse uniqueness in the weak cone forces b_i=b_(i+c-a) for t≤i<a. Hence [t,c) has period p=c-a. The preceding theorem gives c-t<4p+t, whereas c>N-B. This proves the explicit bound

    N < max(t+h+B, 2t+5B).

This is `shared_factor_bound` in [DigitComplexity.lean](DigitComplexity.lean); the history packing and weak cone proof are [DigitDifferencePacking.lean](DigitDifferencePacking.lean). Optimizing h near log_4(L) gives a square-root gap term plus logarithmic rank term. Unlike a repeated-period-only test, this theorem bounds any two matching typed factors.

## 3. Quadratic factor complexity

In an infinite digit path choose k≥6 and 8r0≤4^k. Set n=2^k, M=4^(k-5), t=k, h=k-3. At positions 2a,2c with 0≤a<c<M, rank parity agrees; if binary factors agree, their types agree. Both rank paths are bounded by P=r0+7(2M+n), and 2P<4^t. Their positive rank gap L≤14M<3*4^h, so B=2^h=n/8. Since max(t+h+B,2t+5B)≤n, matching is impossible. Thus the M factors are pairwise distinct. In dyadic lengths this is n²/1024; for arbitrary sufficiently large length n choose k=floor(log₂ n), extend the distinct dyadic factors to n, and obtain P(n)≥M>n²/4096. The proof is constructive as a family of distinct start positions; no asymptotic sampling or simulation is involved.

## 4. Polynomial search frontier and nonmerging

The additional local kernel-checked [DigitFrontier.lean](DigitFrontier.lean) proves that every digit-clock state has at most one safe predecessor, including its label. Indeed an f-predecessor satisfies 12v<s-3 for endpoint (v,s); an e-predecessor satisfies 4v=u+s-1≥s and an s-predecessor satisfies 4v=u+s+3>s. Thus f is disjoint from the two pair types; endpoint rank parity distinguishes e from s, and each label determines both predecessor coordinates. In particular distinct equal-depth histories never merge.

For histories ending at the same rank R, equal h-bit suffixes uniquely determine the suffix's typed labels and rank trajectory, by reconstructing backwards from terminal rank parity. The height difference contracts by 4^h, so their terminal heights differ by at most floor(R/(3*4^h)). Hence each suffix contributes at most floor(R/(3*4^h))+1 terminal states.

For any finite family of distinct terminal states of depth N with terminal ranks in [Q,P] and h≤N, the checked theorem `rank_interval_frontier` gives

    m ≤ (P-Q+1) 2^h (floor(P/(3*4^h))+1).

The checked theorem `rooted_frontier` specializes to pairwise distinct depth-N typed itineraries starting at any fixed rank R:

    m ≤ (4N+1) 2^h (floor((R+7N)/(3*4^h))+1).

For fixed R and sufficiently large N, choose h=floor(log_4(R+7N)). This bounds the search frontier by O(N sqrt(R+N)), rather than an exponential. It does not bound all length-N factors of an infinite path, because those factors have different starting ranks. The quadratic lower factor-complexity theorem and this polynomial fixed-root frontier bound therefore do not contradict one another. This distinction is essential.

## 5. Square-root survival sieve on the branch-29 affine parameter

[DigitFeederCongruence.lean](DigitFeederCongruence.lean) proves the exact start (u,r)=(16t,64t+9), t=c-1, for every hypothetical infinite raw branch-29 feeder path, without discarding any initial digit after its forced first F. If t≤t' and two paths have the same n+2 binary marks, their types and rank gap L=64(t'-t) agree throughout. Iterating the height difference recurrence gives

    4^(n+2) (v_(n+2)-u_(n+2)) = 16 (t'-t) (1+4q)

for some natural q. Cancelling 16 and using gcd(4,1+4q)=1 shows 4^n divides t'-t. Thus each binary word of length n+2 selects at most one parameter residue modulo 4^n. In any interval of width 4^n, at most 2^(n+2) distinct parameters can have a safe digit path of length n+2, and hence at most that many can have an infinite raw path. This is a finite-family counting theorem (`feeder_parameter_count`), independent of the Bad guards beyond the safe digit abstraction, so every true infinite raw path must satisfy it. The resulting zero-density bound does not prove emptiness or a uniform depth cutoff. The three main theorems compile locally with standard axioms, and all committed source blobs match the local checked files.

## Reproduction and next research

At the source folder, reconstruct SignedDrift.lean using reconstruct.py, then under Lean 4.36.0-rc2 with LEAN_PATH set to that folder run lean -o NAME.olean NAME.lean for SignedDrift, SignedBlockNat, PeriodExtraction, PeriodicGridPacking, SignedDigitClock, DigitDifferencePacking, DigitPeriodBound, DigitCycle, DigitFinitePeriod, DigitComplexity, DigitSourceComplexity, DigitFrontier, DigitFeederCongruence in dependency order. The actual signed-source proof depends only on these modules, not on the earlier finite-power interface. All source files were committed, and the existing signed-lift manual finite_power_only workflow was extended for independent reproduction.

The next useful question is a genuine source-specific **upper** complexity restriction or other global obstruction on the residual high-complexity trajectories. More fixed periods or further finite residue scans alone cannot settle that quantifier. For branch-29's authentic positive-root lift, it remains necessary to prove signed tree closure with the precision budget for all feeder parameters, or use a different complete root exclusion.
