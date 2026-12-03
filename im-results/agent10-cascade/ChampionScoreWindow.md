# Final-stage score window for #746

## Mathematical result

Let C be the attained champion score of `results/2026-11-24-champion-exact-attainment.md`, i.e. `BB6ChampionArithmetic.proposedChampionScore`. Put A = penultimateRight 3 7 6 63 and B = nextRight A = 2^A-1 (the right counter before the last positive countdown stage; A is its predecessor). Then

    63 <= A,       6 * 4^B <= C <= 8 * 4^B.
    K = B - floor((A+4)/2).

Consequently every actual #746 halt with fatal index N <= K is within C. Every actual fatal reach with N >= B−1 gives a genuine counterexample to C. The comparison remains unresolved only for indices K < N < B−1, and the reachability of any N > K remains open. This is a relative-width O(log B) uncertainty band around the score crossing, not a proof of late fatal exclusion.

This sharpens the previous seventh-decrement threshold to the *last* positive stage of the full champion computation, including the two enormous resets and middle/final countdowns. No huge power has to be evaluated.

## Proof

Use the invariant b>=63, L+a<=b, spent<=4^b and n<2^L at entry to each positive stage. With p=2^b, v2(n)<=L, and 42p+49+12b<=p², the exact source cost I satisfies 6*4^b<=I<=7*4^b. Since nextRight b>=2b+2, the new exponent and cumulative cost fit under the invariant at the next stage. The same invariant transports through both zero-marker resets, with new width L+a+2 and new exponent b; the new positive counter resetIndex L a is strictly below 2^(L+a+2). Induction gives `section_budget`; the sharper final-stage estimate uses p>=128 to show 2I<=13*4^b, so 6*4^B<=spent+lastSection.cost and 2(spent+lastSection.cost)<=15*4^B. Also 2*terminalCost<=4^B. The initial (root,L,n,a,b)=(27966,3,7,6,63) satisfies all hypotheses. The root 27966 is 27959 ordinary steps plus 7 for the six extra champion moves and final query, moved to the front of the exact sum. This yields the stated bracket by direct substitution into the certified recurrence. The safe comparison follows by putting d=floor((A+4)/2), K=B-d: 4^d>=8*2^A and K+6<=2^A, hence 48(K+6)4^K<=6*4^B. The stronger last-edge clock in PrimitiveClockLastEdge.lean gives 34*4^N>C at N>=B−1.

## Compulsory last-edge lower bound

For every reachable fatal gate at N>=5, the last actual reset must be either even from band N−1 or odd from a lower band. The exact sweep sum satisfies 3*sweepClock k+48*2^k+16=64*4^k+12*k. The terminal block alone costs at least 21*4^N. Every even core at k>=4 costs at least 52*4^k by the quadratic P-loop lower bound, so its contribution at k=N−1 is at least 13*4^N. The odd alternative has output x=8*2^N−2N−3 and its last drain block alone satisfies x²<=3*drainClock+4x+9, yielding drainClock>=14*4^N. Therefore the authentic full halting run costs at least 34*4^N. This is a genuine reachable-root implication, not a prepared predecessor assertion.

## Existing residue filter at the exact champion boundary

The previously source-accepted authentic-root exclusion leaves only N mod 6 in {4,5}. No new all-time exclusion is claimed. Iterating b↦2^b−1 from 63 preserves oddness and from the first iterate onward gives residue 7 modulo 12. The penultimate exponent A and final exponent B therefore both equal 7 mod 12. Hence d=floor((A+4)/2)=5 mod 6 and K=B−d=2 mod 6. The first possible score-ambiguous surviving index is K+2; the last is B−2. The first surviving index in the guaranteed-too-large sector is B+3. The generic right-counter residue and K congruence arithmetic is locally kernel-checked in [ChampionBoundaryResidues.lean](ChampionBoundaryResidues.lean); the concrete root composition is a paper combination of existing root residues and the new clock bracket; the stronger unconditional 34*4^N lower bound itself is new, even though the old 16*4^N plus residue filter already ruled out the same four immediately adjacent index values.

## Lean status and exact remaining obligation

`ChampionScoreWindow.lean` checks the generic three-section theorem `full_window`, the stage budget induction, and both conditional score implications against the counted raw-machine closure. `PrimitiveClockWeighted.lean` proves exact delay list [0] for the D0 halt completion and a conditional `Cover (WeightedBound C) oneHole`, including all other 24 ordinary D0 completions. All new theorem axioms are standard (propext, Quot.sound, Classical.choice). The complete exact upstream transitive build of the generic weighted adapter succeeded in [CI 47074879956](https://github.com/FlareZ123/bb6/actions/runs/47074879956) at c38e1ae571f70a7db34d73ddfe84d98cb3f2d3e4 (artifact 15703266827); the strengthened 8*4^B bracket and last-edge theorem passed [CI 47075847767](https://github.com/FlareZ123/bb6/actions/runs/47075847767) at 41120f9cac0ba761b697bf32f0203eedec4eff3d (artifact 15704113449). Both used the existing shared manual dispatcher with the actual original repository modules, not reconstructed definitions. [ChampionScoreInstantiation.lean](ChampionScoreInstantiation.lean) locally checks the concrete input and root addition identity symbolically. Direct concrete equality to proposedChampionScore in Lean caused kernel attempts to evaluate giant Nat.pow; the generic theorem is checked and the substitution/associativity identity above is a paper step, not a kernel-checked concrete equality. Do not mark the leaf closed: LateFatalExcluded K remains a mathematical premise. This is a score comparison reduction, not a BB(6) decision, new finite root prefix or raw roster Cover.
