# Peak-credit composition through an internal underfunded collision

**Theorem (exact canonical-map level).** For all nine alternating-gap variants, an arbitrary-depth normalized mixed stack with an internal underfunded wrapper has an exact finite first-event transfer whenever its inner suffix meets the existing mixed-clock domain and its enclosing wrappers meet the **actual peak** signed credit. Every such transfer preserves the event kind (even or F1), successful return count, primitive clock and gate multiset. The inner collision can be at any of the six phase tags, not only 20. The enclosing wrappers may also use any of the six tags. The transfer needs neither an upper bound on depth/counters nor a monotone deficit in the inner collision. This is an extension of [MixedDirtyClock.md](MixedDirtyClock.md), not a root decision or a Lean-accepted theorem.

## 1. Maximum rather than endpoint credit is necessary for the synchronized lift

For a normalized finite child first phase write U_j=S^j(U), j=0,...,r, for its r successful odd returns, with initial leading gap-3 run ell_0=0 and ell_j its leading length. Let C count those odd returns, e count the following even return or successful moves up to F1, and Q be the even result with its initial 20 removed (if any). Define

    P = max_{0<=j<=r}(3j+1-ell_j).

The signed lift of [BorrowedCounters.md](BorrowedCounters.md) applies to 20 3^M U for M>=P. This is exactly the guard that every before-step actual run is at least one, including the terminal child query. Also M-3(j+1)+ell_(j+1)>=1, so the five-return odd lift is legal. No bound on a positive leading increment is used.

The wrapper has r0=5r+3 odd returns, leading ell0=6r+3 immediately before its terminal event, and peak P0=9r+7. Its odd clock and terminal clock are

    C0 = C+r(10M+434)+135r(r-1)+135,
    e0 = e+30r+10M+36       (even),
    e0 = e+12r+4M+17        (F1).

The even result is 20 3^ell0 4 shift_(M-3r-1)(Q). The shift is legal by leading transport and the final credit condition. The F1 result has no canonical endpoint; its clock excludes the undefined query.

Proof: each completed five-block contributes outer leading increments 1,1,1,1,2, regardless of the child leading increments. The final three countdowns contribute 1,1,1. Thus the new deficit is increasing and its peak is the displayed endpoint value. The odd clock sums the signed five-block law and those countdowns. The final 200-prefix step has the even surcharge 10 per leading 3, or 4 per leading 3 for F1, giving the two distinct terminal formulas. The leading 3 and 200 prefix introduce no extra F0 queries. This proves an exact compositional interface for *any* child with a certified finite event, including children which are not funded stacks.

## 2. Arbitrary phase tags

Use M=x-offset(T) as in MixedDirtyClock. For a virtual A(M,U) event with r odd returns, terminal multiplier k=10 (even) or 4 (F1), peak P and last leading ell, the prestep tags 4 and 21 use (H,c)=(1,21) or (2,35). They have:

    r'=r+1, ell'=ell+H, P'=P+3-H,
    totalCost'=totalCost+c+H(10r+k), e'=e+kH.

For the countdown tags 202,201,200 remove respectively d=1,2,3 initial odd returns and d initial leading threes, giving

    r'=r-d, ell'=ell-d, P'=P-2d,
    totalCost'=totalCost-35d-5d(d-1)-d(10(r-d)+k),
    e'=e-kd.

Here M>=1 suffices for the three initial countdowns; 21 requires x>=1 for the prestep. The removed prefix's deficit is increasing through d, so subtracting 2d from the full peak is exact, not an upper estimate. In the even case insert H or delete d leading threes just after the initial 20. For F1 preserve the terminal query. The 20 tag is unchanged.

These rephasing laws apply also when the virtual A is underfunded: it is enough that its finite event is already determined by MixedDirtyClock (inner funded depth >=2, arbitrary M>=0). Once this collision summary is obtained, apply section 1 and rephase repeatedly to any number of enclosing wrappers with M>=P of the current exact child. Unlike the prior ordinary inner budget, P is computed on the actual collided trajectory, and may be much smaller than the virtual uncollided budget. The new domain includes some words with multiple violations of the old ordinary budgets; it does not cover a second collision against an arbitrary already-collided child unless its actual credit condition is met.

## 3. Exact peak extraction without expanding the collision clock

The initial j lifted five-blocks have peak 9j+1. Keep the maximum on every explicit odd return. The skipped remainder of a funded child in finishLead has leading increments 1 or 2 (strictly increasing deficit); its first lead jump, if any, can lower the deficit, so the maximum on the entire segment is attained at its entry or last odd endpoint. Its last leading value is H+child.ell-child.ell0. In finish200 the successful 5r odd returns or initial 5k-3 partial odd returns have increasing deficit by the universal five-block increments and their countdown offset; their last leading values are N+6r and N-3+6k. Thus a constant number of peak comparisons per macro suffices. The exact terminal cost is kept separately: for finishLead, child.e-10 child.ell0+10H, plus the 212 prefix's extra 4 only when no odd return remains; for full finish200, child.e-10 child.ell0+30r+10N+10Z+16. The other terminal costs are the actual direct step cost. These are precisely the old counted transfer, with the additional maximum and terminal split retained.

## 4. Explicit unbounded error from using the endpoint

For every variant and every s>=0 take

    U(s)=20 3^4 4 3^(9+s) 4 3 2.

Its normalized child 4 3^(9+s) 4 3 2 is funded. The outer collision has j=2, leading n0=12, row b4, X=8+s, and remaining child h=4 3 2 at time zero with r_h=ell_h=4. After the initial ten odd returns and the next three common moves the leading length is 15, at odd time 13, hence deficit 25. The b4 finishLead uses H=25+s and then the remaining four odd child returns before the even event. The final odd time is 17 and leading length 29+s. The first ten deficits increase to 19, and the next three increase to 25; after the lead jump the four child steps have maximal deficit at their endpoint 23-s. Consequently the **exact peak is 25 but the endpoint is 23-s**, an unbounded difference 2+s.

This is a concrete all-parameter obstruction to replacing the maximum by an endpoint formula when propagating an internal underfunded collision. It is not a claim that the actual blank trajectory reaches these words or that a below-peak wrapper always halts; it proves that the synchronized lifting guard cannot be inferred from that endpoint value.

## 5. Reproduction and remaining quantifier

Run `node test-general-credit-lift.js`. The exact BigInt diagnostics compare all summary fields against the existing independent direct canonical section implementations:

- 2400 mixed profiles, including 4 halts, every collision row and 373 strict peak/endpoint discrepancies;
- 684 arbitrary rephases and 1368 enclosing lifts checked by direct return iteration, 684 complete stack compositions;
- 144 explicit LC halt-lift pairs across all six tags and 36 checks of the parametric family, including s=10^80 via closed-form collision computation.

The algebra and finite collision proof justify the arbitrary-depth theorem; the tests check the implementation seams. Local execution of the original-source Lean closure has not been performed for this result. The next missing quantifier is a second genuinely underfunded wrapper around a collided child. It needs a random-access first-event trace with a prefix-maximum/first-crossing operation, rather than merely the summary used here, or an invariant of the actual root that excludes this configuration. No literal decision, weighted Cover or Canonical37 decrement follows.


## Lean interface preflight (six standard variants)
`GapPeak.lean` defines `peakCredit` recursively and proves its exact prefix-sum characterization, positivity and balance of terminal credit, a generalized stripped `ProfileTrace` (allowing zero leading increment), and its counted odd/even/F1 lifts. It imports the existing `GapBorrow` lemmas. Local Lean 4.36.0-rc2 accepted the proof against a minimal interface model with the imported lemmas assumed; **this is not full original-source acceptance**. The existing manual kernel workflow now includes this module and checks exported theorem axioms. No new workflow was created. The connector does not expose a dispatch operation in this session; an actual workflow run remains outstanding.


The random-access trace and exact first-crossing guard are now available in [CreditTrace.md](CreditTrace.md). They preserve every intermediate word, primitive clock and gate multiset without expanding the compressed child trajectory. The new collision continuation remains open.
