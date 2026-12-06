# Exact inverse for arbitrary consecutive Far blocks before Middle

This is a new source-counter reduction for the remaining non-direct entry obstruction in F321. It does not decide the authentic root orbit. MonotoneFeeder.lean compiled locally with Lean 4.36.0-rc2 against the literal SourceCounter.lean from agent31-f321-bulk; all nine exported axiom audits are standard only.

Let the shifted start and end first counters be A and T, with small second counters c and e. A monotone epoch has h>0 High steps, r>=0 consecutive Far steps, and one Middle reset. Write B=2^h(c+3), u=the shifted first counter at the end of the High block, U=4^r u. The exact guarded inverse is

    T=4^(r+1) u, u>=2,
    A+c+3+h=u+B,
    2U+2 <= u+B+6r,
    u+B+6r+2 < 4U,
    e=1 if u is even, e=2 if u is odd.

hfm_iff_source proves this is equivalent to literal guarded High and Far blocks and the final Middle guard, not just necessary. Fars.balances and fars_of_balances use the exact shifted scale and rank increments; reverse reconstruction needs only positive final d, which the Middle guard supplies.

For any compact frontier representation 7T+L=2^p q with 0<L<2^p, hfm_low_budget proves

    2(r+1)<p, 4^(r+1) divides L, 4^(r+1)<=L,
    (L/4^(r+1)) mod 2 = e-1.

In particular, r is bounded logarithmically in the *small low coordinate*, not the astronomical target. For e=2 the permitted r is unique if it exists. This extends arbitrary-length inverses beyond the direct-High case.

For the initial dangerous family, m=24k+21, P=2^m, L=168k+176, 7T+L=64P, e=1. initial_hfm_shape proves that with an even shifted input A (a necessary condition for positive-time small anchors), all r satisfy either (c,h)=(2,m), or r>0 and (c,h)=(1,m+1). The latter two possible predecessors for r>0 have identical low transport L'=L/4^(r+1)+7(m+5); their high parts differ by 21P. These are prepared candidates, not root claims.

Most importantly initial_hfm_no_far_three_quarters excludes r>0 for **every** k odd or divisible by four, without bounding r or assuming any root invariant. Indeed a nonempty Far block and phase-one output require 32|L, impossible in either class. Thus in 3/4 of all k a non-direct Middle epoch into the initial target cannot be of the form H^h F^r Middle. It must contain at least one additional High after its first Far (assuming a positive leading High block). Direct-HM ancestry and other frontier entries still require their own analysis.

Next: combine the exact inverse with the authentic small-anchor phase/valuation constraints; extend the compressed entry cut to this epoch class or show that only alternating H/F epochs remain. The conclusion is source-counter-level, no F321 verdict, no global Cover decrement.

## Authentic-root refinement

MonotoneRoot.lean uses the existing exact Root/ShiftRoot definitions. Local compile used the literal source map and byte-identical Root/ShiftRoot declarations, not the complete prior dependency closure. All twelve printed axiom profiles are standard. Full source closure is requested via MonotoneEntry.lean (pending at this checkpoint).

* root_two_far_tail strengthens the existing even-v2 invariant to an actual terminal Far run preceded by High. Its initial shifted first counter is odd; its length is determined by the anchor valuation.
* root_middle_requires_alternation excludes **every** monotone epoch into a phase-one dangerous target for k divisible by four, including r=0, using the authentic starting anchor. root_large_epoch proves the last-small-anchor decomposition directly by induction on Root, and Alternation records a literal High after a nonempty Far block. This is not a prepared-path assumption.
* initial_middle_last_high_three_quarters proves that every genuine MiddleOdd producer of the initial target for k odd or k=0 mod4 must have High as its immediate predecessor, regardless of earlier epoch complexity.
* initial_hfm_nonEqual_quotient shows that, unless the starting anchor itself has an authentic Equal producer, the quotient u must be 2 mod4. nonEqual_far_length_unique proves at most one r satisfies this for a fixed T. So the non-Equal-input monotone inverse has at most two candidates, only for odd v2(T), even though arbitrary Far counts are permitted.

MonotoneEntry.lean composes the prior exact infinite FE rejection with the new all-length alternation requirement at the **initial** target for k=1024t; it is submitted for source closure, not yet reported accepted. No claim that alternating histories are impossible.