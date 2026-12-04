# Uniform quadratic primitive-clock bound for the six standard alternating-gap machines

**New result:** write P(r)=3r²+36r, span(G)=sum(g+1), and R(G)=span(G)+1 unless G ends in the two gap symbols 11, in which case R(G)=span(G). For all six source-model variants (0RA,1RA,0RE,0RB,1LB,1LA), any successful canonical return G -> H of ordinary cost c satisfies

    R(H) >= R(G)+1
    c <= 5 span(G)+39
    c + P(R(G)) <= P(R(H)).

Thus any finite live path is strictly growing in R, including 1LB's previously only nondecreasing-span case. Its number of returns is at most R(H)-R(G), and its entire primitive cost at most P(R(H))-P(R(G)). If an authentic blank halt has last canonical word H and score B (including the undefined query), then

    B+480 <= 33 + P(span(H)+2).

This is a new sufficient weighted-bound reduction: for any candidate bound B and cutoff s with 33+P(s+2)<=B+480, it is enough to exclude authentic halts with final canonical span > s. There is no need to exclude all smaller prepared halts. It does NOT prove that authentic final span is bounded, decide any of the six literals, or decrement Canonical37. It does not cover the three extended variants.

## Proof
The existing exact scan preserves its physical budget on each continuation. All exits lose at most two budget cells, except 1LB consuming F0 with a final gap1 and no further gap: loss four. This exceptional exit has remainder empty, first run length two, and input ending 11 (the preceding 1 sent A to F). The decoder's first output at the far end is then either 3 or 21, since its tail is nonempty; all further output is prepended. Consequently this output cannot end 11. From the established span identity, all ordinary live returns grow span by at least two; the exceptional return is nondecreasing and increases the one-bit correction. Therefore R increases by at least one on every live return. In particular two span-neutral returns cannot be adjacent.

For a decoder with first run length a and tail of physical span t, induction gives cost <= a+3t+16. Each scanner continuation preserves the inequality
    scanCost + exitCharge <= 5 span(input) + phaseClock + 3 tailSpan(input),
where the exit charge is a+3t (zero on halt), and phaseClock(A,B,F)=(17,21,20). These constants cover the longest local continuation B00 and the terminal scan branches. The canonical initial tail has span2, so the complete live cost is <=5 span+39, and the halted cost is also below that bound. Finally P(r+1)-P(r)=6r+39 >=5r+39. Telescope P along live returns and charge one more increment for the final halted return. R(H)<=span(H)+1, while R([2,0,2])=8 and P(8)=480. The exact raw equivalence contributes 32 successful moves and one final query, giving the stated bound.

## Formal implementation
[GapClock.lean](GapClock.lean) gives direct structural induction on the existing exact scan and decode, plus the telescoping iteration and final-halt decomposition. All six final core theorems compiled locally in Lean 4.36.0-rc2 against the literal scan/decode/span/iterate definitions copied unchanged from the established modules; the local audit lists only standard axioms. The [raw adapter](GapClockSource.lean) connects the theorem to original-source HaltsAfter through halt_iff. Original repository source CI is pending; local algebraic checking is not a substitute for that acceptance. Reuse the existing manual agent46-gap-kernel workflow with the clock modules enabled.

## Research interpretation
The previously known nondecreasing span fence is insufficient to pay for arbitrarily many successful returns at a fixed span in 1LB. The new strict corrected rank removes this exception universally and gives a polynomial clock-to-span relation even for 1LB. It is an upper-bound criterion, not a trajectory replay or a nonhalting proof. Prepared halting families with unbounded span still exist; their authentic ancestry remains the essential obstruction.
