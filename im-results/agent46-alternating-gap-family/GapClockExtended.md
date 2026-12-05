# Quadratic primitive-score bounds for all three extended alternating-gap maps

This extends [GapClock.md](GapClock.md) to 1LC, 0LC and 0LE, so the complete nine-literal family now has a paper-level weighted score-to-final-span reduction. The extended canonical maps and this result are not yet source-Lean accepted.

Let s(G)=sum(g+1 for g in G), and c be the number of successful primitive transitions in a return, or up to the undefined query if that section halts. For all finite natural gap words the following exact integer bounds hold:

| Variant | 6c, even return | 6c, odd return | 6c, halt |
|---|---:|---:|---:|
| 1LC | <=29s+212 | <=29s+126 | <=13s-21 |
| 0LC | <=32s+142 | <=32s+126 | <=12s-18 |
| 0LE | <=33s+225 | <=33s+216 | <=14s-24 |

The halt inequalities only concern words whose section actually halts.

## Finite proof

Refine the exact scan and backwards decoder in [OddRankExtended.md](OddRankExtended.md) by counting primitive costs. Costs for the scanner phases A, 2, 20 are respectively (3 for gaps 0 or 1, otherwise 4), (5 for gap 0, otherwise 4), and 0. For the F phase of 1LC/0LC, cost is 0 at the undefined query, 3 on gap 1 or 2, and 4 otherwise. For 0LE the cost is 0 at gap 0, 2 on gap 1 or 2, otherwise 8 plus the ordinary A scan of gap g-3 (or EOF); the extra six steps normalize the early A0->A1. B0/B+/E+/L0/L1/L2 charge 5 on zero and 4 otherwise; F1 (the scanner phase after a successful F0 with t=1, not the undefined instruction) charges 4. Deferred postzero phases B00/B+0/E+0/L00/L10/L20 charge zero since their cost has already been paid. Copy is free. These are precisely the local counts of section-1LC.js and section-defect.js; the deferred emission of tokens does not defer a scanner charge.

A reverse decoder pair (a,D,b) costs a+4 for D=1,b=1; a+9b-5 for D=1,b>=2; a+9b+10 for D=2,a>=2. A synthetic a=1 pair uses the D=1 count. The terminal far run costs 6 (odd) or 18 (even); all other pair costs are accumulated once at emission. Thus every complete accepted scan/decoder path gives exactly the return word and primitive count. For a halt the decoder is never executed, so use just the deterministic scanner to its undefined query, ignoring any remaining unread input span.

For each of the nine (variant, mode) combinations build the finite graph of states from [clock-extended.js](clock-extended.js). A consuming edge reading g with cost k has weight n(g+1)-6k, and EOF edges have weight -6k. In the successful modes initialize the potential to -6 times the terminal far-run cost; in halt mode initialize to 0. The guard and cost at every g>=12 are identical to g=12, as the only high-gap normalization subtracts at most seven and produces one unscanned residual gap; the weight is nondecreasing. Hence g=0..12 covers every natural gap for the inequality. Discard states that cannot reach the relevant terminal. The receipt gives integer potentials d satisfying d(v)<=d(u)+weight(u,v) on every retained edge, and the terminal potential is minus the displayed constant. Telescoping proves the table. The scan-halt path can consume less than the entire word; the omitted span has nonnegative contribution.

The diagnostic comparison uses all words of lengths 0..6 on 0..5 and 2,000 deterministic pseudorandom larger words per variant, comparing both return word and exact primitive cost against the prior independent compressed sections: 173,961 cases, including 7,317 halts. The finite inequalities rather than these samples prove the unbounded bound.

## Weighted obligation

[SpanFence.md](SpanFence.md) proves successful even span growth >=5 and odd growth >=3 for these three variants. Choose Q(s)=a*s^2+b*s with coefficients (a,b)=(29,165), (32,156), (33,333), respectively. For delta>=3 (odd) or delta>=5 (even), the clock table gives 36c<=Q(s+delta)-Q(s), checked by comparing linear coefficients and constants. In particular every successful canonical path to H costs at most (Q(s(H))-Q(7))/36, since the authentic root C(202) has span 7 after 32 successful primitive steps.

If a blank-start machine halts with score B including the undefined query and last canonical word H of span s, the final halt clock gives:

| Variant | Necessary bound |
|---|---|
| 1LC (H197) | 36B+1514 <= 29s^2+243s |
| 0LC (H082) | 36B+1580 <= 32s^2+228s |
| 0LE (H281) | 36B+2904 <= 33s^2+417s |

For a candidate champion score U, choose any s0 with the right-hand polynomial at s0 minus its constant <=36U. It then suffices for the corresponding weighted obligation to exclude authentic halts with final span >s0, rather than all authentic halts. This is a sufficient reduction, not a proof of a span cutoff or a nonhalting verdict. No Canonical37 decrement follows yet.

Reproduce with node clock-extended.js. The saved receipt includes every potential, edge count and polynomial coefficient.
