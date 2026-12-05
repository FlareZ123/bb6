# Opaque barrier shielding: funded stacks need not end at the tape boundary

Replace the terminal 2 of the mixed inner-funded stack by 2 3^y U, with y>=1 and arbitrary finite natural-gap word U. The known prefix ends immediately before U (called the cut). All claims below are at the canonical-map interface, not new original-source Lean acceptance.

## Theorem

For the initial word 20 3^m T1 3^x1 ... Td 3^xd 2 3^y U, m>=0, d>=2, the same six tags, budgets and nonnegative slacks as in MixedDirtyClock apply. Until a scan exposes U, the exact counted first-event algorithm is independent of U. In particular:

| variants | sufficient inner depth | first event |
| --- | ---: | --- |
| 0RA,1RA,0RE,1LB,0RB | 2 | even, no F1 |
| 1LA,0LE | 3 | even, no F1 |
| 0LC | 3 | original exact LC verdict |
| 1LC | 4 | original exact LC verdict |

Every completed even output in these domains copies U unchanged. The LC verdicts are exactly those of MixedDirtyClock section 4. At depth 2 for 0LC the only additional potentially exposed case is b5, r=0, s=1. At depth >=3 for 1LC the only additional potentially exposed case is b5, r>=1, s=0, s2>0 (the depth>=4 theorem rules out that exposure). These exceptions are safe up to exposure, not global safety claims. The shallow 1LA/0LE and depth-2 1LC cases are not completely classified here.

Moreover every completed even output **before exposure** has no internal double-tag factor 20 3^a 20 3^b 4 with b<=8, provided U is empty or starts neither 0 nor 3 and contains no low single-tag factor 20 3^b 4 with b<=8. This ancestry extension applies at all d>=2, including completed cases below the sufficient depth thresholds. It survives arbitrary rephasing and enclosing actual-peak-funded lifts as in LiftedHaltAncestry.

## Proof

The new leaf has exactly the same numerical clock as the old leaf: r=ell=C=0, D=1, e=37. The common scan on 2 then 3 exits and decodes to 20320 3^(y-1) U. Thus Q=320 3^(y-1) U. No scan reads U, including y=1. All funded-wrapper formulas, partial states, monotone deficit, collision rows, shifts, and small-shortage guards depend only on this leaf clock and the six tag types. Their exact derivations in MixedDirtyClock, OuterCollision and GeneralCreditLift therefore still apply. The only required change is to the terminal language: replace final 2 with 2 3^+ followed by a cut instead of physical EOF.

At the collision the remaining normalized suffix has d-1 tags. If it has zero remaining odd returns, its form T2 has at least d-1 repetitions of 200 3*. If it has one or two remaining odd returns, the leading 201 or 202 and its slack run are followed by at least d-2 repetitions. These lower bounds survive all partial clock shifts. The previous terminal templates consequently give exactly the starting languages constructed by opaque-barrier-certify.js, with tail depth lower bounds and no upper bounds on runs or depth.

For the first five variants the shortage-three template 20201:R is not reachable by the arithmetic reductions. Non-gate b2 has shortage at most one. For the first four, the direct/enclosed gate exits are even. For 0RB, the b5 continuation has budget M=Y-1=D+s-2, and the b1 enclosed continuation M=Y-2=D+s-1; b0 is funded. Thus shortage at most two suffices; the other 20201:T template (a different tail condition) is retained. The 1LA/0LE shortage-three possibility is retained.

For each terminal DFA the scanner product records whether any accepted prefix can reach F1, or reach its cut in a non-COPY state. The latter is an exposure, not an EOF transition. Successful images are restricted to the pure COPY terminal state; any path that needs input beyond the cut is excluded. This restriction is exact for concrete known prefixes, sound under the arbitrary-gap clamping of inverse-even.js. In particular, even if a decoder guessed a wrong parity it cannot create a missing actual path. Normalize each odd image by removing leading threes, which never changes exposure, F1 or parity. Repeat until the odd language is empty. Leading transport reintroduces only a leading 3-run on odd words and immediately after initial 20 on even words. All seven non-LC shield languages have no exposure/F1, and all 144 classified LC template instances satisfy the stated verdict or exception; the longest closure has 22 rounds. The broad language checks deliberately admit extra exposures but still cover every successful completed even output.

For ancestry, fully funded outputs have only clean wrapper separators 4 before the leaf Q. The leaf adds at most one internal 20. Early even exits have a fixed prefix with at most one internal 20 followed by a partial funded suffix (whose tag 4 requires budget >=9; see LiftedHaltAncestry). That suffix still ends at 2 3^y, so it cannot contain a low single 20 3^b 4. The terminal checks exclude both the internal double factor and a prefix ending with 20 3^a 20 3^b (b<=8) at the cut, which could become forbidden if U begins 4. If U begins neither 0 nor 3, no new 20 crosses the cut and no run of threes is extended across it. Any other forbidden factor crossing the cut would require a low single-tag factor already inside U. The conditions on U therefore suffice. Arbitrary actual-peak-funded wrappers only prepend clean separators and change the initial 3-run, preserving the obstruction.

## Reproduction

Run node opaque-barrier-certify.js. It checks all regular languages, not a bounded number of words. The companion receipt lists depth thresholds and terminal round counts. The executable opaque-barrier.js returns the exact even/halt event or an explicit exposure with exact pre-exposure clock, state and optional random-access trace. Its reserved cut marker 14 is only used in generated known prefixes; arbitrary concrete U is never scanned as that marker. No assumption of physical EOF is made by the shielding certificate.

## Scope

This removes the physical tape-end assumption from the first-phase theorem and isolates shallow seam exceptions. It also removes arbitrarily long opaque suffixes from the ancestry obligation, conditional on their local factor restriction. It is not a blank-root invariant: authentic even words can violate the inner funding inequalities, and the multi-collision handoff remains unresolved. No literal decision, global upper bound or Canonical37 decrement follows.
