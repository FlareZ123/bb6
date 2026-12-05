# Second underfunded collision: dirty universal halt cylinder and authentic exclusion

For every finite natural-gap suffix W, all nine literal variants starting from the prepared configuration C(B W), where

    B = 20 3^19 20 3^4 4 3,

make exactly 55 successful odd canonical returns and query F1 after 21,088 successful primitive transitions (undefined transition excluded). Immediately before that query the word is 3^67 10 2 W. No even return or F0 gate occurs. Peak credit is 99.

On the infinite family

    20 3^m 20 3^4 4 3^(9+s) 4 3^(1+t) 2,   m,s,t >=0,

the first phase halts iff m=19, uniformly in the variant. All other m have a first even return.

## Proof
The opaque-suffix common scanner in three-counter-affine.js evaluates B without reading W. Its exact 55 odd rows and halt row establish the first theorem, including counts and arbitrary suffix, since every used branch is common. For the restricted family the inner clean 4/4 stack has slacks s,t. Its m=4 outer collision is row b4, with j=2, X=8+s, H=25+s and four remaining odd child returns. First even summary has r=17 and last leading count 29+s. The first ten odd returns have maximal deficit 19, and the next three have deficits 21,23,25. The final four yield maximum 23-s. These counts do not depend on t. Exact peak 25 gives even transfer for m>=25 by GeneralCreditLift.md.

For m=0,...,24 the normalized symbolic odd-phase laminar guard partition is exhaustive. Split the last run into the lengths below the variant-specific threshold (2 or 3) and one unbounded run; the first variable is 9+s. All feasible branches terminate, with no cycle, cap or ray; only m=19 has a halt leaf, necessarily at 55 odd returns. The arbitrary suffix argument gives every point in that family. Other cells have even endpoints. This is a symbolic integer-guard partition, not bounded sampling of s,t.

## All-time root exclusion

Let R0 be the regular language of all canonical words starting with 20 or 3, and define R_(d+1)=R_d intersection ({202} union image(R_d)). The image is the finite transducer of successful canonical returns, exact on closed alphabets of 0RA,1RA,0RE,1LA, and a sound abstraction identifying all gaps >=5 for the other five variants. Every live word reachable from authentic 202 lies in every R_d, by induction: the root is retained and successful successors have a predecessor in R_d. No nonhalting hypothesis is used.

Intersection with B Sigma* is empty at these depths:

| Variant | Depth | Range states | Symbolic nodes | Even leaves | Halt leaves |
|---|---:|---:|---:|---:|---:|
|0RA|22|402|2262|83|2|
|1RA|22|372|2262|83|2|
|0RE|21|365|2262|83|2|
|1LB|21|354|2262|83|2|
|0RB|21|320|2705|116|2|
|1LA|21|360|2567|106|2|
|0LC|21|320|3654|142|3|
|1LC|21|323|4277|198|3|
|0LE|21|324|3885|162|3|

Thus no authentic even boundary has prefix B, with arbitrary suffix, at any time. This removes a newly identified dirty prepared halt cylinder, not just finitely many concrete words or bounded time samples.

## Remaining lifted obstruction

The halt summary has r=55, C=20817 odd-transition cost, e=271 and peak 99. GeneralCreditLift.md implies that for every m>=99, the wrapped prefix 20 3^m B W halts after 278 successful odd returns, with exact cost 446720+554m and new peak 502. Further sufficiently funded wrappers give arbitrary-depth halt towers. The new ancestry exclusion is for the unwrapped even-boundary prefix only; it does not exclude those towers or B after leading 3s at an odd boundary.

## Reproduction

The companion double-collision.js is intended to reproduce the symbolic partition and exact ancestry checks. The actual run also passed 81 funded complements including 60-digit slacks, 36 independent arbitrary-suffix first-phase replays and 72 independent wrapper replays. The new result is paper-level and executable; source Lean acceptance and whole-table blank-root verdict are not claimed.
