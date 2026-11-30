# F321: transporting inverse-depth certificates to large MiddleOdd offsets

**Status:** new all-parameter arithmetic transfer lemma (paper proof, Lean draft supplied), plus exact finite JS computation. Not a whole-root F321 decision or a Raw132 Cover. The source interface is Agent31's `dangerous_cross` in [MovingTargetVirtual.lean](../agent31-f321-reset-history/MovingTargetVirtual.lean). No new CI workflow; local shell/Python failed with ClientError before execution.

## 1. Exact transfer, without replaying astronomical source counters

Write the virtual starting point for the dangerous producer at parameter k and offset s as
`V(k,s)=(x,3x+14+14s)`, x=42k+44. A genuine source visit forces a phase-legal virtual crossing of weight L(k)=24k+18. The F move is (u,v)->(u/4,v+3u/4+42), with weight two; phase is that the two coordinates are not both odd.

Let j>=0 be a multiple of three, P=4^j, and let s0>=0 be a multiple of three. Define

    b = P*k + 44*(P-1)/42
    s = s0 + 2*(P-1)*(42*k+44)/7 + 3*j.

Both displayed fractions are integers: 4^3=64=1 mod 21. The offset s is divisible by 3. Then **V(b,s0) reaches V(k,s) by exactly j consecutive legal F moves**. Indeed its initial first coordinate is P*x, and after i moves it is 4^(j-i)*x. This is divisible by 4 whenever another F is required, and is even throughout, so the second coordinate remains even. The sum grows by 42 per move; thus its final second coordinate is

    3*P*x +14+14*s0 + (P-1)*x +42*j
    = 3*x+14+14*s.

Consequently any weight-L(k) crossing from V(k,s) extends to a weight-(L(k)+2j) crossing from V(b,s0). If every path from the latter has weight <=B and L(k)+2j>B, the original source producer (A,D) with

    7*A+42*k+58=2^(24*k+25)
    D+2*s=3*A+1,  A+1<=D

is **unreachable at every time from (1,1)**. This is an all-parameter logical implication; it uses no assumption about the number of earlier source Far moves. The restriction j=0 mod3 is necessary and sufficient for an F-only transfer between these canonical first-coordinate rays: 42 divides 44*(4^j-1) iff 21 divides 4^j-1 iff 3 divides j.

The proof works more generally with arbitrary phase-legal virtual prefix words; the closed-form F-block lift is cheap and exact. It is not an assertion that any of these virtual states are actual source states. [VirtualFarLift.lean](VirtualFarLift.lean) is the uncompiled source-bridge draft. The transfer consumes a **uniform depth bound**, not merely an exclusion at the much larger threshold 24b+18; substituting the latter would be invalid.

## 2. New base rectangle: 15 nonzero offsets, each through 2^24

Using the exact affine-ray DFS in [affineFarOneSieve.cjs](affineFarOneSieve.cjs), I enumerated all legal virtual paths from every V(b,s0), 0<=b<2^24 and s0=3,6,...,45. For each offset the run found no threshold crossing and no depth-cap failure. Since the DFS traverses every legal path, its reported maximum weight is an independent stronger output than its threshold rejection. No cap was reached.

| s0 | nodes | maximum weight | a parameter attaining maximum |
|---:|---:|---:|---:|
|3|689887|79|14260434|
|6|686603|77|11791026|
|9|691514|73|11155732|
|12|690663|75|2011357|
|15|690485|79|13707782|
|18|688186|79|10899079|
|21|689457|75|13270333|
|24|687989|89|15971432|
|27|688946|97|8377494|
|30|687645|93|861874|
|33|690819|73|276297|
|36|689848|83|14623029|
|39|690601|77|4915590|
|42|692102|95|1146602|
|45|691393|81|5540094|

Uniform maximum B=97. This directly excludes 251,658,240 (b,s0) pairs, of which 250,675,200 lie outside the previously staged 16-offset / 2^16 rectangle in [VirtualOffsetFinite.lean](VirtualOffsetFinite.lean). The finite execution took place in the available JS runtime, not local Node or Lean. It used the existing exact guard congruence, singleton conversion and fail-closed traversal, with integers well below 2^53. The separate prior FarOne scan [AffineFarOneSieve.md](AffineFarOneSieve.md) supplies B=117 for s0=0, b<2^32; it was not rerun here.

## 3. New transported MiddleOdd families

Applying Section 1 to the previous FarOne maximum 117 yields the following disjoint offset families, all with the closed formula above (s0=0). Intervals are inclusive.

| j | k interval | excluded pairs |
|---:|---:|---:|
|3|4..67,108,862|67,108,859|
|6|4..1,048,574|1,048,571|
|9|4..16,382|16,379|
|12|4..254|251|
|**total**||**68,174,060**|

For example j=3 gives b=64k+66 and s=756k+801, so the entire k interval above excludes its specific large MiddleOdd offset, not just s=0 or small s. No j>=15 contributes with b<2^32 and L(k)+2j>117.

Applying Section 1 to the new rectangle maximum 97 gives these additional families for **each** s0 in {3,6,...,45}:

| j | k interval | pairs per s0 |
|---:|---:|---:|
|3|4..262,142|262,139|
|6|3..4,094|4,092|
|9|3..62|60|

This adds 3,994,365 pairs. All lifted offsets exceed 45; for fixed k, adjacent j values differ in offset by more than 45, and within a fixed j the distinct s0 values give distinct s. Therefore the 72,168,425 transported pairs are mutually disjoint and disjoint from the new base rectangle. Their offset s is positive, divisible by 3, and below 2^36, while k>=3 and k<2^26. Hence 7s+42k+58<2^40<2^(24k+25), i.e. s<=A in every listed case. The base rectangle also satisfies s0<=A, including b=0 by direct inequality. The combined finite exclusion covers 323,826,665 distinct (k,s) pairs (322,843,625 outside the earlier explicit 16-offset / 2^16 rectangle). These are parameter pairs, NOT distinct community machines or a decrement of the canonical roster. Other research methods may overlap; this is not a claim of marginal novelty against every repository certificate.

## 4. Reproduction and missing edge

Run `node virtualFarLift.cjs` to reproduce the new 15-offset maximum-depth scan, formula-derived census, and exact boundary replay; `--full` additionally reruns the prior 2^32 FarOne result. The finite counts depend on the exact affine DFS and its maximal-depth outputs, not on sampling. The algebraic transfer is independent of the numerical experiment.

Next formalization: check VirtualFarLift.lean against the exact imported Cross / dangerous_cross source. Adapt the existing VirtualAffineCheck.safe checker to a constant threshold B+1 (rather than 24*b+18), prove soundness using its existing affine split lemmas, and consume the bound in the transfer. Reuse an existing focused F321 proof workflow, or local Lean if available; no need to re-simulate the original enormous producer states. The open quantifier is all remaining k,s, including offsets not on these affine families, as well as other terminal families. No F321 verdict, primitive-score bound, or BB(6) upper bound follows.
