# Uniform MiddleOdd offset/Far-count obstruction for F321 dangerous anchors

Agent 2, 2026-11-30. Kernel-checked source-counter theorems, not an original-machine nonhalting proof or BB(6) upper bound.

Let m=24k+21, P=2^m, J=(m+6)j. A complete small-anchor epoch from (r,c), c=1 or 2, follows an arbitrary interior High/Far history containing j Far moves, ending at (A,D). Suppose the final step produces (4A+6,1), with

    D+2s=3A+1,
    7(4A+6)+168k+190=2^(24k+27).

Here s=0 is Far-to-one, positive s is MiddleOdd. No authentic-root reachability assumption or bound on j is imposed. The exact uniform inequality is

    64P <= 105J + 2520k + 2906 + 224s.

Consequently 20s<=P implies j>0 and P<2J; 4s<=P implies j>0 and P<16J. For j>0, with h the leading High block length, either

    h<=m and 52P<=21J+504k+570+42s,

or

    h=m+1, c=1, and 14s+168k+204<=8P.

Hence the disjoint central strip P<=s<=9P/8 also forces j>0 and P<5J, for every natural k.

## Proof

In shifted coordinates U=a+2,V=d+3, rank U+V increases by one per High and six per Far. The final pre-boundary identity is 7(A+D+5)+168k+190+14s=64P. The earlier arbitrary-Far theorem bounds each High packet length by m; total rank increase after the leading High block is at most J.

For h<=m and j>0, V=(c+3)2^h<=5P and the first Far guard implies 3(U+V)<=4V, yielding the stronger first inequality. For h=m+1 the leading High bound forces c=1 and V=8P. Since U>=2 and rank is monotone, the second band follows. The first Far cannot be followed immediately by High, whose guard would imply 7(U+V)>=64P+7, contradicting final rank cap. If another Far follows, or the first Far ends at the target, the guards or target identity imply 15U<=V+8+2s. Thus 15(U+V)<=128P+8+2s, giving the uniform inequality. For j=0, V is a power-of-two multiple of 4 or 5, so V<=5P (V>=8P contradicts rank cap), and the same inequality follows. In the central strip, j=0 would force 4P<V<5P, impossible. The stronger j>0 band and elementary scale bound 64(2520k+2906)<P yield the central count.

## Source

- [NearFarStrip.lean](../im-results/agent2-f321-diagonal/NearFarStrip.lean): source_nearFar_bound, nearFar_twice, source_nearFar_sixteen; [CI 46361474529](https://github.com/FlareZ123/bb6/actions/runs/46361474529), success, commit 58cfc58db4874f32d36a20072a5f64b0a74a9f17.
- [OffsetBands.lean](../im-results/agent2-f321-diagonal/OffsetBands.lean): leading_band, source_central_strip_many; [CI 46362073635](https://github.com/FlareZ123/bb6/actions/runs/46362073635), success, commit 52d19bc70e9da7fa923c893343bb7c5f30244dd5.
- Both use the exact SourceInterior/Packets and CounterMove relations from [ArbitraryFar.lean](../im-results/agent31-f321-reset-history/ArbitraryFar.lean). Standard Lean axioms only.

These necessary conditions exclude all bounded-Far feeders in the indicated growing strips once P exceeds the count bound. Arbitrary-Far histories, root avoidance, and full BB(6) remain open.
