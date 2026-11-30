# F321 virtual inverse forest and mixed-word certificate transfers

**Status:** exact elementary structural proof, plus finite arithmetic census conditional on the earlier FarOne uniform-depth result (not yet a Lean-accepted F321 verdict). This extends [VirtualFarLift.md](VirtualFarLift.md) beyond pure F blocks. No new simulation of actual astronomical source counters.

## 1. Disjoint cones and unique positive ancestry

On positive integers with the virtual phase condition (not both coordinates odd), the inverse-search moves are

    H(x,y) = (x+y/2+7, y/2),      2|y
    F(x,y) = (x/4, y+3x/4+42),   4|x,

where the output also satisfies phase. For a positive, phase-admissible pair (u,v), the image cones are **exactly**

    H image iff u>v+7; predecessor (u-v-7, 2v).
    F image iff v>3u+42; predecessor (4u, v-3u-42).

The conditions are necessary by direct substitution and sufficient because the proposed predecessor is positive, has an even coordinate, satisfies the corresponding divisibility guard, and maps to the given phase-admissible output. The two inequalities are mutually exclusive. Each predecessor reduces coordinate sum by 7 or 42. Thus the directed graph is a forest: every vertex has at most one incoming edge, no cycles, and a unique finite ancestral chain to a root in the closed wedge u<=v+7, v<=3u+42.

In particular every FarOne base V(b,0)=(42b+44,126b+146) is a root, since y=3x+14. Distinct bases have disjoint descendants. Two distinct words from the same base cannot have a common endpoint: peel the unique predecessor until one word ends, then the root's indegree is zero. This supplies a rigorous non-double-counting theorem for **arbitrary mixed-prefix certificate transfers**, not just one F block.

The reverse-chain root can be computed without search or branching. Consecutive reverse H moves have closed form (u-(2^j-1)v-7j, 2^j v), admissible exactly while the first coordinate stays positive; reverse F moves have form (4^j u, v-(4^j-1)u-42j), admissible exactly while the second stays positive. The intermediate conditions follow from monotonicity of the decreasing coordinate and the even-coordinate phase property. This gives a bulk ancestral decoder for any candidate, including large offsets. It does not imply a bound on *forward* branch depth from all roots.

## 2. Transfer criterion and the six-High congruence

For a legal word W with h H letters and f F letters, weight p=h+2f and S=h+6f, coordinate sum rises by 7S. Starting at V(b,0), if the endpoint is V(k,s) then

    168(b-k)+7S = 14s,  i.e. s=12(b-k)+S/2.

When s is an authentic offset (s>=0, s=0 mod3), this forces S=0 mod6, hence h=0 mod6. Conversely, if h=0 mod6 and the final first coordinate is 42k+44 for integral k>=0, the endpoint necessarily has the canonical second coordinate for an integral multiple-of-three offset s (possibly negative, to be filtered). Every such positive offset with 24k+18+p>117 and b<2^32 is excluded by the previous uniform FarOne depth bound: a source visit would append its compulsory crossing to W, contradicting maximum depth 117.

An explicit mixed word is HHHHHHFFF. For every integer i>=0, take

    b=2185+4096i,  k=134+253i,  s=24624+46116i.

The six H moves and three F moves are legal: the initial y is divisible by 128, and after the H block the first coordinate is divisible by 128. All resulting coordinates are positive, with correct phases. H^6 yields (x+(63/64)y+42,y/64), and F^3 then yields (x'/64,y'+(63/64)x'+126). Substitution gives exactly V(k,s). For i<2^20 the base is below 2^32, so the entire 1,048,576-element family is excluded by the earlier depth certificate. The algebraic identity and phase proof hold for every i, independently of the finite certificate range.

## 3. Exact mixed-family census through weight 24

The new checker [virtualMixedLift.cjs](virtualMixedLift.cjs) traverses affine congruence rays for b<2^32, only to weighted depth 24. It does not repeat the prior full inverse-depth scan. It discards words with zero H count or H count not divisible by six, solves the endpoint first-coordinate congruence modulo 42, then clips each arithmetic ray by b<2^32, k>=4, s>=3 and the strict crossing threshold. Every retained offset is divisible by three. Exact sum/positivity and upper bounds give k<2^33, s<2^36 and 7s+42k+58<2^40<2^(24k+25), so s<=A in the authentic producer strip. Every ray's two endpoint replays are independently checked in the script.

| Weight | Distinct mixed-word pairs |
|---:|---:|
|12|7,340,032|
|14|3,407,872|
|16|1,441,792|
|18|1,769,472|
|20|856,064|
|22|431,104|
|24|397,824|
|Total|15,644,160|

The census traverses 196,417 nonempty affine states and yields 2,334 nonempty arithmetic families. There is one overlap with the previous direct nonzero-offset rectangle (k=16,s=15), none with its lifted nonzero offsets, and by the forest theorem none with its pure-F FarOne families. The overlap computation intersects exact integer intervals for each of the earlier s0 ranges, not a heuristic sample. Thus **15,644,159 additional distinct parameter pairs** are excluded relative to the 323,826,665 pairs of VirtualFarLift.md, for a combined 339,470,824. These are parameter pairs for the moving dangerous source family, not a count of Turing machines or global candidate decrements.

The exact affine traversal, overlap census, and all 4,668 endpoint replays of the standalone BigInt checker passed in the available JavaScript tool runtime (using its source directly with a minimal console/argv adapter). An initial transcription omitted the +7 in the affine H intercept; the independent replay detected it, and the repaired checker reproduced every reported count. Local shell execution is unavailable. Reproduction: node virtualMixedLift.cjs (add --families for all arithmetic progressions). The proof of the forest and arithmetic identities is independent of the finite census. No assertion of all-k nonhalting follows.
