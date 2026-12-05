# Funded clean ancestry of the three correlated halt diagonals

**Theorem (canonical model, paper-level with finite exact/sound certificates).** No ordinary-inner-funded clean stack of depth at least four has a first even return in the RB or LA7 halting diagonal of [CorrelatedEvenAncestry.md](CorrelatedEvenAncestry.md). No such stack of depth at least seven has a first even return in LA5. Combined with the shallow-source theorem, an authentic RB/LA7 diagonal must have a dirty or inner-underfunded previous even boundary. An authentic LA5 diagonal must have a dirty or inner-underfunded previous boundary, or one of the explicit bounded-outer, depth 4–6 candidate families below. These are restrictions on ancestry, not root decisions.

## Normal funded clocks

Write source depth d, p=5^(d-1), slacks s_i=x_i-9*5^(d-i-1) for i<d, s_d=x_d-1. The proof of [TerminalSafety.md](TerminalSafety.md) exhausts collision cases for both variants. In the full outer-budget case the first even output increases depth to d+1. A completed 200-clock row in [outer-collision.js](outer-collision.js) has one additional 4 before the child's clean output of depth d-1, so output depth d. The direct b=3,6,8 even rows instead have an interior 20 or 202 and are not clean. Neither case can hit a clean depth-three target for d>=4.

The remaining completed lead-clock rows m=1, b=4, b=7 yield the child's clean vector of depth d-1 with its first counter increased. Consequently d=4, and the final three output counters are x2-45,x3-9,x4. In particular x4>=1 excludes RB and LA7. For LA5 parameter K>=36, these require x2=75+2K,x3=14,x4=1. The child clean output has first counter 6*5^(d-2)-2=148, and stripping the child's initial ell leading 3 subtracts ell from this counter. The lead clock adds H=7+x1 for m=1, H=n+X+5 for b=4, or H=n+8+X for b=7. Substituting n and X from the collision table gives 251 candidate source families:
- m=1, x1=1+9K.
- m=9q+4, x1=9K-8-27q, 0<=q<125.
- m=9q+7, x1=9K-17-27q, 0<=q<125.
In each case retain x1>=225 and K>=36.

## Terminal languages

The remaining cases are the terminal words of TerminalSafety: a fixed prefix, followed by T2=(200 3^s2)...(200 3^sd)2, W1=201 3^s2 T3, or 3^s2 T3 when the fixed prefix already contains the 201 tag. Thus at source depth >=d, a T template has at least d-1 blocks, and W1/R at least d-2 subsequent 200 blocks. Do not require a terminal 3: s_d may vanish.

Compute the image of the even parity branch separately from the odd branch, using the existing canonical scanner transducer. Normalize only odd outputs, by the exact left quotient by 3* intersected with words not beginning in 3 (or empty). Leading transport means the removed prefix can affect only the initial 3-run after 20 in the final even word. Hence intersect the even image with 20 3*4 3^{>=88}4 3^y4 3^z2, ignoring only the first counter. Every odd image becomes empty within 12 rounds. The abstraction H>=5 is sound for RB and LA. No finite counter or depth cutoff occurs.

For all source depths >=4 there is no intersection for RB (y,z)=(8,0) or LA7=(7,0). For LA5=(5,1), there are 11 matching template/round pairs at minimum depth4, 7 at depth5, 2 at depth6, none at minimum depth7. Therefore only depths 4,5,6 need further analysis.

## Exact terminal counter relations at depths 4–6

Partition each of the d-1 tail slacks into 0,1,2+u and apply the exact laminar symbolic image and parametric projection of CorrelatedEvenAncestry. The finite sweep exhausts all paths, with no cycle, ray, halt or cap. For every cell compatible with LA5's last three counters, the final three output runs are exactly (s_(d-2),s_(d-1),s_d+1), except depth4 templates 203202 T and 1 T, where the second output counter is s2-2. The exceptions at depth4 will be excluded independently. Thus for d>=5, s_(d-2)=30+2K,s_(d-1)=5,s_d=0; the final three source counters are again (75+2K,14,1). The first output counter below is relative to the stripped initial leading count N.

| depth | terminal template | relative first counter |
|---:|---|---:|
|4|20202 T|5|
|4|203202 T|14|
|4|203201 T|8|
|4|1 T|7|
|5|203201 R|8+s2|
|5|13 T|5+s2|
|5|1333 W1|11+s2|
|5|200133 T|8+s2|
|5|20013333 W1|14+s2|
|6|203202 T|13+s3 (s2=0)|
|6|1 T|6+s3 (s2=0)|

For depth4 the only occurrences of the first three templates in the terminal derivation are r=0,s1=0 and b=4,5,7 respectively. Here q=p-1, and N=30q+12,30q+12,30q+18 respectively. The final template 1 T is the direct b=5,r=0,Y=0 gate, with N=30q+19. With p=125, the corresponding actual first output counters are 3737,3746,3746,3746, all congruent 2 modulo 9. LA5's first counter is 156+9K, congruent 3. Thus there are no depth4 terminal predecessors.

For depth5, write p=625. The shortage template 203201 R is delta=2, either enclosed b=1,s1=0 or direct b=5,s1=1. The normalized 200 wrapper has leading n+11 or n+13 respectively; undo its three countdowns and lift r-1 child odd returns, adding 6(r-1), where r=p-1-q. This gives N=24q+6p-4 or 24q+6p+10. The other four templates are the direct/enclosed r=0,1 gate cases with H=n+7 (direct) or n+2 (enclosed). Hence every depth5 terminal candidate satisfies one of these rows, with s2>=0 and K>=36:
| source m | s1 | s2 |
|---|---:|---|
|9q+1, 1<=q<=p-3|0|152+9K-24q-6p|
|9q+5, 0<=q<=p-3|1|138+9K-24q-6p|
|9p-4|1|162+9K-30p|
|9p-13|1|186+9K-30p|
|9p-8|0|176+9K-30p|
|9p-17|0|200+9K-30p|

For depth6, p=3125. The two terminal templates are alternative points in the same b=5,r=0,s1=0 branch. Their leading counts are 30p-18 and 30p-11. Both yield first output 30p-5+s3. The only necessary family is m=9p-4, s1=s2=0, s3=161+9K-30p>=0, K>=36. For all depth5/6 rows the last three slacks are as above.

The source restrictions are intentionally stated as necessary conditions; this proof does not need to establish existence of every source in the table. Every candidate now has bounded outer counter (at most 28121), at most six 4's, and three final source counters (75+2K,14,1), with the same unbounded K as the target.

## Authentic ancestry filter for all funded candidate families

Intersect the 1,501 affine families above with the exact descending canonical range R_d (inverse-exact-range.js), retaining the two correlated runs with lengths a+9K and 75+2K. The intervening symbols and all other run lengths are constant within each family. After the fixed prefix, the first run's DFA state sequence under increasing K is a finite transient followed by a cycle of period p. For each transient index, test the second run directly. For each cycle position j, K=K0+j+pt, the state after the first run is constant and the second run advances by 2p symbols as t increases. Its unary state sequence is again a finite transient followed by a cycle. Thus intersection with the entire family is exactly a finite set and a finite union of arithmetic progressions, never a bounded simulation of K.

At range depth 150 (29,799 DFA states):

| Source depth | Families | Empty intersection | Finite nonempty | Infinite nonempty |
| --- | ---: | ---: | ---: | ---: |
| 4 | 251 | 25 | 0 | 226 |
| 5 | 1,249 | 24 | 0 | 1,225 |
| 6 | 1 | 0 | 0 | 1 |

The depth-four result reproduces the earlier lead-clock filter. The 24 depth-five exclusions are new and hold for every authentic canonical return at every K. The remaining 1,452 families are only overapproximate candidates: nonempty intersection does not imply actual reachability. This filter alone does not close dirty or underfunded ancestry.

Reproduce with `node funded-affine-range.js 150`. It prints the counts at each selected depth and the explicit empty family descriptors at the final depth. The integer unary cycle calculation was executed in V8 with the pinned exact finite transducer and range construction from bf35ce7b. There is no new Lean acceptance or global Cover decrement. The earlier terminal-cell certificate is reproduced separately with `node funded-even-ancestry.js`; its JSON receipt retains the original lead-clock filter and all matching terminal guards.
