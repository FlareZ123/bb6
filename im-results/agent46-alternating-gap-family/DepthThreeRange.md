# Exact unary range intersections for the depth-three halt partition

## Result and scope

The complete prepared clean first-phase partition in [DepthThreeFirstPhase.md](DepthThreeFirstPhase.md) contains 26,070 bounded-outer halt cells. The 4,780 singleton cells are already excluded from authentic ancestry by [SpanFence.md](SpanFence.md). The present calculation excludes 3,737 of the remaining 21,290 nonsingleton cells, without truncating any unbounded inner counter. It extends [DepthThreeInfiniteAncestry.md](DepthThreeInfiniteAncestry.md), which used previous-even predecessor chains for 110 0RE cells at outer counter 0..81. These counts overlap; do not add them indiscriminately.

| F0 | Alphabet | Range depth | Final DFA states | Bounded nonsingleton cells | Excluded |
|---|---|---:|---:|---:|---:|
| 0RE | exact | 180 | 58,881 | 1,070 | 252 |
| 0RA | exact | 130 | 21,413 | 1,058 | 136 |
| 1RA | exact | 130 | 21,347 | 1,059 | 150 |
| 1LA | exact | 130 | 19,472 | 2,485 | 332 |
| 0RB | abstract | 100 | 8,748 | 2,472 | 233 |
| 1LB | abstract | 100 | 10,099 | 1,070 | 102 |
| 0LC | abstract | 140 | 21,978 | 6,033 | 1,231 |
| 1LC | abstract | 140 | 22,447 | 4,575 | 1,054 |
| 0LE | abstract | 100 | 8,884 | 1,468 | 247 |
| Total | | | | 21,290 | 3,737 |

The exact intersection engine covers all unbounded outer lifted cells and the three correlated diagonal families too, but **none of these cells was excluded** at the reported depths. This is a partial all-time root-ancestry restriction, not a decision of any literal machine, and no global Cover or Canonical37 decrement follows. Together with the singleton fence, at least 8,517 bounded-outer depth-three halt cells are excluded (disjoint singleton and nonsingleton categories).

## Mathematical argument

Let R0 be the regular language of canonical outputs starting in 20 or 3 (with alphabet 0..4, or 0..4,H>=5 as appropriate). Let S be the one-return transduction restricted to successful returns, and let r=202 be the authentic root. Define

    R_(d+1) = R_d intersect ({r} union S(R_d)).

The exact alphabet closure for 0RE/0RA/1RA/1LA is checked by the existing transducer construction. For the other five variants, use the sound saturated abstract transducer of [InverseEven.md](InverseEven.md). An actual root-reachable word is in every R_d by induction on its return count and on d: the root is included; a successful successor is in the image of the preceding range. In fact, if R_d is closed under successful returns, so is R_(d+1), since S(R_(d+1)) is contained in S(R_d), hence in both defining factors. R0 has the required output-prefix closure. This stronger property also permits a finite independently checked forward-closure witness rather than re-running all image construction.

A target rectangle E(m,x,y,z) is queried directly in the DFA for R_d. Starting at the state reached on 20, propagate a set of states through each counter block 3^n and its next delimiter 4,4,4,2. A fixed parameter [n,false] has one endpoint. A ray [n,true] uses every state on the finite orbit obtained by iterating the transition on 3, beginning at the state after n copies and stopping at the first repetition. This orbit is exhaustive for all natural excesses. The target intersection is empty exactly when no final state accepts. This avoids constructing a new product DFA for every cell.

For a correlated unbounded family m=a+9k, x=b+2k, y,z fixed, k>=k0, use the orbit of the first DFA state under the transition on nine copies of 3. Check every transient index directly. If its cycle length is p, each cyclic residue j repeats the first state at k=k0+j+tp. The second counter then advances by exactly 2p per repeat; enumerate that second unary orbit until repetition. The final fixed y,z blocks and delimiters are tested at each state. This is an exact decision procedure for the intersection of each diagonal with a finite DFA, not bounded sampling of k. The three parameter families are derived in [DoubleRayWrapper.md](DoubleRayWrapper.md).

For m>M, the eight or more lifted cells for each variant are taken directly from the depth-two partition, and the diagonal cutoffs enforce both m>M and x>=88. The driver validates the bounded certificate depth and the form of the depth-two cells. The outer bound M is 301, 304, or 471, depending on variant, exactly as in the prepared partition.

## Reproduction and limitations

Run `node depth-three-range.js VARIANT MAX_DEPTH 5` in this directory. The receipt includes each target rectangle/diagonal, its earliest checked exclusion depth or null, and exact DFA sizes. Receipts:
[0RE](depth-three-range-0RE.json), [0RA](depth-three-range-0RA.json), [1RA](depth-three-range-1RA.json), [1LA](depth-three-range-1LA.json), [0RB](depth-three-range-0RB.json), [1LB](depth-three-range-1LB.json), [0LC](depth-three-range-0LC.json), [1LC](depth-three-range-1LC.json), [0LE](depth-three-range-0LE.json).

0RE excludes 140 cells with outer counter >82; the previous-even method independently excludes the two cells at 82. The largest exact-range construction at depth 180 has 58,881 states. The proof of the generic source-connected finite checker is [GapRegular.lean](GapRegular.lean), but the large JavaScript receipts themselves are not kernel-checked. See [GapLean.md](GapLean.md) for precise acceptance status.

The independently checked source pilot in [run 47290371124](https://github.com/FlareZ123/bb6/actions/runs/47290371124) proves twelve explicit families E(m,x,y,z0+k) unreachable from the 0RE authentic root for every k>=0 and every finite canonical return count. The triples (x,y,z0) for m=0 are (11,2,0), (20,4,0), (29,6,0), (38,8,1), (42,8,1), (43,8,1); for m=2 they are (13,2,0), (22,4,0), (31,6,0), (40,8,1), (44,8,1), (45,8,1). The generated Lean theorems excludedIterate0 through excludedIterate11 explicitly quantify the excess k, return count and cost, with no numerical bound. These twelve are included in, not additional to, the 3,737. The closure and target membership checks are independent of the JavaScript image algorithm.

A targeted backward search of the union of the eight 0RE lifted rectangles in R20 (337 states) reached 96,285 minimized predecessor states at layer 14, then hit the 300,000 preimage-product cap. Root was absent throughout those layers; nonempty predecessors remain, so this is not an exclusion. Forward k-tail widening on the weaker F1-only bad language also failed to find a separator for 0RE at k=3,5,7,9,12,16,24,32. The backward widening attempt timed out. These are method failures, not halting evidence. The unbounded outer-counter cases need a structural invariant beyond finite range descent; dirty and arbitrary-depth clean states remain the global obstacle.
