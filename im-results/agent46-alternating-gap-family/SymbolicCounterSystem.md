# Exact ordered-copyless counter system for all nine alternating-gap maps

**Theorem (canonical interface).** Every finite word over natural gaps admits an exact symbolic representation using a finite literal skeleton and natural-valued counters. For every fixed control shape, each of the nine canonical maps has a finite partition into guarded affine transitions. The transitions preserve variable order, and each input variable appears in at most one output counter, with coefficient one. This includes both parity branches and the three extended LC/defect decoders.

Combined with the [all-nine structural ranks](StructuralRankExtended.md), every odd phase starting with s non-3 symbols reduces to a bounded-dimension, finite-control guarded counter system, uniformly in the initial run lengths and high gap values. This is a symbolic reduction, not a proof of semilinearity, a blank-root decision, or source-Lean acceptance for the extended variants.

## 1. Exact two-symbol transport

Use [odd-rank.js](odd-rank.js) and [odd-rank-extended.js](odd-rank-extended.js), whose scanner and reverse decoder describe the exact canonical return. In the two initial parity branches, the emitted initial prefix is 20 (even) or empty (odd).

A run atom with parameter x denotes 3^(2+x). In every reachable transducer state, every successful path consuming two 3 symbols ends in a state with exactly one outgoing 3 edge: the self-loop emitting [3]. This includes the nondeterministic reverse decoder. For the six standard variants, the stronger one-symbol theorem already appears in [GapRunTransport.lean](GapRunTransport.lean). For 1LC and 0LC, the first 3 can enter B0; a second 3 either rejects the parity guess or enters the copy state. For 0LE, all successful first 3 edges already enter a stable state. The remaining stable states in the extended maps are (A,1,pending=0 or 1) and copy. The finite check enumerates reachable states, with each high guard represented by 13, and checks all two-edge paths, including those from either parity initialization.

Thus a run atom requires two ordinary 3 edges, followed by a single symbolic emission 3^x. A high-gap atom with parameter x denotes one gap 13+x. The all-natural guard/shift lemma of [OddRankExtended.md](OddRankExtended.md) and [OddRank.md](OddRank.md) applies: every input >=13 is transported exactly once with an additive shift in [-7,3], all other emitted gaps are <=5, and state and shift do not depend on x. Emit the corresponding affine high atom instead of evaluating x. All other atoms are literal.

Induct on the input atom list. Each symbolic accepting path expands to a concrete accepting path for every natural valuation; conversely every concrete path is covered. Every variable marker is emitted exactly once, in its original order. Thus an empty symbolic result is a halt (no successful parity branch), independently of the valuation. For successful input the exact decoder yields the unique concrete output. This argument uses the scanner semantics, not bounded tests on counter values.

[Executable checker and representation](symbolic-gap-transducer.js) includes a BigInt run-compressed expander. Its local receipts:

| F0 | Reachable states | Successful two-3 paths | High-guard paths | First-3 paths not yet stable |
|---|---:|---:|---:|---:|
| 0RA | 12 | 7 | 6 | 0 |
| 1RA | 12 | 7 | 6 | 0 |
| 0RE | 12 | 7 | 6 | 0 |
| 1LB | 13 | 8 | 7 | 0 |
| 0RB | 12 | 8 | 7 | 0 |
| 1LA | 12 | 8 | 7 | 0 |
| 1LC | 33 | 19 | 17 | 3 |
| 0LC | 18 | 11 | 10 | 2 |
| 0LE | 27 | 17 | 15 | 0 |

All 5,400 finite symbolic/concrete path-set comparisons passed; 5,294 successful symbolic outputs were additionally evaluated at values >=10^100 using compressed arithmetic. These diagnostics are complementary, not the proof.

## 2. Exact finite-alphabet root closure for the extended maps

The original root is 202. Enumerate transducer states reachable on 0..4 (0LC,0LE) or 0..5 (1LC); discard edges that cannot lead to a successful EOF. Every remaining edge and EOF emits only that same alphabet. The even prefix 20 is also in the alphabet. This proves by induction that every authentic successful return stays in the indicated alphabet, without saturation or high-symbol nondeterminism.

| F0 | Exact alphabet | Reachable states | Coaccessible states | Retained input edges | EOF alternatives |
|---|---|---:|---:|---:|---:|
| 0LC | 0..4 | 18 | 15 | 63 | 10 |
| 0LE | 0..4 | 27 | 23 | 95 | 15 |
| 1LC | 0..5 | 33 | 33 | 135 | 17 |

1LC does not preserve 0..4 on arbitrary prepared words: the B00,pending=1 edge on 0 emits 5. This is why its exact alphabet is 0..5. The previous abstract range calculations remain sound. A side-by-side exact-vs-abstract range test to depth 60 found one additional bounded 0LE cell excluded at that depth and no extra 0LC/1LC cells or unbounded lifted exclusions; the exact alphabet is principally a soundness/precision tool, not a claim of a global decrement.

## 3. Finite control and guarded affine partition

Compress each maximal 3-run by its length: 0 and 1 are distinct finite cases, lengths >=2 use a run atom with excess x. Each non-3 gap in 0..12 is a literal, and each gap >=13 uses a high atom with excess x. There are at most s+1 maximal 3-runs and s high gaps, hence at most 2s+1 counters. For the exact finite-alphabet roots there are no high atoms, so at most s+1 counters.

In the symbolic output, merge adjacent 3 literals and run atoms into a length expression c+sum(x_i). Partition into length 0, 1, or >=2 using exact linear guards, emitting a new run counter with excess length-2 in the third case. Partition a high atom's affine value into the finitely many literal values below 13 or >=13. The latter produces a high counter with excess value-13. This generates a finite partition of the input valuation space for each control shape, with no approximated threshold. Each output counter is a constant plus a sum of distinct input counters; each input occurs at most once among all output counters, and their surviving order is unchanged. Dropped counters have entered a bounded literal case. The map is copyless and ordered.

For an odd phase starting with s0 non-3 symbols, the structural rank bounds s by S=3s0+1 (five standard variants), 8s0+1 (1LA), 6s0+1 (0LC), or 5s0+1 (0LE/1LC). Consequently all reached control shapes belong to a finite set and at most 2S+1 counters suffice (S+1 on exact finite alphabets). This is an exact bounded-counter-dimension reduction, not a bound on the number of possible control shapes independent of s0.

## 4. Exact acceleration of any repeated control cycle

[ordered-counter-cycle.js](ordered-counter-cycle.js) extracts a guarded affine transition at an arbitrary valuation, composes such transitions, and accelerates a repeated control cycle. The transition guards are exact, and all their pullbacks along the cycle are affine. Composition preserves copylessness and order.

Let a repeated control cycle on d counters have map F(x)=A x+b, where A is a 0/1 matrix with at most one 1 per column, and the partial function j -> i indicated by A_ij=1 is nondecreasing on its domain. The partial function has no cycles of length greater than one: if j<f(j), every defined subsequent iterate is nondecreasing and cannot return to j; the reverse inequality is analogous. Thus every index reaches a fixed point or disappears within d iterations, and A^(d+1)=A^d.

After d valid repetitions the sequence x_n has constant difference:

    x_(n+1)-x_n = A^n (F(x_0)-x_0),  n>=d.

Every affine guard therefore has constant drift. Its first violation is calculated exactly by integer division, or never occurs. The minimum across all guards and nonnegativity constraints is the exact number of additional repetitions of that particular guarded path. A path valid forever supplies a genuine infinite return orbit, not an extrapolation from observed values. This is stronger than guessing a one-parameter difference vector: the entire affine map and its guards are derived from the exact transducer.

The algorithm does not establish that an arbitrary phase has only finitely many distinct cycles; nor does ordered copylessness alone imply global reachability decidability. It can accelerate any verified repeated cycle, including several counters merging or decreasing simultaneously.

## 5. Concrete correlated test and remaining root obligation

For W(B,L)=20 3^B20 3^L20, choose k=10^60+7. All nine variants independently produce the exact halt after 25k+5 odd returns from W(9k+1,2k), and a first even output after 25k+5 odd returns from W(9k+1,2k+2). The generic engine discovers a 25-return affine cycle, uses one exact jump, and needs only 56 explicit return queries in each case. This reproduces the known diagonal theorem of [DoubleRayWrapper.md](DoubleRayWrapper.md) without providing the five/25-return macro to the engine. The test is evidence of the engine's ability to retain the counter correlation, not a new verdict for those known prepared families.

Reproduce with:
```
node symbolic-gap-transducer.js
node ordered-counter-cycle.js
```

The counter driver currently tracks successful canonical returns, not primitive transition counts. The source-accepted six-standard exact count/halting bridge remains in [GapSource.lean](GapSource.lean). A first 3,000 direct-query root cycle probe (0RE,0LE,0LC,1LC,0RB,1LA) found no infinite full-control cycle or useful skip. This method failure is not a verdict; full root words grow in structural complexity, and nested prefix/suffix coupling remains the real problem. Next use the exact guarded counter representation at the authentic even-boundary ancestry/collision relation, with arbitrary-length suffixes and the existing signed borrowing macros. Avoid treating a long finite run as safety or a prepared halt as a blank-start halt. No Cover decrement.
