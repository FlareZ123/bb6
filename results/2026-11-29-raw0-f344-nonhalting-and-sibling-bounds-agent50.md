# F344 nonhalting and a six-hole Raw0 frontier reduction

## Source-accepted result

The exact one-hole table `1RB0RC_0LA0LC_1LD0RB_1LE---_1RF0LB_1RA0RF` never halts from the blank tape for any compatible completion. This is `BB6.Agent50F344Finite.f344_never`, original-source Lean 4.36.0-rc2 accepted in [CI 46278363408](https://github.com/FlareZ123/bb6/actions/runs/46278363408), artifact 15317271529. The proof uses the four accelerated exceptional phases to reach a translating pump; see [the detailed development and accepted source receipts](../im-results/agent50-f344-block-transducer/README.md). The pump starts at computed primitive step 421813365308294461, with period 22213032 and rightward displacement 1540 cells.

The deep C1/B1 parent join is now unconditional. [F344DeepJoin.lean](../im-results/agent50-f344-block-transducer/F344DeepJoin.lean), commit `bf10a6a162f699718953760d4fb29d7e0d5b7dae`, proves `BB6.Agent50F344DeepJoin.p7_bound` for the exact three-hole table `1RB0RC_0LA---_1LD---_1LE---_1RF0LB_1RA0RF` at weighted bound **7014**. Original-source composition, exact table match and axiom audits passed [CI 46286422278](https://github.com/FlareZ123/bb6/actions/runs/46286422278); artifact 15320124618, ZIP SHA256 `79b91d492063ad47a7937f8300217e651f9bcaa64ad0678ca5f8edbf573123b6`. This proves a bound for 15,625 literal physical completions; it is not a new global Canonical37 decrement.

## Local kernel-checked sibling bounds

Three disjoint five-hole cylinders have hypothesis-free WeightedBound 7014 proofs in original-source Lean 4.36.0-rc2, each covering 25^5 = 9,765,625 literal completions. The common prefix is `1RB0RC_0LA---_1LD---_1LE---_1RF---_---`; the last F1 transition specifies each child.

| F1 | Hard leaves resolved | Theorem |
| --- | ---: | --- |
| 1LE | 827 | BB6.Agent50F344F1.F1OneLE.closed |
| 0LD | 1594 | BB6.Agent50F344F1.ZeroLD.F1ZeroLD.closed |
| 0LC | 1693 | BB6.Agent50F344F1.ZeroLC.F1ZeroLC.closed |

All three root theorems have standard axiom audits. The precise six-hole parent `1RB0RC_0LA---_1LD---_1LE---_1RF---_------` is thereby reduced from 24 to **21** ordinary-move child obligations, with halting assignment separately checked. [F1FrontierLocal.lean](../im-results/agent50-f344-f1-siblings/F1FrontierLocal.lean) proves `localCount` and `localSound`, with exact table-equality checks and certified TNF quotient compatibility in the residual alternative. This is a local original-source kernel result, not yet a global source-accepted roster delta.

The direct mathematical certificates developed while closing the hard leaves include an arbitrary-F1-code counter recurrence conditional on exact seed entry, its four-code positive-block simulation, a second counter geometry, a nested variable-position binary increment with `incAt n (incAt n R) = incAt (n+1) R`, and a 22-bit periodic growth orbit with a four-phase cycle. All those direct nonhalting proofs passed local Lean checking; see [the reproducible sibling certificate dossier](../im-results/agent50-f344-f1-siblings/README.md) and [1LE dossier](../im-results/agent50-f344-f1-onele/README.md).

Independent source export and further rooted-parent integration are separate edges. The exact six-state Busy Beaver upper bound remains unproved.
