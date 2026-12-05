# Raw133 F1=0LB: unconditional five-hole Cover via macro-level finite automata

**Accepted theorem.** `BB6.Agent30Raw133F01.cover : Cover (WeightedBound 1000000) parent` for `parent = 1RB0LF1RC---0RD---1LE---0LA------0LB`. The exact six-hole receiving theorem `BB6.Agent30Raw133Join6V8.six_hole_cover_of_remaining` consumes it at bound `2^280`. The residual roster changes from 14 to 13 five-hole cylinders; labelled completion mass from 136,718,750 to 126,953,125 (exact reduction 25^5 = 9,765,625). This is a local Raw133 cut, not an unconditional Raw133 theorem or a reduction of the 37 global Canonical37 hypotheses.

## Last residual: exact macro proof

The initial first-query census of F01 split on F0 at step 12. Ordinary bounded halting, cycle/state closures and primitive FAR left 158 residual recipes. Richer finite descriptors close 157. The source-accepted conditional five-hole theorem has precisely one remaining literal:

```
1RB0LF1RC0RE0RD1RA1LE---0LA0RA1RA0LB
```

D1 is the only unspecified instruction. A joint regular language of A-return configurations excludes all visits to the missing instruction. Let a,b denote the scanned symbol 0,1 in state A. The left tail is written far-to-near and the right tail near-to-far. Exact arbitrary-tail first-return rewrites are:

| Input local word | Output local word | Primitive steps |
|---|---|---:|
| a000 | 1b01 | 5 |
| a001 | excluded | — |
| a010 | 111a | 3 |
| a011 | 111b | 3 |
| a10 | 1a0 | 3 |
| a110 | 100a | 3 |
| a111 | 100b | 3 |
| 0b | 1a | 2 |
| 01b | b01 | 6 |
| 11b | a00 | 4 |

The binary prefix tree partitions all padded local tape windows. Every permitted leaf has a strictly positive exact return time, independently of the unvisited tails. In particular, the unsafe leaf need not be executed or justified: its input language has empty intersection with the invariant.

### Macro-FAR discovery

Rather than abstract each primitive step, saturate the **whole** local A-return rewrite. The left/right deterministic push abstractions retain the most recent eight run blocks, run length capped at 20 with period 6 beyond the cap. Inverse push edges implement nondeterministic pops. An incremental worklist registers a dependency on each queried inverse-edge set, so that later edge discoveries revisit earlier blocked abstract rewrites. Every newly reachable pair of abstract stack states and scanned bit becomes a work item. For this literal there are 7,423 reachable triples, 198 left and 2,691 right states, and 37,297 worklist evaluations. Reading the left stack forward and right stack backward produces a joint DFA (463 states before minimization; 361 after).

The finite candidate is independently validated by Lean's kernel: 97 prefix states, 27 accepting states, 97 dead states and 109 nontrivial suffix-language inclusion pairs. Closure checks require both blank-padding directions, blank acceptance, prefix reachability, dead-state exclusion, inductive inclusion, and every local rewrite. The arbitrary-tail transport and section-progress theorem imply an infinite sequence of positive-length defined runs. Hence every completion of the partial table is nonhalting, and its weighted Cover holds for every bound B. No discovery algorithm, tested execution horizon, or heuristic is an assumption of the final theorem.

The initial source audit rejected a typo in the cost for a111 (5 instead of 3); corrected source accepted. Automatic symbolic first-return tree generation now reproduces the corrected partition exactly and is exposed by `deriveMacros` and `solve` in the generator. Capped symbolic branches are classified as unsafe, so a valid proof must exclude them too.

## Reproduction and accepted artifacts

All sources under [agent30 Raw133 neighborhood](../im-results/agent30-raw133-0la-neighbor/).

- [F01LastCorrelated.lean](../im-results/agent30-raw133-0la-neighbor/F01LastCorrelated.lean), theorem `BB6.Agent30Raw133F01Last.cover`, source-accepted [CI 47486053712](https://github.com/FlareZ123/bb6/actions/runs/47486053712), compiled artifact 15918137704, SHA256 8e59d82eb4732da2b2e7522017438df402e92c7947bae9c46123925e1551baa5.
- [f01_last_macro.cjs](../im-results/agent30-raw133-0la-neighbor/f01_last_macro.cjs), deterministic discovery and emission. `node f01_last_macro.cjs F01LastCorrelated.lean` reproduces the accepted source.
- [Frozen 24 first-query recipes](../im-results/agent30-raw133-0la-neighbor/ancestor6-recipes/f01/), [conditional receiving theorem](../im-results/agent30-raw133-0la-neighbor/Agent30Raw133F01.lean), [grouped CI 47484463303](https://github.com/FlareZ123/bb6/actions/runs/47484463303).
- [Unconditional parent](../im-results/agent30-raw133-0la-neighbor/Agent30Raw133F01Closed.lean) and [V8 receiving cut](../im-results/agent30-raw133-0la-neighbor/Agent30Raw133Join6V8.lean), [successful receiving CI 47486307339](https://github.com/FlareZ123/bb6/actions/runs/47486307339), artifact 15918572339, SHA256 c613ed330a34bea70680c9c3d1bb9ffeb9ad245d4c6404da41a7b00c5773d230.

The remaining 13 F1 branches are listed literally in V8. Further work should use the generalized macro-level decider on residuals where the primitive FAR abstractions fail. Universal maximality at the champion score remains open.
