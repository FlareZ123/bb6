# Shared correlated regular tape invariant for two Raw55 OLF0LA residuals

**Original-source Lean acceptance:** [47521145723](https://github.com/FlareZ123/bb6/actions/runs/47521145723), successful 2026-12-05. Root source [Raw55OLF0LA213xCorrelated.lean](../im-results/agent9-raw55-re/Raw55OLF0LA213xCorrelated.lean). The source gate required both weighted_codes declarations.

## Statement
For either partial table
```
1RB1LF_1RC---_0RD0RA_1LD0RE_1RD0LF_0LA0LE
1RB1LF_1RC---_0RD0RA_1LD0RE_1RD0LF_0LA0LF
```
every compatible completion is nonhalting on the blank tape. In particular these exact Raw55 OLF0LA leaves 2133 and 2135 admit Cover (WeightedBound 0), by BB6.Agent9Raw55OLF0LA213x.Leaf2133.weighted_codes and Leaf2135.weighted_codes.

## Mathematical certificate
At state A use the complete binary prefix partition on the two stacks (29 leaves). The 25 safe leaves implement positive-clock exact return rewrites. The four others are excluded by a correlated regular language of the entire marked tape. Both partial machines have identical rewrite words even though some exact return clocks differ. A single 309-state DFA contains the blank marked tape, is closed under left/right zero padding, excludes all unsafe input contexts, and accepts every output of every safe return rewrite for every accepted input. The prefix-reachable set has 71 states; the right-language dead set has 71 states; a sparse inclusion certificate of 141 pairs proves preservation of the accepted right languages. The original source checks the exact local execution trees independently of the learner; arbitrary-tail transport plus blank equivalence yields a positive-clock invariant, and the original physical-machine bridge establishes nonhalting.

## Discovery method and reproducibility
The finite language was obtained by counterexample-guided saturation of phase-tagged 24-grams (before and after the unique head marker), initialized from a sparse set of 2,117 A-section configurations in a 500,000-step sample. For each admitted contextual rule, exact right-language inclusion checking gives a finite counterexample if closure fails. Add the grams of the rewritten word; repeat until closure, minimize, and emit the finite certificate. Thirty saturation rounds yield 93 pre-marker and 3,575 post-marker grams; the initial final graph has 3,314 states. No sampling or extrapolation hypothesis enters the theorem. [Reproducible discovery program](../im-results/agent9-raw55-re/discover_olf0la213x.cjs).

## Consequence and scope
The frozen OLF0LA bank [47421433013](https://github.com/FlareZ123/bb6/actions/runs/47421433013) listed exactly 1660,2133,2135 missing. The first is independently source-accepted [47498696011](https://github.com/FlareZ123/bb6/actions/runs/47498696011). The new pair closes the remaining leaf-level mathematical obligations for that bank. The exact frozen partition consumer [47521276146](https://github.com/FlareZ123/bb6/actions/runs/47521276146) has since completed successfully. The whole exact OLF0LA parent is source-accepted. Its incorporation into the 81-residual Union173 is a separate pending gate. No global decrement or universal BB(6) upper bound is claimed.
