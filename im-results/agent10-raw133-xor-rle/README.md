# Raw133 five-hole: all five former residuals covered

**Source accepted, 2026-12-03.** This is an exact research handoff, not a global BB(6) proof.

The five-hole table `1RB0LF1RC---0RD---1LE---0LA------1LA` queries B1. After Agent30's modular refinement, ordinary children 08, 10 and 21 had a total of five exact one-hole residual tables. This work supplies unconditional weighted Covers for all five. All three residual receiving consumers and the complete 24-child parent are now source accepted.

## New witnesses

| Branch | Exact residual table | Method | Abstract configurations |
|---|---|---|---:|
| 08 | 1RB0LF1RC0RC0RD1RB1LE1RE0LA---0RE1LA | lag-2 XOR RLE (3,2,2) | 3383 |
| 08 | 1RB0LF1RC0RC0RD1RB1LE1RE0LA---1RB1LA | lag-2 XOR RLE (3,2,2) | 2932 |
| 10 | 1RB0LF1RC0RE0RD0RB1LE0LF0LA---0LC1LA | lag-1 XOR RLE (2,1,2) | 1232 |
| 21 | 1RB0LF1RC1RD0RD0LD1LE1RB0LA0LB---1LA | exact affine return | — |
| 21 | 1RB0LF1RC1RD0RD1RC1LE1RB0LA0LB---1LA | exact affine return | — |

The FAR checker is the existing Lean TwoSidedAutomata theorem. Discovery transforms each pushed bit by XOR with the bit lag positions earlier, retains the lag-bit suffix, and RLE-compresses the resulting difference word. Alternating stretches can become constant stretches under this transformation. This is a new certificate-search descriptor, not a new trusted checker. Reproduce the committed leaf sources with `node xor_rle.cjs` from this directory. The kernel checked the aggregate theorem `BB6.Agent10Raw133XorBank.all_cover` at commit febbfddf865c7c428f7fe6f56358bd7d7deec699 in [run 47153597915](https://github.com/FlareZ123/bb6/actions/runs/47153597915).

The growth proof `Agent10Raw133Growth.lean` handles both C1 variants. In head-near order, the A0 family at index j has left tape including the scanned zero
`0 1^(10j+7) 0 1^(2j+3) 0 1^11 0 1`
and right tape `1010101010101001`. Its exact first entry is 866 or 856 primitive steps, and the j-th return has cost 80j+344 or 80j+340 respectively. The parameterized `double_sweep` lemma transfers an odd leading run by two inductively repeated left and right sweeps for arbitrary untouched tails. The final fixed excursion restores the right word and advances j. `never_of_growth` proves nonhalting for every compatible completion, hence `Cover (WeightedBound B)` for every B. The source closure, including `BB6.Agent10Raw133Growth.cover`, passed [run 47155367776](https://github.com/FlareZ123/bb6/actions/runs/47155367776) at commit 668c0a6f5ffb6f9f1464c6440fa6d11a14933a30.

## Receiving consumers

In the neighbor directory, batch2 is branch08, batch3 is branch10, batch4 is branch21. Each applies the original `child_cover_of_residuals` theorem to the new exact target tables, via definitional equality of literals, and exports `child_cover`. They are prepared by the existing shared source-closure workflow. Move21's exact receiving consumer passed [47156851494](https://github.com/FlareZ123/bb6/actions/runs/47156851494). Moves 08 and 10 were source accepted in [run 47188085252](https://github.com/FlareZ123/bb6/actions/runs/47188085252), using compositional cut shards and the previously checked FAR banks.

The accepted exact parent theorem `BB6.Agent10Raw133Join5.five_hole_cover` (bound 2^280; 25^5 = 9,765,625 labelled completions) passed [run 47190543313](https://github.com/FlareZ123/bb6/actions/runs/47190543313) at commit 27c2a3a523beaa14296a871edd635023823b4896. All 24 exact child Covers were consumed, not just independently accepted. The pin roster, source regeneration and artifact hashes are in [join5-pins.json](../agent30-raw133-0la-neighbor/join5-pins.json) and [join5_ci.py](../agent30-raw133-0la-neighbor/join5_ci.py). This is a local Raw133 subcylinder Cover, not a Canonical37 decrement.

The growth module was renamed to avoid an existing Agent38 module basename collision; theorem bodies unchanged.

## Reusable advances and next ancestor

The checked theorem [FARReuse.lean](../agent30-raw133-0la-neighbor/FARReuse.lean), accepted in [run 47185488715](https://github.com/FlareZ123/bb6/actions/runs/47185488715), permits a closed two-sided automaton invariant to be shared across exact transition tables with allowed row choices. The search in grouped_far.cjs tries row-union certificates and incidence quotients, then chooses a weighted greedy set cover. On A5 moves 08/10/13/14 this reduced 1697 to 434 automata and 234717 to 75060 abstract joint states. All 15 corresponding FAR shards passed in run 47186325428. The large cut-check repair (emit_ancestor.cjs opt-in cutBudget=240) replaces a single kernel evaluation with exact small subtree checks plus a proof of the split composition. It accepted moves 08/10 and 07/19 without repeating FAR checks (runs 47188085252, 47188911371).

The next ancestor is `1RB0LF1RC---0RD---1LE---0LA---------` with six holes; its first query is F1 at step 6. The sibling F1=0RA has an unconditional weighted Cover with bound 1000000, accepted in [run 47190555836](https://github.com/FlareZ123/bb6/actions/runs/47190555836) at the same commit, using all 24 accepted child closures from run 47189137897. The six-hole receiving cut `Agent10Raw133Join6.lean` consumes those two accepted Covers and direct cycles 0LA,0LE; 20 ordinary children remain before incorporating later results. The halting F1 choice is discharged by the cut framework. The first receiving cut passed [47191373692](https://github.com/FlareZ123/bb6/actions/runs/47191373692). F1=1RA then passed [47190587243](https://github.com/FlareZ123/bb6/actions/runs/47190587243), and the extended cut [Agent10Raw133Join6V2.lean](../agent30-raw133-0la-neighbor/Agent10Raw133Join6V2.lean) passed [47192174676](https://github.com/FlareZ123/bb6/actions/runs/47192174676): 19 residuals, mass 185546875, 24% decrease from 25^6. See [the theorem report](../../results/2026-12-03-raw133-five-hole-receiving-covers-agent10.md).

Additional reproducible candidate discovery (not source-accepted unless separately stated): F1=0RB zero residuals (2298 FAR), F1=1LB zero residuals (2911 FAR, including two hard gram-12 witnesses). F1=0LF has 23 residuals after four additional resolutions; F1=0LC has seven after two additional block-run witnesses. The exact branch recipes are in ancestor6-1ra-recipes and ancestor6-recipes/fXX. Do not equate raw candidate closure with Lean acceptance or a global residual decrement. Current grouped CI supports grouped1ra, grouped06, grouped07, grouped13; all new families use the compositional cut emitter.
