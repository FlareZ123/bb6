# Raw133: correlated periodic nonhalting and counter-growth Covers

**Source accepted, 4 December 2026.** These are local classification theorems under the project's weighted convention, not a proof of BB(6).

## F1=0LC five-hole cylinder

The E1-hole table `1RB0LF1RC0RB0RD1LD1LE1LA0LA---1RF0LC` admits a finite correlated regular-language invariant for an A-state Poincaré section. Its 91-state DFA is checked against a complete 69-leaf binary-prefix execution tree (depth 17, 335 generated rewrite rules including unsafe leaves). Each safe finite execution window transports over arbitrary untouched tails. The periodic-tail checker covers near, long and cross-boundary cases; unsafe leaves must be excluded by the DFA. The exceptional alternating-tail bounce is proved by induction over every tail exponent, including zero, rather than approximated by a finite simulation. Entry is checked after 739 steps. Positive return times imply unbounded nonhalting for every compatible completion.

The exact theorem `BB6.Agent10F02Correlated.cover` is kernel accepted with only standard axioms in [47261153277](https://github.com/FlareZ123/bb6/actions/runs/47261153277). Sources: [window transport](../im-results/agent30-raw133-0la-neighbor/CorrelatedMacroTransport.lean), [periodic closure](../im-results/agent30-raw133-0la-neighbor/CorrelatedPeriodicCore.lean), [finite data](../im-results/agent30-raw133-0la-neighbor/F02CorrelatedData.lean), [nonhalting proof](../im-results/agent30-raw133-0la-neighbor/F02CorrelatedProof.lean). The companion B1-hole table was accepted in [47230978354](https://github.com/FlareZ123/bb6/actions/runs/47230978354).

Both leaves are consumed by the exact 24-child receiving theorem `BB6.Agent10Raw133F02.cover : Cover (WeightedBound 1000000) parent` in [47261180749](https://github.com/FlareZ123/bb6/actions/runs/47261180749). The parent is `1RB0LF1RC---0RD---1LE---0LA------0LC`. The updated [six-hole V4 receiving cut](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133Join6V4.lean) is accepted in [47263188839](https://github.com/FlareZ123/bb6/actions/runs/47263188839), commit b318cbea1a36d389b6a2d0c7ddf6409259f36220. The checked residual count is 17 and residual labelled mass is 166015625, down from 18 and 175781250 in V3. The reduction of 9765625 is local, not a global Canonical37 decrement.

## F1=0LF: sixteen exact counter Covers

Three parametric families replace long simulations by finite local transition lemmas plus structural induction:
- Ternary carry on arbitrary finite digit lists, with width-two and width-three codes and a second B-state boundary representation. A finite carry prefix leaves an arbitrary untouched suffix. Nine exact Covers are accepted in [47263560149](https://github.com/FlareZ123/bb6/actions/runs/47263560149). Sources: [A core](../im-results/agent30-raw133-0la-neighbor/TernaryCounterCore.lean), [A proof](../im-results/agent30-raw133-0la-neighbor/F05TernaryProof.lean), [B core](../im-results/agent30-raw133-0la-neighbor/TernaryBCounterCore.lean), [B proof](../im-results/agent30-raw133-0la-neighbor/F05BCounterProof.lean).
- Binary carry with a growing left word of repeated 01 or 011 blocks. The right counter is arbitrary; each positive return increments it and adds a left block. Five exact Covers use [binary growth core](../im-results/agent30-raw133-0la-neighbor/BinaryGrowthCore.lean) and [proof](../im-results/agent30-raw133-0la-neighbor/F05BinaryGrowthProof.lean).
- Ternary carry followed by periodic left-word transfer and restoration. Two further exact Covers use [ternary growth core](../im-results/agent30-raw133-0la-neighbor/TernaryGrowthCore.lean) and [proof](../im-results/agent30-raw133-0la-neighbor/F05TernaryGrowthProof.lean). Together with the five binary Covers these pass [47265042607](https://github.com/FlareZ123/bb6/actions/runs/47265042607).

All are `Cover (WeightedBound B)` for arbitrary B, proving nonhalting for every compatible completion. The index is zero-based in the frozen F05 [residual roster](../im-results/agent30-raw133-0la-neighbor/ancestor6-recipes/f05/summary.json).

| Index | Literal | Accepted declaration |
|---:|---|---|
| 2 | `1RB0LF1RC---0RD1RA1LE0LD0LA0LA0RA0LF` | `BB6.Agent10F05B.p02_cover` |
| 3 | `1RB0LF1RC---0RD1RB1LE0LD0LA0LA0RA0LF` | `BB6.Agent10F05B.p03_cover` |
| 4 | `1RB0LF1RC---0RD0RE1LE0LD0LA0LF0RA0LF` | `BB6.Agent10F05B.p04_cover` |
| 5 | `1RB0LF1RC---0RD1RA1LE0LD0LA0LF0RA0LF` | `BB6.Agent10F05B.p05_cover` |
| 6 | `1RB0LF1RC---0RD1RB1LE0LD0LA0LF0RA0LF` | `BB6.Agent10F05B.p06_cover` |
| 7 | `1RB0LF1RC---0RD1RA1LE0LD0LA1LC0RA0LF` | `BB6.Agent10F05B.p07_cover` |
| 8 | `1RB0LF1RC0LD0RD0RE1LE1LA0LA---0RA0LF` | `BB6.Agent10F05B.p08_cover` |
| 9 | `1RB0LF1RC---0RD1RB1LE0LD0LA0LF0RB0LF` | `BB6.Agent10F05B.p09_cover` |
| 10 | `1RB0LF1RC0LD0RD0RE1LE1LA0LA---0RB0LF` | `BB6.Agent10F05B.p10_cover` |
| 11 | `1RB0LF1RC---0RD0LE1LE0LB0LA0RA0RD0LF` | `BB6.Agent10F05TG.p11_cover` |
| 12 | `1RB0LF1RC0RA0RD---1LE0LB0LA---1LA0LF` | `BB6.Agent10F05TG.p12_cover` |
| 13 | `1RB0LF1RC0RA0RD0RE1LE0LF0LA---1LA0LF` | `BB6.Agent10F05TG.p13_cover` |
| 16 | `1RB0LF1RC0RA0RD---1LE1RD0LA0LE1LA0LF` | `BB6.Agent10F05TG.p16_cover` |
| 17 | `1RB0LF1RC0RA0RD1RA1LE1RE0LA---1LA0LF` | `BB6.Agent10F05TG.p17_cover` |
| 19 | `1RB0LF1RC---0RD0RA1LE0LB0LA0LA1LE0LF` | `BB6.Agent10F05TG.p19_cover` |
| 20 | `1RB0LF1RC---0RD0RA1LE0LB0LA0LF1LE0LF` | `BB6.Agent10F05TG.p20_cover` |

The exact receiving-cut implementation at 596c0d8b2ca672ae7d62a84d4ae170a310f98368 imports all sixteen proofs, and conditionally requires only the following seven literals. The full receiving audit [47265505354](https://github.com/FlareZ123/bb6/actions/runs/47265505354) is pending; **no additional parent-level reduction is claimed here**.

- 0: `1RB0LF1RC---0RD0RB1LE0RE0LA0RE0LC0LF`
- 1: `1RB0LF1RC---0RD0RB1LE0RE0LA1LC0LC0LF`
- 14: `1RB0LF1RC0RA0RD0RF1LE0RE0LA---1LA0LF`
- 15: `1RB0LF1RC0RA0RD1RA1LE0RE0LA---1LA0LF`
- 18: `1RB0LF1RC0RA0RD1RB1LE1LB0LA---1LD0LF`
- 21: `1RB0LF1RC---0RD0RA1LE0LB0LA0RC1LE0LF`
- 22: `1RB0LF1RC---0RD0RB1LE0RA0LA0RC1LE0LF`

Source-level acceptance, not simulation, establishes the leaf results. The seven-table conditional parent requires its own successful receiving proof; the remaining seven machines are not classified by this report.

## Additional mixed-block theorem (accepted)

Index 21, `1RB0LF1RC---0RD0RA1LE0LB0LA0RC1LE0LF`, also has an unconditional Cover for every B. The [source](../im-results/agent30-raw133-0la-neighbor/F05MixedCounterProof.lean) (cea831a8fb0f1388b9c375c3eb81c5f22eaa4fc3) is accepted in [47266147199](https://github.com/FlareZ123/bb6/actions/runs/47266147199). Its section permits an arbitrary list of 001/011 blocks on the left and arbitrary binary word after a two-zero separator on the right. Right carry uses the previously established sweep. Left restoration transfers leading 001 blocks out, rewrites the first 011 to 001, and restores the transferred blocks as 011; the blank boundary grows the word by one. The two independent lists need not be numerically correlated. This yields positive return for every member of the section and therefore nonhalting on every compatible completion. The accepted F05 count is now 17/23; unsolved indices are 0,1,14,15,18,22.

The first conditional receiving audit 47265505354 failed on a generated list-membership tactic and a runner interruption (03/04); 16 exact child Covers and all but one FAR bank passed. Corrected source 5644289374eeba0f83d86c4cf526e21bfe538a6a uses `List.mem_nil_iff, or_false` and consumes the mixed-counter theorem. Targeted repair [47266632371](https://github.com/FlareZ123/bb6/actions/runs/47266632371) reuses the 16 accepted children and all completed FAR banks, checking only interrupted shard 03/04 and eight failed child roots before the six-table conditional parent. The parent is not yet accepted.
