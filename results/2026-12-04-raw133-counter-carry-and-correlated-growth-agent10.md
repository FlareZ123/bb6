# Raw133: correlated periodic nonhalting and counter-growth Covers

**Source accepted, 4 December 2026.** These are local classification theorems under the project's weighted convention, not a proof of BB(6).

## F1=0LC five-hole cylinder

The E1-hole table `1RB0LF1RC0RB0RD1LD1LE1LA0LA---1RF0LC` admits a finite correlated regular-language invariant for an A-state Poincaré section. Its 91-state DFA is checked against a complete 69-leaf binary-prefix execution tree (depth 17, 335 generated rewrite rules including unsafe leaves). Each safe finite execution window transports over arbitrary untouched tails. The periodic-tail checker covers near, long and cross-boundary cases; unsafe leaves must be excluded by the DFA. The exceptional alternating-tail bounce is proved by induction over every tail exponent, including zero, rather than approximated by a finite simulation. Entry is checked after 739 steps. Positive return times imply unbounded nonhalting for every compatible completion.

The exact theorem `BB6.Agent10F02Correlated.cover` is kernel accepted with only standard axioms in [47261153277](https://github.com/FlareZ123/bb6/actions/runs/47261153277). Sources: [window transport](../im-results/agent30-raw133-0la-neighbor/CorrelatedMacroTransport.lean), [periodic closure](../im-results/agent30-raw133-0la-neighbor/CorrelatedPeriodicCore.lean), [finite data](../im-results/agent30-raw133-0la-neighbor/F02CorrelatedData.lean), [nonhalting proof](../im-results/agent30-raw133-0la-neighbor/F02CorrelatedProof.lean). The companion B1-hole table was accepted in [47230978354](https://github.com/FlareZ123/bb6/actions/runs/47230978354).

Both leaves are consumed by the exact 24-child receiving theorem `BB6.Agent10Raw133F02.cover : Cover (WeightedBound 1000000) parent` in [47261180749](https://github.com/FlareZ123/bb6/actions/runs/47261180749). The parent is `1RB0LF1RC---0RD---1LE---0LA------0LC`. The updated [six-hole V4 receiving cut](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133Join6V4.lean) is accepted in [47263188839](https://github.com/FlareZ123/bb6/actions/runs/47263188839), commit b318cbea1a36d389b6a2d0c7ddf6409259f36220. The checked residual count is 17 and residual labelled mass is 166015625, down from 18 and 175781250 in V3. The reduction of 9765625 is local, not a global Canonical37 decrement.

## F1=0LF: 23 exact counter and correlated-language Covers

Three parametric families replace long simulations by finite local transition lemmas plus structural induction:
- Ternary carry on arbitrary finite digit lists, with width-two and width-three codes and a second B-state boundary representation. A finite carry prefix leaves an arbitrary untouched suffix. Nine exact Covers are accepted in [47263560149](https://github.com/FlareZ123/bb6/actions/runs/47263560149). Sources: [A core](../im-results/agent30-raw133-0la-neighbor/TernaryCounterCore.lean), [A proof](../im-results/agent30-raw133-0la-neighbor/F05TernaryProof.lean), [B core](../im-results/agent30-raw133-0la-neighbor/TernaryBCounterCore.lean), [B proof](../im-results/agent30-raw133-0la-neighbor/F05BCounterProof.lean).
- Binary carry with a growing left word of repeated 01 or 011 blocks. The right counter is arbitrary; each positive return increments it and adds a left block. Five exact Covers use [binary growth core](../im-results/agent30-raw133-0la-neighbor/BinaryGrowthCore.lean) and [proof](../im-results/agent30-raw133-0la-neighbor/F05BinaryGrowthProof.lean).
- Ternary carry followed by periodic left-word transfer and restoration. Two further exact Covers use [ternary growth core](../im-results/agent30-raw133-0la-neighbor/TernaryGrowthCore.lean) and [proof](../im-results/agent30-raw133-0la-neighbor/F05TernaryGrowthProof.lean). Together with the five binary Covers these pass [47265042607](https://github.com/FlareZ123/bb6/actions/runs/47265042607).

All are `Cover (WeightedBound B)` for arbitrary B, proving nonhalting for every compatible completion. The index is zero-based in the frozen F05 [residual roster](../im-results/agent30-raw133-0la-neighbor/ancestor6-recipes/f05/summary.json).

| Index | Literal | Accepted declaration |
|---:|---|---|
| 0 | `1RB0LF1RC---0RD0RB1LE0RE0LA0RE0LC0LF` | `BB6.Agent10F05SharedRegular.p0_cover` |
| 1 | `1RB0LF1RC---0RD0RB1LE0RE0LA1LC0LC0LF` | `BB6.Agent10F05SharedRegular.p1_cover` |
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
| 14 | `1RB0LF1RC0RA0RD0RF1LE0RE0LA---1LA0LF` | `BB6.Agent10F05NineBit.p14_cover` |
| 15 | `1RB0LF1RC0RA0RD1RA1LE0RE0LA---1LA0LF` | `BB6.Agent10F05NonzeroCarry.p15_cover` |
| 16 | `1RB0LF1RC0RA0RD---1LE1RD0LA0LE1LA0LF` | `BB6.Agent10F05TG.p16_cover` |
| 17 | `1RB0LF1RC0RA0RD1RA1LE1RE0LA---1LA0LF` | `BB6.Agent10F05TG.p17_cover` |
| 18 | `1RB0LF1RC0RA0RD1RB1LE1LB0LA---1LD0LF` | `BB6.Agent10F05IndependentCounters.p18_cover` |
| 19 | `1RB0LF1RC---0RD0RA1LE0LB0LA0LA1LE0LF` | `BB6.Agent10F05TG.p19_cover` |
| 20 | `1RB0LF1RC---0RD0RA1LE0LB0LA0LF1LE0LF` | `BB6.Agent10F05TG.p20_cover` |
| 21 | `1RB0LF1RC---0RD0RA1LE0LB0LA0RC1LE0LF` | `BB6.Agent10F05Mixed.p21_cover` |
| 22 | `1RB0LF1RC---0RD0RB1LE0RA0LA0RC1LE0LF` | `BB6.Agent10F05CoupledBudget.p22_cover` |

### Further parametric and regular-language proofs

- Index 21: the [mixed-block proof](../im-results/agent30-raw133-0la-neighbor/F05MixedCounterProof.lean) treats an arbitrary list of 001/011 blocks on the left and arbitrary binary word after a two-zero separator on the right. Right carry is independent; left restoration transfers leading blocks, rewrites the first 011, then restores the transferred blocks. Blank boundary grows the word. [Kernel audit 47266147199](https://github.com/FlareZ123/bb6/actions/runs/47266147199).
- Index 15: the [nonzero ternary carry](../im-results/agent30-raw133-0la-neighbor/F05NonzeroCarryProof.lean) uses digits 000,001,010, where 0 stops and both nonzero digits recurse, cycling 1 to 2 and 2 to 0. [47268776212](https://github.com/FlareZ123/bb6/actions/runs/47268776212).
- Index 14: a [six-return ternary counter](../im-results/agent30-raw133-0la-neighbor/F05NineBitCounterProof.lean) uses nine-bit digit words, phase-dependent rewrites and four end phases. [47270220332](https://github.com/FlareZ123/bb6/actions/runs/47270220332).
- Index 18: [independent counters](../im-results/agent30-raw133-0la-neighbor/F05IndependentCountersProof.lean) use binary 000/001 on the right and mixed 01/11 pairs on the left. Both arbitrary words, including the end cases, have positive returns. [47269986074](https://github.com/FlareZ123/bb6/actions/runs/47269986074).
- Index 22: the [coupled arithmetic budget](../im-results/agent30-raw133-0la-neighbor/F05CoupledBudgetProof.lean) uses a left n-bit binary value b and right word U^u V^v Z^z, with U=0010, V=0011, Z=0001 and v in {0,1}. At the A0 section the invariant is n>0, 2z+v <= b and u+b <= 2^n-2+z. Decrement and right-word growth preserve both inequalities; b=0 forces z=v=0. The wrap increases n by one, sets b'=2^(n+1)-3, z'=u, u'=0, and preserves the inequalities. Entry is checked at step 52. This proves positive recurrence over unbounded tape lengths. [47272119805](https://github.com/FlareZ123/bb6/actions/runs/47272119805).
- Indices 0 and 1: the [shared regular-language certificate](../im-results/agent30-raw133-0la-neighbor/F05SharedRegularProof.lean) checks a single 360-state DFA on the joint marked tape, allowing arbitrary exterior blank padding. The complete prefix tree has 78 leaves, 29 safe and 49 excluded by the language. There are 83 nontrivial suffix-inclusion pairs. The exact execution counts differ between the machines; the induced rewrites agree. The [generic closure theorem](../im-results/agent30-raw133-0la-neighbor/CorrelatedBlankCore.lean) proves that each accepted configuration returns to the language in positive time, with arbitrary unchanged tails. Packed base-512 transition columns permit efficient exact kernel evaluation. The DFA was discovered by widening a k=24 factor language; that discovery is untrusted, and the proof checks the final finite certificate. [47274281406](https://github.com/FlareZ123/bb6/actions/runs/47274281406).

All 23 literal residual Covers are now accepted. The [conditional five-hole receiving audit 47273841184](https://github.com/FlareZ123/bb6/actions/runs/47273841184) accepted every exact child and the six-table conditional parent, reusing already checked banks. Its one interrupted large bank was decomposed into independent state-symbol row certificates using [FARReuseRows](../im-results/agent30-raw133-0la-neighbor/FARReuseRows.lean) and [split_far_bank.py](../im-results/agent30-raw133-0la-neighbor/split_far_bank.py). The six conditional obligations are precisely the now-proved indices 0,1,14,15,18,22. No residual classification relies on a simulation timeout. The unconditional parent composition and its six-hole V5 receiver both passed [47274574586](https://github.com/FlareZ123/bb6/actions/runs/47274574586). The exact theorem `BB6.Agent10Raw133F05.cover : Cover (WeightedBound 1000000) parent` in [Agent10Raw133F05Closed.lean](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133F05Closed.lean) covers `1RB0LF1RC---0RD---1LE---0LA------0LF`. The [V5 receiving cut](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133Join6V5.lean) checks 16 residual ordinary children and labelled mass 156250000, a local reduction of 9765625 relative to V4. The global Canonical37 count is unchanged.

## F1=1LB: second five-hole receiving closure

The F13 exact 24-child parent `BB6.Agent10Raw133F13.cover : Cover (WeightedBound 1000000) parent` covers `1RB0LF1RC---0RD---1LE---0LA------1LB`. The previously interrupted bank 21/02 was divided into twelve independent row certificates; [47274646892](https://github.com/FlareZ123/bb6/actions/runs/47274646892) accepted the repaired child and unconditional parent, consuming all other previously accepted children. [V6](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133Join6V6.lean) is accepted by [47275731932](https://github.com/FlareZ123/bb6/actions/runs/47275731932); it has exactly 15 residual branches and labelled mass 146484375. Combined V4→V6 removes 19531250 labelled completions (two exact five-hole cylinders). The global Canonical37 count remains unchanged.

## F1=0RF: two additional exact ternary carry Covers

The two remaining hard F11 literal candidates from the targeted abstraction search are `1RB0LF1RC---0RD0RB1LE0LD0LA0LF0LA0RF` and `1RB0LF1RC0LD0RD0RB1LE1LA0LA---0LA0RF`. [F11TernaryCarryProof.lean](../im-results/agent30-raw133-0la-neighbor/F11TernaryCarryProof.lean) encodes arbitrary little-endian ternary digits as 00,01,10 to the right of a zero separator. B scans over each 10 carry, pushing a two-bit work pair; F/A return clears each pair into 00. A finite exit on 00 or 01 increments the digit. Both machines share the same macro equations except the 01 stopping case takes five or seven steps. The induction includes blank padding and entry from the all-blank tape, proving `BB6.Agent10F11Ternary.p0_cover` and `p1_cover` for arbitrary B. Both accepted in [47276292030](https://github.com/FlareZ123/bb6/actions/runs/47276292030). The F11 full parent is not yet accepted: 39 additional finite candidate certificates and the exact receiving tree are submitted in [47276463215](https://github.com/FlareZ123/bb6/actions/runs/47276463215).
