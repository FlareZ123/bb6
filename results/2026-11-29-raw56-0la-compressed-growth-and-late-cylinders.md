# Eight difficult Raw56 E0=0LA cylinders: exact late-query compression and affine growth

## Six long exact first-hole computations

The partial tables are `1RB0RD_1RC---_0RD0RF_1LD1LE_0LA0LE_<F0>0RA`, with the only hole B1.

| Frozen index | F0 | First B1 query (executed transitions) | Macro commands |
|---:|---|---:|---:|
| 592 | 0LD | 1171436 | 35 |
| 593 | 0LE | 278813018 | 63 |
| 594 | 0LF | 8217051053 | 71 |
| 595 | 0RC | 1968669 | 53 |
| 597 | 0RE | 374778864 | 66 |
| 603 | 1RC | 6049216 | 37 |

The exact counts refer to the prefix before executing the unspecified instruction. They are not universal halting times. In particular 594 exceeds the initial direct simulation horizon of one billion steps.

In the original projected zipper semantics, with the left stack containing the scanned cell, define T(n)=1^n. Uniformly over all six variants, for any n and untouched right tail R,

`E([], T(3n) ++ [0] ++ R) -> E([], [0] ++ T(5n) ++ R)`

in exactly 6n(n+1) raw transitions. The one-triple removal for a remaining run of n+1 triples takes 12(n+1) transitions; summation by induction yields the quadratic identity. The finite scan and reverse sweep are framed in arbitrary untouched tails, and there is a separate exact implicit-blank-end theorem. This enables arithmetic cost accounting without expanding the tape or trusting a native simulator.

The compressed checker represents each stack as a list of repeated nonempty words, decodes them into the original zipper lists, and proves the soundness of each command and concatenation. Every successful trace checks the accumulated exact cost and final slot. The original last-hole weighted certificate then supplies a `Cover (WeightedBound 9000000000)` for each partial table; this handles every compatible completion, including all possibilities for the last instruction. The query theorem and Cover are distinct claims.

## Two universal nonhalting results

Frozen indices 828 and 860 have tables

- `1RB0RF_1RC---_0RD1RA_1LD1LE_0LA0LE_1LC0RC`;
- `1RB0RF_1RC---_0RD1RA_1LD1LE_0LA0LE_1LE0RC`.

In both, the blank run reaches the configuration with state E, empty left stack and right word

`0^4 1^3 0^6 1^(72+42k) 0^5 1^18 0^2 1^6`

at k=0, respectively after 5247 and 4529 transitions. One epoch maps k to k+1 in respectively 3524+812k and 3174+784k transitions. The derivation separates 17 pieces: nine exact finite turns and eight arbitrary-tail sweeps, where the symbolically repeated 42-cell block is moved between stacks and transformed into periodic words 010, 100 or 001 and back into unary ones. The repeated block is never touched by the finite turns. Each finite turn and one-block transition is a definitional computation in the original semantics; the sweep lemma lifts it to any repetition count. The final word equality follows from the unary length equation 66+42k+48=36+42(k+1)+36.

The positive-cost epochs establish NeverHalts for every compatible completion of both tables (including an arbitrary B1 instruction).

## Reproduction and scope

Lean 4.36.0-rc2 local checks against source closure of run 46203664861, artifact 15286019949. The two growth theorems and the six Cover theorems depend only on propext, Classical.choice and Quot.sound; query and replay soundness theorems use only propext and Quot.sound. No sorryAx or native_decide.

Sources under [Raw56 LE](../im-results/agent1-raw56/le/):
- `Raw56LE0LAMacro.lean` commit e0265563ac864e97f90ac0b8cf5bcad3e0ce3e46, blob 01ebfbf62e35aef0f58107549be38ad1b3a5cd86.
- `Raw56LE0LAReplay.lean` commit 7e282e0b6e3a11a8a203d381e063f706036790c1, blob 69bea6f0e10dff43fa6887e4f15c3c3ff15f0561.
- `Raw56LE0LALate.lean` commit 041a59074ba1cacd9d397e09c0eae365827eb081, blob dc42a69c48875c5ee576fc72ac4e62d4c07700ee. Theorems `BB6.Agent4Raw56.LE0LALate.M<index>.query` and `.cover`.
- `prepare_le0la_growth.py` commit 55ac69adfc39fc9b15ce01d9ea42bb33edc454c3, blob c9f6f1d3174f3132f456883ea773798b7b8fec66. Given the frozen global LE open list, emits `Raw56LE0LAGrowth.lean` with `BB6.Agent4Raw56.LE0LAGrowth.M828.never` and `M860.never`. Its output matches the locally checked proof up to one leading whitespace.
- `prepare_le0la.py` (commit b7f25b8f9ecfd71399b323394cefc0e274ce8c27) reconstructs all 1800 residuals of the 0LA parent, leaving precisely six late tables in the canonical partial frontier and consuming them using these exact weighted Covers and sameTable_sound/quotientSafe. Generator reproduced locally (1532 FAR, 243 nonhalting, 19 ordinary late, six compressed late). Full parent source check separately dispatched; this document does not claim parent acceptance until its CI gate passes.

These results remove all eight hard cylinders from the mathematical obstruction list. They do not prove an exact BB(6) value or independently reduce the accepted global Canonical38 roster.
