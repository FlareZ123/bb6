# Five exact arbitrary-tail pumps in Raw30 / ZeroRE

**Paper proof and independently replayed finite premises; Lean source prepared, not yet accepted.** Five previously unresolved literal rows of the frozen discovery 46865799811 have all-time nonhalting arguments. None of their blank-start runs queries the unassigned slot. No child Cover or global decrement follows until the generated checker compiles and the full exact receiving audit consumes the theorems.

Use nearest-first zipper A(l,r), with the scanned cell in l (implicit zero padding). In the following table s is the return state, X denotes the growing side, P the fixed prefix, W the inserted block, T the original suffix and O the other side. The exact law is (s,P U,O) → (s,P W U,O) for X=L, or (s,O,P U) → (s,O,P W U) for X=R, for every finite list U. The blank-start seed reaches the configuration with U=T after N steps. Period K is positive.

| E0 / row | Partial table | s | X | N | K | inserted cells |
|---|---|---|---|---:|---:|---:|
| 1LF/15 | `1RB1LE1RC1RE0RD0RE1LB---1LF0RB0LA0LD` | B | L | 2095 | 932 | 24 |
| 1LF/127 | `1RB---1RC0LF0RD0RE1LB1RA1LF1RE0LC0LB` | B | R | 521 | 1295 | 23 |
| 1LD/251 | `1RB0RF1RC1RE0RD0RE1LB1RA1LD0LE0RB---` | C | L | 907 | 522 | 26 |
| 1LF/20 | `1RB0LF1RC---0RD0RE1LB0LA1LF1RB0LA0LC` | A | R | 645 | 1001 | 31 |
| 1LD/240 | `1RB---1RC0LE0RD0RE1LB0RF1LD0LE0LF0RA` | F | L | 2008 | 2367 | 29 |

Exact words:

- **1LF/15:** P=`100101010101010010101010101010101001010101010101010`, W=`101001001010101010101010`, T=`01001010100100101`, O=`11111`.
- **1LF/127:** P=`00010001000001010`, W=`00100010001000100010001`, T=`1`, O=`10111`.
- **1LD/251:** P=`01001100100110011101`, W=`11010011001100100110011001`, T=`0011001001100100110010011001001`, O=`10001`.
- **1LF/20:** P=`010010000100100001001001001010101`, W=`0100101001001010010010100101101`, T=`ε`, O=`10111`.
- **1LD/240:** P=`000110011001001000110001100110010001100`, W=`10010010011001100110010001100`, T=`ε`, O=`01100`.

**Proof.** Replay the finite blank seed and replay the K-step kernel with a distinct opaque marker immediately after P; no transition reads that marker and the final zipper has precisely the marker after PW. The opposite side is reproduced exactly, including explicit zero padding. Replacing the marker with any list U therefore gives the same K defined transitions, by induction on the primitive-step trace (the inspected tape cells never depend on U). Induct on j to obtain a fully defined blank-start prefix of N+jK primitive moves ending with growing side P W^j T and fixed opposite side O. All compatible completions follow these prefixes by determinism, hence none can halt. This is an all-time argument, not extrapolation from finite orbit samples.

[Physical-tape checker](ZeroREAdditionalPumps.js) independently reproduces five exact literals, five seeds, five opaque kernels and 25 finite family regressions. [Lean module](Raw30ZeroREAdditionalPumps.lean) gives universal arbitrary-list kernels in 80-step definitional chunks, exact seed joins, and the original SweepPumping `never_of_growth` adapters. The local shell/Python tool boundary returned ClientError, so the checker was executed in the JS analysis runtime; the committed module has not yet been compiled. Reuse the existing manual parallel workflow for a focused compile.

For child composition import the precise namespace `BB6.Agent32Raw30ZeroREAdditionalPumps.<LD251|LD240|LF15|LF20|LF127>.never` against its literal table. Retain all other unresolved rows and the exact exhaustive complement. The five cylinders each have one hole, so their disjoint union contains 125 compatible literal completions in these two children. They are not community holdout decisions and must not be added to the global 37-roster count.

## Sixth exact pump (LD271)

Row 271 in the frozen 1LD JSON, `1RB---1RC0LF0RD0RE1LB1LA1LD0RC0LE0LD`, has seed 2027, state B, fixed left 01001, right P++T with P=1000010011001001001001100000001001, T=0010011001000010010000100110010000001001000010011. The 1593-step segment acts as P++R → P++W++R for every suffix R, W=10010000001001000010011010110100100100110100110001001 (53 cells). Its head excursions are -57 to 27 from the start. The opaque marker is never read, and five concrete repeats were independently replayed. The new original-source theorem is `BB6.Agent32Raw30ZeroREAdditionalPumps.LD271.never`, pending kernel acceptance. Six separate one-hole leaves now account for 150 literal completions; no parent Cover claimed.
