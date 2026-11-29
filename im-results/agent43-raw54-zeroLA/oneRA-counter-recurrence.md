# Raw54 E1=0LA / E0=1RA: counter-shaped one-hole leaves

**Status: experimental structural discovery; not a proof.** Keep this in `im-results/`, not `results/`, until the macro recurrence is proved against the original transition semantics.

## Exact residual tables

The two remaining one-hole tables in the E1=0LA, E0=1RA branch are:

- A: `1RB0LA_1RC0RE_0RD0RF_1LD0LE_1RA0LA_---1RA`
- B: `1RB0LA_1RC0RE_0RD1RF_1LD0LE_1RA0LA_---0LB`

Only F0 is undefined. In the `FAR.fromCodes` convention the arrays are A
`[7,0,11,17,13,21,14,16,3,0,24,3]` and B
`[7,0,11,17,13,23,14,16,3,0,24,4]`. The companion Python verifier parses the same transition strings using the repository's `MOVES` order.

## 100-million-step evidence

A direct, independent C++ simulator was run from the blank tape for 100,000,000 primitive transitions on each exact table:

| Table | F1 visits | F0 reads | Final state | Final head offset |
|---|---:|---:|---|---:|
| A | 7,130,677 | 0 | A | -2,000 |
| B | 6,239,168 | 0 | A | -7,392 |

This is computational evidence only. It does not establish that F0 is never read.

## A/empty-left gap family

At state A with empty left stack, encode the right tape (including the current blank cell) as a list of gaps: a gap (g) means (0^g11). Let `gapWord(gs)` concatenate these blocks.

The observed family is:

```
P(n) = [3,3] ++ replicate(n,2) ++ [0] ++ E(n)
I(n) = [7]   ++ replicate(n,2) ++ addFirst(4,E(n+1))
Q(n) = [3,3] ++ replicate(n,2) ++ addFirst(4,E(n+1))
```

where `addFirst(d, []) = []` and `addFirst(d, x::xs) = (x+d)::xs`; `decFirst` subtracts one from the first entry and leaves the empty list unchanged.

The candidate counter encoding is recursively:

```
E(0)       = []
E(4q)      = addFirst(6, E(q))                 (q > 0)
E(4q + 1)  = 1 :: addFirst(3, E(q))
E(4q + 2)  = 3 :: 0 :: decFirst(E(q))
E(4q + 3)  = 1 :: 0 :: 0 :: decFirst(E(q))
```

The special case `E(0)=[]` makes the residue formulas valid at q=0 as well. The first 30 observed P/Q pairs from blank-run sections agree with this encoding.

## Candidate exact macro recurrence

The observed transitions are:

| Macro | Table A | Table B |
|---|---:|---:|
| blank (	o P(0)) | 41 steps | 41 steps |
| (P(n)	o I(n)) | (14n+43+R_A(n)) | (16n+45+R_B(n)) |
| (I(n)	o Q(n)) | 7 steps | 7 steps |
| (Q(n)	o P(n+1)) | (14n+48) | (16n+50) |

The recursive carry costs are:

```
RA(4q)      = 0
RA(4q + 1)  = 14
RA(4q + 2)  = 0
RA(4q + 3)  = 20 + RA(q)

RB(4q)      = 0
RB(4q + 1)  = 16
RB(4q + 2)  = 0
RB(4q + 3)  = 22 + RB(q)
```

Thus the full P-to-Q costs are (14n+50+R_A(n)) and (16n+52+R_B(n)). The combined P-to-P growth costs are (28n+98+R_A(n)) and (32n+102+R_B(n)), respectively.

The Python verifier checks both exact macro transitions for (0\le n<50), including the intermediate I state, against the bit-level simulator. The recursive formulas are therefore strongly supported by finite computation but are still conjectural as universal identities.

## Proof target

Formalize the gap family in a Lean module importing the same `FARCheck`, `WeightedTNF`, and `RootShift` foundations as `Raw54ZeroLAZeroRAC1.lean`. The intended proof shape is:

1. prove the 41-step blank seed;
2. prove the P-to-I, I-to-Q, and Q-to-next-P `runO` macros for each table;
3. compose them with `joinO`;
4. use the existing `run_sound` / `NeverHalts` transfer to cover every completion compatible with the one-hole table.

The P-to-I macro is the difficult part: its suffix code E(n) behaves like a base-4 counter, and the recursive carry cost records trailing base-4 digits 3. The Q-to-next-P macro appears to be a linear sweep over the repeated `0011` blocks. Prove these symbolically before promoting any theorem to `results/`.

The simple periodic/block-push searches and the existing exact-side-cycle scanner did not close either table. Do not repeat those searches unchanged. The useful next step is a symbolic decomposition of the counter update into arbitrary-tail sweep lemmas, with the four residue classes handled by induction on q.

## Reproduction

- `verify_oneRA_counter.py`: checks E(n), P/I/Q configurations, the seed, and both macro transitions for n<50.
- `raw54_oneRA_100m.cpp`: reproduces the two 100-million-step blank runs and F1 visit counts.
- Local Lean archive reconstruction was attempted from the two uploaded ZIP segments, but the concatenated file is 50,244,742 bytes shorter than the ZIP member's declared size. Do not repeatedly retry that damaged local archive; use repository CI for Lean verification.
