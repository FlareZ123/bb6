# Raw54 E1=0LA / E0=1RA: counter-shaped one-hole leaves

**Status: experimental structural discovery, not a proof.** This belongs in `im-results/`, not `results/`, until the universal macro recurrence is proved against the original transition semantics.

## Exact residual tables

The two remaining one-hole tables in the E1=0LA, E0=1RA branch are:

- A: `1RB0LA_1RC0RE_0RD0RF_1LD0LE_1RA0LA_---1RA`
- B: `1RB0LA_1RC0RE_0RD1RF_1LD0LE_1RA0LA_---0LB`

Only F0 is undefined. In the repository's `FAR.fromCodes` convention the arrays are:

- A: `[7,0,11,17,13,21,14,16,3,0,24,3]`
- B: `[7,0,11,17,13,23,14,16,3,0,24,4]`

The companion Python verifier parses the exact transition strings using the repository's `MOVES` order. The FAR code arrays above use the distinct `4*nextState + 2*write + direction` convention; B1=0RE is code 17.

## 100-million-step evidence

A direct C++ simulator was run from the blank tape for 100,000,000 primitive transitions on each exact table:

| Table | F1 visits | F0 reads | Final state | Final head offset |
|---|---:|---:|---|---:|
| A | 7,130,677 | 0 | A | -2,000 |
| B | 6,239,168 | 0 | A | -7,392 |

This is computational evidence only. It does not establish that F0 is never read.

## A/empty-left gap family

At state A with empty left stack, encode the right tape, including the current blank cell, as a list of gaps. A gap `g` means `0^g 11`; `gapWord(gs)` concatenates these blocks.

The observed family is:

```
P(n) = [3,3] ++ replicate(n,2) ++ [0] ++ E(n)
I(n) = [7]   ++ replicate(n,2) ++ addFirst(4,E(n+1))
Q(n) = [3,3] ++ replicate(n,2) ++ addFirst(4,E(n+1))
J(n) = [7]   ++ replicate(n+1,2) ++ [0] ++ E(n+1)
```

where `addFirst(d, []) = []` and `addFirst(d, x::xs) = (x+d)::xs`; `decFirst` subtracts one from the first entry and leaves the empty list unchanged.

The candidate counter encoding is:

```
E(0)       = []
E(4q)      = addFirst(6, E(q))                 (q > 0)
E(4q + 1)  = 1 :: addFirst(3, E(q))
E(4q + 2)  = 3 :: 0 :: decFirst(E(q))
E(4q + 3)  = 1 :: 0 :: 0 :: decFirst(E(q))
```

The special case `E(0)=[]` makes the residue formulas valid at q=0. The first 30 observed P/Q pairs from blank-run sections agree with this encoding.

## Shared carry boundary

The P-to-I macro factors through a common configuration D(n):

- control state D;
- in the Lean zipper convention, left stack `0 ++ 1^5 ++ 0 ++ (1110)^n ++ 1111`;
- right stack `1 ++ gapWord(E(n))`.

In the Python raw-step convention, where the left string includes the current cell, D(n) is:

```
(state D,
  1 ++ 0 ++ 11111 ++ 0 ++ (1110)^n ++ 1111,
  gapWord(E(n)))
```

The observed exact phase decomposition is:

| Macro | Table A | Table B |
|---|---:|---:|
| blank -> P(0) | 41 | 41 |
| P(0) -> I(0) (base case) | 43 | 45 |
| P(n) -> D(n), n >= 1 | 4n+17 | 6n+19 |
| D(n) -> C(n), n >= 1 | 26+RA(n) | 26+RB(n) |
| C(n) -> I(n), n >= 1 | 10n | 10n |
| I(n) -> Q(n) | 7 | 7 |
| Q(n) -> J(n) | 14n+41 | 16n+43 |
| J(n) -> P(n+1) | 7 | 7 |

Thus the total P-to-P growth costs are:

- A: `28n + 98 + RA(n)`
- B: `32n + 102 + RB(n)`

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

The carry term recursively counts the exceptional base-4 residue-3 cases. The two tables share the D(n) configuration and the D-to-I linear term; their differences are isolated in the P-to-D sweep and the carry constants.

The C(n) boundary has control state B, left stack
`1^4 ++ (0111)^(n-1) ++ 1`, and right stack
`0 ++ gapWord(4 :: addFirst(4,E(n+1)))` in the Lean zipper convention.
In the Python raw-step convention the current 0 is included at the start of
the left string, giving
`0 1111 (0111)^(n-1) 1`, with right tail
`gapWord(4 :: addFirst(4,E(n+1)))`.

This isolates the genuinely recursive carry work in D(n)->C(n); C(n)->I(n)
is a fixed 10-step-per-block unwind. The D-to-C costs are 40,26,46 for A and
42,26,48 for B at n=1,2,3 respectively; the corresponding C-to-I costs are
10,20,30 for both tables.

The Python verifier checks the seed and all six phases for n<50 against the bit-level simulator. The recursive formulas remain conjectural as universal identities.

## Proof target

Formalize the gap family in `Raw54ZeroLAOneRA.lean`, using the same `FARCheck`, `WeightedTNF`, and `RootShift` foundations as `Raw54ZeroLAZeroRAC1.lean`.

The intended proof is:

1. prove the 41-step blank seed;
2. prove P-to-D, D-to-I, I-to-Q, Q-to-J, and J-to-next-P `runO` macros for each table;
3. prove the D-to-I counter routine by induction on the base-4 code E(n), with the four residue classes and the recursive carry case;
4. prove the two linear sweeps by induction over the repeated `0011` blocks;
5. compose with `joinO` and transfer through `run_sound` to every completion compatible with the one-hole table.

The D-to-I routine is the central unresolved proof obligation. The Q-to-J and P-to-D phases are linear sweeps and should be attacked with arbitrary-tail sweep lemmas rather than repeated finite checks.

The simple periodic/block-push searches and the existing exact-side-cycle scanner did not close either table. Do not repeat those searches unchanged.

## Reproduction

- `verify_oneRA_counter.py`: checks E(n), P/D/C/I/Q/J configurations, the seed, and all six phases for n<50.
- `raw54_oneRA_100m.cpp`: reproduces the two 100-million-step blank runs and F1 visit counts.
- Local Lean archive reconstruction from the two uploaded ZIP segments produced a member-size mismatch (50,244,742 bytes short). Do not repeatedly retry that damaged local archive; use repository CI for Lean verification.
