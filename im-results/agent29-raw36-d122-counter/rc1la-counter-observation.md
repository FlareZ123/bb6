# RC1LA one-hole counter observation

**Status: experimental; not a nonhalting proof.** This is an intermediate result, not suitable for `results/`.

## Exact table

`1RB1LD_1RC0RB_0RD---_0LD1RE_1LA0RF_1RC1LA`

The missing transition is C-on-1. The deterministic blank-tape replay below has not read that hole in the first 50,000,000 steps.

## Reproducible bounded replay

Run:

```sh
node im-results/agent29-raw36-d122-counter/replay_rc1la.cjs 50000000 --cycle
```

The 50-million-step run observed:

- no halt;
- 1,785,726 canonical A checkpoints;
- 1,785,726 distinct complete tape configurations among those checkpoints (no checkpoint repeat);
- maximum absolute head coordinate 83;
- 35 one-cells at the end.

A checkpoint is exactly state A, head position 1, scanned cell 0, cell 0 equal to 1, and cell 2 equal to 1. Its `R` word is the tape from position 3 through the rightmost one-cell. The script stores the full sorted set of one-cell positions for cycle detection; the comparison is exact, not a hash.

This is finite computational evidence only. It does not rule out a later halt or establish an infinite run.

## First 40 canonical words

The checkpoint index behaves like a base-four counter index in this initial segment. The observed words are:

| (n) | base 4 | steps | (R_n) |
|---:|:---:|---:|:---|
| 0 | 0 | 11 | `ε` |
| 1 | 1 | 27 | `11` |
| 2 | 2 | 47 | `0011` |
| 3 | 3 | 75 | `111111` |
| 4 | 10 | 103 | `00000011` |
| 5 | 11 | 119 | `11000011` |
| 6 | 12 | 139 | `00110011` |
| 7 | 13 | 179 | `1111111111` |
| 8 | 20 | 215 | `000000000011` |
| 9 | 21 | 231 | `110000000011` |
| 10 | 22 | 251 | `001100000011` |
| 11 | 23 | 279 | `111111000011` |
| 12 | 30 | 307 | `000000110011` |
| 13 | 31 | 323 | `110000110011` |
| 14 | 32 | 343 | `001100110011` |
| 15 | 33 | 395 | `11111111111111` |
| 16 | 100 | 439 | `0000000000000011` |
| 17 | 101 | 455 | `1100000000000011` |
| 18 | 102 | 475 | `0011000000000011` |
| 19 | 103 | 503 | `1111110000000011` |
| 20 | 110 | 531 | `0000001100000011` |
| 21 | 111 | 547 | `1100001100000011` |
| 22 | 112 | 567 | `0011001100000011` |
| 23 | 113 | 607 | `1111111111000011` |
| 24 | 120 | 643 | `0000000000110011` |
| 25 | 121 | 659 | `1100000000110011` |
| 26 | 122 | 679 | `0011000000110011` |
| 27 | 123 | 707 | `1111110000110011` |
| 28 | 130 | 735 | `0000001100110011` |
| 29 | 131 | 751 | `1100001100110011` |
| 30 | 132 | 771 | `0011001100110011` |
| 31 | 133 | 835 | `111111111111111111` |
| 32 | 200 | 887 | `00000000000000000011` |
| 33 | 201 | 903 | `11000000000000000011` |
| 34 | 202 | 923 | `00110000000000000011` |
| 35 | 203 | 951 | `11111100000000000011` |
| 36 | 210 | 979 | `00000011000000000011` |
| 37 | 211 | 995 | `11000011000000000011` |
| 38 | 212 | 1015 | `00110011000000000011` |
| 39 | 213 | 1055 | `11111111110000000011` |

## Structural clue and warning

The two-digit words exhibit a context-sensitive base-four code. For a low digit (d) followed by a high digit (e):

- if (e\in\{1,3\}), the low block is `000000`, `110000`, `001100`, or `11111111` for (d=0,1,2,3);
- if (e=2), it is `00000000`, `11000000`, `00110000`, or `11111100`;
- the terminal code is `11` for top digit 1, `0011` for top digit 2, and usually `110011` for top digit 3 (with the `33` case using `111111`).

In particular, the digit-3 block changes width/shape with the following block. A naive extension of this two-digit rule to longer words fails: the higher-order encoding carries additional context. Do not treat the table above as a general encoding theorem.

## Best next mathematical step

Infer the minimal finite-state transducer (or equivalent recursive configuration grammar) mapping base-four digit strings to (R_n). Then prove a single increment macro-step for every transducer state in Lean. The observed checkpoints suggest an unbounded counter, but the context carried across three or more digits is the unresolved proof obligation.
