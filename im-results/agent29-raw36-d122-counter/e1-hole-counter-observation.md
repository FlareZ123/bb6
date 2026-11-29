# E1-hole residuals: observed counter-shaped root returns (not a proof)

This note records a reproducible simulation lead for the remaining D122 exact misses. It is deliberately an intermediate result: no nonhalting theorem is claimed here.

## Residual partition

After registering the V56 extension, the 24 exact residual keys are distributed by missing transition as follows:

| Missing slot | Keys |
|---|---:|
| A1 | 4 |
| B1 | 6 |
| C1 | 1 |
| E1 | 6 |
| F0 | 1 |
| F1 | 7 |

One key has both B1 and E1 missing, so the slot counts sum to 25 although there are 24 distinct keys.

The most coherent E1-hole subfamily consists of these four machines:

| Key | Table |
|---|---|
| E1-19 | `1RB0LF_1RC0RB_0RD0RA_0LD1RE_1LA---_1LA1LE` |
| E1-20 | `1RB0LF_1RC0RB_0RD0RA_0LD1RE_1LA---_1LA1LF` |
| E1-21 | `1RB0LF_1RC0RB_0RD0RF_0LD1RE_1LA---_1LA0LF` |
| E1-22 | `1RB0LF_1RC0RB_0RD0RF_0LD1RE_1LF---_1LA0LF` |

All four survive a five-million-step sparse-tape simulation without querying E1. This is computational evidence only.

## Root-return observation for E1-19

Use the usual Z0 convention: `left[0]` is the current cell, followed by cells to its left; `right[0]` is the next cell to the right. From blank tape, after six transitions E1-19 reaches

`state E, left = [0,1,1], right = [0]`.

It subsequently returns to configurations of the same shape (state E, current 0, left prefix [0,1,1], right [0]) at these step counts:

`0, 15, 137, 186, 434, 607, 997, 1156, 1672, 2003, 2661, 2930, 3714, 4203, 5129, 5508, 6560, 7207, 8401, 8890`.

The complete left words at the first twenty such returns were:

| Step | Left word |
|---:|---|
| 0 | `011` |
| 15 | `01101001` |
| 137 | `01101010101010101011` |
| 186 | `0110100101010101010101001` |
| 434 | `0110101010101011010101010101010101001` |
| 607 | `0110100101010100101010101010101010101011` |
| 997 | `011010101010101101010100101010101010101010101011` |
| 1156 | `0110100101010100101010101010110101010101010101010101001` |
| 1672 | `01101010101010110101010010101010101011010101010101010101010101001` |
| 2003 | `0110100101010100101010101010110101010010101010101010101010101010101011` |

The right list remained `[0]` in these sampled root configurations. The word grows on the left, suggesting a counter encoded in the left tail rather than the right-tail encoding used by the existing EFrameCounters proof.

At five million steps, E1-19 and E1-20 both had coarse endpoint data (state B, head 620, 1,895 ones); E1-21 and E1-22 both had (state C, head -1,244, 1,267 ones). Matching coarse data does not establish identical configurations or a shared proof.

## Possible route

`im-results/agent29-raw36/Raw36D122EFrameCounters.lean` is a useful template because its root is also state E with left prefix `[0,1,1]` and a right-side zero delimiter. Its existing macros do **not** directly cover these four tables: the A1, C1, E0, E1, and/or F1 transitions differ. A new left-tail counter grammar and explicit macro lemmas are needed; do not treat the existing theorem as already applicable.

A future investigation should first formalize the root-return relation and identify the exact language of left words, then prove that each macro preserves the language and never queries E1. Until that is done, the five-million-step observations remain experimental.
