# A1-hole residual: exact two-stack run-token reduction

Target `1RB---_1RC1RE_0RD1LD_0LD1LE_1RF0LE_0RC0RA`, one of the last two D116 manual-bank keys. This is a new paper-level reduction, **not yet a nonhalting certificate or a Cover**.

## Representation and complete local rules

The physical A section has current cell and next cell to the left zero, followed by a finite sequence of positive one-runs separated by single zeros. The E section has a left sequence of the same runs, with no initial two zeros. Trailing zero cells are implicit. Encode the left run lengths nearest-first as a list, and write its reverse to the left of the section marker. In A, the right stack encodes a word of form `0^(b-1)1 0^c1 ...`, with first token b>=1 and subsequent gap tokens one greater than the number of zeros (i.e. tokens are distances between adjacent ones, including 0 for the exceptional encoded adjacent head crossing; equivalently after the first token, each subsequent token is the number of zeros plus one). More precisely, if the right word is `0^g0 1 0^g1 1 ...`, set every token to gi+1. For the E section, the right word is `10` followed by the same encoded word. The rules below use a **shifted gap convention**: first token equals leading zeros+1, subsequent token equals zeros between ones (not plus one). Thus zero tokens can occur internally, and at E the first token may also be zero. In A a zero first token is a failed guard. Interpret the E suffix convention directly using the primitive prefix derivations below; the precise E representation is further checked in the source bridge.

Write #/$ for left/right ends; x denotes a positive left token, y a positive right token or $, and b>=4. The following rewrite system is obtained by simulating each finite primitive window with opaque tails, and sweeping a run of ones/zeros:
```
A 3 y     -> 3 A y
A 1 1 y   -> 3 A y
A 1 3 y   -> 3 1 A y
x A 1 2   -> (x+1) 1 A 1
x A 1 b   -> (x+1) 1 A (b-1)
x A 1 $   -> (x+1) 1 A $
A 2       -> E 1 0
A b       -> E 1 (b-2)
A $       -> E 1 $
A 1 0 z   -> E (z+3)    (z>=0)
A 1 0 $   -> E $
x E       -> E x        (x!=2)
x 2 E     -> (x+1) 1 A
# 2 E     -> # 1 1 A
# E       -> # 1 A
```
In the three rules with x A 1, use # 1 1 in place of (x+1) 1 when x is #. The only A-to-A failure guards are A 3 0, A 1 1 0, A 1 3 0: a primitive return scans a one in A, i.e. the unassigned row. Blank initial word is # A $.

## Primitive prefix calculation

At A with left `00 L`, the eight disjoint right-prefix windows are:
- 001 (6 moves) and 101 (4 moves): A with new left `b01110 L` and remaining right tail, where b is the next bit.
- 10001 (8 moves): A with left `b0101110 L` and remaining right tail.
- 1001 (15 moves): A with left `00101 L` and right `1 T`.
- 10000 (17 moves): A with left `00101 L` and right `00 T`.
- 000 (12 moves): E with left L and right `10100 T`.
- 01 (10 moves): E with left L and right `1011 T`.
- 11 (12 moves): E with left L and right `1000 T`.

At E the leading left run is swept; run length 2 is the exceptional return to A, while other positive lengths transfer a token to the right. Empty left returns to A and creates a single one-run. Each rule corresponds to positive primitive time. A precise arbitrary-tail Lean bridge and a closed invariant are the remaining goals.

## Evidence boundary

An independent primitive simulator was run for 100,000 moves from blank; the exact macro evaluator (on run lengths and raw zero-gap counts) matched **all 4,778 consecutive A-return pairs**. No unassigned row occurred in that finite run. A separate 200,000-token-step replay found no bad pattern. Neither observation establishes all-time safety. Finite prefix, factor, and capped local-window overapproximations admit spurious bad configurations; a global regular or pushdown invariant is needed.

This reduction is intended to eliminate the primitive sweep cost from the invariant search, not to change the D116 bank count. The other residual remains independent.
