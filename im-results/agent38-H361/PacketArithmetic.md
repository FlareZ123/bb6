# Complete sufficient-capacity packet arithmetic

This extends [RecursiveFrontier.md](RecursiveFrontier.md), without claiming
that the remaining zero-terminal carry is closed. Let (Q(x)=(01)^{x-2}00110),
(x\ge2). Write (v=(a,U,t)), (S=\sum v), (m=|v|-1\ge1),
with all interior exponents at least two. The input state/leading-zero
mode is B=(B,0), C=(C,3), or D=(C,4); the first exponent is at least 3 in
B and 2 in C,D. Output modes are B or C.

For each row, let d be the terminal depletion and f=d/2.
The exact cost is (4fS+18fm+c(x)).
The displayed terminal t-d requires t>=d. For singleton v=(a), use
the same clock with m=0 and the substitutions below.

| Mode | x parity | d | Output mode, vector | c(x) |
|---|---|---:|---|---|
| C | even | 2x | C: (4x,a,U,t-d) | 4x²+28x+5 |
| C | odd | 2x+2 | B: (9,4x-5,a,U,t-d) | 4x²+36x+57 |
| B | even | 2x | B: (9,a+4x-9,U,t-d) | 4x²+10x+29 |
| B | odd | 2x-2 | C: (a+4x-4,U,t-d) | 4x²+2x+3 |
| D | even | 2x | C: (a+4x+1,U,t-d) | 4x²+14x+5 |
| D | odd | 2x+2 | B: (9,a+4x-4,U,t-d) | 4x²+22x+43 |

For singleton C, remove the interior a in the output (t=a); require
a>=d. For singleton B,D, subtract d from the updated a and omit the
separate terminal coordinate, retaining the new leading 9 where present;
require the resulting exponent nonnegative. All clocks refer to primitive
transitions, not compressed calls.

## Derivation

Use the exact one-cell rules of RecursiveFrontier.md. Write R=01. From
C, the first R leads to B with vector (8,a,U,t-4), cost
68+8S+36m. From D, R leads to B with (a+9,U,t-4),
cost 40+8S+36m. From B, R leads to D with (a-1,U,t),
cost 4. Consequently R² from D returns D with first +8 and last -4,
cost 44+8S+36m. Its j-fold iterate costs
j(44+8S+36m)+16j(j-1), since S increases by four per iteration.

The suffix 00110 from C consumes two ordinary deep exits and yields
C (8,a,U,t-4), cost 77+8S+36m.
From D it yields C (a+9,U,t-4), cost 49+8S+36m.
From B it yields B (9,a-1,U,t-4), cost 65+8S+36m.
These three suffix laws follow by the five single-bit compositions.
Apply the initial R when needed, the repeated D R², and the final
suffix; their affine costs sum to the table. The C-even x=2 and
D-even x=2 and B-even x=2 cases are the suffix laws directly.
For a singleton, ordinary A and D deep returns shift the single
exponent by two fewer than their multi-exponent first update; there
is no distinct terminal coordinate. C deep return creates a second
coordinate. This gives exactly the singleton substitutions above.

All non-singleton rows stay in the good interior grammar. In particular
a>=3 makes the B-even x=2 updated second exponent >=2. Even packets
preserve mode C or B; odd packets swap C/B. For consecutive even
packets with identical x and input B, r>=1, t>=2xr, the final vector
is (9,(4x) repeated r-1,a+4x-9,U,t-2xr); total cost is r times the
B-even cost plus (8x²+18x)r(r-1)/2. This removes the dependence on
the potentially enormous number of repeated packets as a loop count.

## Executable evidence

The updated counted-frontier.js applies all six laws where their
hypotheses hold. Its check() now includes 222 new primitive framed
comparisons (291 total). The macro remains partial: the depleted-tail
carry calls itself on a new finite packet word and an unsupported
domain or resource cap is not a halt. No actual-machine verdict or
weighted Cover is claimed.

A coarse mode-only fixed point is insufficient: allowing each carry
to return arbitrarily into A,B,C3,C4 can produce C5 at the end of a
packet and spurious C7 under nested ones. Direct raw exits at C0 with
seven leading zeros leave the alternating-block encoding (internal 00).
Hence closure needs a correlated terminal/continuation invariant, or
an expanded exact encoding; do not identify that abstract failure with
a reachable halt. The sufficient-capacity table isolates this open
boundary from the now elementary normal packet dynamics.
