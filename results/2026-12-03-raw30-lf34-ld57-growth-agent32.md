# Raw30 LF34 and LD57: exact infinite growth

Both certificates prove nonhalting for every completion of the indicated one-hole partial table. Tape words are head-relative (left word includes the scanned cell); these are arbitrary-exponent recurrences, not extrapolations from bounded traces.

## LF34: three coupled periods

Table: `1RB1LF1RC---0RD0RE1LB0RB1LF0RF0LA0LF`. B1 is absent.

At step 10152 from blank the machine enters state A, left word empty, right word
```
(0001)^(21+4k) 001011001000101 (101)^(2+k)
001001011001000000 (10110)^k 10111001000100000001001000101
```
with k=0. For every natural k, this configuration returns to the same family with k+1 after exactly 624k+3884 steps. The proof uses 32 repeatable sweeps, finite trace segments, and normalization identities; the blank seed is checked separately. No transition through B1 is needed.

Source generator: [LF34MultiSweep.js](../im-results/agent32-raw30/LF34MultiSweep.js), with [split checker](../im-results/agent32-raw30/split_lf34.js). [Lean source verification, 47127615671](https://github.com/FlareZ123/bb6/actions/runs/47127615671), source d7715a40, complete artifact 15733312044, SHA256 f7049f8b1e5e5719d4340dd3d6192ef599130656ce5f8cfc890903da2835d189.

## LD57: quadratic unary descent

Table: `1RB0LC1RC1RA0RD0RE1LB0LF1LD1RE---1LA`. F0 is absent.

From blank at t=18, state B has left word 1 and right word 1111. The family B(1,1^(2k+4)) returns at k+1 in exactly 6k²+24k+53 steps.

The central descent family is C with left word 1^(a+2), right word 1^(2b+2) 0 1^(c+1). For b+1, the return advances a,c by one and decrements b, at cost 12b+13. At b=0 a 14-step exit produces state B with left word 1^(a+4), right word 1^(c+2). The initial B-to-C entry and final leftward sweep give the stated quadratic clock. All local identities and induction are kernel checked.

[Lean source](../im-results/agent32-raw30/Raw30ZeroRELD57.lean); [verification 47128004073](https://github.com/FlareZ123/bb6/actions/runs/47128004073), source ffc63c5476cacd8c206c33e3e34abfbc1fdf182a.

These local certificates advance Raw30 but do not by themselves establish the entire Raw30 cover or change the global canonical obligation count.
