# Raw46 / C1=1RA: six counter structures, twelve exact cylinders

**Source-accepted counter theorem.** `Raw46OneRACounters.lean` proves all completions nonhalting for a ternary pair countdown and five quaternary separator-delimited countdowns, with both assignments of E and F. Run [46930274615](https://github.com/FlareZ123/bb6/actions/runs/46930274615) passed at `d83d3749b8afd75a7374d8ca088e6ec37d036dae`.

## Exact residuals

The conservative cut-5 scan gives 324,409 nodes, 12,785 horizon leaves. Reducing the initial cut to 4 is valid because the exact C1=1RA table mentions only A–D. This uses the existing weighted TNF fresh-state theorem, not an informal state-symmetry assumption. At cut 4 the depth-six scan (1000 primitive moves) gives 162,261 nodes: 6,762 splits, 104,631 translated cycles, 29,615 last-hole queries, 14,860 state closures, 6,393 horizon leaves. Maximum query time is 406. The C++ packed learner at a 50,000-state cap classifies 6,387 of those, with six remaining:

- `1RB---1RC0RE0RD1RA1LD0LC0RB1RF1LF0LD` — ternary
- `1RB---1RC0RE0RD1RA1LD0LC0RF0LD0RB0LD` — zeroR
- `1RB---1RC0RE0RD1RA1LD0LC0RF1LE0RB0LD` — zeroL
- `1RB---1RC0RE0RD1RA1LD0LC1RF0LD0RB0LD` — oneL
- `1RB---1RC0RE0RD1RA1LD0LC1RF0LD0RB1LB` — oneB
- `1RB---1RC0RE0RD1RA1LD0LC1RF0LD0RB1LF` — oneF

## Inductive proof

After exactly 7 moves the machine reaches A reading the middle zero of tape prefix 1011 (left sentinel 1, right sentinel 1, then high digit 1). Denote this family A(R), with scanned 0 and right bank 1R. Every macro return restores the left sentinel and A reading zero. A1 is therefore never queried.

For the ternary variant, the right word is a finite sequence of digits 01,10,11, with high 10 optionally represented by a single 1. Starting with A0 B1, E sees the low digit; 11→10 costs 5 moves to D, 10→01 costs 3. Digit 01 is carried by E0 B1, leaving 00, and an exhausted word grows 1111 in 9 moves to D. D0 sweeps carried pairs back into 11; D0 D1 C1 restores A. Exact arbitrary-tail lemmas and list induction are in the Lean source.

For the quaternary variants, the right word consists of low digits xy1 (separator 1) and a terminal pair xy, potentially shortened by exterior blank zeros. Low digit 11→01 and 10→00 use 1 or 3 moves; 01→10 uses 3, 5 or 7. A zero digit with separator is carried right by E0 F0 B1 (3 moves), leaving the near-left block 00e where e is the E0 write bit. At D the carried blocks are restored to 111 by 3 (e=0) or 5 (e=1) moves per block, followed by D0 D1 C1 to restore A. The terminal zero digit grows 11111 in 11 or 13 moves. These are literal source-transition computations for arbitrary untouched tails. The formal invariant is closed under all returns, which have positive cost, so every compatible completion has unbounded defined runs.

The same proof parameterizes E/F labels. The packed cut-4 assembly uses only the canonical six cylinders; the source theorem also covers the other six literal tables from the earlier conservative cut.

## Integration

`Raw46Hard1RA.lean` binds the twelve literal table certificates at WeightedBound 120000. The generalized packed scanner, source emitter and join consume the six canonical hard leaves and use the exact finite-automata checker for every remaining horizon leaf. The join must pass the kernel and axiom checks before claiming a complete C1=1RA Cover. This result is not yet a Canonical37 decrement.
