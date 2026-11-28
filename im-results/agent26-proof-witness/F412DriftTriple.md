# Three further F412 hard-cylinder nonhalters

These are three disjoint one-hole cylinders among the previously hard traces of 28 November. E1 is unspecified in every table.

| A1 trace | Literal table | Blank entry | Growth |
|---|---|---|---|
| 0LD [15,17] | 1RB0LD_1LC1LF_1RF0LD_0RE1LB_1RC---_1LD0RA | 123 | 92 steps, +4 cells |
| 1RE [18,14] | 1RB1RE_1LC1LC_1RF0LD_0RE1LB_1RC---_1RA0RA | 205 | +6 cells, 24n+41 steps |
| 1RE [7,9] | 1RB1RE_1LC0RD_1RF0LD_0RE1LB_1RC---_0RB0RA | 168 | +6 cells, 30n+107 steps |

Drift: exact relative zipper (C,01,110111111 (0110)^(n+1)) at 123+92n. The 92-step rule preserves arbitrary unexamined right suffix R after the nine-cell front word and inserts 0110 immediately before R.

Triple sweeps: state C, left list empty, right word (110110)^n S, n>=2; S=1 fast, S=10110 slow. Fast enters n=3, slow n=2. The first rightward block installs left frame 011 and terminal 0111. Subsequent 110110 transfers into 011111 in 18/22 moves. A fixed 44/110 step turn removes one block and emits 110 three times. The remaining 011111 transfers back into 110110 in 6/8 steps. Final 9/13 moves emit another triple of 110. Thus n increases by one, at the stated positive costs. Source uses parameter n-2.

The entry, arbitrary-tail rules and arbitrary-n growth in F412Drift.lean and F412TripleSweep.lean passed local Lean 4.36.0-rc2 against transcribed original zipper/table definitions and sweep lemmas (propext, and Quot.sound for triple growth). In [CI 46202569294](https://github.com/FlareZ123/bb6/actions/runs/46202569294), all five drift declarations compiled against the original repository source with only standard axioms; triple-sweep entry and growth also compiled, but the fast-case NeverHalts adapter needed a definitional normalization fix. The drift proof is a compact independent alternative to the existing width-12 F412HardNGramFifth candidate for the same cylinder, not an additional disjoint branch relative to that candidate. No whole-parent or roster decrement asserted.
