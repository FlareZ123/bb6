# F200 exact three-mode prefix reduction (Raw131 archived branch)

Machine: 1RB0LF_1RC0RB_0RD1LE_0LE0RA_1LC1LA_0LD---. This is the F200 row of im-results/agent46-raw131/README.md. It remains an unresolved *conditional* leaf; no canonical roster claim.

Both stacks read nearest cell first and continue with implicit zeros. A and B scan right (active cell is first of right stack), E scans left (active cell is first of left stack). For each row L/R are prefixes of the old stacks, L'/R' replace them, and the untouched tails stay unchanged. Empty prefix means no test or change.

| Mode | L | R | Next | L' | R' | Primitive steps |
|---|---|---|---|---|---|---:|
| A | | 0 | B | 1 | | 1 |
| A | 00 | 1 | E | | 000 | 3 |
| A | 01 | 1 | A | 0 | 00 | 3 |
| A | 1 | 1 | F1 danger | | | 1 |
| B | | 000 | E | 01 | 0 | 3 |
| B | | 001 | A | 001 | | 3 |
| B | | 01 | E | 1 | 1 | 2 |
| B | | 1 | B | 0 | | 1 |
| E | 00 | | A | 00 | | 3 |
| E | 01 | | E | | 11 | 2 |
| E | 10 | | B | 1 | 1 | 2 |
| E | 1100 | | E | | 0001 | 4 |
| E | 1101 | | A | 0 | 001 | 4 |
| E | 111 | | F1 danger | | | 2 |

Seed after one primitive step is B with L=1, R=empty. The 14 logical cases are expanded into 25 Lean patterns to handle finite-list blank padding explicitly. F200Macro.lean proves every positive step against original run0, both danger cases reach F1, and the exact reduction for a completion whose F1 slot is halt. Source audit [46333790508](https://github.com/FlareZ123/bb6/actions/runs/46333790508) checked source cb96e1b4ff62923c6ba14aab608353f0d585cb60, 12 transitive project modules, no forbidden axioms. Exported exact_reduction and never_of_invariant use propext, Quot.sound; advance_sound and advance_bad use only propext. Artifact 15339510886.

A further elementary observation removes the A danger: every macro transition into A leaves a leading zero on its left. The strengthened theorem reduction_single_danger at 16e854b4df82219d11d3b1d9f31ece1476dd5bf4 is in audit 46335268863 (pending as of 01:33Z).

## Numerical/structural exploration (not a proof of safety)

A direct word simulator executed 3,000,000 macro steps from A on blank stacks. Case counts in table order were 57597, 220034, 0, 0, 218476, 55155, 215548, 1086649, 222405, 438833, 431582, 53651, 70, 0. No left stack contained 111 in that prefix; the A01 return was never seen. These are empirical only.

The E sweep parses repeated 01 and 1100 (transfers 11 and 0001 to right), then stops or changes direction at 00, 10, or 1101; danger is 111. E10 forces the next B1 rule, so together they replace left 10 by 01 with the right unchanged. A plausible invariant must control E-accessible 1011 and 11011 patterns, not simply forbid triples in every left word: 1011 does occur at interior positions.

Finite regular abstractions attempted:
- Correctly padding-normalized alternating forward PDS saturation on primitive boundary-oriented machine grew 3,8,14,59,83,263 DFA states (no certificate, capped product).
- On the macro system: 1,3,6,23,21,63,76,294; all admitted abstract bad states. Prefix-only abstraction on either stack through 6 bits also admitted bad states.
- An initially apparent 2-state certificate was invalid because its blank summary failed zero-padding stability; discarded before commit.
- Exact two-sided backward prefix-cylinder expansion through depth 13 produced 101,324 new depth-13 cylinders, no blank seed and no pair-prefix subsumptions in first 100k. Exponential growth makes literal expansion unpromising. 
- Odd moduli 3,5,7,9,11,13,17,19 all exhibit every residue pair in every macro mode within 300,000 steps, excluding simple fixed congruence invariants on the pair alone.

Next: a transducer/grammar capturing E-accessible boundaries and cross-stack correlations, or a decider using a qualitatively different certificate. Do not repeat ordinary two-DFA search without a stronger structural insight.
