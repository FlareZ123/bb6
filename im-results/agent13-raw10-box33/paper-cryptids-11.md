# Eleven newly discovered BB(6) cryptids — automaton-invariant search input

Source: Dos Santos et al., [At the Limits of Computability: Steps Towards Autonomous AI Discovery on the Busy Beaver Frontier](https://arxiv.org/abs/2610.22603), arXiv:2610.22603 (2026), Table 1 Part I / Appendix A. These are the eleven newly identified holdouts, not the separately listed community-known machines.

The transition notation is six state-pairs in A–F order; each transition is `write/move/next-state`, and `---` is halt. `paper-cryptids-11.json` stores the same machines as 12 integer codes in the repository convention `1 + 4*nextState + 2*write + moveRight` (zero means halt). The search tests whether each exact machine admits a finite two-sided automaton invariant proving `NeverHalts`; a generated certificate is only accepted after Lean kernel compilation and the standard-axiom audit.

| ID | Standard machine notation |
|---|---|
| 0 | `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` |
| 1 | `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE` |
| 2 | `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` |
| 3 | `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` |
| 4 | `1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE` |
| 5 | `1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA` |
| 6 | `1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA` |
| 7 | `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` |
| 8 | `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` |
| 9 | `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` |
| 10 | `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` |
