# Agent38: seven additional exact Raw44 B1=0LB residuals

All files under `im-results/agent38-raw43-pair/` import SweepPumping and compiled locally with Lean 4.36.0-rc2. Combined import of all four modules passed. All never theorems use only propext and Quot.sound. Each table has exactly one hole.

| Residual | Module | table/never namespace suffix | Exact entry | Growth cost | Commit |
|---|---|---|---:|---|---|
| 22 | Raw44B10LBMulti22Macro | Agent38Raw44B10LBMulti22.M22 | 389 | 108*n+392 | 56e073af20da5cbb22ce6e85d0285344fc9deb18 |
| 23,84,161,170 | Raw44B10LBMulti23Macro | Agent38Raw44B10LBMulti23.M23 | 2398 | 104*n+678 | eb1d842a94ee8c34999dbe09aa019c050cd40506 |
| 207 | Raw44B10LBMulti207Macro | Agent38Raw44B10LBMulti207.M207 | 136 | 492*n+612 | b61b9499c9133f87feafa7ab006378689f37f0bc |
| 219 | Raw44B10LBMulti219Macro | Agent38Raw44B10LBMulti219.M219 | 135 | 492*n+610 | 2fbc0416a2061cb595eba30d85218db41ad6e2ef |

Prefix namespace suffixes with BB6. For M23, table and never take Kind.m23, Kind.m84, Kind.m161, Kind.m170 respectively. Use current isolated namespace commits, not the pre-isolation versions of the 22/207 modules.

Exact literals:
22 1RB1RF_1RC0LB_0RD0LE_1LD1LB_1RA1RE_---0RE
23 1RB1RA_1RC0LB_0RD0LE_1LD1LB_1RF1RE_---0RA
84 1RB1RA_1RC0LB_0RD0RE_1LD1LB_1RF0LE_0RA---
161 1RB1RA_1RC0LB_0RD0RE_1LD1LB_1RF1LE_---0RA
170 1RB1RA_1RC0LB_0RD0RE_1LD1LB_---1LF_1RF0RA
207 1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1RA_0LE0RE
219 1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1RA_1RA0RE

These plus six proofs communicated earlier this invocation comprise thirteen distinct exact partial tables/325 physical completions, subject to exact parent alignment. No global decrement claimed. I am continuing the remaining early-bank residuals.
