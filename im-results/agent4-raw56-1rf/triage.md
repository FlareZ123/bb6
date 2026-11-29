# Exact Raw56 E1=0LE inventory rows for 1RC/1RF follow-up

**Status:** deterministic inventory extraction only; no halting or nonhalting claim.

- Canonical parent: `1RB---_1RC---_0RD---_1LD1LE_---0LE_------`
- Open rows: 26493
- Open-list SHA-256: `aba63f28439c707c3343fd4ff53f66717d5924b88b1aa8012947f6039e0da7ef`
- Pinned cut.cpp Git blob SHA-1: `88d5dfc4994f8bd203fe3f3def5ea90efda86037`
- Frozen inventory SHA-256: `869a651cebab0b5eda351eb783438e7040237b3412747f3ac6265629b840da6f`
- Extracted frozen indices: 22923, 22924, 22925, 22926, 22927, 22928, 22929, 22930, 22931, 22932, 22933, 22934, 22935, 22936, 23828

| Frozen index | Exact partial table | B1 slot | E0/E1 slot | Inventory classification |
|---:|---|---|---|---|
| 22923 | `1RB0RF_1RC0LC_0RD1RA_1LD1LE_1RC0LE_---0RD` | `0LC` | `1RC0LE` | hard residual |
| 22924 | `1RB0RF_1RC0RA_0RD1RA_1LD1LE_1RC0LE_---0RD` | `0RA` | `1RC0LE` | hard residual |
| 22925 | `1RB0RF_1RC0RB_0RD1RA_1LD1LE_1RC0LE_---0RD` | `0RB` | `1RC0LE` | hard residual |
| 22926 | `1RB0RF_1RC0RE_0RD1RA_1LD1LE_1RC0LE_---0RD` | `0RE` | `1RC0LE` | hard residual |
| 22927 | `1RB0RF_1RC0RF_0RD1RA_1LD1LE_1RC0LE_---0RD` | `0RF` | `1RC0LE` | finite abstraction |
| 22928 | `1RB0RF_1RC1LB_0RD1RA_1LD1LE_1RC0LE_---0RD` | `1LB` | `1RC0LE` | hard residual |
| 22929 | `1RB0RF_1RC1LC_0RD1RA_1LD1LE_1RC0LE_---0RD` | `1LC` | `1RC0LE` | finite abstraction |
| 22930 | `1RB0RF_1RC1LD_0RD1RA_1LD1LE_1RC0LE_---0RD` | `1LD` | `1RC0LE` | late [22930, 'last', 1622, 10] |
| 22931 | `1RB0RF_1RC1LE_0RD1RA_1LD1LE_1RC0LE_---0RD` | `1LE` | `1RC0LE` | finite abstraction |
| 22932 | `1RB0RF_1RC1LF_0RD1RA_1LD1LE_1RC0LE_---0RD` | `1LF` | `1RC0LE` | late [22932, 'last', 1778, 10] |
| 22933 | `1RB0RF_1RC1RA_0RD1RA_1LD1LE_1RC0LE_---0RD` | `1RA` | `1RC0LE` | late [22933, 'last', 1754, 10] |
| 22934 | `1RB0RF_1RC1RB_0RD1RA_1LD1LE_1RC0LE_---0RD` | `1RB` | `1RC0LE` | hard residual |
| 22935 | `1RB0RF_1RC1RE_0RD1RA_1LD1LE_1RC0LE_---0RD` | `1RE` | `1RC0LE` | hard residual |
| 22936 | `1RB0RF_1RC1RF_0RD1RA_1LD1LE_1RC0LE_---0RD` | `1RF` | `1RC0LE` | hard residual |
| 23828 | `1RB---_1RC0LA_0RD0RC_1LD1LE_1RF0LE_0LD1LB` | `0LA` | `1RF0LE` | hard residual |
