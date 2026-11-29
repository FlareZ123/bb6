# Four further 196-family literals: a preserved lookahead block

The two-phase induction in [Raw44-0LB-196-family.md](Raw44-0LB-196-family.md) extends to four tables if the right-sweep rule explicitly retains one U=00111 block of lookahead:
```
(E,10L,U U R) -> (E,10 W L,U R)   (11 steps)
```
This is an exact finite rule for arbitrary untouched L,R. It suffices because prep produces U U^n C... or U U^n D...; sweeping n=k+2 blocks with the fixed right prefix U leaves U C... or U D..., exactly the input to the turn rules. All five other local rule outputs are unchanged. Costs are:

| ID | Exact literal | prep | right | turnA | turnB | entry |
|---:|---|---:|---:|---:|---:|---:|
| 179 | `1RB0RF_1RC0LB_0RD0RE_1LD1LB_---1RA_0LD0LC` | 205 | 11 | 60 | 34 | 1929 |
| 180 | `1RB0RF_1RC0LB_0RD0RE_1LD1LB_---1RA_0LD0RF` | 217 | 11 | 66 | 34 | 2019 |
| 181 | `1RB0RF_1RC0LB_0RD0RE_1LD1LB_---1RA_0LD1LD` | 193 | 11 | 54 | 34 | 1839 |
| 209 | `1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1RA_0LF1LD` | 177 | 11 | 46 | 34 | 1719 |

Left sweep 9, finish 45. All four have only E0 unspecified; genuine entry and all local returns avoid it. Hence the induction establishes nonhalting of all 100 local physical completions. The checker verifies 24 arbitrary-tail rules, four entry configurations and 240 sampled phase returns. No global decrement claimed.
