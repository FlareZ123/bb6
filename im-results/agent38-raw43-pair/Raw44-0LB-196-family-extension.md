# Five further Raw44 B1=0LB miss literals share the 196-family two-phase induction

Use the exact word definitions, stages A(k), B(k), six arbitrary-tail rules and induction from [Raw44-0LB-196-family.md](Raw44-0LB-196-family.md), without changing any output word. The five additional literal tables differ only in the number of primitive transitions needed to realize each fixed rule:

| ID | Exact literal | prep | right | turnA | turnB | entry |
|---:|---|---:|---:|---:|---:|---:|
| 197 | `1RB1LF_1RC0LB_0RD0RE_1LD1LB_---1RA_1LB0RA` | 193 | 11 | 54 | 34 | 1839 |
| 198 | `1RB1LF_1RC0LB_0RD0RE_1LD1LB_---1RA_1LC0RA` | 221 | 13 | 62 | 36 | 2047 |
| 201 | `1RB1LF_1RC0LB_0RD0RE_1LD1LB_---1RA_0RD1LF` | 193 | 11 | 54 | 34 | 1839 |
| 202 | `1RB1LF_1RC0LB_0RD0RE_1LD1LB_---1RA_1RC1LF` | 165 | 9 | 46 | 32 | 1631 |
| 174 | `1RB0LF_1RC0LB_0RD0RE_1LD1LB_---1RA_1LD1RF` | 193 | 11 | 54 | 34 | 1839 |

The left sweep rule and final return remain 9 and 45 steps. For n=k+2, each phase cost is prep+(right+9)n+turnA/B+45. Each table has only E0 unspecified, which is never read by the genuine entry or the six arbitrary-tail rules. Therefore the previous induction proves all 25 completions of each literal nonhalting. The five additional disjoint residuals account for 125 physical completions. Together with 196,173,199,200 the same induction now handles nine tables and 17,625 physical completions. This is local miss-bank mass, not a global roster decrement.

The executable checker verifies 30 exact arbitrary-tail rule instances, five blank entries and 300 sampled phase returns. The induction, not the samples, proves unbounded nonhalting. Formal source is a candidate until Lean acceptance.
