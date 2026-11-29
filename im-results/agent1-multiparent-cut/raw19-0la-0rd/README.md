# Raw19 C1=0LA, A1=0RD full-depth search

**Status: untrusted discovery, not a Lean acceptance or a parent Cover.** Exact root `1RB0RD1RC---0LC0LA------------------`, introduced states A–D, seven holes. The initial canonical full-depth search used first-query splitting with limit 994 (bound 1000, allowing the six-state delay). In each known transition table the scanner seeks a translated one-sided cycle or an unassigned transition, with an immediate closed reachable-state test. Only the least unused label is split as a representative.

| Kind | Nodes | Physical mass |
|---|---:|---:|
| Unresolved | 10842 | 1702500 |
| Last hole | 98443 | 4922150 |
| Cycle | 439239 | 5679639075 |
| Closed state | 10284 | 37775000 |
| Split (halt alternative only) | 24297 | 379476900 |
| Total | 583105 | 6103515625 |

Open cylinders have 10425 one-hole, 395 two-hole and 22 three-hole tables. Largest first-query time was 239. Finite-stack saturation (fixed grams and run-length/modular summaries) found candidate certificates for 10818 of these, and a larger preset found two more. Motif-specific stack normalizers (cyclic rotations of repeated patterns shortened by fixed repeat counts, followed by prefix truncation) and asymmetric grams found another 17. These candidates still require source-checked proof generation and canonical assembly.

Five literal one-hole tables remain without candidates:
```
1RB0RD1RC1RE0LC0LA1LA---1LF1RA0RA0LF
1RB0RD1RC1RE0LC0LA1LA---1LF1RA0RE0LF
1RB0RD1RC0RB0LC0LA0LE1RB1LF---1LA1LE
1RB0RD1RC---0LC0LA1LE1RB1RF0LE1LA1RD
1RB0RD1RC1LF0LC0LA1RE---0LF0RE1LB1LD
```

Each passed a 1,000,000-step exact scanner horizon without a hole/cycle certificate. Their tape lengths grow slowly, with sparse irregular zero/one runs rather than just a single periodic sweep. Do not report their nonhalting as proven. Next: construct a stronger abstraction or direct return-map proof for those five, generate Lean certificates for the other leaves and a sharded canonical cut. The global Canonical38 frontier is unchanged.
