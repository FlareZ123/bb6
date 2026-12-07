# E0=1RC: exact 17-row residual bank
Discovery [47879892591](https://github.com/FlareZ123/bb6/actions/runs/47879892591), bank artifact 16088500743 SHA256 7ec75f3c647e38d5f2e969660657fb27a1447ce6eb1c98d4cc64ef1742fb4d49, roster 16086783127 SHA256 ec0f02a3381ab87ad3d660dad9365c264d9669c8b6c5d8553d5b0c4066dcd86c. Eighteen prior direct proofs were source-accepted. Fourteen of 17 fresh residuals now have independently replayed exact-stack PDS certificates (original-source accepted in run 47885122450), using 3- or 6-bit phase-aware block run summaries with three runs, cutoff 2, period 2.

| Row | Literal table | Phase width / orientation | DFA sizes | Rows / edges |
|---|---|---|---:|---:|
|3666|1RB0RC0LA0RB1LD1RA1LE---1RC0LF1LC1LE|3 / reflected|134 / 88|2326 / 281|
|5808|1RB0RC0LA0RD1LD0RB1LE0RD1RC0LF0LC---|6 / direct|1475 / 179|18899 / 1858|
|5940|1RB0RC0LA0LE1LD0RB1LE0RD1RC0LF0LC---|6 / direct|1637 / 202|23430 / 2072|
|8967|1RB0RC0LA1LD1LD1RB1LE0RD1RC0LF0LC---|6 / direct|1637 / 179|18858 / 2038|
|16249|1RB0RC0LA0RF1LD1RD1LE1RA1RC0LE---0LD|3 / direct|311 / 310|8824 / 749|
|16252|1RB0RC0LA0RF1LD1RD1LE1RA1RC0LE---1LE|3 / direct|308 / 274|7025 / 701|
|16267|1RB0RC0LA1RF1LD1RD1LE1RA1RC0LE---0LC|3 / direct|273 / 271|6108 / 643|
|16272|1RB0RC0LA1RF1LD1RD1LE1RA1RC0LE---0RD|3 / direct|263 / 312|6670 / 680|
|16274|1RB0RC0LA1RF1LD1RD1LE1RA1RC0LE---1RD|3 / direct|308 / 274|7023 / 701|
|16276|1RB0RC0LA1RF1LD1RD1LE1RA1RC0LE---1LE|3 / direct|273 / 271|6106 / 643|
|16277|1RB0RC0LA1RF1LD1RD1LE1RA1RC0LE---1RE|3 / direct|262 / 312|6681 / 680|
|31007|1RB0RC0LA---1LD1RF1LE1RA1RC0LF1LD1LA|3 / direct|413 / 70|3842 / 552|
|31308|1RB0RC0LA---1LD1RF1LE1LC1RC0LE1LE1RA|3 / direct|226 / 523|11941 / 856|
|35139|1RB0RC0LA0RB1LD1RF1LE1RB1RC0LE---1RE|3 / direct|867 / 55|17040 / 1287|

## Two-hole 31342
Literal `1RB0RC0LA---1LD1RF1LE1LD1RC1RE---1RA`. Authentic first query F0 at 1108 steps; for 22 nonhalting assignments, phaseBlocks(3,3,2,2) direct certificates exclude the B1 hole (1088–1180 rows each). Two exceptions (F0=0LB,1LB) query the last hole B1 at step 1109. The 24-way cut in [OneRC31342.lean](OneRC31342.lean) covers the F0 halt through the existing first-hole weight theorem, these two branches through the last-hole checker, and the 22 others through exact nonhalting certificates. The proposed bound 14413 is intentionally conservative. No finite-horizon nonhalting inference. Source gate 47885122450 succeeded, artifact 16090042220.

## Original-source acceptance
The complete partial proof bank passed [run 47885122450](https://github.com/FlareZ123/bb6/actions/runs/47885122450), artifact 16090042220 SHA256 eff9d2c3022994822d1658486dd7bf95e531d22302abbff225acb146aafacc39. All fourteen nonhalting and the one weighted-bound proof are source accepted; the bank still has exactly two unresolved leaves. Earlier run 47883225596 failed only because of ambiguous FastBiDFA source selection, fixed by 081763bd7a9a929f152dcdc1749643c6393d9fad.

## Still open
- 31101: `1RB0RC0LA---1LD1RF1LE0LD1RC0LA1RE1RA`.
- 31337: `1RB0RC0LA---1LD1RF1LE0LD1RC1LE1RE1RA`.
Both have growing three-bit-sweep-like runs; 200k-step simulation has no hole, not a proof. Phase widths 2–9, run histories up to 8, modular counts and suffix-window products did not close in the initial capped grid. Seek structural sweep/return grammar instead of endless blind search.

See [1RC-sweep.md](1RC-sweep.md) for exact run-level return formulas for both outstanding leaves and the remaining phase-shift obstruction.
