# Whole-stack phase-conditioned factor abstraction (Raw133 F1=0LC)

**Status:** exact candidate discovery, not yet Lean source acceptance. Five of seven former F1=0LC open literals are discharged by reproducible candidates. Of the two still in the machine-readable open roster, one now has an [exact paper nonhalting proof](F02AlternatingGrowth.md) pending source acceptance; the other is unresolved. No Canonical37 decrement or complete Raw133 Cover is claimed.

A stack descriptor `positioned(k,m,g)` stores a near-head gram of width g, an initialized flag, a length phase modulo m and m bitsets of occurring k-factors. Read the finite stack from its far end toward the head; leading zero padding does not initialize the phase. On appending a bit, record the new k-factor in the current phase bitset and increment phase. The update is deterministic; it remembers distant factors after an arbitrarily long homogeneous run. The ordinary two-sided FAR learner constructs the finite push/predecessor graph and its joint reachable closure. A certificate is checked by the existing sound FAR checker, with no new trusted semantic rule.

The earlier same-descriptor XOR/RLE sweep and ordinary bounded-factor abstractions did not close the two phase-sensitive one-hole tables. `positioned(3,6,3)` does:

| Exact literal | Discovery descriptor | Joint configurations / stack states |
|---|---|---|
| `1RB0LF1RC0LE0RD0RE1LE0RB0LA---0LE0LC` | positioned(3,6,3) | 26982 / 64,1597 |
| `1RB0LF1RC0LE0RD1RB1LE0RB0LA---0LE0LC` | positioned(3,6,3) | 22222 / 63,1597 |
| `1RB0LF1RC---0RD0RB1LE1RD0LA0LE1LA0LC` | xorRle(1,2,2,2) | 960 / 9,40 |

An independently implemented finite check in Python verified the initial abstract blank state, blank predecessor edges, and each required push edge and reachable pop successor of every generated certificate, with no reached hole. This is a finite computational proof candidate, not an original-source Lean result. The candidate recipes are preserved under `ancestor6-recipes/f02`. Both descriptors are integrated into exact replay and grouped certificate selection. Replay using the original `discover.cjs` learner and `ancestor5.cjs` descriptor export; the source checker must still accept the emitted witnesses and actual receiving cut.

Two additional residuals reach the sole undefined row F0 after exactly 51056 and 21192 successful transitions from blank:
- `1RB0LF1RC0LD0RD0RE1LE0RC0LA1RA---0LC` (51056)
- `1RB0LF1RC0RF0RD0RE1LE0RC0LA1RA---0LC` (21192)

The exact first-hole scan recipes use horizon 100000, far below the weighted local bound 1000000. In particular these are last-hole cut candidates, not claims that all ordinary completions halt at the query.

Remaining candidate open literals:
- `1RB0LF1RC---0RD0RE1LE1RC0LA0LD1LA0LC`
- `1RB0LF1RC0RB0RD1LD1LE1LA0LA---1RF0LC`

Next: formalize the alternating growth proof, discharge the last mathematically unresolved literal, replay exact per-child recipes, and source-check the existing cut and FAR interfaces in the shared manual workflow. Do not equate candidate reduction with accepted weighted Cover.
