# Three previously unresolved Raw30/ZeroRE/1RD literal cylinders are nonhalting

**Theorems.** In the original partial-machine semantics of the BB6 project, every completion of each of the following three eleven-instruction tables is nonhalting. All three named Lean `never` theorems are kernel-accepted with ordinary axioms; they do not depend on a simulation cutoff.

| Row | Literal table (--- is the missing entry) | Proof |
|---|---|---|
| 37 | `1RB0LC1RC0LD0RD0RE1LB0LA1RD0RF1RC---` | [five-phase growth](../im-results/agent32-raw30/ZeroREOneRD37.md), [Lean](../im-results/agent32-raw30/Raw30ZeroREOneRD37.lean), [CI 47050612400](https://github.com/FlareZ123/bb6/actions/runs/47050612400) |
| 77 | `1RB---1RC0LF0RD0RE1LB0LB1RD1RF1LD0RA` | [arbitrary-tail pumping](../im-results/agent32-raw30/ZeroREOneRD77.md), [Lean](../im-results/agent32-raw30/Raw30ZeroREOneRD77.lean), [CI 47054895171](https://github.com/FlareZ123/bb6/actions/runs/47054895171) |
| 79 | `1RB---1RC0LF0RD0RE1LB1RE1RD0RA1LD1LD` | [closed packet language](../im-results/agent32-raw30/ZeroREOneRD79.md), [core Lean](../im-results/agent32-raw30/Raw30ZeroREOneRD79Core.lean), [closure Lean](../im-results/agent32-raw30/Raw30ZeroREOneRD79.lean), [CI 47054531046](https://github.com/FlareZ123/bb6/actions/runs/47054531046) |

## Independent mathematical structures

Row 37 reaches a five-phase recurrence after 1586 steps. For every n≥1, the section C(n,U14) returns to C(n+5,U14) after exactly 230n+1294 moves, via four intermediate sections. The arbitrary-tail kernels establish the five-phase transition law uniformly, including the entry and exit boundaries.

Row 77 reaches a section after 27745 steps with left word P++T and right word 00 (scanned symbol included in the left word), where P has length 90. An exact finite symbolic computation of 16070 moves maps P++U to P++W++U for every arbitrary suffix U, where W has length 110. This gives a direct one-parameter growth proof. The seed and pump are checked in 400-step literal kernel chunks; no finite list of orbit samples is used as the induction premise.

Row 79 reaches a closed section after 44 steps. Its left word, excluding the scanned zero, is a finite concatenation of packets 00 1^m with m≥2. The right word is either a pure word in (a|ba)* with optional trailing zero, or a marked word a^j 0 V, where a=01, b=011, and V is pure. An exhaustive case analysis and induction on packet lengths/stacks show that every section has a positive finite return to the same language. Thus all reachable sections extend indefinitely without touching A1.

## Consequence for the proof frontier

These are three new all-time classification results on previously unresolved literal cylinders. In the 93-leaf hard cut for Raw30/ZeroRE/1RD, seven literal nonhalters are now independently source-accepted, leaving two unresolved hard literals (31 and 33); the other 84 records are block/late-query candidates still requiring import and acceptance. The exact 1RD child Cover and its parent composition remain open. No decrement of the global BB6 holdout roster or exact BB6 value is asserted.
