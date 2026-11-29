# Raw54 whole-root E1=1RF

Parent `1RB---_1RC---_0RD---_1LD0LE_---1RF_------`, distinct from zeroLA/E0=1RF. First undefined query F0 after seven live moves; six initially unassigned transitions.

Discovery only: horizon-500 first-hole scan 47060 open leaves, 265369 last holes, 892427 cycles, 52385 splits; maximum weighted halt score 496. The 482-pattern bank (313 additional patterns harvested from accepted zeroLA receipts) resolves 46541 opens. At horizon 20000, another 43 close via cycles or last holes. Mutation finds FAR witnesses for 225 of the remaining 476, periodic stack abstraction 240 of the remaining 251, and aligned/sliding gram abstraction 2 of the 11. Of the nine left, one has a 34878+6910 translated-cycle witness, one has a 591-step two-hole split with 19 cycle children and five bounded last-hole children (longest cycle 49727+49130). Seven require exact unbounded proofs; see the current source work.

## First exact nonhalting result

`1RB---_1RC0LB_0RD1RE_1LD0LE_0RE1RF_1LB1RA` (A1 hole). `Raw54RootOneRFSixCounter.lean` proves arbitrary-length blank-start runs for every compatible completion. At the A section, the left stack is 0(11111)^k11001 and the right stack is a sequence of five-cell digits 00000,11100,01100,00010,11110,01110. The last digit carries in five moves, transferring one five-cell block to the left. Each other digit increments and restores k preceding zero blocks in 5k+14 or 5k+20 primitive steps. The proof does not assume a finite simulation bound; for each n, initial blank padding with n digits permits at least n macro steps. Its original-machine `never` and uniform `cover B` theorem compiled in Lean 4.36.0-rc2 against original recovered dependencies, local Git blob 4ee4617a0db6e0f41e62852d79995bafe2795392, axioms propext and Quot.sound; cover adds Classical.choice. All 25 physical completions are nonhalting. This is a new proof leaf, not a parent closure.

`Raw54RootOneRFChunk.lean` proves the original retained-side window composition theorem, used to bypass long-trace recursion limits; local checked blob abedb8623e4640059ff59293704c743413319c0f, standard axioms. The 41788-step translated-cycle witness has passed local Lean; generator and remaining assembly are forthcoming.

The 11 exception tables were checked against all 1094 roster tables and nine pending reductions under all 24 A/B-fixing permutations; no matches. This does not establish novelty relative to all public deciders. They are needed as exact checked leaves for the repository's internal disjoint proof cut.

## Six checked closures (2026-11-29)

All of the following are kernel-checked using Lean 4.36.0-rc2 and the coherent original dependency closure reconstructed from the accepted zeroLA child receipts. No new axioms beyond propext, Classical.choice and Quot.sound.

| Partial table (ordinary labels, concatenated triples) | Exact proof |
|---|---|
| 1RB---1RC0LB0RD1RE1LD0LE0RE1RF1LB1RA | SixCounter: arbitrary-depth six-digit carry |
| 1RB1RC1RC---0RD0RA1LD0LE0RC1RF1LE0LF | ThreeCounter: ternary seven-cell counter |
| 1RB0LD1RC0RE0RD---1LD0LE1LA1RF0RB0RA | Grammar: matched-block forward/backward sweeps |
| 1RB1LB1RC0LB0RD0RC1LD0LE0LF1RF1RA--- | Modulo: modulo-three run-length grammar, positive advance with 3 left and 2 right padding cells |
| 1RB0LA1RC1RD0RD0RE1LD0LE1LA1RF0RB--- | CycleA: 34878 entry, 6910 period, retained left side boundary 22 |
| 1RB1LC1RC---0RD0RE1LD0LE0LA1RF0RC--- | HardTwo: first F1 query at 591, 19 cycle children, 5 last-hole children, halt alternative accounted for by the canonical split |

The first five each cover 25 ordinary completions by nonhalting. HardTwo proves WeightedBound 100000 for 625 completions. These are disjoint cylinders; total 750 physical completions. The other discovery certificates still need source replay and composition, so neither this E1 parent nor Raw54 nor the global bound is claimed closed.

For HardTwo the two longest cycle witnesses are 49727+49130 (0RD) and 44252+4163 (0RF). The direct check exceeded local 4 GiB memory. The bank generator checks 128-step segments, 32 segments per module. Generic CycleJoinExact.cycle_from_exact avoids reducing the long trace in final simplification. The 0RD and 0RF root replays took 0.85 and 0.72 seconds respectively after checked banks were imported. The final HardTwo bound and cover compiled in 13.95 seconds, peak RSS 2541564 KiB. Exact checked source blob for HardTwo: 82ba8fbd3e766c346105ce5cd78bd4e817077e1c. CycleA generator reproduces source blob b8f59285388f5c96c36b0782dfd68b176f57afff exactly.

## Reproduction and remaining obligations

Run reproduce-discovery.sh in an empty working directory with the repository root and the 19 zeroLA accepted ZIPs (IDs in ../agent43-raw54-zeroLA/README.md). It regenerates the expanded bank, horizon cut, FAR mutation, period and gram discovery certificates with SHA256 checks. This is a saved discovery recipe, not an accepted source-gate receipt.

For explicit proof replay, use Lean 4.36.0-rc2 and the original coherent dependency closure on LEAN_PATH. Copy the Lean sources and cycle generators in this directory to a fresh workdir, run check-exceptions.sh with the absolute dependency directory. CycleA is regenerated by cycle_chunks.py; 0RD/0RF are regenerated by cycle_banks.py. The other proofs are explicit hand-written sources. PaddedMacroCounter and MacroStack are generic proof tools; no concrete new machine is claimed from MacroStack alone.

Remaining exceptional cylinders:
- 1RB0LD1RC1LA0RD0RE1LD0LE1RA1RF0RA--- (F1). Eleven finite A-to-A prefix rewrites; a complex counter/sweep with repeated 0111 on left and 1000 on right.
- 1RB1LF1RC---0RD0RE1LD0LE1RB1RF1RA0LF (B1). Repeated 1100011 right and 11110 left blocks, variable gaps; try paired inductive sweep grammar.
- 1RB0RD1RC0RE0RD---1LD0LE1RA1RF1LD0LF (C1). Run-length sweeps: for n>=1, the observed A macro 0 1^n 0 | 111 R -> 01 | 1^(n+1)00 R takes 3n+8 steps. Derive grammar with coupled left/right block multiplicities.

All three are one-hole tables. 75 physical completions remain among the exceptional set. The 482-bank FAR and periodic searches are untrusted until replayed. Integrate the six explicit closures via bounded leaves and the discovery certificates via the ordinary cut generator before claiming an E1=1RF parent theorem.
