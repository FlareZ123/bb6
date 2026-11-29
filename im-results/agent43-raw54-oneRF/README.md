# Raw54 whole-root E1=1RF

Parent `1RB---_1RC---_0RD---_1LD0LE_---1RF_------`, distinct from zeroLA/E0=1RF. First undefined query F0 after seven live moves; six initially unassigned transitions.

Discovery only: horizon-500 first-hole scan 47060 open leaves, 265369 last holes, 892427 cycles, 52385 splits; maximum weighted halt score 496. The 482-pattern bank (313 additional patterns harvested from accepted zeroLA receipts) resolves 46541 opens. At horizon 20000, another 43 close via cycles or last holes. Mutation finds FAR witnesses for 225 of the remaining 476, periodic stack abstraction 240 of the remaining 251, and aligned/sliding gram abstraction 2 of the 11. Of the nine left, one has a 34878+6910 translated-cycle witness, one has a 591-step two-hole split with 19 cycle children and five bounded last-hole children (longest cycle 49727+49130). Seven require exact unbounded proofs; see the current source work.

## First exact nonhalting result

`1RB---_1RC0LB_0RD1RE_1LD0LE_0RE1RF_1LB1RA` (A1 hole). `Raw54RootOneRFSixCounter.lean` proves arbitrary-length blank-start runs for every compatible completion. At the A section, the left stack is 0(11111)^k11001 and the right stack is a sequence of five-cell digits 00000,11100,01100,00010,11110,01110. The last digit carries in five moves, transferring one five-cell block to the left. Each other digit increments and restores k preceding zero blocks in 5k+14 or 5k+20 primitive steps. The proof does not assume a finite simulation bound; for each n, initial blank padding with n digits permits at least n macro steps. Its original-machine `never` and uniform `cover B` theorem compiled in Lean 4.36.0-rc2 against original recovered dependencies, local Git blob 4ee4617a0db6e0f41e62852d79995bafe2795392, axioms propext and Quot.sound; cover adds Classical.choice. All 25 physical completions are nonhalting. This is a new proof leaf, not a parent closure.

`Raw54RootOneRFChunk.lean` proves the original retained-side window composition theorem, used to bypass long-trace recursion limits; local checked blob abedb8623e4640059ff59293704c743413319c0f, standard axioms. The 41788-step translated-cycle witness has passed local Lean; generator and remaining assembly are forthcoming.

The 11 exception tables were checked against all 1094 roster tables and nine pending reductions under all 24 A/B-fixing permutations; no matches. This does not establish novelty relative to all public deciders. They are needed as exact checked leaves for the repository's internal disjoint proof cut.
