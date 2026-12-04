# Raw54 whole-root E1=1RF

Parent `1RB---_1RC---_0RD---_1LD0LE_---1RF_------`, distinct from zeroLA/E0=1RF. First undefined query F0 after seven live moves; six initially unassigned transitions.

**Complete parent source acceptance (2026-12-04):** [Run 47288825386](https://github.com/FlareZ123/bb6/actions/runs/47288825386), job one-rf-join, passed the pinned Lean source replay, exact parent composition, and transitive axiom audit. The unconditional theorem is `BB6.Agent43.Raw54RootOneRF.Joined.cover : Cover (WeightedBound 100000) table`, with zero residuals and exact parent stated above. This covers all 25^6 = 244,140,625 physical completions, including the F0 halt alternative. Artifact [15818836908](https://github.com/FlareZ123/bb6/actions/runs/47288825386/artifacts/15818836908), `raw54-one-rf-joined`, SHA-256 `a83c315b78b6b8d006d8eb79191d16ccb1c0ffd022be2e98618060e3c50d8554`, source head `2c6ba21944a4b53d7190f4e6d93520c31506c8da`. The two earlier branch gates and conditional parent join are superseded.

The successful exact F0 branch receipts are run 46714595477 for indices 0, 4, 21, and run 46717059641 for every other index 0..23. The final join consumes the original frozen preparation 46329771233 and independently checked source/olean dependencies. No census, certificate discovery, or per-child source search was repeated. This is a whole E1 child theorem, not a closed Raw54 root or global Canonical37 decrement.

Discovery only: horizon-500 first-hole scan 47060 open leaves, 265369 last holes, 892427 cycles, 52385 splits; maximum weighted halt score 496. The 482-pattern bank (313 additional patterns harvested from accepted zeroLA receipts) resolves 46541 opens. At horizon 20000, another 43 close via cycles or last holes. Mutation finds FAR witnesses for 225 of the remaining 476, periodic stack abstraction 240 of the remaining 251, and aligned/sliding gram abstraction 2 of the 11. Of the nine left, one has a 34878+6910 translated-cycle witness, one has a 591-step two-hole split with 19 cycle children and five bounded last-hole children (longest cycle 49727+49130). Seven required exact unbounded proofs; all now have kernel-checked mathematical witnesses.

## First exact nonhalting result

`1RB---_1RC0LB_0RD1RE_1LD0LE_0RE1RF_1LB1RA` (A1 hole). `Raw54RootOneRFSixCounter.lean` proves arbitrary-length blank-start runs for every compatible completion. At the A section, the left stack is 0(11111)^k11001 and the right stack is a sequence of five-cell digits 00000,11100,01100,00010,11110,01110. The last digit carries in five moves, transferring one five-cell block to the left. Each other digit increments and restores k preceding zero blocks in 5k+14 or 5k+20 primitive steps. The proof does not assume a finite simulation bound; for each n, initial blank padding with n digits permits at least n macro steps. Its original-machine `never` and uniform `cover B` theorem compiled in Lean 4.36.0-rc2 against original recovered dependencies, local Git blob 4ee4617a0db6e0f41e62852d79995bafe2795392, axioms propext and Quot.sound; cover adds Classical.choice. All 25 physical completions are nonhalting. This is a new proof leaf, not a parent closure.

`Raw54RootOneRFChunk.lean` proves the original retained-side window composition theorem, used to bypass long-trace recursion limits; local checked blob abedb8623e4640059ff59293704c743413319c0f, standard axioms. The 41788-step translated-cycle witness has passed local Lean; generator and remaining assembly are forthcoming.

The 11 exception tables were checked against all 1094 roster tables and nine pending reductions under all 24 A/B-fixing permutations; no matches. This does not establish novelty relative to all public deciders. They are needed as exact checked leaves for the repository's internal disjoint proof cut.

## Nine checked exceptional closures

All of the following are kernel-checked using Lean 4.36.0-rc2 and the coherent original dependency closure reconstructed from the accepted zeroLA child receipts. No new axioms beyond propext, Classical.choice and Quot.sound.

| Partial table (ordinary labels, concatenated triples) | Exact proof |
|---|---|
| 1RB---1RC0LB0RD1RE1LD0LE0RE1RF1LB1RA | SixCounter: arbitrary-depth six-digit carry |
| 1RB1RC1RC---0RD0RA1LD0LE0RC1RF1LE0LF | ThreeCounter: ternary seven-cell counter |
| 1RB0LD1RC0RE0RD---1LD0LE1LA1RF0RB0RA | Grammar: matched-block forward/backward sweeps |
| 1RB1LB1RC0LB0RD0RC1LD0LE0LF1RF1RA--- | Modulo: modulo-three run-length grammar, positive advance with 3 left and 2 right padding cells |
| 1RB0LA1RC1RD0RD0RE1LD0LE1LA1RF0RB--- | CycleA: 34878 entry, 6910 period, retained left side boundary 22 |
| 1RB1LC1RC---0RD0RE1LD0LE0LA1RF0RC--- | HardTwo: first F1 query at 591, 19 cycle children, 5 last-hole children, halt alternative accounted for by the canonical split |
| 1RB0RD1RC0RE0RD---1LD0LE1RA1RF1LD0LF | RunLengthPump: three-phase expanding sweep, 4707-step blank entry, arbitrary block count |
| 1RB1LF1RC---0RD0RE1LD0LE1RB1RF1RA0LF | PairedSweep: 16-phase two-counter expanding sweep, 1810-step blank entry |
| 1RB0LD1RC1LA0RD0RE1LD0LE1RA1RF0RA--- | BinaryCarry: all-depth binary carry with ten terminal types and a four-phase expanding epoch |

Eight one-hole cylinders each cover 25 ordinary completions by nonhalting. HardTwo proves WeightedBound 100000 for 625 completions. These are disjoint cylinders; total 825 physical completions. The non-exception discovery certificates are incorporated into the frozen prepared cut. The entire E1 parent has now been source-accepted as above. Raw54 and the global bound remain conditional.

For HardTwo the two longest cycle witnesses are 49727+49130 (0RD) and 44252+4163 (0RF). The direct check exceeded local 4 GiB memory. The bank generator checks 128-step segments, 32 segments per module. Generic CycleJoinExact.cycle_from_exact avoids reducing the long trace in final simplification. The 0RD and 0RF root replays took 0.85 and 0.72 seconds respectively after checked banks were imported. The final HardTwo bound and cover compiled in 13.95 seconds, peak RSS 2541564 KiB. Exact checked source blob for HardTwo: 82ba8fbd3e766c346105ce5cd78bd4e817077e1c. CycleA generator reproduces source blob b8f59285388f5c96c36b0782dfd68b176f57afff exactly.

## C1-hole exact unbounded sweep

[Raw54RootOneRFRunLengthPump.lean](Raw54RootOneRFRunLengthPump.lean), commit f99826820e32ce253fc0c9dfdc22f4455171064d, passed the original-source [Lean audit 46317966145](https://github.com/FlareZ123/bb6/actions/runs/46317966145). The table is `1RB0RD1RC0RE0RD---1LD0LE1RA1RF1LD0LF`; the only undefined row is C1. At the recurrent A0 section, the nearest-first left tail is H=11111 and the right tail is P U^5 V^m T0, where m>=1, P=1111100, U=111001100, V=11100111111001100, T0=1111001001. Exact blank entry is 4707 steps. Three phases cost 480+116m, 466+116m, 542+116m, giving epoch cost 1488+348m and increasing m by one. Arbitrary-tail equations require six left and eleven right blank cells per epoch; choosing enough initial zero padding yields arbitrarily long defined runs on the original infinite blank tape. The finite prefix has 48 rfl-checkable chunks. The uniform `BB6.Agent43.Raw54RootOneRF.RunLengthPump.cover B` theorem uses only standard Lean axioms and is valid for every B. This eliminates one of the three previous exceptional leaves, not the entire E1=1RF parent.

## B1-hole exact paired sweep

[Raw54RootOneRFPairedSweep.lean](Raw54RootOneRFPairedSweep.lean), commit d1c6e7b4579dc5d00e9e5436b04dc323f461482d, passed the original-source [Lean audit 46319510609](https://github.com/FlareZ123/bb6/actions/runs/46319510609). The table is `1RB1LF1RC---0RD0RE1LD0LE1RB1RF1RA0LF`; only B1 is undefined. At A0, the nearest-first left tail is 1 and the right tail is P U^a 0^12 11 U^b 0^10 1111, where P=0011000000011 and U=00011. The 1810-step blank entry has (a,b)=(4,0). Sixteen phases cost 3596+352a+184b steps, transform (a,b) to (a+8,b+2), and require 32 left and 18 right padding cells. Three elementary block sweeps and five types of paired phases are proved for arbitrary counts and tails. The original-source `BB6.Agent43.Raw54RootOneRF.PairedSweep.cover B` holds for every B. This is an unbounded nonhalting proof for all 25 compatible physical completions.

## Reproduction and remaining obligations

Run reproduce-discovery.sh in an empty working directory with the repository root and the 19 zeroLA accepted ZIPs (IDs in ../agent43-raw54-zeroLA/README.md). It regenerates the expanded bank, horizon cut, FAR mutation, period and gram discovery certificates with SHA256 checks. This is a saved discovery recipe, not an accepted source-gate receipt.

For explicit proof replay, use Lean 4.36.0-rc2 and the original coherent dependency closure on LEAN_PATH. Copy the Lean sources and cycle generators in this directory to a fresh workdir, run check-exceptions.sh with the absolute dependency directory. CycleA is regenerated by cycle_chunks.py; 0RD/0RF are regenerated by cycle_banks.py. The other proofs are explicit hand-written sources. PaddedMacroCounter and MacroStack are generic proof tools; no concrete new machine is claimed from MacroStack alone.

## Final F1 exceptional cylinder — exact source-accepted proof

`1RB0LD1RC1LA0RD0RE1LD0LE1RA1RF0RA---`: [F1BinaryCarry.md](F1BinaryCarry.md) gives an exact unbounded binary-carry grammar with ten terminal types, a 700-step blank entry, and a four-phase epoch of cost 323+104n+c(s). Every epoch grows n by two and requires eight left and at most five right blank cells. The [finite-window checker](verify-f1-binary-carry.mjs) checked all twenty literal arbitrary-tail identities. The inductive argument gives nonhalting for all 25 compatible completions. [Raw54RootOneRFBinaryCarry.lean](Raw54RootOneRFBinaryCarry.lean), commit 33c50d38188b7490c7dc5d67d7d9ae334aa44247, passed the original-source [Lean audit 46328944768](https://github.com/FlareZ123/bb6/actions/runs/46328944768), compiled artifact 15337256787. Its uniform theorem BB6.Agent43.Raw54RootOneRF.BinaryCarry.cover B covers every compatible completion. All nine exceptional witnesses, accounting for 825 physical completions, are now kernel-checked. The ordinary FAR and periodic certificates have now been consumed in the accepted parent composition above. No global decrement is claimed.
