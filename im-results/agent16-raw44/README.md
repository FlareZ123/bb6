# Raw44: complete B1=0RC mathematical cover and remaining top-level branches

**Current scope:** All 25 C1 actions in the six-hole B1=0RC parent have source-checked mathematical weighted-bound arguments. Its parent join at bound 475 is still conditional on five representative Covers; the first wrapper build [46249121059](https://github.com/FlareZ123/bb6/actions/runs/46249121059) exposed a missing `BB6Coverage.Agent10ZipAudit` import, now fixed; the corrected source build is queued as [CI 46250904942](https://github.com/FlareZ123/bb6/actions/runs/46250904942). Separately, the six-hole B1=0LA parent has a hypothesis-free source-accepted Cover at bound 7,107 ([CI 46245520562](https://github.com/FlareZ123/bb6/actions/runs/46245520562), artifact 15304753907). The original seven-hole Raw44 parent remains open; no global canonical roster decrement is claimed. The top-level parent now has 132 depth-two, 2,708 depth-three, and 48,994 depth-four source-accepted nonhalting cycle cylinders, in addition to the five immediate nonhalting branches and halt; see [top-level depth-two through depth-four cycle certificates](top-level-depth-cycles.md) and [top-level proof and audit reduction](audit-reduction.md).


## 2026-11-29 late B1=0LB frontier progress

Ten new frozen canonical representatives have original-source, local Lean 4.36.0-rc2 proofs of universal nonhalting: 346, 589, 590, 631, 638, 653, 659, 665, 712, 716. Their combined local physical mass is 500. [Scanner invariants](phase-language-method.md) document the eight DFA proofs; [packed sweep checker](Agent16PackedSweep.lean), [346](Raw44Pump346.lean), and [638](Raw44Pump638.lean) document two independent growth proofs. The exact tables and accepted source hashes are registered in [the scanner registry](b1-0LB-agent16-scanner-registry.json).

The last frozen replay covered 696/723; adding five earlier accepted proofs (670,678,679,680,683) and these ten gives projected 711/723, with 12 remaining candidates (73,76,163,194,302,304,500,594,601,604,647,682). This is a set-difference projection, pending a new aggregate replay. Neither the B1=0LB Cover nor the entire Raw44 Cover is claimed.

The exact symbolic growth candidates [302](Raw44Pump302Chunked.lean) and [604](Raw44Pump604Chunked.lean) have source-level chunk witnesses, but monolithic checking exceeded memory, and chunked checking was killed (302) or timed out (604); no acceptance is claimed. [Independent-counter recurrence discovery](independent-counter-recurrences.md) handles 594/601/647 with three exact candidate transfers and a kernel-checked conditional induction theorem. These remain open until their entry and transfer certificates compile.


## Raw44 B1=0LA, C1=0RC: complete five-hole growth cylinder

The entire literal table `1RB---_1RC0LA_0RD0RC_1LD1LB_------_------` is universally nonhalting. It leaves A1, E0/E1 and F0/F1 free, so the result covers all 25^5 = 9,765,625 physical completions. The earlier B1=0LA probe (run 46188540377, artifact 15280119494) had exactly one unresolved leaf in this C1 child: the child itself. This resolves that whole child without further splitting.

In the original zipper representation (head included in the left list), the authentic orbit reaches state A with empty left list and right word `0 1^3` at step 7. Let F(n) denote the same state with right word `0 1^(3n+3)`. Two steps enter C; C erases the run of ones to its right, D fills the expanded run of zeros with ones, and D1/B1 restore A immediately left of the new zero. The exact return is F(n) → F(n+1) in 6n+13 live transitions, for every natural n. The two sweep lemmas use arbitrary untouched list tails. Consequently no compatible completion ever executes A1 or E/F.

[Raw44B10LAC10RCGrowth.lean](Raw44B10LAC10RCGrowth.lean) proves the recurrence, `BB6.Agent16Raw44B10LAC10RC.never`, and `cover (B : Nat) : Cover (WeightedBound B) table` for every B. Local Lean 4.36.0-rc2 accepted the exact source blob b3a133034934c1a905e3100093972252bfbf0b9a against accepted dependency artifact 15220979453; the SweepPumping source blob is e518c288ecdf5c96890ad64b5971f5c2f18a2106, matching the repository. Axiom profiles: never [propext, Quot.sound]; cover [propext, Classical.choice, Quot.sound]. This is an original-source local proof, not a CI acceptance or a complete B1=0LA Cover. The other C1 branches remain separate obligations.

## Raw44 B1=1LC: complete six-hole Cover, bound 389

The first-use quotient has 160,661 nodes (6,695 splits, 117,687 cycles, 5,364 state-closed leaves, 28,074 last-hole leaves, 2,701 n-gram leaves, 140 residual representatives). Before residual classification the physical mass was 31,000 of 244,140,625. Every one of the 140 residual representatives now has a concrete witness: 123 AutoPump, 14 direct FAR (12 exhaustive d≤5 and two seeded d=6), one width-14 n-gram, one previously proved counter (Raw44B1LC96Counter), one translated cycle (362,170,left,-2). The full unquotiented 280 hard tables have 246 repaired pumping certificates, 28 direct FAR certificates, two deep n-grams, two long cycles and two counter conjugates. All 246 pumping proofs, all 28 FAR proofs and both deep n-grams compiled locally with standard axioms; the canonical counter source compiled too. The noncanonical counter conjugate is handled by the canonical state quotient. The previous artifact 15282470444 serialized flattened integer words, lost primitive-step ordering and used incorrect pump costs. Correct serialization retains literal strings, starred repeat words, exact costs and interleaved primitive actions, and encodes holes as 24.

The compact [canonical witnesses](1LC-closed-witnesses.json.gz) and [source generator](reproduce_b1lc.py) regenerate a complete canonical cut, with weighted bound 389 (maximum first query 383 + 6). **Local original-source Lean 4.36.0-rc2 accepted all 166 final modules**, including `BB6.Agent16Raw44B1LCClosed.cover` with axioms [propext, Classical.choice, Quot.sound]. Final assembler blob 3feb6c856e92acf9bf043e752619236c85703d4b. The four memory-killed parts were split at theorem boundaries and rebuilt successfully. See [complete Cover theorem](../../results/2026-11-29-raw44-b1lc-cover-agent16.md). The separate source-closure gate [46233093681](https://github.com/FlareZ123/bb6/actions/runs/46233093681) was dispatched on commit d2a3b3e; it completed successfully at 06:44:30 UTC (artifact 15299009527). No global roster reduction claimed. The generator checks equality between residual tables and retained witnesses; Lean independently verifies the certificates, quotient branching, and closure. Run `python im-results/agent16-raw44/reproduce_b1lc.py /tmp/raw44-1lc-closed` then compile `Raw44B1LCClosedAssembled.lean` using the existing source-closure tool.


## B1=0LA: complete literal-child certificates

At the B1=0LA parent `1RB---_1RC0LA_0RD---_1LD1LB_------_------`, C1 is first queried after 9 live steps. The local original-source Lean 4.36.0-rc2 checks now establish the following disjoint five-hole cylinders (each has 9,765,625 physical completions):

| C1 | Weight bound | Checked theorem |
|---|---:|---|
| 0LC, 0LD, 0RB, 1LC, 1LD | any | `Raw44B10LAC1Easy.cover_*`, translated cycles |
| 0RC | any | `Raw44B10LAC10RC.cover`, growth invariant |
| halt | 15 | `Raw44B10LAC1Easy.halt_bound` |
| 1LB | 135 | `BB6.Agent16Raw44B10LAC11LBClosed.cover` |
| 0LA | 70 | `BB6.Agent16Raw44B10LAC10LAClosed.cover` |
| 0LB | 86 | `BB6.Agent16Raw44B10LAC10LBClosed.cover` |
| 1RD | 87 | `BB6.Agent16Raw44B10LAC11RDClosed.cover` |
| 1RB | 130 | `BB6.Agent16Raw44B10LAC11RBClosed.cover` |
| 1LA | 174 | `BB6.Agent16Raw44B10LAC11LAClosed.cover` |
| 0RA | 680 | `BB6.Agent16Raw44B10LAC10RAClosed.cover` |
| 0RD | 358 | `BB6.Agent16Raw44B10LAC10RDClosed.cover` |
| 1RA | 309 | `BB6.Agent16Raw44B10LAC11RAClosed.cover` |

The 1LB canonical cut (6,021 nodes; 2 residual representatives) and 0LA cut (10,317 nodes; no hard residuals) passed every generated module including their final hypothesis-free Cover. The complete source generator [reproduce_b1lc.py](reproduce_b1lc.py) now supports `--b1 0LA --c1 <instruction>` and optional `--witnesses <file>`; for 1LB use [0LA-1LB-witnesses.json](0LA-1LB-witnesses.json). The exact 0LA/1LB residuals have explicit AutoPump certificates (entry 18; return costs 12n+21 and 18n+25). The formal wrappers have only propext, Classical.choice, Quot.sound. The 0LB cut (7,389 nodes; no hard residuals) also passed all six generated modules including the final Cover at bound 86. The 1RD cut has no hard residuals; all seven modules passed at bound 87. The 1RB cut (26 pumping witnesses) passed all 22 modules at bound 130. The 1LA cut (20 pumping and four FAR witnesses) passed all 16 modules at bound 174.

Three additional C1 cuts are fully accepted, with complete retained witness inventories:

| C1 | Canonical nodes | Pump | FAR | Cycle | Checked bound |
|---|---:|---:|---:|---:|---:|
| 0RD | 9885 | 53 | 0 | 1 | 358 |
| 0RA | 10389 | 53 | 4 | 0 | 680 |
| 1RA | 13533 | 58 | 5 | 0 | 309 |

Their witness files are `0LA-{1LA,1RB,0RD,0RA}-witnesses.json.gz` (commit a587086) and `0LA-1RA-witnesses.json.gz` (commit 53807f3, blob 3a9b3bcf653cff44535d193a8f30714dde59213a). Use the general emitter with `--witnesses` and `--module-nodes 650`. All three displayed inventories are end-to-end kernel accepted (33, 20 and 24 modules respectively). The 0RD translated-cycle witness is entry 238, period 180, left, boundary 0; the 0RA FAR exceptions include size-7 and size-6 DFAs. All 25/25 C1 cylinders now have proofs. The kernel-checked [parent join](Raw44B10LAJoin.lean) integrates the first eleven outcomes, and the accepted [further join](Raw44B10LAJoinFurther.lean) reduces the six-hole parent to eight representative Covers: 0RA, 0RD, 1RA, 1RC, 0LE, 0RE, 1LE and 1RE. All eight representatives are independently accepted. The hypothesis-free `BB6.Agent16Raw44B10LAClosed.complete_cover` is now source-accepted in [Lean 4.36.0-rc2 CI run 46245520562](https://github.com/FlareZ123/bb6/actions/runs/46245520562), artifact 15304753907, as `Cover (WeightedBound 7107) parent`; this closes all 25^6 = 244,140,625 physical completions of the B1=0LA six-hole parent. A new [top-level conditional join](Raw44TopJoinB10LA.lean) now combines B1=0LA, B1=0RB and B1=0RC with the accepted B1=0RD, B1=1RC and B1=1LC Covers, leaving exactly nine literal B1 child-Cover hypotheses for the seven-hole Raw44 parent. The 10-premise predecessor run [46249034264](https://github.com/FlareZ123/bb6/actions/runs/46249034264) was cancelled after 24 minutes of source compilation to prioritize the B1=0RC parent closure; it produced no accepted result. The corrected B1=0RC wrapper is queued in [CI 46250904942](https://github.com/FlareZ123/bb6/actions/runs/46250904942). The 9-premise workflow is wired to consume that run's artifact if successful. Neither top-level interface is accepted yet. The seven-hole Raw44 parent remains open; no Canonical38 decrement is claimed. Exact membership of this parent in `Raw112Canonical38AfterRaw39.roster38` is being probed in `Raw44Canonical38MembershipProbe.lean`; run 46249948830 exposed missing generated `Raw39LAComplete` source; after adding its generator, run 46250211190 exposed an ambiguous `FastBiDFA`; after selecting the `agent32-raw59` source, run 46250341624 reached a missing generated `Raw39LBComplete` source. The LA generator and explicit `FastBiDFA=im-results/agent32-raw59/FastBiDFA.lean` override are present. Pause retries until the LB source-generation path is identified. No membership conclusion is available.

Parent (canonical manifest Raw44): `1RB---_1RC---_0RD---_1LD1LB_------_------`. Here we study B1=0RC, C1=0RA, namely `1RB---_1RC0RC_0RD0RA_1LD1LB_------_------`.

Run `node discover.cjs`. The committed `0RC-0RA.json` records the result: 12,601 nodes, 525 first-hole splits, 2,096 last-hole finite-query leaves, 9,880 translated lassos, 96 sparse n-gram closures, four one-hole residuals. Mass by category: 570,525 halt-at-split; 52,400 last-hole; 9,128,200 lasso; 14,400 n-gram; 100 residual. Sum 9,765,625 = 25^5. Maximum live time to any first hole is 369. A last-hole ordinary assignment cannot halt since every slot is then ordinary. The weighted first-one convention adds at most 6 to the live time (halt query and blank delay). The complete original-source child Cover at bound 375 was accepted by [CI 46107243916](https://github.com/FlareZ123/bb6/actions/runs/46107243916).

Directional lasso justification: for an observed segment with same control state and head displacement d >= 0, let m be the minimum visited head position. Exact equality of the two tape half-lines from m and m+d, relative to the respective head positions, permits replay translated by d, indefinitely. The next required half-line lies inside the previous matched half-line; the finite segment does not read outside it. The leftward case is symmetric. Equality is checked by full one-sided BigInt stacks and a finite prefix of the other stack; d=0 also works. Sparse n-gram fixed-point search uses the same stack abstraction as agent47-raw111-cut/ngram_sparse.cpp: the head symbol is separate, every (k+1)-bit window on each stack is admitted by that side's edge relation, a push adds its new boundary window and a pop removes one. Abstract successors for all admitted pop continuations are closed, and no reached control/head pair has an undefined instruction. Initial blank stacks are admitted. A cutoff or failed closure never classifies a machine. This is a finite certificate-generation algorithm, not a kernel-checked certificate.

## Four residuals, two representatives

M1 = `1RB0LE_1RC0RC_0RD0RA_1LD1LB_0LF---_1LA1LB`
M2 = `1RB1RE_1RC0RC_0RD0RA_1LD1LB_---0RF_0RC0RE`

The other two listed in the JSON are exactly their E/F state renamings, which fix the start A. All four can be decided without guessing unbounded behavior.

Write an E configuration as (L,R), where L is nearest-first and excludes the head, R is nearest-first and includes it, and finite displayed words are zero-padded. For M1 use arbitrary infinite tails alpha,beta in the following exact E-to-E rewrites; the listed cost counts ordinary moves. The only E instruction used is E0.

| Rule | Input L prefix | Input R prefix | Output L prefix | Output R prefix | Cost |
|---|---|---|---|---|---:|
| 1 | 001 | 00 | 0 | 0011 | 12 |
| 2 | 010 | 0 | empty | 0010 | 3 |
| 3 | 11 | 0010011 | 1101100 | 00 | 11 |
| 4 | 000 | 00 | 1 | 0011 | 12 |
| 5 | 10 | 0011 | 1101 | 00 | 8 |
| 6 | 11 | 0010000 | 001100 | 001 | 16 |
| 7 | 11 | 0011 | 1100 | 00 | 8 |

Each prefix pair bounds the entire visited tape segment. The tails alpha,beta are unchanged and appended to the corresponding output prefixes. The local checker in this directory rejects any read outside the input window and checks the final window and head. No unknown transition is executed.

Define U = 01100 and V = 00. Define [k0,...,km] to be R = concatenation of blocks 00 followed by 2*k_i+1 ones, then infinite zeros. Let A(n) be L=1101 with R=[0,1^n] (n entries of value 1); B(n) be L=11011 with the same R. Let base b be 01 for A, 011 for B.

For either base, repeat rule 3 n times: (11 base,[0,1^n]) becomes (11 U^n base,[0]). Rules 6,1,2 in sequence change it to (0 U^n base,[0,1]). Each pair 1,2 removes one U from the left and inserts one value-1 block on the right. Thus after 26n+31 moves the configuration is (0 base,[0,1^(n+1)]).

For base 01, rules 1,4,5,7 in sequence yield (11 V 01,[0,1^(n+1)]). Repeat the same drain with n+1 in place of n, keeping V 01 as the base. This yields (0 V 01,[0,1^(n+2)]). Rules 4,5 produce B(n+2). The total cost from A(n) is 52n+148.

For base 011, rules 1,2,4,5 instead yield A(n+2), in 26n+66 total moves.

Blank reaches E with L all zeros, R=001 padded, at time 9. Rules 4,5 give A(0) at time 29. Consequently A(n) -> B(n+2) -> A(n+4) for every n>=0; the increasing positive-time sequence is infinite. M1 never queries E1.

For M2, blank reaches E at time 9 with L=10 and R=1, both zero-padded. At E define C(n) by L=10 1^n and R=1^(2n+1), both zero-padded. E1=0RF, F1=0RE erase n pairs, leaving E on the final 1. E1 erases this and moves right to F0; F0 then C0 move right to D0. D0 writes a contiguous block of 2n+4 ones while moving left across the blank interval, reaches D1 at the original left marker, and D1 goes left to B0. B0 writes 1 and moves right to C1, which erases the marker and moves right to A1; A1 moves right to E, leaving the first two cells of the new left stack 10 and n+1 trailing ones. The new right block has 2n+3 ones. This gives C(n)->C(n+1) in 4n+11 moves for every n>=0; only E1 is used. M2 never queries E0. (The precise count of D0 steps is 2n+4; the control/tape trace checker can independently replay instances.)

These explicit inductions settle the four exceptional tables, including all ordinary and halt completions because their holes are never queried. The four growth modules were individually source-accepted (M1: [46106975907](https://github.com/FlareZ123/bb6/actions/runs/46106975907), M1Swap: [46106979259](https://github.com/FlareZ123/bb6/actions/runs/46106979259), M2: [46106710160](https://github.com/FlareZ123/bb6/actions/runs/46106710160), M2Swap: [46106713615](https://github.com/FlareZ123/bb6/actions/runs/46106713615)). The complete 12,601-node first-hole tree, all 96 n-gram closures and the four symbolic residuals were assembled into the original-source theorem `Cover (WeightedBound 375) parent` in [CI 46107243916](https://github.com/FlareZ123/bb6/actions/runs/46107243916). The JavaScript search is not trusted: the emitted `zipCheck` tree and certificate witnesses are checked by Lean. The full Raw44 parent remains open.

## Additional B1=0RC, C1=0LA child

The exact first-hole partition in [0RC-0LA.json](0RC-0LA.json) has 18,841 nodes, maximal first query time 120, and two E/F-conjugate residual tables of mass 25 each. The blank-root recurrence is `T(n) -> T(n+1)` in `16n+23` moves from entry time 12. Both representative and conjugate growth modules passed original-source CI ([M3 46106387271](https://github.com/FlareZ123/bb6/actions/runs/46106387271), [M3Swap 46106454402](https://github.com/FlareZ123/bb6/actions/runs/46106454402)); the complete generated first-hole tree and both residual proofs were assembled as `Cover (WeightedBound 126) parent` in [CI 46107124798](https://github.com/FlareZ123/bb6/actions/runs/46107124798). See the [full recurrence dossier](0RC-0LA-proof.md).

## Additional B1=0RC, C1=0RE child (28 November)

The independently reproducible first-hole partition for `C1=0RE` has **27,265 nodes**, 22,686 translated cycles, 214 sparse n-gram leaves and **four exceptional partial tables** of physical mass **700** (25+25+25+625). The four exact blank-root return costs are `40n+61`, `12n+41`, `16n+35`, and `8n+33`, with entry times 29, 49, 18, and 63 respectively. The four recurrence modules passed original-source Lean 4.36.0-rc2 and the axiom gate: M7 [46104882632](https://github.com/FlareZ123/bb6/actions/runs/46104882632), M4 [46105172131](https://github.com/FlareZ123/bb6/actions/runs/46105172131), M6 [46105351870](https://github.com/FlareZ123/bb6/actions/runs/46105351870), M5 [46105492096](https://github.com/FlareZ123/bb6/actions/runs/46105492096). The complete first-hole tree, all 214 n-gram certificates and four symbolic residuals were assembled into `Cover (WeightedBound 211) parent` in [CI 46107082911](https://github.com/FlareZ123/bb6/actions/runs/46107082911). See the [precise proof and partition dossier](0RC-0RE-proof.md). This is a source-accepted five-hole child, not the seven-hole Raw44 parent.


## Cross-agent B1=0RC, C1=1RA child

Agent8's [source emitter](../agent8-raw44/emit_c1ra_closed.cjs) composes the six hard one-hole residuals of the C1=1RA conditional tree. Three representatives have exact blank-root entries at step 53 and growth laws `20n+56`, `22n+58` and `24n+60`; the other three are literal E/F-renaming conjugates. The generated theorem `BB6.Agent8Raw44C1RAClosed.parent_cover : Cover (WeightedBound 211) parent` passed the original-source gate in [CI 46144122176](https://github.com/FlareZ123/bb6/actions/runs/46144122176). This closes the C1=1RA whole child; it does not close the seven-hole Raw44 parent.


## C1=0LE and C1=0LF Covers source-accepted

The five-hole C1=0LE child has a reproducible 33,721-node partition with 45 hard residuals of total mass 19,125; the other 9,746,500 completions are classified by halts, translated cycles, last-hole checks and n-gram certificates. All 45 residual nonhalting proofs passed the original-source Lean kernel and axiom audit in [CI run 46166705089](https://github.com/FlareZ123/bb6/actions/runs/46166705089). The complete C1=0LE Cover (WeightedBound 373), together with the E/F-renamed C1=0LF Cover at the same bound, passed full source compilation and axiom audit in [CI run 46167386448](https://github.com/FlareZ123/bb6/actions/runs/46167386448). The exact counts and reproducible generator are in [0RC-0LE-frontier.md](0RC-0LE-frontier.md), [prepare_0le_autopump.py](prepare_0le_autopump.py) and [Raw44C1LEFESymmetry.lean](Raw44C1LEFESymmetry.lean). The theorem-level synthesis is in the [20/25 Raw44 result](../../results/2026-11-28-raw44-b1rc-20-c1-children-agent16.md).
