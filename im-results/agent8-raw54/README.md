# Raw54: root child coverage status

Parent `1RB---_1RC---_0RD---_1LD0LE_------_------`. E1 is the next hole. Twelve source-accepted E1 children below are disjoint cylinders: the original eight, plus 0LB, 1LC, 1RB, and 1RD. The four additional whole-child Covers have weighted upper bounds 2,000,000, 100,000, 100,000, and 100,000 respectively. The current root cut leaves eight explicit residual children: 0LA, 1LA, 1RA, 1LB, 1LE, 0LF, 1LF, and 1RF. The rootEightFrontier consumer is in CI run 46310808875 (queued at last check; runs 46308117624 and 46309520400 failed in preflight/artifact packaging, and 46309805757 exposed a legacy source-copy recovery bug); see [the current handoff](next/README.md) for the exact repair and artifact inputs. Four direct-cycle branches (0LC, 0LD, 0RD, 1LD) are handled by the root composition. Agent43 separately reports a whole-parent E1=0LA Cover at 100,000, with its coherent source-gate run 46310166618 pending; do not count it until accepted, but it could remove 0LA from the residual list. No global roster change follows from these child results alone.

| E1 | Weighted bound (exact except 1RD) | Accepted source run | Artifact |
|---|---:|---:|---:|
| 0LE | 39447 | [46089155933](https://github.com/FlareZ123/bb6/actions/runs/46089155933) | 15241480930 |
| 0LB | 2000000 | [46275815213](https://github.com/FlareZ123/bb6/actions/runs/46275815213) | 15316089134 |
| 0RA | 27669 | [46078961045](https://github.com/FlareZ123/bb6/actions/runs/46078961045) | 15239307204 |
| 0RB | 12634 | [46087618052](https://github.com/FlareZ123/bb6/actions/runs/46087618052) | 15243964279 |
| 0RC | 623 | [46088429391](https://github.com/FlareZ123/bb6/actions/runs/46088429391) | 15242228730 |
| 0RE | 4076 | [45960006400](https://github.com/FlareZ123/bb6/actions/runs/45960006400) | 15183587278 |
| 0RF | 840 | [45960012324](https://github.com/FlareZ123/bb6/actions/runs/45960012324) | 15184007689 |
| 1LC | 100000 | [46253380712](https://github.com/FlareZ123/bb6/actions/runs/46253380712) | 15307660943 |
| 1RB | 100000 | [46306056401](https://github.com/FlareZ123/bb6/actions/runs/46306056401) | 15328775543 |
| 1RC | 1847 | [46122232071](https://github.com/FlareZ123/bb6/actions/runs/46122232071) | 15254946492 |
| 1RD | 100000 | [46228050992](https://github.com/FlareZ123/bb6/actions/runs/46228050992) | 15297620000 |
| 1RE | 8212 | [46103257412](https://github.com/FlareZ123/bb6/actions/runs/46103257412) | 15252591144 |

The 0LE artifact SHA256 is `766b74af87a0dfd06f46ba1aed87e82ecf45f7873c79868c607e4fc9c488f9da`. Its exact-source theorem exports are `BB6.Agent8Raw54.e1_complete`, `.e1_attained`, `.e1_exact_threshold`. The other accepted exports and artifacts are in [E1RA_RB.md](E1RA_RB.md), [E1RC.md](E1RC.md), [E1RE_RF.md](E1RE_RF.md), and [E1OneRC.md](E1OneRC.md). The maximum of the original eight base-child thresholds is 39447; the additional 0LB, 1LC, 1RB, and 1RD Covers lift the common root bound to 2,000,000. [Raw54RootCompose.lean](Raw54RootCompose.lean) expresses the root coverage interface. [Raw54RootEightCut.lean](Raw54RootEightCut.lean) enumerates twelve outstanding children after the eight designated branches, and its conditional theorem passed [original-source Lean 4.36.0-rc2](https://github.com/FlareZ123/bb6/actions/runs/46120162657), with only standard axioms. [Raw54RootEightClosed.lean](Raw54RootEightClosed.lean) is the identity-checked proof consumer of all eight child certificates; [compose_root8.py](compose_root8.py) is its artifact merge/audit driver. The complete eight-child consumer passed original-source Lean 4.36.0-rc2 in [run 46128737867](https://github.com/FlareZ123/bb6/actions/runs/46128737867), producing artifact `raw54-root8-conditional-source-audit` ID **15257282243**, SHA-256 `297507417131f95efa52230030f704f6e8232cd388ec3b1cc29bccba55316c1c`. The accepted eight-child root theorem has twelve explicit residual E1 child Cover hypotheses; the separately accepted 1RD theorem discharges one at a higher weighted bound. This is still a conditional root statement, not an unconditional Raw54 Cover.

Eight non-cycle root children remain without accepted whole-child Covers: 0LA, 1LA, 1RA, 1LB, 1LE, 0LF, 1LF, and 1RF. E1=1RC is now source-accepted: repair run 46122232071 compiled the interrupted shard by subdivision, assembled all source slices, and kernel-checked the exact bound 1847. The historical sub-child dossier below predates the successful 0LE assembly; its older pending flags are superseded by that accepted parent certificate.

## E1=1RD: complete source-accepted child Cover

The eleven heavy E0 branches, thirteen direct FAR branches and halt alternative have been assembled in `BB6.Agent8Raw54.ChoiceRootClosed.cover`. [Run 46228050992](https://github.com/FlareZ123/bb6/actions/runs/46228050992) passed original-source Lean and the standard-axiom gate, producing artifact 15297620000. The accepted weighted upper bound is 100,000; exactness is not claimed. The next root integration should lift the eight-child result to this bound and discharge 1RD. See [E1OneRD.md](E1OneRD.md) for reproducibility.

Raw54 is a retained global candidate; no global roster reduction follows from a child bound. Agent43 owns the independent E1=0LA line.

## Historical E1=0LE sub-child research

The material below is retained for the underlying derivations and certificate methods. Older pending descriptions refer to the historical research stage; the source-accepted 0LE parent in the opening table supersedes those pending statuses.

---

# Raw54 E1=0LE, E0=1LB: five-hole child reduction

Canonical raw54: `1RB---_1RC---_0RD---_1LD0LE_------_------`.
The current child is `1RB---_1RC---_0RD---_1LD0LE_1LB0LE_------`.
First-hole enumeration gives 1,515 split, 25,133 cycle, 8,567 last-hole and 1,146 open nodes (25^5 raw completions); observed maximum weighted halt 451. **The full child audit has not passed original-source Lean.** No global roster cut follows.

Of 1,146 open nodes, 1,065 have FAR candidates (1,058 frozen-bank hits, seven additional hits), 49 have affine sweep proofs, eight have arbitrary-tail strong-induction proofs, eleven have sparse n-gram certificates, and all thirteen formerly unresolved one-hole tables now have new exact recurrence proofs. [unresolved.txt](unresolved.txt) is empty; this is the generated candidate ledger, not yet an accepted coverage theorem. The 49 affine, eight strong-induction and eleven n-gram witnesses were previously compiled against original sources from raw117 artifact 14997867504, source revision 988705d0e0d7de1b736777b1b66b324115d75fdb. All thirteen new nonhalting statements compile locally using the relevant original source definitions and transport lemmas extracted from Frontier, RootShift, SparseZipper, SweepPumping and Raw54Return. The full repository import closure and child audit remain pending.

## Two-leaf counter invariant

[Raw54Pair.lean](Raw54Pair.lean) handles IDs 2 and 72 (zero-based in the 88 original bank misses), which differ only at C1:
- 2: `1RB0RF_1RC1RA_0RD0LB_1LD0LE_1LB0LE_1RA---`;
- 72: `1RB0RF_1RC1RA_0RD1RB_1LD0LE_1LB0LE_1RA---`.

Let k count scanned groups of four ones, and w be a finite Boolean list encoding four-cell blocks 0000 and 0011 (right tape padded by zeros). At A the left word, nearest-first excluding the scanned zero, is (1111)^k 1010111. The right word including the scanned zero encodes w. Both blank runs enter (0,[]) after 21 and 19 steps, respectively.

The exact total return system, with positive primitive costs, is:
- (k,1::w) -> (k+1,w), cost 6 for ID 2 and 4 for ID 72;
- (k,0::w) -> (0,0^k 1::w), cost 12+4k;
- (k,[]) -> (0,0^k 1), cost 12+4k.

Here 0^k denotes k zero block digits. The reset uses a six-step prefix, a left sweep E1 that converts each four-one block to four zeros, and a six-step suffix. The rules close over every finite list, including the implicit blank suffix. Iterating the total map gives unbounded live prefixes without F1 for every assignment of that sole hole. Lean 4.36.0-rc2 checked the recurrence and the original-semantics never theorem with only propext and Quot.sound, in a local build of the relevant source excerpts. The full original repository dependency closure still needs compilation.

## Left-tape counter invariant for IDs 62 and 63

[Raw54LeftPair.lean](Raw54LeftPair.lean) handles these two partial tables, differing only at F1:
- 62: `1RB---_1RC1LE_0RD0RF_1LD0LE_1LB0LE_1RA0RC`;
- 63: `1RB---_1RC1LE_0RD0RF_1LD0LE_1LB0LE_1RA0RF`.

Both enter A after 11 steps with left zipper 0101 (nearest first, including scanned cell), right zipper 11. A general return configuration has left zipper 01 followed by little-endian digits encoded as 00 or 01; right zipper 11. The next return increments the finite binary word (empty word increments to [1], 0::w to 1::w, 1::w to 0::inc(w)). The five-step entry into B prepares a leftward carry, each 1 digit costs two steps and moves a pair of ones onto the right tape, and the first 0 or blank takes one step into C. If k ones were carried, both variants return to A in 2k+2 steps by restoring k zero digits. The exact return cost is 8+4k. The transport uses C/F alternating steps for ID 62 and an F-only sweep after the first C step for ID 63. Structural induction on the unprocessed digit list establishes a total positive-cost increment; the source-excerpt Lean build checks `never` with axioms propext and Quot.sound. Every A1 completion is nonhalting.

## Further right-tape counter variants (IDs 73 and 87)

[Raw54RightPair.lean](Raw54RightPair.lean) handles the two additional tables:
- 73: `1RB---_1RC0RB_0RD1RF_1LD0LE_1LB0LE_0LB1RA`;
- 87: `1RB---_1RC0RC_0RD1RF_1LD0LE_1LB0LE_1RC1RA`.

They use the same total four-bit digit recurrence as IDs 2 and 72. Their left anchors are 111000001 and 111111010 respectively; the blank entries are 33 and 49 steps. Each one-digit advance costs 4. Reset costs are 26+4k and 64+4k, consisting of the same six-step prefix and E1 block sweep, followed by a 20- or 58-step fixed suffix preserving the right tape. Both arbitrary-word recurrence and original-semantics nonhalting theorem compile locally using the relevant source excerpts, with only propext and Quot.sound. Every A1 completion is nonhalting.

## Unary and double-sweep growth

[Raw54Growth49.lean](Raw54Growth49.lean): from A with left zipper 0 followed by n ones and empty right zipper, the machine adds ten ones in exactly 4n+34 primitive steps. Entry after 34 steps; n=10.

[Raw54Growth50Pair.lean](Raw54Growth50Pair.lean): IDs 50 and 51 share two sweeps. A has left zipper 000 followed by n+1 ones, right zipper 2n+2 ones. The first phase consumes the right tape and creates n paired zero digits on the left. The drain processes each pair, producing a new right pair, then returns to the same family at n+1. Entry 11, epoch 12n+23 / 10n+21.

[Raw54Growth52.lean](Raw54Growth52.lean): A has left zipper 100 followed by j copies of 000 and n+1 ones, right empty. A double sweep replaces these with j+1 zero triples and n+2 ones, preserving A and empty right. Entry 17 at (j,n)=(0,2).

[Raw54Growth71.lean](Raw54Growth71.lean): A has left zipper 111111 followed by n copies of 001110, right zipper 2n ones, n>=1. A complete epoch has exact length 60n+110 and replaces n by n+1. The proof gives two independent arbitrarily long drains, each consuming a right 1 in nine steps and adding a left 0, followed by raises consuming two left zeros in twelve steps and creating a right pair. Entry 123 at n=1.

## Arbitrary-word invariants

[Raw54Word66.lean](Raw54Word66.lean): an arbitrary finite Boolean word, each digit encoded twice, is scanned into a stack of 11b1 blocks. Processing a leading pair 1b pushes b; processing a zero or implicit blank starts the unwind. Unwinding writes paired digits 0,!b; popping the base block returns to the A family with a true prefix. Entry 37 with word [1,0,1]. Both scanning and unwind use well-founded word/stack length.

[Raw54Word41.lean](Raw54Word41.lean): a two-phase return from A with left zipper 01 and right marker 01 followed by k+1 copies of 0111, then payload 0100000 and paired binary digits. The first phase transforms the marker and payload into a second phase with k copies of 0111 and payload 0100110100011. The second phase increments the little-endian paired binary payload and increases the original block count by one. The entry is 101 steps, k=0, word [1]. Each macro preserves an arbitrary tail; the digit recurrence includes the implicit blank case.

All thirteen new `never` theorems were checked locally in Lean 4.36.0-rc2 using the relevant original repository source definitions and transport proof excerpts, with only propext and Quot.sound. All source files and the generator integration are committed.

## E0=1LF child: zero unresolved candidate leaves

The distinct child `1RB---_1RC---_0RD---_1LD0LE_1LF0LE_------` has 1,926 splits, 28,735 cycles, 14,366 last-hole and 1,198 open nodes. The frozen FAR bank matches 1,085 of the open nodes. The [LF generator](generate_lf.py) and [witness ledger](lf-witnesses.txt) encode the partial audit at weighted bound 7014; [the empty residual list](lf-unresolved.txt) are the remaining candidate holes, not a source-accepted residual theorem. The earlier nine residual IDs were reproduced by an independent exact first-hole/side-cycle enumerator and FAR saturation with the same ordering and counts.

ID 64 (`1RB---_1RC1LB_0RD0RF_1LD0LE_1LF0LE_1LA0RC`) has a total three-phase return proof in [Raw54LFGrowth64.lean](Raw54LFGrowth64.lean). Write D(p,n) for state D, left zipper (00)^n p and empty right zipper. The anchor words p0=11, p1=1011, p2=101011 give exact transitions:
- D(p0,k+2) -> D(p2,k+3), 4k+56 moves;
- D(p2,n) -> D(p1,n+2), 4n+12 moves;
- D(p1,n) -> D(p0,n+2), 4n+12 moves.

The D sweep transfers zero pairs to one pairs, a fixed 48- or 10-step local computation changes the anchor, and F/C drain one pairs into zero pairs. At time 103 the blank orbit is D(p0,6). The three phases compose D(p0,5n+6) -> D(p0,5(n+1)+6) in 60n+160 moves, never reading the sole hole A1. Lean 4.36.0-rc2 checked the complete new `never` theorem against locally reconstructed relevant Frontier, RootShift, SparseZipper and SweepPumping source excerpts; its only axioms are propext and Quot.sound. The full repository closure and generated child audit remain pending. This proves a specific cylinder nonhalting, not the entire Raw54 parent or BB(6) maximality.

ID 99 (`1RB0RC_1RC---_0RD0RA_1LD0LE_1LF0LE_1RC1LE`) has a total arbitrary-word return in [Raw54LFCounter99.lean](Raw54LFCounter99.lean). At A the left zipper is `00` followed by the little-endian digit encoding b0, terminated by a single 1; the right zipper is 0 followed by n+1 one-pairs. The blank run enters n=0, empty word after 10 moves. The epoch maps (n,w) to (n+1,bump(w)) in 4n+14+4c(w) moves, where c counts leading one digits, plus one for reaching the empty word. The carry and restoration are proved for arbitrary words including the implicit blank case. Every B1 completion is nonhalting. Lean 4.36.0-rc2 checks the original-semantics theorem against the same relevant source excerpts, using only propext and Quot.sound; full original import closure and child audit are pending.

ID 0 (`1RB0LF_1RC---_0RD0RA_1LD0LE_1LF0LE_0LA1RA`) has an exact linear growth cycle in [Raw54LFGrowth0.lean](Raw54LFGrowth0.lean). Let A(k,R) denote left zipper 0 followed by k ones and right zipper R. The blank entry is A(8,00) at move 86. The reset with right 00 or 000T gives A(2,0011 0^(k-2) 11 [T]) at cost k+23. A 22-step pair of local macros consumes four zeros after the 0011 marker and adds four left ones. The two residue phases (zero runs of length 2 mod 4 and 0 mod 4) alternate; the first terminates at A(8n+10,00011), the second at A(8n+16,00). Hence A(8n+8,00) returns to A(8(n+1)+8,00) in exactly 104n+190 moves. The full recurrence and original-semantics transport compile locally with only propext and Quot.sound, covering all B1 completions. Original full import closure remains pending.

IDs 84 (`1RB1RB_1RC---_0RD1RA_1LD0LE_1LF0LE_1RA0RA`) and 105 (`1RB---_1RC1RA_0RD1RB_1LD0LE_1LF0LE_1RC0RC`) share a parameterized binary carry proof in [Raw54LFCarryPair.lean](Raw54LFCarryPair.lean). At F the left zipper is 11; right frames are 10000011 and 1000011, respectively, followed by little-endian digits 000/011 or 0000/0011. Blank entries at moves 29 and 27 give empty words. An increment scans leading ones in 3 or 4 moves per digit, reverses direction at the first zero or blank, clears the carried digits by the E sweep, and restores the marker. For a finite word w, the exact epoch is w -> bump(w), with cost 66+6c(w) or 64+8c(w), c counting leading one digits. Structural induction covers all words and blank extension. The shared original-semantics theorem compiles locally with axioms propext and Quot.sound; no B1/A1 assignment can halt these respective cylinders. Original full import closure is pending.

ID 68 (`1RB0RA_1RC1LE_0RD0RA_1LD0LE_1LF0LE_1LB---`) has a total stack/word invariant in [Raw54LFWord68.lean](Raw54LFWord68.lean). At B the right zipper is 1^(3k+2) followed by 01110011. Left is either empty (mode none) or a Boolean word with digits b00 and terminal 1 (mode some). The blank run enters (k,none)=(1,none) at move 32. The exact macro system is (k,none) -> (0,some 0^k), cost 8+3k; (k,some []) -> (k+1,none), cost 3; (k,some (1::w)) -> (k+1,some w), cost 3; (k,some (0::w)) -> (0,some (0^k ++ 1::w)), cost 8+3k. This closes over every abstract state without an assumption about exponential complete-counter return times. The Lean original-semantics theorem compiles locally with propext and Quot.sound only and covers every F1 completion. Original full import closure remains pending.

ID 90 (`1RB---_1RC0RA_0RD0RE_1LD0LE_1LF0LE_1RB0LE`) has a growing marker plus arbitrary-word counter in [Raw54LFWord90.lean](Raw54LFWord90.lean). At F left is empty, right is (10)^(j+1) followed by an inductive word with digits 0010/0100 and terminator 011/010. The blank entry j=0, terminal 011 occurs after 8 steps. A rightward sweep transfers the alternating marker to the left zipper; the carry phase adds a block 1101 to the left for each leading one digit. After a zero/terminal branch, an F/E return sweep turns the carry stack into zero digits (using the identity (1000)^c10 = 10(0010)^c) and restores the marker with one extra pair. The exact epoch increments the word and j, with cost 4j+4+s(w), where s=8 for a zero or terminal 011, s=18 for terminal 010, and s(1::w)=10+s(w). The terminal 010 expands to zero digit followed by 011. The arbitrary-word proof compiles locally with propext and Quot.sound and covers all A1 completions; original full import closure pending.

### LF ID 34: paired-word / odd-run grammar

At A, the left zipper is a zero followed by an arbitrary word of doubled bits. The right zipper is a zero followed by a grammar of odd positive one-runs separated by odd positive zero-runs, ending in an even positive one-run. Encode a terminal run by `last n`, and a nonterminal run by `more m g w`, with lengths 2n+2, or 2m+1 and 2g+1. `strip` removes initial true bits from the paired word and one false if present; let a be its count. Terminal runs reset to `more 0 a (last (n+1))` in 4n+16+2a steps; a minimal gap transfers m zero pairs and a true pair to the left and removes the first run in 2m+10 steps; a longer gap resets to `more 0 a (more (m+1) g w)` in 4m+14+2a steps. Entry 12. `Raw54LFRun34.lean` proves every branch for arbitrary words and derives `never` (axioms propext, Quot.sound) with the local semantic excerpt closure. Full integration remains pending.

### LF ID 44: quaternary counter

The six-cell digits 0,1,2,3 are encoded respectively as `000000`, `110000`, `001111`, `111111` (least significant digit first). The final digit 1 is truncated to `11` to model the exact sparse zipper at the blank boundary. At A, left is `000`, right is `0` followed by the nonempty digit word. The blank entry is 10 steps, digit 1. A carried digit 3 transfers six ones to the left in 10 steps; the terminating digit 0 or 2 is incremented and returns in 10+n steps where n counts transferred ones; digit 1 returns in 26+n steps. A carried final digit 3 extends the word onto blank cells, returning in 26+n steps. Thus the macro implements total base-4 increment with 16 extra steps per carried nonterminal digit. `Raw54LFDigit44.lean` proves the recurrence for arbitrary words including all terminal cases, then `never` with only propext and Quot.sound in the local original-semantic excerpt closure. This is the last LF candidate. Both LB/LF candidate ledgers are empty; the two child coverage certificates still require full original import-closure acceptance.

## Reproduction

The columns of sweeps.txt are the zero-based ID in the original 88 bank misses, table, state, left/right zipper words (- empty, V denotes rep P n), P, jump j, entry t, and cost coefficients a,b. Each witness proves run0 table t blank = family 0 and run0 table (a*n+b) (family n) = family (n+j) for every n, then uses orbit k = family (j*k). Example ID 3: E, empty left, right (001)^n 0011, entry 7, epoch cost 20n+52, jump 2.

```sh
python im-results/agent13-coverage/unpack.py
python im-results/agent8-raw54/generate.py --sweeps-only
python im-results/agent8-raw54/generate.py
python tools/lean_compile_closure.py --workdir /tmp/a8-raw54-cut --jobs 4 im-results/agent8-raw54/Raw54Cut.lean
```

The manual Agent 13 coverage target `weighted-tnf-agent8-raw54` generates and checks `BB6.Agent8Raw54.cover`, and produces a source manifest on success. The full audit must be checked before using its residual roster. Raw54 has other children; closure of this child alone cannot close the raw54 parent. Raw55/56 are distinct canonical siblings; raw126–129 are excluded by state-introduction canonicality.

### E0=1RB child (discovery and new proof)

665 splits, 11658 cycles, 2985 last, 653 open; frozen bank hits 521, leaving 132. The rb witness ledger records 68 sparse n-gram, 32 new FAR, 15 extended last, one extended cycle, six symbolic single-period multi-sweep candidates. ID50 splits at 1967 on B1, four last children at 1968 and twenty FAR certificates with one-state DFA 000. All four ID10/11/13/14 machines share an exact two-phase recurrence in Raw54RBWordQuad.lean, locally checked with only propext and Quot.sound. E blank-left right zipper is 00000 (1100)^n 1111 enc(w_n), where enc uses 0000/1111 and w_0=[]; w_{n+1}=bump(w_n). Entry 34, exact return cost 128+44n+32c(w_n) where c counts leading true digits. The marker scan transfers 1100 to 0111 on the left, the digit scan consumes carried ones and the E stack unwind restores the marker and clears carried digits. Arbitrary-word induction includes implicit blank extension. **No candidate residuals remain.** IDs 3, 7, 19, 23 and 80 are original-source kernel-checked locally; full child audit remains open.

ID80 (`1RB---_1RC---_0RD0RF_1LD0LE_1RB0LE_1RA1RE`) has a total return on **every** paired-bit word in [Raw54RBWord80.lean](Raw54RBWord80.lean). The authentic blank run reaches E with empty left zipper and right zipper `0000001111` in 34 steps. A section E([], 000000 enc(w)), with enc(0)=00 and enc(1)=11, prepares an A scan in 15 moves. The scan builds a stack of blocks 0·1^(2n+3) above base 01111; its two modes consume 10 and 11 digit prefixes in 4 and 10 steps respectively (here 10 and 11 are digit words, not tape bits). The false digit, empty word and terminal true digit all trigger a drain. Each odd-run block is popped in 2n+10 primitive steps, producing a three-zero frame and paired word 0^(n+1)1w. The base returns to E with six leading zeros and a paired word. Induction on the remaining digit count and on the stack proves positive total return for every word; induction on the number of returns gives arbitrarily long live prefixes. Both A1 and B1 remain unqueried, so every compatible completion is nonhalting (625 raw completions before canonical restrictions). The original theorem `BB6.Agent8Raw54.RBWord80.never` and `sectionReturn` compile with only propext and Quot.sound in Lean 4.36.0-rc2. The complete five-module transitive project source closure (Frontier, Symmetry, RootShift, SparseZipper, SweepPumping) was rebuilt locally from artifact 15048626150, with each source SHA-256 matching its manifest. Proof source commit bca8301eedc9aa378e4ed90fd0fb45a082dd5090; blob c60ab1a18a5837e5b979bf40d462e39bf7e0c31b, SHA-256 337970089d167d0bbf92614066a08ebdb8123cc644c43dd8a2a2001164a9078a. The RB generator ledger includes the proof; no whole-child coverage claim until generated audit passes.

IDs 3 and 7 differ only in F1 (0LC or 1LD), with B1 undefined. [Raw54RBRunPair.lean](Raw54RBRunPair.lean) proves a shared total return at E, empty left zipper, right zipper 00000 followed by a finite run word. A token (a,g) denotes 1^a 0^g, a>=2. The macro starts with pending output run p=2; emits (p,a-1), then for g=1 or 3 continues with p=2 or 4; g=0 terminates with (6,0); g=5 merges six ones into the next run; g>=6 appends (6,g-5) and copies the remaining tokens. The exact machine scan/drain proof covers all structurally well-shaped words by induction, including the implicit blank tail. The initial word [(4,0)] is reached after 34 steps. A 12-symbol adjacency language and a 25-state product of its input/output automata with the transducer give an inductive invariant for **all** accepted words. The product transition/terminal obligations are checked by Lean decide, without native_decide. The original-source theorems sectionReturn, closed, and never were compiled with Lean 4.36.0-rc2 against the same full artifact 15048626150 dependency closure as ID80. SectionReturn uses propext/Quot.sound; never uses propext, Classical.choice, Quot.sound, with no sorryAx or custom axioms. Exact source commit 2eede2950214745a57cef448af235a97ec893208, verified blob 328761b589039e74001544bde24b290f37edbc4c, SHA-256 3938c1432e7a38b8860548fec914c1798551cb81444ac9a7ac97050e7e3f671c. Both B1 cylinders are fully nonhalting for every compatible completion. Generator entries added; whole-child audit remains pending.

IDs 19 and 23 share [Raw54RBCounterPair.lean](Raw54RBCounterPair.lean), with F0 undefined. In both, the E section has empty left zipper and right zipper 0^8 (1100)^n R. An exact scan of the marker takes 23+4n moves, and its unwind takes 10n+13 moves. ID19 has an eight-return recurrence from n and a fixed digit prefix followed by arbitrary R, to n+3 with an extra 1100 before R, at exact cost 112n+640. The blank entry after 640 moves has n=3 and R=11. ID23 has total positive return on every paired-bit word preceded by two false digits: a finite scanner consumes two digits per continuing transition, and a nonempty stack drains with a bottom run of at least seven ones, preserving the paired prefix while incrementing n. Empty and singleton input cases are included. Blank entry at 122 steps. The parameterized original theorem BB6.Agent8Raw54.RBCounterPair.never covers both complete cylinders, with only propext and Quot.sound under Lean 4.36.0-rc2 against the same full source closure as ID80. Source commit ae4c2e00d24a5f28375fe3af3c7fd0534069c684; checked blob 463f767682eda4ffd012ded21b23b555f789d972; SHA-256 8ba0f986a95f20f8fd298875edf34a4b982eb6f572b1234982f4db3248b6afce. All 132 RB candidate misses have witnesses; the original full coverage audit is still pending.

LF/LB full source audits 45715947363 and 45715952521 reached generated kid modules but runner shutdown terminated them (exit 143), not an observed theorem rejection. All new LF modules had already reached the dependency compilation stage; full closure unaccepted. Next reduce certificate-check granularity and/or use local original source closure.

## 2026-11-26 update: RB child completely certified; RA exact-bound construction

**RB is now closed.** Lean 4.36.0-rc2 accepted the full original-source closure of `BB6.Agent8Raw54.RB.cover`, `sound`, and `residual_count`, with precisely [propext, Classical.choice, Quot.sound]. All 253 modules passed. The zero-residual statement is checked, so every compatible completion of `1RB---_1RC---_0RD---_1LD0LE_1RB0LE_------` has weighted bound 7014. This supersedes the older pending-RB-audit notes above. No entire Raw54 parent or global roster claim follows. Original exact-source export artifact 15079633196 (revision bdd87f2fa9569fd70ce09d18358e53367757f07f, archive SHA-256 57e5f71527d5b3ddebf3764c0b0ee0fe62e1a5602333799249cdc7b76ef0638b); all 1045 manifest source hashes matched. A 4 GiB local memory cap killed a monolithic kid, so the same certificate was sharded with [shard_rb.py](shard_rb.py), commit f244f6377cdec561b3a44aaed79ba33899f8a711. Reproduce: unpack compressed repository sources, run generate_rb.py (fuses sparse data/rows), then shard_rb.py, then compile closure of Raw54RBCut.lean sequentially. Root theorem and residual computation unchanged.

**RA candidate exact bound 363:** child `1RB---_1RC---_0RD---_1LD0LE_0RA0LE_------`; 1393 splits, 23428 cycles, 6947 last, 1665 open. All open witnesses: 1563 bank, 84 new FAR, one sparse n-gram, and 17 exact nonhalting theorems. IDs 1,32,40,62,65,67,68,86,88,93,94,99 (commit 2f1e955957957fe01778cdad1fd10af1e0519f47), 11,35,46,66,87 (commit bbd1e5a5c8f3bc62657db057fb3848ebbe4eb2a4) are kernel-checked against original source. Each uses only propext and Quot.sound. [generate_ra.py](generate_ra.py) deterministically constructs a complete sharded audit from the original first-hole tree; full root proof compilation is still in progress. The lower-bound proof [Raw54RAAttained.lean](Raw54RAAttained.lean) is already accepted against the original source closure. The exact witness `1RB1LF_1RC0RC_0RD1RA_1LD0LE_0RA0LE_HHH0LA` has 361 ordinary moves, one halt, and an incoming blank delay of 1 (E0 to A). Thus every universal weighted bound for RA is at least 363. Both attained and lower_bound depend only on propext, Classical.choice, Quot.sound. The upper bound awaits the full RA root audit.

The 17 new recurrence proofs use arbitrary digit words, including implicit blank extension. The final five include a ternary five-cell counter (11), two radix-four seven-cell counters (35/66), an eight-cell seven-digit grammar (46), and a three-cell block grammar (87). [Raw54RAClosedCore.lean](Raw54RAClosedCore.lean) supplies a general existential positive-time section-return theorem, avoiding unnecessary explicit orbit/time formulas.
