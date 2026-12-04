# Raw10 base34 rectangle 11

**Latest E0=2 source-accepted root: two one-hole cylinders / 50 literal completions at B ≥ 580,812,725.** [Box11E2ReducedF0Wave.lean](Box11E2ReducedF0Wave.lean) consumes the F0 traveling wave, [source gate 47388169395](https://github.com/FlareZ123/bb6/actions/runs/47388169395), [receiving gate 47388667666](https://github.com/FlareZ123/bb6/actions/runs/47388667666). Artifact 15868543288 SHA256 b3848a5a629ffd9df5587f02f0f20fa00e9409c915d684ea5285d9d79f42cc05. [Exact witness](F0-WAVE.md). Only H013/H369 remain. No global decrement.

**Previous E0=2 source-accepted root (2026-12-04): three one-hole cylinders / 75 literal completions remain at any weighted bound B ≥ 580,812,725.** [Box11E2ReducedF0.lean](Box11E2ReducedF0.lean) consumes the F0 BiDFA certificate, accepted in [run 47250590076](https://github.com/FlareZ123/bb6/actions/runs/47250590076). The three exact arrays are listed in that source. The new [H013 separator reduction](H013-SEPARATOR.md) gives an exact-count finite-left-alphabet transducer, original-source bridge, universal suffix composition and kernel-evaluable block checker (all source gate [47284821591](https://github.com/FlareZ123/bb6/actions/runs/47284821591)). A counterexample establishes that an unrestricted five-symbol A-language cannot prove nonhalting. The [H369 counted separator](H369-SEPARATOR.md) is a new source candidate for the third residual: its D/B scan transfers arbitrary low-digit words (0,1,2) with exact clock; 140 authentic A returns are computationally reproduced. No additional H013 or H369 leaf decision; no global or whole-box decrement. The four-row D22 predecessor and all earlier counts below are historical.

**Previous E0=2 source-accepted root (2026-12-03 19:42Z): four one-hole cylinders / 100 literal completions remain at any weighted bound B ≥ 580,812,725.** [Box11E2ReducedD22.lean](Box11E2ReducedD22.lean) consumes the D22 run-stack graph theorem, source-accepted [47186239387](https://github.com/FlareZ123/bb6/actions/runs/47186239387), and its receiving root passed [47187037428](https://github.com/FlareZ123/bb6/actions/runs/47187037428), artifact 15766815207 SHA256 835e5eb364d44126358d9cf941c9310ed63146f075c9b058ae9158c8dedcdaac. Details [E2B4-D22-MACRO.md](E2B4-D22-MACRO.md). All remaining E2 rows have B1=20. The preceding [Box11E2ReducedLate.lean](Box11E2ReducedLate.lean) five-row theorem consumes the exact 580,812,719-step F1 witness via E2B20LateF1Weighted.weighted, [source gate 47181163313](https://github.com/FlareZ123/bb6/actions/runs/47181163313), artifact 15763630305, SHA256 de08d7010208a737def2758bbab65221da496181debe0105ca3c72e71f1bc3cd. Halt completion runs 580,812,720 steps inclusive; cap includes five blank-delay moves. No global decrement or whole-box closure. The older E0=2 counts below are historical.

The exact source domain is matched by [Box11Core.lean](Box11Core.lean), checked locally in Lean 4.36.0-rc2 with the accepted Box6 dependency artifact and the Agent48 packed certificate infrastructure.

Fixed codes: [8,25,11,25,17,13,11,25,25,25,25,25], with holes denoted by 25. B1 has the 20 values [0,1,2,3,4,8,10,12,13,14,15,16,17,18,19,20,21,22,23,24]; E0 has 11 values [0,2,3,4,12,18,20,21,22,23,24]. All other holes have 25 choices. Total mass 20*11*25^5 = 2,148,437,500.

**Proved:** the E0=halt subrectangle of 195,312,500 tables has weighted bound 11, since the fixed authentic prefix reaches E0 after five ordinary moves. The exact source-index match and source-restricted bound have standard axioms only. The other ten E0 branches remain unclosed as whole branches. E0=2 has thirteen fully checked B1 subrectangles (0,1,2,3,8,10,12,13,16,17,18,19,23), seven of them newly hosted-source accepted, and E0=3 has seven fully checked B1 subrectangles plus a sweep bank. The E4 counter extension requires a much larger weighted bound, as detailed below. The historical Box11 residual mass 669,515,050 preceded the newer E4 parent consumption below; do not treat it as the current integrated Box11 census. No full Box11 or global verdict.

**E0=4: current source-accepted residual 24,534 cylinders / 19,054,950 literal tables, at any weighted bound B ≥ 2^677300.** Remaining B1 values are 18 and 22. The [B24 extension](Box11E4B24Extend.lean) consumes the entire B1=24 family from the already accepted B2/B4 successor. It is source-accepted in [run 46925516278](https://github.com/FlareZ123/bb6/actions/runs/46925516278), artifact 15631625285 (sha256:029ec982b3ce0e07aa0ef17f8ec01de32d882647fb6c2459b80aef4b8be2acf5). The original-source Lean check prints only propext, Classical.choice, Quot.sound; the exact residual census assertion passes. No whole E4, Box11, or global frontier decrement.

| Remaining B1 | Cylinders | Literal tables |
|---:|---:|---:|
| 18 | 12,394 | 9,451,450 |
| 22 | 12,140 | 9,603,500 |
| Total | 24,534 | 19,054,950 |

The remaining counts refer to the frozen predecessor partition, not a new independent full-branch search. B8 has a **source-accepted whole-branch bound 764**: [run 46926094440](https://github.com/FlareZ123/bb6/actions/runs/46926094440), artifact 15632442114 (sha256:3f6a5e92282aeff8f22aeabf36e0d78f97e34e5ed246df061c6a7f0aefb12c11). The [B8 extension](Box11E4B8Extend.lean) consumes that branch from the B24 successor without replaying the tree; its exact residual is source-accepted in [run 47006802843](https://github.com/FlareZ123/bb6/actions/runs/47006802843), artifact 15673372368 (sha256:157e472b6217cb57b5b3a96c8eb178d85b0207063ac989ec86572a1591d4af25), with standard axioms only. B21 is also source-accepted at weighted bound 717 in [run 46926659191](https://github.com/FlareZ123/bb6/actions/runs/46926659191), artifact 15633087972 (sha256:48d3435b9c854099e8c82119868a842867bc7ff081c11336c22b1a9f75ed5398), The [B21 extension](Box11E4B21Extend.lean) consumes it, leaving 24,534 cylinders / 19,054,950 literals, and its second theorem assembles the entire E4 branch with exactly two whole-branch premises (B18 and B22), independent of native census correctness. Both source theorems passed [run 47007932313](https://github.com/FlareZ123/bb6/actions/runs/47007932313), artifact 15673354364 (sha256:c954c9d361b2b330b8a871081d299526bd723de3518e45706c3883124919b1da), standard axioms only. B18 and B22 have complete candidate inventories. The previous B22 run stopped with runner exit 143 after Hard118; the exact next partial table [8,3,11,22,17,13,11,20,4,25,8,22] has a 3-state/24-node reflected witness with 84 events. Seven additional heavy FAR witnesses across B18/B22 have smaller exact finite closure candidates: the two B18 width-four rows now require 300 rather than 5,476 saturation events each; four B22 rows fall from 1,985/1,724 to 194–214/180 events, and the width-six row from 450 to 207. The original recipes are preserved in the repair inventories. The existing split source gate is generalized to both complete branches; its acceptance is still required. No independent new machine decisions are claimed.

### Accepted E4 proof chain

| Source run | Consumed additional B1 values | Remaining cylinders | Remaining literal tables | Weighted bound |
|---|---|---:|---:|---|
| [46333398645](https://github.com/FlareZ123/bb6/actions/runs/46333398645) | 0,1,3,10,13,14,15,16,17 | 139,783 | 105,325,975 | 4,266 |
| [46500734697](https://github.com/FlareZ123/bb6/actions/runs/46500734697) | 12,19,20 | 101,967 | 76,703,175 | 15,310 |
| [46507342359](https://github.com/FlareZ123/bb6/actions/runs/46507342359) | 23 | 89,092 | 67,028,500 | 15,310 |
| [46835093772](https://github.com/FlareZ123/bb6/actions/runs/46835093772) | 2,4 | 62,469 | 47,825,925 | 2^677300 |
| [46925516278](https://github.com/FlareZ123/bb6/actions/runs/46925516278) | 24 | 50,655 | 38,261,175 | 2^677300 |
| [47006802843](https://github.com/FlareZ123/bb6/actions/runs/47006802843) | 8 | 37,688 | 28,745,600 | 2^677300 |
| [47007932313](https://github.com/FlareZ123/bb6/actions/runs/47007932313) | 21 | 24,534 | 19,054,950 | 2^677300 |

The first extension uses [Box11E4Extend.lean](Box11E4Extend.lean), while [Box11E4CounterExtend.lean](Box11E4CounterExtend.lean) lifts the accepted B2/B4 proof into its successor using the larger counter bound. B2's source-accepted exact counter and marked-counter leaves are in [run 46719996865](https://github.com/FlareZ123/bb6/actions/runs/46719996865), and its full cover in [run 46721545605](https://github.com/FlareZ123/bb6/actions/runs/46721545605). The mathematical details are in [the index 6 derivation](e4b2-counter-macro.md) and [the index 8 derivation](e4b2-index8-macro.md). B4's exact nested counter proof is in [E4B4Nested.lean](E4B4Nested.lean), with its full cover consumed by the B2/B4 successor.

B24's frozen conditional parent (150,385 leaves, 8,290 initially open) passed in [run 46835432864](https://github.com/FlareZ123/bb6/actions/runs/46835432864); ten residual FAR witnesses passed in [run 46511294051](https://github.com/FlareZ123/bb6/actions/runs/46511294051). [E4B24Full.lean](E4B24Full.lean) matches each exact residual and closes the branch at weighted bound 5,812. The new parent extension composes that bound with the accepted B2/B4 cap without replaying the old partition. Recovery is pinned by [recover-e4-b24-extend.sh](recover-e4-b24-extend.sh) and [recover-e4-counter-extend.sh](recover-e4-counter-extend.sh).

[Box11E4Replace.lean](Box11E4Replace.lean), source-accepted in [run 46509524840](https://github.com/FlareZ123/bb6/actions/runs/46509524840), also supports conservative replacement of old branch residuals by explicitly certified shorter residual lists; remaining obligations are never assumed solved.

## E0=2: two uniform growth families and one halt branch

[Box11E2Sweep.lean](Box11E2Sweep.lean) proves the two complete B1=2 and B1=10 subrectangles, and B1=0 at weighted bound 13. Each has five free slots, hence exactly 25^5=9,765,625 completions. All three are disjoint from the earlier Box12 lift, which did not contain E0=2, and from the E0=3 coverage.

The authentic six-step seed in both growing branches is `A(n=1)`, where A(n) has state A, head-facing left list 00 and right word (10)^n 1. The right sweep consumes each 10 pair in s moves, with s=2 for B1=2 and s=4 for B1=10. It adds the same pair to the left list. The end of the right word, the two-step turn, the two-step-per-pair C sweep and the two-step E return compose to the uniform exact transition

    A(n) -> A(n+2) in (s+2)n+s+8 ordinary steps.

The original SweepPumping.never_of_growth theorem transports this unbounded live family to every compatible raw machine completion. No free transition is queried. The exported `BB6.Agent48Box11E2Sweep.source_weighted` holds for every bound B and either growth branch; `source_b1halt` handles the third branch using the exact seven ordinary moves and halt query, with the weighted blank-delay allowance.

Local Lean 4.36.0-rc2 compiled the new module against the recovered original Box6/Box12 objects and exact Git blobs of Box11Core and Box11BranchCore. Both growth and never use only propext and Quot.sound; the two source weighted theorems additionally use Classical.choice. No sorryAx or native_decide. New module Git blob 840f2aadab08f9ed7b49260d98a81d2ebab63ce9. The dependency ZIP SHA256s are 783b0daa58f8d42e6bc49bb29b6cb743b70acc6070337faa2686aa02379c55e9 (15158192432) and bf8ed92ad5dc8a2ef10c0c86df6602c82afcf027d2cf149ff960239ef5b33706 (15250836225). No hosted acceptance yet.

The three new source-certified local domains have combined mass 29,296,875. The B1=13,1,17 branches are also completely covered below; 14 other B1 values at E0=2 remain unproved as whole branches.

## E0=2, B1=13: complete source-weighted cover

The entire fourth E0=2 subrectangle, B1=13, is locally kernel checked at weighted bound 1005 by `BB6.Agent48E2B13.source_weighted`. Its exact partition has 9,001 leaves: 375 halts, 1,421 last-hole cases, 6,685 translated cycles, 516 ordinary n-gram certificates and four width-two Block-FAR certificates. The four literal hard tables are

    [8,24,11,13,17,13,11,19,2,13,4,25]
    [8,24,11,13,17,13,11,22,2,9,20,25]
    [8,2,11,13,17,13,11,23,2,22,20,25]
    [8,10,11,13,17,13,11,23,2,22,20,25]

Their complete active sparse certificates have respectively 6/33, 8/30, 46/217 and 46/221 left-state/active-node counts, plus one dead node. All four original `ActiveData.sound` and `transfer_never` proofs passed. The 45 finite-tree shards, 39 exact array-row joins, external dispatcher, hard witnesses and final root (90 generated modules) all compiled against the original recovered source objects. The final theorem and four external nonhalting theorems print only [propext, Classical.choice, Quot.sound]. No hosted final gate has run.

The [deterministic proof tools](e2-branch-tools.json.zlib.b64) expand to solve_e2.py, e2_blockcert.py, emit_e2.py and compile_e2.py. Their raw JSON SHA256 is 669a55ee566958d485772d946a7fd39500570055ba133387799ff66edd6f6cf5. Recover the same two dependency ZIPs above into a work directory with the Box6 archive expanded under deps/ and the Box12 tar archive expanded in the work directory. Copy scan.py, Box11Core.lean, Box11BranchCore.lean and Box11Join.lean into that directory, compile those three original modules, and expand the scripts:

```python
import base64, hashlib, json, pathlib, zlib
raw = zlib.decompress(base64.b64decode(pathlib.Path("e2-branch-tools.json.zlib.b64").read_text()))
assert hashlib.sha256(raw).hexdigest() == "669a55ee566958d485772d946a7fd39500570055ba133387799ff66edd6f6cf5"
for name, source in json.loads(raw).items():
    pathlib.Path(name).write_text(source)
```

With Lean 4.36.0-rc2 and LEAN_PATH including the work directory and deps/tmp/a49-raw10-box6-probe and deps/tmp/a49-box6-proof, run:

```bash
python scan.py 2 200 13
python solve_e2.py 13
python e2_blockcert.py
python emit_e2.py 13
for f in E2B13Hard{0,1,2,3}.lean E2B13External.lean; do
  lean -j1 -o "${f%.lean}.olean" "$f" || exit 1
done
python compile_e2.py E2B13 Shard 0 45 2
python compile_e2.py E2B13 Join 0 39 1
lean -j1 -o E2B13Cover.olean E2B13Cover.lean
```

The exact generated 90-module digest, SHA256 over sorted file names, NUL, bytes, NUL, is e259f1a1b03601b51ea855028ec28239b32734d1187eab10563114f06109eba5. The original imported Box11Join blob is a020840177cb61d8a292eaaad29c765f9b562d66. No search success flag is treated as a certificate; the entire proof uses the original finite-tree, n-gram, sparse Block-FAR and weighted-bound semantic interfaces. This adds another 9,765,625 disjoint completions to the earlier three E0=2 families.

## E0=3: exact two-sided sweep and halt subrectangles

The earlier sibling's E0=3 ray uses B1=11, which is excluded from Box11; its lift certifies none of this branch. [Box11E3B2.lean](Box11E3B2.lean) instead closes two allowed B1 choices, each with five arbitrary holes and mass 25^5 = 9,765,625.

- B1=2: the original table `[8,25,11,2,17,13,11,25,3,25,25,25]` reaches state A with empty left/current list and right word `(10)^2 1` after six ordinary moves. For every n ≥ 1 the complete alternating two-sided sweep sends `A([], (10)^n 1)` to `A([], (10)^(n+3) 1)` in exactly 4n+10 moves. The proof composes arbitrary-tail two-step sweeps and explicit turns, so no free slot is queried. Starting with n=2 gives n=3k+2 and positive costs 12k+18 for all k. The authentic blank-root theorem `source_never` and all-B `source_weighted` apply to every compatible original source completion.
- B1=0: a halt query occurs after seven ordinary moves; `source_b1halt` proves weighted bound 13.

Both source-index adapters and the growth/never proof passed Lean 4.36.0-rc2 locally against the exact accepted Box6 artifact 15158192432 and Box12 common artifact 15250836225 (SHA-256 values recorded in the [recovery script](../agent48-raw10-box12/recover-join.py)). The new source blob is `9c4cc73086c692f4c0be2f26627c3eca0b777679`. The growth and nonhalting theorem depend only on propext and Quot.sound; weighted theorems additionally use Classical.choice. There is no hosted acceptance of this new module yet. These are disjoint new source-connected local proofs, not a complete E0=3 or Box11 bound.

## E0=3: reusable alternating sweep certificate bank

[BankCore.lean](BankCore.lean) generalizes the first sweep proof to variable costs u,r,v,t,l,f and intermediate alternating pair Q=(b,1). The seven exact arbitrary-tail run identities compose to A(n+1) → A(n+4) in u+rn+v+t+l(n+2)+f steps. Cert.never requires positive aggregate cost; Cert.weighted gives every weighted bound. bankCheck_sound accepts any partial-table refinement of a certified row.

The compressed [sweep data](sweeps.json.zlib.b64) contains 606 literal partial tables and their seven parameters. The [emitter](emit-bank.py) expands the exact dependent certificate values (each identity checked by kernel rfl). All 26 generated BankChunk modules, BankRows and BankCore compiled locally with the same accepted source dependencies; BankRows depends only on propext, Cert.never and bankCheck_sound on propext/Quot.sound, and Cert.weighted also on Classical.choice. No hosted gate yet.

Computed disjoint union across the five free slots: 11,122,350 completions, of which 9,765,625 are the already-proved B1=2 family; thus 1,356,725 additional completions. The B1=0 halt family is disjoint, giving 20,887,975 total certified completions in E0=3. The count is an arithmetic enumeration, not itself a Lean count theorem. The row-wise soundness is kernel checked.

Reproduce by copying BankCore.lean, Box11E3B2.lean and the data/emitter into the recovered dependency work directory; compile Box11Core, Box11E3B2, BankCore, run python emit-bank.py sweeps.json.zlib.b64, compile BankChunk0 through BankChunk25 independently, then BankRows. The exact raw JSON SHA256 is 47a8425b8148adb8525c8e7035652e205e8c131376b5dca61abf24122ef75909. No trust in the emitter's mathematical correctness is required.

## E0=3, B1=13: complete exact source cover

The full subrectangle of 25^5=9,765,625 completions is now proved at weighted bound 1005, via BB6.Agent48E3B13.source_weighted. The first-hole partition has 8425 leaves: 351 explicit halts, 1574 last holes, 6313 translated rays (one extended trace), 163 ordinary n-grams, 22 bank certificates and two width-three Block-FAR leaves. Every leaf is checked by the original PackedFinite.fastTree_sound, with the exact external adapters in [E3B13External.lean](E3B13External.lean). The 31 shard modules and final root all compiled locally in Lean 4.36.0-rc2 against the accepted dependency artifacts; final axiom audit [propext, Classical.choice, Quot.sound] only. No hosted acceptance yet.

The two hard leaves are [8,14,11,13,17,13,11,22,3,5,4,25] and [8,14,11,13,17,13,11,22,3,13,4,25]; the existing Agent13 width-three generator produces 11-left-state, 13-right-node certificates for both, whose forever theorems passed the kernel. They are independent of F1.

Reproduce using [reproduce-e3b13.py](reproduce-e3b13.py), [scan.py](scan.py), and [emit-e3b13.py](emit-e3b13.py) in the recovered work directory with E3B13External.lean and bank data. The accepted Box6 dependency ZIP also supplies the original ngram and Block-FAR generators at its deps/home/runner/work/bb6/bb6/... paths. The generated 37-module source digest is d660931e7be4780bf42a8ff61b5dce96d6ee89f767c307fa10677e1a17d9f08c. After BankRows, compile the two E3B13Hard*Packed/Proof pairs, E3B13External, E3B13Shard0–30, and E3B13Cover. The maximum bound used is deliberately conservative, 1005.

This branch replaces 19,150 bank-covered completions by a complete branch of 9,765,625; hence 9,746,475 additional completions, and the E0=3 certified union is now 30,634,450. The lifted remainder is at bound 205; combining these results uses the larger bound 1005. No full Box11 or global frontier decrement is claimed.

## E0=3: five complete nontrivial B1 covers and a combined cut

The exhaustive source-connected theorems BB6.Agent48E3B{1,10,13,17,21}.source_weighted all compiled locally at weighted bound 1005, with the same three standard axioms only. The two elementary B1=0,2 families remain accepted. The new tree sizes and hard width-two Block-FAR counts are:

| B1 | Partition leaves | Block-FAR certificates |
|---:|---:|---:|
| 1 | 12,001 | 10 |
| 10 | 16,081 | 26 |
| 17 | 9,313 | 14 |
| 21 | 10,945 | 18 |

All external certificates are checked against literal partial tables; reflected width-two certificates transfer through the original reflection theorem. B1=10 required retrying two memory-killed shards at one Lean thread; both passed and the root passed.

[reproduce-e3-more.py](reproduce-e3-more.py) recovers the fixed recipes and deterministic source trees, and checks the exact per-branch source digests. Compile each branch's X modules, External, Shards, then Cover; use low parallelism (Lean -j1) for large checks. [emit-e3-cut.py](emit-e3-cut.py) combines complete branches with the bank, without assuming any unproved branch. The exact local run with arguments 1 10 13 17 21 produced BB6.Agent48Box11E3Cut.cut, checked with standard axioms only. Its hypothesis concerns only the B1 values [3,4,8,12,14,15,16,18,19,20,22,23,24] and machines incompatible with every bank row.

The additional branch covers and the bank give a computed disjoint E0=3 union of 69,556,375 completions at weighted bound 1005, or 35.61% of the E0=3 rectangle. This is an arithmetic census of certified domains, not a kernel-checked count. In particular the count is not a claim that Box11 itself is solved.

Fixed complete *candidate* recipe sets for B1=3,8,12,14,15,16,19,23 are also preserved, with late first-hole steps 1017, 1127 and 2178 requiring weighted bound 3005 for B1=12,23. These candidates do not enter the checked cut unless their final root is accepted.

## Certificate lifting from the complete Box12 sibling

Instead of rediscovering all certificates, free the fixed B1 row in the existing Box12 tree. Its partition remains valid as a decomposition by the other slots. At every leaf recheck its witness under the weaker assignment; if that fails, recheck it under each permitted B1 assignment. At every unfinished frontier (missing child or exhausted recursion fuel), refine the designated late coordinate and apply the external checker; retain only failed residuals.

[TreeLift.lean](TreeLift.lean) proves this generic residual-emitting checker sound for arbitrary input trees, including incomplete ones. Its `lateResiduals` frontier rule branches the designated late coordinate at fuel exhaustion and missing children before applying the external checker, so branch-specific proof hooks cannot be bypassed by a sparse or incomplete tree. [Box11Lift.lean](Box11Lift.lean) links it to the exact source rectangle and proves a weighted bound B+5 conditional on DecidedBelow B for every compatible emitted residual. Both exported theorems compiled locally against the exact extracted Box12 and accepted Box6 dependencies, with axioms [propext, Classical.choice, Quot.sound] only. No external solver output is trusted.

The following is a historical native Lean evaluation of the lifted Box12 witness trees at B=200, with disjoint cylinders inherited from the original first-hole partition (not a kernel-checked numerical census). It was computed under the pre-frontier-check TreeLift semantics and is retained for historical context only; do not use these counts as the current residual obligations.

| E0 | Residual cylinders | Residual mass |
|---:|---:|---:|
| 0 | 0 | 0 |
| 2 (new, no sibling tree) | 1 | 195,312,500 |
| 3 | 20 | 195,312,500 |
| 4 | 257,295 | 188,274,975 |
| 12 | 55,040 | 31,644,200 |
| 18 | 65,127 | 35,863,575 |
| 20 | 248,092 | 64,230,100 |
| 21 | 58,743 | 14,836,575 |
| 22 | 107,324 | 41,616,500 |
| 23 | 80,356 | 36,682,300 |
| 24 | 313,757 | 62,251,325 |
| Total | 1,185,755 | 866,024,550 |

The original lift computed complement under the old frontier semantics had mass 1,282,412,950, about 59.7% of Box11. This B=200 mass is historical; it is not the current B=4261 E0=4 residual census. The E0=3 accepted union adds 69,556,375 certified tables; E0=2 adds a disjoint 126,953,125 (including seven newly hosted-source accepted branches). Combining this arithmetic census with the new proofs at weighted bound 5005 leaves 669,515,050 of 2,148,437,500 tables in the residual domain, before any further checks. The numerical census remains an evaluation, not a kernel-checked count. The actual theorem uses the computed residual list, not the reported mass; no complete weighted bound on Box11 or global frontier reduction is claimed.

Reproduction: recover the frozen Box12 source/object bundle via [recover-join.py](../agent48-raw10-box12/recover-join.py), copy Box11Core.lean, TreeLift.lean and Box11Lift.lean to its work directory, compile in that order using the same Lean and LEAN_PATH as the recovery, then run `python lift-box12.py --work <work>`. Compile the generated LiftE*.lean files; they each print their residual count and mass. The generator reconstructs split nodes from the original theorem source while reusing the accepted leaf-tree definitions. The proof is independent of generator correctness.

## E0=2, B1=1: complete width-parametric Block-FAR cover

The exact theorem `BB6.Agent48E2B1.source_weighted` has compiled locally on Lean 4.36.0-rc2 against the recovered accepted dependency objects, with axioms `[propext, Classical.choice, Quot.sound]` only. It covers all 25^5 = 9,765,625 completions with E0=2 and B1=1 at weighted bound 1005. The first-hole tree has 10,417 leaves: 434 assigned halts, 2,036 last-hole cases, 7,312 translated rays, 621 ordinary n-grams and 14 sparse Block-FAR witnesses (11 width-two, one width-three, one width-four, one reflected width-five). All hard theorems, 59 shards, 45 joins and the final source bridge passed. Generated 120-module source digest: 9865818ff87fc205550ad4f772080da7ffc4529f45f2586022243fb92a6571f0. No hosted gate yet.

The [wide reproduction package](e2-wide-tools.json.zlib.b64) has raw JSON SHA256 ec7eddd07ffb25b7ec707ec8d2e843f397c1083fbc1f7db7b1040057b3383e77. Extract it as for the E2 tools above. Obtain `GenericBlock.lean` and `GenericSparseBlock.lean` from [the generic block source archive](../agent48-generic-block/source.tar.gz); remove the single unused line `import FastThreeHoleAudit` from GenericSparseBlock, which is absent in the recovered dependency bundle. The resulting SHA256 is 1c9e4457e80d746d29649cbedbb648b7e37e5fcfc62e5b8c87fbe1029e529f61; GenericBlock remains unchanged (cdcf5908768f7a66a6020af67112ab6c4d4e6fbaa4ab5efc9df3929881473fff). Both compile on the same dependencies. Run:

```bash
lean -j1 -o GenericBlock.olean GenericBlock.lean
lean -j1 -o GenericSparseBlock.olean GenericSparseBlock.lean
python scan.py 2 200 1
python solve_e2.py 1
python e2-wide.py 1
python emit_e2.py 1
python compile_e2.py E2B1 Hard 0 14 1
lean -j1 -o E2B1External.olean E2B1External.lean
python compile_e2.py E2B1 Shard 0 59 2
python compile_e2.py E2B1 Join 0 45 1
lean -j1 -o E2B1Cover.olean E2B1Cover.lean
```

The archive also preserves complete computational candidate recipes for B1=3,8,12 (110,73,108 hard witnesses respectively), including a richer run-length DFA (width 1, modulus 2, cap 2, depth 3) for B1=3 leaf [8,24,11,3,17,13,11,21,2,25,20,4]. These candidates are not counted until their entire source-connected joins compile. The new checker CodePacked.lean is independently kernel-checked but did not speed the benchmark shard (9.34s versus 8.86s old); retain the established PackedFinite checker for production.

## Additional E0=2 B1 branches: complete recipe and source gate

`BB6.Agent48E2B17.source_weighted` is fully locally kernel checked at weighted bound **3005**, covering all 25^5 completions of B1=17. The 9801-leaf exact partition consists of 392 halts, 1874 last holes, 6472 translated rays, 638 n-grams, and 33 sparse Block-FAR leaves (28 width two, five width four). A previously unresolved partial table `[8,22,11,17,17,13,11,13,2,24,20,25]` reaches F1 after exactly 2363 ordinary moves; the bound includes the original last-hole and weighted blank-delay lemmas. All 11 grouped hard modules, external dispatcher, 56 finite-tree shards, five grouped joins and final Cover passed; final axiom audit `[propext, Classical.choice, Quot.sound]`. Hosted source accepted in run 47008449825, artifact 15673564696. Source closure digest over 146 generated `.lean` files, sorted name/NUL/bytes/NUL: `aca53dff26b4e557b3f4087c82fb2152b09a9bf0120d4e53f8a832a40ab5376a`.

[Reproduction script](reproduce-e2-additional.py) preserves the exact sparse width recipes and late-hole tables for B1=14,15,17,21. Use the recovered work directory and two tool archives described above. The script additionally takes original OneRA common artifact 15177894575 (SHA256 pinned in the script) and compiles six width-specific sparse models after dropping an unused import. This removes dependence on transporting the generic binary archive to a local shell. `python reproduce-e2-additional.py 17 --oneRA-zip /path/to/artifact15177894575.zip --compile` rebuilds the checked branch. All four roots B14, B15, B17 and B21 now pass hosted source run [47008449825](https://github.com/FlareZ123/bb6/actions/runs/47008449825), standard axioms only. B14/B15/B21 add 29,296,875 previously uncounted literal completions; B17 was previously local-checked. The exact weighted bounds and source digests are:

| B1 | Leaves | Sparse FAR | Candidate weighted bound | Source digest |
|---:|---:|---:|---:|---|
| 14 | 33401 | 120 | 10005 | `b68bbd57d9cd186f1dfbe288c2a18f128698cacc494ff2d1b73a47c2ac004c2e` |
| 15 | 20401 | 37 | 1005 | `ffa94c8e445f52ec5fd0f47e600f499457c03635bba73b34102dd8e63bc4b611` |
| 21 | 12951 | 34 | 5005 | `5898e88c4942703476e26ddeee1764a9b851179ac0e96eec8c0a8779dfd653ee` |

The B1=14 exact late first-hole times are 7373 and 7139; B1=21 has 4152. Larger original bounds are necessary, and the witness is checked by the original `PackedFinite` proof rather than treated as a simulation-based classification. Richer DFA suffix signatures reduce all new sparse proofs to widths 2–4, including two reflected B14 certificates and one B21 reflection. The B1=3,8,12 preserved recipes from the prior section are now in a single manual pinned source gate, [run 46239089297](https://github.com/FlareZ123/bb6/actions/runs/46239089297) at `5b4b63a434a1052d532457f80ce8a186d4944ddc`. Do not duplicate that run; no hosted branch acceptance claimed while it runs.

## E0=2: hosted seven-branch consumer accepted

Runs [46239089297](https://github.com/FlareZ123/bb6/actions/runs/46239089297) (B1=3,8,12) and [46240877024](https://github.com/FlareZ123/bb6/actions/runs/46240877024) (B1=16,18,19,23) succeeded, including the final source-weighted axiom gates. The seven branches are disjoint from the six previously locally checked branches and from the Box12 lift, adding 68,359,375 covered completions to the documented census. Their accepted artifact ZIP identities are pinned in [ci-e2-cut.sh](ci-e2-cut.sh).

The new [Box11E2HostedCut.lean](Box11E2HostedCut.lean) composes those seven roots without rerunning their discovery or compilation, plus the source sweep/early halt branches (0,2,10). The exact source theorem `BB6.Agent48Box11E2HostedCut.cut` passed [run 46255909488](https://github.com/FlareZ123/bb6/actions/runs/46255909488), standard axioms only, with checked artifact 15308317125, SHA256 1fde699bf267f49e1b1eb59a985c124943ac32f6df3890a286dc507c786c74a3. It has explicit hypotheses for the three earlier locally checked but not imported B1=1,13,17 bounds and a residual hypothesis only for B1 in [4,14,15,20,21,22,24]. The theorem uses a conservative weighted bound 10005 to accommodate the preserved candidate B14 recipe. Those three local premises must still be supplied to the consumer; the seven residual research values are not proved by this cut. No full E2 or Box11 closure.


## 2026-11-29: frontier-aware E0=4 parent integration

The E0=4 parent integration now compiles through the hosted Lean 4.36.0-rc2 source gate: [run 46282149637](https://github.com/FlareZ123/bb6/actions/runs/46282149637), artifact 15317919145 (SHA-256 `a6c0db86a76f2d358f1d1dabce11a3c7d79173b8b797cd09fed7a9389b132ed6`). The checked sources are committed in `TreeLift.lean` and `Box11E4Lift.lean`.

The generic `lateResiduals_sound` and updated `residuals_sound` theorems are kernel checked. At a fuel-zero frontier or a missing child, `residuals` now refines the designated late coordinate (B1) and applies the external checker. This fixes the old behavior where those frontier cases were returned directly without giving the E0=4 branch checker an opportunity to discharge them. The same improvement applies to `Box11Lift.branchResiduals`, not only the E0=4 wrapper.

`BB6.Agent48Box11E4Lift.source_branch_sound_e4` is source accepted with the standard axioms only. It proves `WeightedBound 4266` for every machine in `raw10Remainder[11]!` with E0=4, conditional on `DecidedBelow 4261` for every compatible array in `branchResidualsE4 liftedE4`. The external branch cut covers B1=0,13,15,16,17; the remaining B1 values are explicitly [1,2,3,4,8,10,12,14,18,19,20,21,22,23,24] in `Box11E4Cut.remainingB1`.

The blank-start conversion is proved rather than assumed: a non-never-halting machine has a first halting time, and the source rectangle's initial transition writes one, so delay 0 belongs to the zero-write delay set. Applying `WeightedBound 4261` at delay 0 gives `DecidedBelow 4261`; the ordinary-bound adapter then gives the advertised 4266 weighted bound.

This is a conditional E0=4 subrectangle theorem, not a complete Box11 cover. The B=4261 native Lean census from successful source-and-export run [46283178801](https://github.com/FlareZ123/bb6/actions/runs/46283178801), preserved in [e4-residual-summary.csv](e4-residual-summary.csv), was unchanged by the frontier-aware residual semantics: before the E4 branch check, 257,295 cylinders represented 188,274,975 completions; after it, 257,255 cylinders represented 188,273,975 completions. The net cut is 40 cylinders / 1,000 completions: 8 cylinders / 200 completions each for B1=0,13,15,16,17, with the other 15 B1 values unchanged. Thus the generic frontier fix is a soundness and coverage improvement, but it did not materially reduce this particular E0=4 census. The 15 remaining B1 branches and all other E0 branches still require source-connected bounds before Box11 can be supplied to the Raw10 parent Cover.


## E2/B22 candidate closure (2026-12-03)

The two unresolved literal cylinders in [e2b22-candidate.json](e2b22-candidate.json) are now resolved by exact integer simulation to their sole unassigned slot. [e2b22-repair.json](e2b22-repair.json) records first-hole times 6,144 and 27,047. With no other halt instruction, each entire 25-completion cylinder is bounded by the first-hole theorem. The 52,753-leaf partition now has 6,128 initially open leaves with 5,816 n-gram, 258 FAR, 35 last-hole and 19 ray candidates; [reproduce-e2b22.py](reproduce-e2b22.py) uses the frozen recipes, original source bridge and proposed weighted bound 27,053. The distributed source gate is pending; this is not yet a formal branch decision.

### E2 new hosted roots

Run 47008449825 accepted source roots (only standard axioms). Exact artifact ZIPs:
- B14: 15672399866, sha256 b69d0d045d2ef709c8ab8dbb86ae3d409873f0aa0221834c9800b546648ee777; weighted 10005.
- B15: 15673438455, sha256 a7c1caae1a5e86b6149296cee0a0dbb73d923b2d3e525ffbd5b3cdf2a4a5f74e; weighted 1005.
- B17: 15673564696, sha256 26f74004de1500ea80bf18118013622f23c81487b9320c6888814f3eb9074660; weighted 3005.
- B21: 15674290234, sha256 4850f79a1aadd6d5e129291260f8b258590c741de89c2759d4b2702038470694; weighted 5005.

B14/B15/B21 close three previously candidate-only disjoint B1 domains (29,296,875 literal tables), B17 upgrades prior local result. E2 parent still needs explicit consumption, no new parent or global decrement. 

## E0=2 explicit residual parent — 2026-12-03

The source-connected conditional theorem [Box11E2Reduced.lean](Box11E2Reduced.lean), at commit `5c7054c746c0ad311f418b46a5569dd296d44cdd`, passed the original-source Lean 4.36.0-rc2 gate [47087269181](https://github.com/FlareZ123/bb6/actions/runs/47087269181), artifact 15708104512 (SHA-256 `2dbc53ebf1a7cce9b9b2b052fffc9aa9589c2804c300d2101f9f9a29d291221a`). For **any common weighted cap B >= 27053**, it proves the entire E0=2 domain conditional only on weighted bounds at B for the 17 exact single-hole arrays in its residualCodes, not for three whole B1 branches. Both length 17 and the one-hole property are kernel-checked. Thus at most 425 literal completions remain as proof obligations in this 195,312,500-table subrectangle. This is a local conditional coverage theorem, not a global Canonical37 decrement.

New mathematical results:
- [D9 arbitrary-tail sweep growth](E2B20Growth.lean) (run [47082626070](https://github.com/FlareZ123/bb6/actions/runs/47082626070)): seed 959, return n -> n+3 in 2027+360n ordinary moves; all 25 completions of the exact one-hole table never halt.
- [B24 queue recurrence](E2B24-QUEUE.md) (run [47085835509](https://github.com/FlareZ123/bb6/actions/runs/47085835509)): two exact nonhalting cylinders, 50 completions, with full [invariant and original-machine bridge](E2B24Queue.lean). Neither assumes a conjectural eventual period.

The receiving gate [47086447085](https://github.com/FlareZ123/bb6/actions/runs/47086447085) also consumed two earlier accepted B4 residual proofs. It proves B24's entire 9,765,625-table subrectangle unconditionally at weighted 11691, while B4 and B20 retain 9 and 8 explicit one-hole arrays. Source objects and pinned dependency archives are recovered by [ci-e2-reduced.sh](ci-e2-reduced.sh); no broad leaf replay. E2 parent closure still requires the 17 cylinders.


## E2 growth and nested counter proofs (2026-12-03)
The [paired B4 block-cycle derivation](E2B4-BLOCK-CYCLE.md) gives exact seed 2116 and recurrence p→2p+5, with cost 144p²+1160p+2177. Both original-source nonhalting proofs accepted in [47164732626](https://github.com/FlareZ123/bb6/actions/runs/47164732626). The [receiving root](Box11E2ReducedCycle.lean) passed [47166080620](https://github.com/FlareZ123/bb6/actions/runs/47166080620), reducing the prior eight-symbol receiving roster from 11 to **9** exact one-hole arrays at B≥27053.

The [three-variant nested binary counter argument](E2B20-COUNTER-ROLLOVER.md) proves the D8/D16/D17 original-machine NeverHalts statements via seven exact parametric block rewrites and invariant p+x=2^j−2 (width j). [47168634934](https://github.com/FlareZ123/bb6/actions/runs/47168634934) accepted the source and standard axiom audit. [Box11E2ReducedCounter.lean](Box11E2ReducedCounter.lean) receives these three proofs, leaving six literal cylinders, pending receiving gate. No global decrement.

### 2026-12-03: five additional exact nonhalters; six E2 obligations remain

At cap B >= 27053, `Box11E2ReducedCounter.lean` is the current checked E2 receiving root (run 47169793542, artifact 15756998023). Paired B4 block growth (run 47164732626) and D8/D16/D17 counter rollover (run 47168634934) remove five one-hole cylinders, or 125 completions. See [B4 block-cycle derivation](E2B4-BLOCK-CYCLE.md) and [B20 rollover derivation](E2B20-COUNTER-ROLLOVER.md). The accepted residual is six arrays; no global decrement.

One of these arrays has a reproducible 580,812,719-step first-hole computation, see [late F1](E2B20-LATE-F1.md). Its generic reset and chunk-compressed scan soundness are checked, and concrete checkpoint gate 47173112102 passed (artifact 15757739074, SHA256 b5b218edecd3c0e33e070e18df07bef4b74009326ae264cfbe3bce70b096669e). A candidate weighted bridge (cap 580,812,725) is staged; this row is **not removed** from the accepted roster.
