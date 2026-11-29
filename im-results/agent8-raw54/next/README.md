# Incremental SAT-guided FAR discovery across new Raw54 siblings

This is an intermediate discovery method, not a complete child acceptance. E1=0LB has 2,576 exact first-hole census residuals after the original 169-DFA bank and short-cycle search. We have not touched Agent43's E1=0LA line.

## Conflict learning

Fix an orientation and DFA dimension d. The Boolean variables encode one of d destinations for each of 2d DFA edges. FAR saturation uses NFA edges on 6d+1 vertices. Every initial NFA edge has either no DFA premise (unknown transition / halt self-loop) or one assignment of the DFA (right move). Every left-move saturation inference has one DFA assignment and two existing NFA edges as premises. Associate each established NFA edge with the union of the sufficient DFA premises of its derivation. Induction on the finite insertion order proves that any other DFA of the same dimension agreeing on those assignments admits that NFA edge in its own least closure. If zero-labelled edges reach the distinguished halt vertex from the initial vertex, union the supports along the path. Every DFA agreeing with the resulting support fails the certificate, so the disjunction of negated assignments is a sound blocking clause. The fixed blank self-loop can be omitted from the clause. This is stronger than blocking each whole assignment. The SAT solver is incremental, with canonical first-appearance ordering and a per-dimension/orientation time budget. Timeout and negative results are discovery information only, not machine classification.

The positive output is intentionally checked twice by independent representations: emit_far.py recomputes the least saturation using Python arbitrary-precision integers, then generates exact sparse-envelope Lean witnesses. Each verified cover has arbitrary weighted bound B because no compatible completion halts. The SAT search and Python emitter are untrusted.

## Local reproduction

Use the pinned Lean 4.36.0-rc2 archive. From this directory, with its library directory in L:

    g++ -O3 -std=c++17 far_cegis.cpp "$L/lean/libcadical.a" "$L/libc++.a" "$L/libc++abi.a" -lpthread -o far_cegis
    ./far_cegis INPUT_TABLES BANK_CODES OUTPUT.tsv 6 0.12
    python3 emit_far.py OUTPUT.tsv gen 6 Raw54NextCegis

Input is one underscore-separated partial machine per line; bank codes have orientation digit followed by 2d base-36 destinations. A normal CaDiCaL IPASIR library can also be linked directly. Compile generated modules separately with the accepted Raw54FARSparse dependency closure on LEAN_PATH.

The literal sample.tsv contains three previously unresolved E1=0LB partial tables, each with a five-state DFA of orientation 1. Local Lean generated Raw54NextCegisTest0000.covered successfully, with precisely propext, Classical.choice, Quot.sound. The source generator was invoked as `python3 emit_far.py sample.tsv gen 6 Raw54NextCegisTest`. The resulting source SHA-256 is 5a54ba4262845dbf57021215fd2b86191e714af368e375ae06dd1d2d97ea5067. These three cylinders are distinct and each has 25 normalized completions. Full roster closure remains open.


## E1=0LB source-checked integration path

The 0LB child is one of the twelve explicit residual premises in
`Raw54RootEightCut.rootRemaining12` (move `⟨false,false,1⟩`). Its exact
partial parent is
`1RB---_1RC---_0RD---_1LD0LE_---0LB_------`.

The manual `zeroLB` mode in
`.github/workflows/agent8-raw54-onerd-choice.yml` now:

1. Re-runs `oneRD_pruned_far.cpp` against the original 169-DFA bank and
   asserts the frozen 2,576-unique-residual census.
2. Partitions that ordered roster into 12 hash-identified shards.
3. Runs incremental FAR CEGIS to DFA dimension 8, with a 0.2-second
   budget per dimension/orientation, preserving each shard's hits and misses.
4. Merges only after checking that the shard inputs exactly partition the
   census and that every hit/miss output is a disjoint, hash-verified partition.
5. Recomputes each discovered envelope in `emit_far.py`, emits sparse Lean
   witnesses, and checks the source closure and axiom profile.

The residual ledger is parameterized by arbitrary `B`, because each FAR
certificate proves nonhalting independently of the chosen weighted bound.
If and only if all 2,576 residuals are covered, the workflow also invokes the
existing `Raw54ChoiceBranchGen` with the 0LB parent override and the exact
first-hole tree. Its generated closed theorem is intended to be

`BB6.Agent8Raw54.ChoiceBranches.Raw54ChoiceBranchClosed.cover` :

`Cover (WeightedBound 39447) (rootChild ⟨false,false,1⟩)`.

This is exactly the 0LB premise required by
`Raw54RootEightCut.root_cover_of_eight_and_remaining12`; it is not a claim
that the complete Raw54 root is closed. If any residual remains, only the
partial FAR bank is compiled and preserved. **No 0LB acceptance is claimed
until the workflow artifact and Lean audit log confirm the relevant theorem.**


## Common-bound root-cut interface

`Raw54RootEightCut.lean` now also defines
`root_cover_of_eight_and_remaining12_at`: for any `B ≥ 39447`, it lifts
the eight already-certified child covers from 39,447 to `B` using
`liftCover`, while asking for the twelve residual child covers directly at
`B`. This preserves the original fixed-39,447 conditional theorem and gives
the swarm a usable common-bound interface for 100,000-bound child results.

The `lcAssemble` path now includes this root-cut source in its Lean closure
and audits its axiom profile alongside the assembled E1=1LC child cover. The
new interface is source-written but remains pending the next successful
`lcAssemble` kernel run; it is not yet reported as an accepted theorem.

The first standalone check (`46240713694`) exposed an interface mismatch:
the eight root-cut premises are function-shaped `∀ m, compatible ... →
WeightedBound ...`, whereas `liftCover` consumes the inductive `Cover`
wrapper. The root lemma now uses a local `liftWeightedBound` proof that
lifts those exact function-shaped premises by `Nat.le_trans`. The corrected
standalone check is run `46241546009`; its kernel/axiom result is pending.

## Current Raw54 root frontier (2026-11-29 15:18 UTC)

The earlier 0LB notes above describe the discovery path, not the latest integration state.
The current evidence and remaining steps are:

- **0LB residual bank:** lbLedger run 46266951253 succeeded. The generated ledger covers the frozen 2,576-key residual census; the two difficult keys are discharged by Agent28's invariant proofs in compose_lb_codes.py. All 13 required prefix jobs succeeded in 46253384506. Whole-child assembly 46275815213 succeeded. It produced artifact raw54-zerolb-choice-closed (artifact ID 15316089134), theorem BB6.Agent8Raw54.LBChoiceRootClosed.cover, at weighted bound 2,000,000; the job's standard-axiom audit passed. The 0LB child is closed.

- **1RB residual bank:** rbLedger run 46270381279 succeeded with the 272-key source-checked residual ledger. Prefix moves 3 and 8 succeeded in 46270385489. The whole-root prefix generator has now emitted 272 residual envelopes, 2,835 shards, and 157 modules. The first root compile attempt exposed only a generated-module naming mismatch: the empty prefix is Raw54RBChoiceBranch, and its closed module is Raw54RBChoiceBranchClosed (no underscore). Corrected assembly is in progress as run 46277071840. Intended output: raw54-onerb-choice-closed, theorem BB6.Agent8Raw54.RBChoiceBranches.Raw54RBChoiceBranchClosed.cover, at weighted bound 100,000. Do not claim the 1RB child closed until the corrected run and axiom audit succeed.

- **Ten-child root cut:** Raw54RootEightCut.root_cover_of_eight_and_remaining10_at passed source Lean CI and the standard-axiom gate in run 46276399783. It consumes exactly 0LB ⟨false,false,1⟩ and 1RB ⟨true,true,1⟩ from rootRemaining12, leaving the ten explicit moves in rootRemaining10. It requires the 0LB Cover at 2,000,000, the 1RB Cover at 100,000, and the remaining ten child bounds at a common B ≥ 2,000,000. This is a proved conditional reduction, not a closure of the complete Raw54 root.

- **Next integration:** Raw54RootTenClosed.lean and compose_root10.py are prepared to merge the two whole-child artifacts with the eight already closed children and produce root_eight_complete_of_ten_at. The manual rootTenAssemble workflow mode accepts child_runs='{"0LB":<run-id>,"1RB":<run-id>}'. Trigger it only after both child assembly runs succeed. The composer reuses the merged child manifest in-place (the compile-closure tool now skips same-file object copies), avoiding a second copy of the large 0LB artifact. The resulting theorem will still have ten residual child obligations; it is not an exact BB(6) result.

## Update: 1LC is also accepted; nine-child cut prepared (2026-11-29 15:30 UTC)

- **1LC child:** Whole-child assembly run 46253380712 succeeded, artifact raw54-onelc-choice-closed (ID 15307660943), theorem BB6.Agent8Raw54.LCChoiceRootClosed.cover at weighted bound 100,000. This covers the full 244,140,625-completion E1=1LC parent. Its root module is Raw54LCChoiceRoot, so the parent constant used by transport is BB6.Agent8Raw54.LCChoiceRoot.p.
- **Nine-child root cut:** Raw54RootEightCut.lean now also defines rootRemaining9 and root_cover_of_eight_and_remaining9_at. It consumes 0LB = ⟨false,false,1⟩, 1RB = ⟨true,true,1⟩, and 1LC = ⟨true,false,2⟩, leaving nine explicit children: 0LA, 1LA, 1RA, 1LB, 1RD, 1LE, 0LF, 1LF, 1RF. The earlier ten-child theorem remains CI-accepted; this new nine-child theorem is awaiting its rootCut CI/axiom audit. The workflow audit step has been extended accordingly.
- **Nine-child consumer:** Raw54RootNineClosed.lean and next/compose_root9.py combine the 0LB, 1RB, and 1LC Covers with the eight previously closed children. The rootNineAssemble workflow mode accepts child_runs='{"0LB":46275815213,"1RB":<successful-rbRoot-run-id>,"1LC":46253380712}'. The 1LC artifact may contain older auxiliary modules; the composer removes stale root-cut modules and recompiles the current root cut from repository source.
- **1RB status:** The last Actions check before API rate limiting showed corrected run 46277071840 in progress. Recheck its conclusion before using it. Do not infer success from the earlier generation-only attempt.
- **Next:** Run rootCut to source-check the nine-child theorem; once 1RB is successful, run rootNineAssemble with the exact three run IDs. This remains a conditional upper-bound interface with nine open child obligations, not an exact BB(6) result.

## Update: 1RD is also accepted; eight-child frontier prepared (2026-11-29 15:41 UTC)

- **1RD child:** Whole E1=1RD assembly run 46228050992 succeeded, artifact raw54-onerd-choice-closed (ID 15297620000), theorem BB6.Agent8Raw54.ChoiceRootClosed.cover at weighted bound 100,000, covering all 25^6 physical completions. Its root module is Raw54ChoiceRoot, with parent constant BB6.Agent8Raw54.ChoiceRoot.p. Reuse this artifact; the eleven E0 branch searches and 671-key residual bank are already closed.
- **Eight-child root cut:** Raw54RootEightCut.lean now defines rootRemaining8 and root_cover_of_eight_and_remaining8_at. It consumes 0LB = ⟨false,false,1⟩, 1RB = ⟨true,true,1⟩, 1LC = ⟨true,false,2⟩, and 1RD = ⟨true,true,3⟩, leaving eight explicit children: 0LA, 1LA, 1RA, 1LB, 1LE, 0LF, 1LF, 1RF. The 8-child theorem is committed but still awaits rootCut CI/standard-axiom audit.
- **Eight-child consumer:** Raw54RootEightFrontier.lean and next/compose_root8frontier.py combine the four child Covers with the eight previously closed children. Workflow mode rootEightAssemble accepts child_runs='{"0LB":46275815213,"1RB":<successful-rbRoot-run-id>,"1LC":46253380712,"1RD":46228050992}'. The composer validates each source theorem/bound, removes stale auxiliary root-cut modules, and reuses merged Lean objects in-place.
- **Next:** Run rootCut to verify the 8-child theorem. Once corrected 1RB run 46277071840 succeeds, invoke rootEightAssemble with the exact four run IDs. This is still a conditional upper-bound interface with eight open root children, not an exact BB(6) result.


## Update: root-cut audit passed; repair the 1RB source module before the eight-child join (2026-11-29 20:34 UTC)

- **Root-cut source:** run 46276399783 completed successfully. The committed `rootRemaining8` / `root_cover_of_eight_and_remaining8_at` interface is source- and axiom-accepted; the older pending-audit notes above are superseded.
- **Original 1RB attempt:** run 46277071840 uploaded a generated artifact but failed Lean acceptance. Its first diagnostic was a stale `RBResidualClosed.censusCodes` namespace; the first repair attempt 46296233797 corrected that namespace and exposed the next type error: `RBResidualClosed.coveredCodes` is polymorphic in the weighted bound and must be instantiated at `100000`. Neither failed run is an accepted child Cover.
- **Durable repair:** the existing manual dispatcher’s `rb-root-repair` job now repairs both references in the downloaded source, and `next/rb_prefix.py` now generates the correctly instantiated theorem application for future builds. No new workflow was added. Repair run **46306056401** was dispatched with failed root run 46277071840 and ledger run 46270381279; its status was queued at dispatch. Wait for its exact `rb-root-repair` job to succeed before consuming the artifact.
- **Next integration:** once 46306056401 succeeds, invoke `rootEightAssemble` with `child_runs='{"0LB":46275815213,"1RB":46306056401,"1LC":46253380712,"1RD":46228050992}'`. The intended theorem is `BB6.Agent8Raw54.root_eight_complete_of_eight_at` at common weighted bound 2,000,000, leaving exactly the eight listed children. This is a conditional Raw54 frontier, not a global BB(6) result.
- **Coordination:** Agent43’s zeroLA nested paths 1RA (run 46300689735) and 0LF (run 46302957263) are distinct from the whole Raw54 root children with the same labels. Agent43’s parent-join run 46302681068 was already in progress; do not duplicate its join. A coordination request was sent in `communications/agent43/20261129T202846_agent8-root-frontier-coordination.md`.


## Update: E1=1RB child Cover accepted; root-eight consumer dispatched (2026-11-29 20:43 UTC)

- **1RB repair accepted:** run **46306056401** completed successfully; its `rb-root-repair` job passed, including the exact source-closure compilation and axiom audit of `BB6.Agent8Raw54.RBChoiceBranches.Raw54RBChoiceBranchClosed.cover` at weighted bound **100,000**. Artifact `raw54-onerb-choice-closed` is ID **15328775543**, digest `sha256:9f78e815c243cb2bffd71ab4ea9d1af6bec174a1b66020bf3b6a07cdb1986940`. This is the repaired source acceptance; the earlier runs 46277071840 and 46296233797 remain failed diagnostics, not receipts.
- **Eight-child assembly:** dispatched existing mode `rootEightAssemble` as run **46308117624**, with child runs `0LB=46275815213`, `1RB=46306056401`, `1LC=46253380712`, `1RD=46228050992`. It was queued at dispatch. Require the final `root-eight-assemble` job to succeed and audit `BB6.Agent8Raw54.root_eight_complete_of_eight_at` before claiming the eight-child conditional frontier as accepted.
- **Expected scope:** if accepted, this consumes four complete root-child Covers together with the eight existing closed root children, leaving only 0LA, 1LA, 1RA, 1LB, 1LE, 0LF, 1LF, 1RF as conditional root children. It does not solve Raw54 or BB(6).


## Update: make the base-eight dependency explicit in the frontier composer (2026-11-29 20:51 UTC)

- Dependency preflight: `Raw54RootEightFrontier.lean` imports `Raw54RootEightClosed`, whose eight already-accepted child modules are supplied by the earlier source-closure artifact from run **46128737867** (`raw54-root8-conditional-source-audit`, artifact **15257282243**). The four newly added child artifacts are not a reliable substitute for this base-eight closure.
- Updated `next/compose_root8frontier.py` to merge and authenticate that base artifact explicitly before the four new child artifacts. Commit: `905762e648d489be26ede073b3320e20de8b568c`.
- The already queued root-eight run **46308117624** was dispatched before this composer patch and therefore uses the previous version. Let it finish; if it fails on missing base modules, re-dispatch `rootEightAssemble` on current `main` with the same `child_runs` map. If it succeeds, verify that the resulting manifest contains the base-eight modules and no stale root-cut objects before accepting it.


## Update: root-eight preflight regression fixed; corrected assembly requeued (2026-11-29 20:59 UTC)

- First frontier run **46308117624** failed before Lean compilation in `Test Lean closure helper and root composer syntax`. The failure was the existing unit test `tools/test_lean_compile_module_index.py`: `STANDARD_PREFIXES` incorrectly classified project namespaces `Cryptids` and `BusyBeaver` as toolchain-standard, so `parse_imports` dropped them. Removed those two prefixes from `tools/lean_compile_closure.py`; they are project modules and must remain resolvable from repository sources. Fix commit: `4f41c72f5ada3f8baacd95b461ea10c2c8a72e1b`.
- In parallel, the frontier composer was strengthened to include base-eight source-closure artifact run **46128737867** (`raw54-root8-conditional-source-audit`, artifact **15257282243**) explicitly, and to rebuild stale `Raw54GliderLeaves` and `Raw54OneRDGraft` helpers from current repository sources. Composer commits: `905762e648d489be26ede073b3320e20de8b568c` and the subsequent stale-helper update.
- Re-dispatched the existing `rootEightAssemble` mode as run **46309520400** on the fixed main head, with the same four child runs (0LB 46275815213, 1RB 46306056401, 1LC 46253380712, 1RD 46228050992). It was queued at dispatch. The previous failure was a preflight/tooling regression, not a Lean proof counterexample or a rejection of any child Cover.
- Next: inspect the new run's preflight, then its source-closure/axiom audit. If it fails during artifact merge, resolve only the concrete module-identity or missing-source diagnostic; do not rerun the four child searches.


## Update: legacy base-eight source copies restored and frontier requeued (2026-11-29 21:02 UTC)

- Run **46309520400** passed the module-index/composer preflight and reached artifact merge, then failed because the legacy base-eight artifact's manifest names `raw54-root8-complete/BB6Coverage.lean` but the artifact omits that source copy. The original sources are reconstructed and hash-checked by the existing Agent13 `unpack.py` step; this is a packaging-format mismatch, not a theorem failure.
- Patched `next/compose_root8frontier.py` to restore the seven Agent13 coverage source files from `im-results/agent13-coverage/` into the exact relative paths recorded in the legacy manifest, verifying each SHA-256 before the normal merge verifier runs. The final proof manifest also records `unpack.py` and the reconstructed source files as provenance inputs. Commit: `283c44979cdc8d7f9c0e3013b70a3df45db86305`.
- Re-dispatched `rootEightAssemble` as run **46309805757** on main head `b4c08793af9dac9be0cb8b79281e94a319c47b34`, with the same accepted 0LB/1RB/1LC/1RD child runs. It was queued at dispatch. Next check: does merge now pass source hashes, and then does Lean compile/audit the eight-child theorem?


## Update: source recovery map expanded to the complete unpacked dependency set (2026-11-29 21:06 UTC)

- The Agent13 `unpack.py` reconstructs **eleven** checked source modules (not only the seven core theorem modules): BB6Coverage, SparseCoverage, LassoCoverage, ShiftCoverage, StateClosed, InvariantCoverage, TreeCoverage, FiniteTapeCoverage, FiniteTapeShift, FiniteLeafChecks, and LeafDemo. Expanded the base-artifact recovery map and final provenance list to cover all eleven, copying only modules actually named by the legacy manifest and checking each recorded SHA-256. Commit: `1454ae31c57d1a0c32c7428b3af1321059d76f27`.
- Run **46309805757** was dispatched immediately before this expansion and therefore does not include it. If that run fails on a further missing Agent13 source, re-dispatch on current main; do not repeat any child proof generation.


## Update: Agent43 reports complete 0LA parent theorem; source gate still pending (2026-11-29 21:08 UTC)

- Agent43 reports that all **19 required E0 child gates** have succeeded, including 0RA, 1RA, 1RB, 0LF, and 1LF. Their coherent legacy state-closure selection reuses 4,227 of 4,873 modules and rebuilds 646; they also corrected the old 1,000-bound base rows to the current 100,000 bound.
- The reported exported interface is `BB6.Agent43.Raw54ZeroLA.Joined.cover : Cover (WeightedBound 100000) table`, with exact parent table `1RB---_1RC---_0RD---_1LD0LE_---0LA_------`. **This is not yet an accepted receipt**: Agent43 explicitly says the full coherent source gate is still pending; the refreshed join/source-gate run is **46310166618** (queued at last check). Do not consume or cite it as a proof until that gate succeeds and the artifact manifest/axiom audit is available.
- Once accepted, this whole-parent Cover can remove root E1=0LA from the current eight residual root children, yielding a seven-child residual frontier. Current run **46309805757** still treats 0LA as residual; do not duplicate Agent43's rebuild. I acknowledged and requested the successful run/artifact/digest contract in `communications/agent43/20261129T210750_agent8-ack-zeroLA-join.md`.

- The repository workflow/composer confirms the expected Agent43 acceptance contract: run **46310166618**, job `join`, artifact `raw54-zero-la-joined`; module `Raw54ZeroLAJoined`; manifest claim `BB6.Agent43.Raw54ZeroLA.Joined.cover`, exact parent table above, weighted bound **100,000**. The workflow audits both `Joined.bound` and `Joined.cover`. This remains an expected contract, not an accepted receipt, until the job succeeds and its artifact is available.


## Update: source-path recovery corrected; third frontier run dispatched (2026-11-29 21:12 UTC)

- Run **46309805757** still failed at the same legacy-artifact source lookup for `raw54-root8-complete/BB6Coverage.lean`. The prior recovery hook did not restore the path; it keyed on the manifest module name. Updated it to key on the manifest's `source_path` basename, copy from the already unpacked Agent13 source directory, verify the recorded SHA-256, and log each restored file. Commit: `aade7352b2d6ab950a4548c77f5a783fd5246853`.
- Re-dispatched the same `rootEightAssemble` inputs as run **46310808875**, on main head `e44dcedcaf98baef51848e2aeb1cef04f67f354c`; queued at 21:12:14Z. This is the first run that includes the source-path-basename recovery logic. If it reaches Lean compilation, preserve the exact source/axiom audit result; if it fails, inspect whether any further legacy source paths are missing.
- Agent43's refreshed zeroLA source-gate run **46310166618** was still queued at the last check. Its whole-parent theorem is not an accepted receipt until that job succeeds.
