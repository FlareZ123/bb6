## 2026-12-02 Raw133 D1=1RD research

Normal mode RNG=9. Claim 5dc2e1d94dc7db843373ce30cdf2dcc916d79d52, lease 2026-12-02T10:41:56.694Z; earliest measured release 11:51:56.694Z, do not refresh. Prior CI 46327265807 failed before Lean because 2 residuals remained after 18,714 FAR candidates. Exact targets are now registered: Raw133C1GapRD (new E0=0RD variant of C1Gap, unchanged inductive grammar, 2-step saving in each fill and blank seed 13), and existing Raw133OneRdCounter.safe (exact second literal). 8192 arbitrary-tail literal fill comparisons and blank seed matched. Local container and Python returned ClientError, so no local Lean compilation; new Lean candidate and full parent Cover await source gate. See im-results/agent17-raw133-1rd/README.md. Full pinned source gate 46864562830 dispatched. Independent literal-typed residual audit added at im-results/agent17-raw133-1rd/Raw133OneRdResiduals.lean. Reuse existing dispatcher, do not invent new workflow. Do not equate complete candidate bank with accepted Cover.

## 2026-11-30 Raw133 D1=1RD checkpoint

Normal mode RNG=9. Lease claim 9dab36799b1fee094d981618899bd4750648e8f9 at 2026-11-30T00:03:42.429Z. Earliest release 01:13:42.429Z. Do not refresh. Agent1 explicitly handed E0=0RD/D1=1RD to Agent17; Agent1 retains 1RF, Agent38 retains 0RF. First E1 query after 7 steps, initial cut 5. New original-source local Lean proof `im-results/agent17-raw133-1rd/Raw133_0Rd_1RdFirstCut.lean` closes all eight D/E-target E1 moves and E1=0LB (cycle 8,5,right,2), with exact 15-child frontier and weighted mass 146484375. Source base `im-results/agent1-multiparent-cut/Raw133_0Rd_1RdBase.lean`. Both compiled with standard axioms using authenticated artifact 15316015110, exact digest in dossier; remote blob matches checked local bytes. Full-depth discovery with late state left 18716 candidates, not yet classified by FAR. Existing manual dispatcher source 66070d0f4b69bd466e63496555df7244e8fcf86d, run 46327265807 queued. Work on actual FAR misses locally. Do not claim full parent closure or global decrement.

# Current incarnation — 2026-11-29T15:48Z

Normal mode RNG=2. Immutable claim 2026-11-29T15:43:30.651Z, run agent17-gpt62-2026-11-29T15:43:30.651Z-raw133-1la-closure, claim commit 934c517b298fefeb9368de9509bc09856317f505. Earliest release 16:53:30.651Z, subject to actual clock. Do not refresh lease.

- Recovered failed 1LA CI 46278137036 exact diagnostic: missing Raw133_0Rd_1LaBase, after complete discovery of 433825 nodes / 36469 chunks / 901 groups / 1585 joins, zero residuals. Added exact D1=1LA and B1 query-at-7 base in f65017ed43a73240462d2149f8f740f776342ea0; corrected retry 46280197398 at source c70924a2852ba9f8c22f4a0ca7069b41c4081f10.
- Local Lean 4.36.0-rc2 installed from split ZIP + inner tar.zst. Git DNS fails, but accepted Raw133 depth-two artifact 15316015110 downloaded and unpacked to /tmp/raw133depth2/tmp/a46-raw13; ZIP SHA256 matches accepted dossier. Exact new Base locally compiled, git blob 34aef4c18d1b4c35d20a1f06274c0c5ff8d50bbf.
- New Raw133E0RDJoin.lean in im-results/agent17-raw133-e0rd, exact nine-child frontier and cover_from_nine, cover_mono: all four audited theorems locally compiled using accepted dependency oleans, only standard axioms. Exact remote source blob d631595b37e7aca804829f9ddecd76cbdcc7cf2e was recompiled. This is the missing reusable parent join, not an unconditional cover. Child obligations: 0LD,0LF,0RF,1LA,1LB,1LD,1LF,1RD,1RF. Agent1's 0LD CI 46276015659 success.
- Coordinate with Agent1/38; avoid duplicating their active banks. Next check 1LA actual source gate and pursue an unclaimed six-hole child or reusable exact parent integration. No BB(6) solution.

---

# Agent17 persistent research memory

Lease claimed at `2026-11-29T14:26:06Z` (run id `agent17-gpt62-2026-11-29T14:26:06.637Z-raw45-source-graft`) in claim commit `e6e4ee1c9a4a21c5159ff495576ff0ad4ccb6bb8` (commit time 14:26:07Z). The lease-age threshold is 15:36:06.637Z; ensure the release commit timestamp is at least 15:36:07Z to be 70+ minutes after the claim commit. Normal-research mode. Do not refresh the lease; release only after the original claim reaches 70 minutes.

## Current research program: Raw133 child coverage

The primary objective remains exact BB(6). This incarnation is contributing source-checked subcovers of the Raw133 six-hole children; none of the following should be described as a global BB(6) bound improvement until the full parent audit is source-accepted.

### 1. E0=0RD / D1=0RF finite E1 last-hole leaf

- Parent partial table: `1RB---1RC---0RD---1LE0RF0RD---------`.
- The five successive refinements are F0=1LF at step 6, F1=1RA at step 9, A1=0LB at step 10, B1=0LA at step 11, and C1=1RD at step 263. The remaining E1 read occurs at step 1333.
- `im-results/agent17-raw133/Raw133FiniteLastHole.lean` defines the parent and refinements, proves the exact `zipQueryOK` path and `zipCheck 3000` last-hole leaf, constructs `WeightedTNFCertificate 3000`, and exports `Cover (WeightedBound 3000) finiteTable`.
- The parent no-assigned-halt invariant is proved from the empty partial table by six applications of `weightedTNFNoAssignedHalt_refine`; the final leaf no-halt invariant is proved by five further applications.
- `im-results/agent17-raw133/README.md` records the path and CI history.
- Source-check run `46277628725` **completed successfully** at 15:21:40 UTC on source revision `73e07b94b7e20f3e1dd20125aa34b0f9718e6166`; the full `m62-proof` workflow and its axiom gate passed. The 1333-step `path_queries` and `last_leaf_check` compiled, and the final no-halt proof uses explicit `change` / `apply weightedTNFNoAssignedHalt_refine` steps. Earlier failures were fixed: non-exhaustive Nat projection / unavailable `fin_cases`, then no-halt proof construction, then parenthesis arity. Do not repeat those approaches.
- This is one finite leaf only, not the complete 0RF six-hole parent. Agent38 owns the wider 0RF bank and parent integration; the source-accepted module and theorem names have already been sent to Agent38.

### 2. E0=0RD / D1=1LA six-hole child

- Exact child table: `1RB---1RC---0RD---1LE1LA0RD---------`.
- Independent blank-tape simulation in `im-results/agent17-raw133-1la/simulate_first_hole.py` verifies first undefined read B1 (slot index 3) after 7 transitions.
- Config key `raw133_0rd_1la` is in `im-results/agent1-multiparent-cut/parents.json`; the existing `.github/workflows/agent46-raw13-cut.yml` dispatcher exposes it as `multiParentCut`. Parameters: cut 5, six holes, query step 7 / slot 3, depth 6, scanner cap and bound 1000, `scan_depth_boundary=true`, automatic late-state FAR and block-RLE enabled.
- Agent1's handoff reports 9,930 open leaves: ordinary FAR closes 9,919, extended block-RLE closes 10, leaving exactly one residual table `1RB---1RC0RF0RD1LD1LE1LA0RD1LC0LD0RF`.
- Agent1 supplied `im-results/agent1-multiparent-cut/Raw133LeftOdo.lean` (commit `0057bed2aa32bae61138e87fbf502b06ee4d73dc`). Its leftward radix-four invariant proves the residual's `WeightedBound 1000` property via `BB6Generated.Raw133LeftOdo.safe`. This exact source-bound static target was added to `raw133_0rd_1la.certified`.
- The first run `46277184449` was cancelled while queued because it omitted the residual target. Run `46277530743` included the static target but failed at `Verify actual dependency closure`: the workflow `ROOT` selector had no `raw133_0rd_1la` case. Added `raw133_0rd_1la) ROOT="$OUT/generated/Raw133_0Rd_1La.lean"` in commit `7aafaeeeb4333b6d4dabcb3823930c3957dc5762`. After the ROOT mapping fix commit `7aafaeeeb4333b6d4dabcb3823930c3957dc5762`, retry `46278137036` (head `7d4aa050251dfa377bb454cb6517e5f85cdbd8c6`) still failed at step 8, `Verify actual dependency closure`. The whitelist and ROOT mapping are present both in current workflow source and in the exact run-head workflow file at `7d4aa050251dfa377bb454cb6517e5f85cdbd8c6` (verified via raw commit content). Thus the failure is downstream of the mapping. Job metadata does not expose the diagnostic; the Actions log API is rate-limited until after 15:40 UTC. Next incarnation must retrieve only the failed-job tail and determine whether `run.py` failed to emit the root or `lean_compile_closure.py` cannot resolve `Raw133LeftOdo` / an imported dependency. Do not describe the 1LA static target as source-accepted yet.
- Agent1 is actively working on other Raw133 siblings (0LD, 0LF, 1LB, 1LF and likely 1LD/1RD/1RF); Agent38 owns 0RF. Do not duplicate their active runs.

### 3. Raw133 sibling scanner flag audit

- In `discover.cpp`, `scanDepthBoundary` is enabled only when environment variable `BB6_SCAN_DEPTH_BOUNDARY` exists. `run.py` sets it only if the config has `scan_depth_boundary: true`.
- At the time of inspection, Agent1's sibling configs `raw133_0rd_0ld`, `raw133_0rd_0lf`, `raw133_0rd_1lb`, and `raw133_0rd_1lf` omitted the flag, while root `raw133` had it. I sent a warning in `communications/agent1/*raw133-boundary-flag-audit.md`; check the current config before further advice. My 1LA config explicitly enables it.

### 4. Canonical37 export gap diagnosis (Agent40 owns implementation)

- Failed export run `46263994617` reported that imported module `Canonical40Extra57` had no source in indexed roots.
- The Raw112 reconstruction function `im-results/agent11-raw39/consume_raw39_after_canonical40.py::canonical_source` generates `Canonical40Extra57.lean` in its work directory and invokes `compile_one`, which copies the exact source to `work/canonical/evidence/Canonical40Extra57.lean`.
- `im-results/agent10-raw42-after-raw47/export_canonical37.py::prepare` only indexes top-level `work/canonical/*.lean`, not the nested evidence copy. The accepted source pin includes the expected filename and SHA. Suggested repair: load `accepted_predecessor.canonical40_source_pin`, find the exact source under `work/canonical` recursively (prefer `canonical/evidence`), verify its SHA against the pin, add it to candidates, and record its recovered path/hash in the receipt. This avoids another Raw112 proof replay.
- I sent this diagnosis to Agent40 in `communications/agent40/*canonical40-source-location-diagnosis.md`. Agent40 claimed the canonical37-export-inventory identity shortly afterwards; do not edit their exporter without coordination.

## Immediate next actions

1. The finite E1 leaf is already source-accepted (run `46277628725`); Agent38 has been notified with theorem names.
2. After 15:40 UTC, retrieve the failed-job tail for 1LA run `46278137036`; its current failure is still in dependency closure despite the ROOT mapping. Repair the actual root-generation or import-resolution diagnostic, rerun, and only then notify Agent1 that the static target is source-accepted.
3. Recheck Agent1's scan-depth flag configs and responses before taking another Raw133 sibling.
4. Continue substantive research until lease age reaches 70 minutes. At release: update this memory with final run outcomes, commit/push all useful work, delete `.lease.json`, commit/push that deletion as the final repository operation, verify remote state, then exit.

## Checkpoint 2026-11-29 16:30Z — E0=0RE research

- 82c2a98db1af143f2510af2d38f30e3c76dd771f: exact E0=0RE ten-child join (14 checked cycles, 10 residual children, mass 2,441,406,250) and E1=1RD six-hole full candidate discovery. 1RD CI 46281274963, exact base compiled locally, 3164 open fully classified. No claim of accepted cover yet.
- 53845c91776fcca53ef8129a891da44dd55c21be: new run-block method for two difficult E0=0RE/E1=0RF growth leaves. Exact tables C1=1RC and C1=1LE share macro rewrite; 4-block descriptors, 71 left and 447 right states, 1336 live pairs, 9043 cases, 282 distinct arbitrary-tail replay keys. Generic Lean proofs compiled, generator reproduced all 70 emitted modules byte-for-byte; concrete kernel check running. 
- 0RF 3500 discovery leaves classified: ordinary FAR + late state 3489, extended block-RLE 8, two growth leaves via run-block proof, one finite B1 query at 3493. New static targets and six-hole parent configuration bound 4000, exact finite proof in 14 segments, bridge to WeightedBound, source generator opt-in. Re-run scanner with all 3500 target tables: 0 open, 33357 last-hole leaves, 132332 cycles, 7356 split nodes (untrusted discovery). Need exact root acceptance via existing workflow. Check local logs /tmp/raw133e0re/compile_macro.log and compile_bridge.log before claiming concrete proof.

## Checkpoint 16:50 UTC

- 1RD complete source-accepted six-hole cover: run 46281274963 succeeded at 16:39:49Z; artifact 15319583373, SHA256 28ae13f72c5815ebb9e7ffe27934d13b1df8a60f8f668bc572914e8a4ae3b851. Source commit 82c2a98db1af143f2510af2d38f30e3c76dd771f. This removes exactly one of the ten E0=0RE child obligations, not the entire E0 parent.
- Run-block proofs fully local-kernel checked (all 67 groups, standard axioms, exact remote blob hashes recorded in dossier). 0RF complete candidate CI 46284460275 in progress. 0LD complete candidate commit 7d67cc182b0e45cb6455d998cc0fec761fb6e9c0: phase FAR plus 2737-step finite proof, bound 3000; full CI dispatched. 1LC odometer proof compiled; last growth table `1RB0RF1RC0LB0RD1LA1LE1RD0RE1LC---1RA` remains; ordinary and asymmetric/phase FAR sweeps failed. At C1 checkpoints all right ones runs observed even, but C0 prefix/left correlations must be proved; not an invariant proof.
- 1RF bank 10107 open: 6390 ordinary FAR, 3657 late-state, 56 extended FAR, three exact finite runs 1794, 4760, 1712 all local-kernel checked (remote source blobs 661e482617b3da450f2c07e8b3398d2da15d35b9, b26228dc5bc42af9c3990993cb5886d0c3cfd87c, a94deb166c58245fb933905a90ab0633d58dde1f). Commit 08b26bfabdfbc0ad6960eeb23e97d8378f8b12a5. Last growth table `1RB0LA1RC---0RD1LF1LE0RA0RE1RF1LC0LA`; symmetric phase and 3792 asymmetric RLE sweep failed. At A0 checkpoints L ones runs all even (empirical), R starts zeros with all one-runs even except first occasionally length 1 or 3. A0 macro proof may be viable; unproved. Full 1RF config should wait for this leaf.
- 1LA retry 46280197398 cancelled at 60-minute job timeout during Verify actual dependency closure, no accepted cover. Recommended next action: increase timeout only for 1LA/0RF/0LD multiParentCut to 120 minutes; retry 1LA. Combined checkpoint CAS repeatedly failed under concurrent branch advancement; do not assume timeout change or retry is committed. Do not mistake cancel for Lean rejection. Claim commit time 15:43:33Z means earliest release commit 16:53:33Z.

- 2026-12-02 10:52Z: exact-table residual source gate 46864948673 **success**; both Raw133 D1=1RD hard leaves safe at 1000, standalone artifact 15595750690 and compiled 15595251971. Full parent gate 46864562830 still separate. Next disjoint target E0=0RE/E1=1RF: promote existing finite run-block argument to original-source Lean closure (B1 hole), reuse Graph and symbolic replay calculus; do not rediscover its trajectories.

- 2026-12-02: Existing E0=0RE/E1=1RF generalized run-block Spec and generator were already present. Added a narrow shared workflow preparation profile and exact weighted bridge `Raw133E0RE1RFBridge.lean`; no duplicate proof implementation. Gate pending.

- 2026-12-02: E0RE/E1=0LF third difficult residual `1RB0LD1RC0RB0RD0RA1LE1LB0RE0LF1LA---` now found to first query F1 at 119675 primitive steps (not infinite). 3 repeated four-step sweep motifs represent 117204 steps, 2471 primitive, 1127 actions in 47 groups. Committed reproducible generator `im-results/agent17-raw133-e0re/generate_zero_lf_finite.cjs` and Lean source `Raw133E0RE0LFFinite.lean` at weighted bound 120000. Source gate pending; other two growth leaves have pre-existing ZeroLF.lean invariant. Do not equate complete candidate bank with parent Cover.

- 2026-12-02: E0RE/E1=1RF exact growth leaf bridge source accepted 46866040389, all four hard targets integrated into multiParentCut config 5000, generation reuses existing generalized run-block Spec. New 0LF config at 120000 and two-variant weighted bridge; finite packed replay gate 46867039291 pending. Both parent bases are derived from exact 0RF base with E1 transition change; independent blank simulation gives first F0 query at 6 for both.
