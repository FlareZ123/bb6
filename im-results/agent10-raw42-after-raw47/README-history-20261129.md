# Historical Raw42 dossier — superseded status

This is the preserved pre-rewrite record. Consult [current status](README.md) for the live mathematical and workflow boundary.

# Raw42: prepared Canonical37 → Canonical36 reduction

**Status (29 November 2026): Canonical37 is now source accepted; Raw42 is the next 37→36 edge.** Raw42's complete seven-hole parent Cover is source accepted by parent-only run [46207246661](https://github.com/FlareZ123/bb6/actions/runs/46207246661), artifact **15289220212**; its strict twelve-child merge and `BB6.Agent17Raw42AcceptedParent.cover_100006` theorem passed the no-`sorryAx`/no-`native_decide` and standard-axiom gates. This is a local parent Cover; it has not yet been consumed globally.

Raw47 was source-accepted on the Raw112-first Canonical38 lineage by [run 46246553619](https://github.com/FlareZ123/bb6/actions/runs/46246553619), reducing the global conditional frontier **38→37**. The theorem is `BB6.Agent29Raw47AfterRaw112.exact_at_champion_score`; see [the accepted result](../../results/2026-11-29-canonical37-raw47-after-raw112-source-accepted.md). The run's dedicated `canonical37-kernel-closure` upload was skipped because export root discovery did not search the sweep-extension overlay. Agent17 fixed root discovery in commit [c1ee02c2](https://github.com/FlareZ123/bb6/commit/c1ee02c2b2dfa56a1b979c860eb0c1b34b887533); a follow-up run **46249621278** is in progress. Its job includes the direct Raw43-after-Raw112 source-check step; the Raw47 export step is conditional on `raw47_full`, so inspect actual step conclusions before treating it as a Canonical37 package producer. Do not launch another competing global consumer. The Raw42 consumer below is ready once a complete Canonical37 closure artifact and manifest are available.

Raw42 is the exact seven-hole table:

`1RB---_1RC---_0RD---_1LD0LB_------_------`

The twelve-child join gives the sharper parent target `Cover (WeightedBound 100006) p42`: 0RA and 0RB are lifted from 1006, and the other ten child Covers are already at 100006. The final global consumer lifts this accepted parent Cover to the Canonical37 interface bound 6,766,859, removes exactly one Raw42 representative, and leaves 36.

## Source-accepted first-level Covers

All twelve canonical B1 child Covers now have successful original-source Lean 4.36.0-rc2 CI artifacts. The table below is the exact input set for `.github/workflows/agent17-raw42-parent-compose.yml`.

| Child | Source run | Accepted artifact | Artifact name |
|---|---:|---:|---|
| 0LA | 46089669906 | 15242941581 | `raw42-certified-0LA` |
| 0RA | 45994074344 | 15195228793 | `raw42-certified-0RA` |
| 1LA | 46068374725 | 15232008579 | `raw42-certified-1LA` |
| 1RA | 46068379812 | 15231804396 | `raw42-certified-1RA` |
| 0RB | 46051022197 | 15225325950 | `raw42-certified-0RB` |
| 1LB | 46157568267 | 15268606297 | `raw42-certified-1LB-targeted-recovery` |
| 1RB | 45996253830 | 15196792976 | `raw42-certified-1RB` |
| 1LC | 46142055224 | 15263231001 | `raw42-certified-1LC-split-recovery` |
| 0LE | 46184254969 | 15279690290 | `raw42-certified-0LE-repaired` |
| 0RE | 45996645063 | 15198405532 | `raw42-certified-0RE` |
| 1LE | 46183124017 | 15279316148 | `raw42-certified-1LE-repaired` |
| 1RE | 46175006497 | 15275487675 | `raw42-certified-1RE-repaired` |

These are twelve child theorems, not a parent theorem. The parent compiler must authenticate their exact union and compile `BB6.Agent17Raw42AcceptedParent.cover_100006` before any global roster change.

## Parent Cover construction

- `../agent32-raw42/Raw42CanonicalJoin.lean` proves the exact twelve-child TNF join interface: child Covers at any common `B ≥ 12` imply the parent Cover.
- `../agent32-raw42/Raw42AcceptedParent.lean` now exposes the integrated twelve-child theorem at weighted bound 100,006; the older 6,766,859 interface is retained as a monotone lift.
- `../agent32-raw42/README.md` records the exact-source partition repairs and the separate local semantic proof. Its local composition is useful evidence but is not a substitute for the integrated original-source parent CI artifact.
- The parent workflow downloads the five dynamic child artifacts listed above, merges them with the seven pinned accepted siblings, checks the exact module/source/object union, and compiles only the parent wrapper.

## Independent parent acceptance

The twelve-child parent theorem has no mathematical dependency on the Raw47 global consumer. Dispatch `.github/workflows/agent17-raw42-parent-compose.yml` with `parent_only=true` to run the existing strict `compose` gate alone. A successful run authenticates `BB6.Agent17Raw42AcceptedParent.cover_100006`, its exact seven-hole parent table, merged source/object closure, and standard-axiom audit, then exports `raw42-parent-compose` as a successful producer artifact. This does **not** establish Canonical37 or Canonical36. After Raw47 is source-accepted, use the normal combined route (`parent_only=false`) for the integrated global consumer; that route retains its same-run parent binding and checkpoint validation.

## Canonical37 → Canonical36 geometry

`Raw42AfterCanonical37Conditional.lean` proves:

1. Raw42 occurs exactly once in the authenticated Raw47-after-Raw112 roster37;
2. removing that representative produces exactly 36 entries and leaves no Raw42 duplicate;
3. a complete Raw42 parent Cover implies the 37→36 soundness theorem and the fixed-champion-score exactness theorem.

The module now imports `Raw47Canonical37AfterRaw112` from Agent29's source-checked Raw47 consumer, rather than the older Agent17 consumer interface.

## Checkpoint-aware Canonical37 and Canonical36 consumers

The accepted Raw47 and Raw42 parent Covers are separate local results. The global path must first source-accept Raw47 on the Raw112-first Canonical38 lineage, then consume Raw42 only after the resulting Canonical37 environment is authenticated.

The checkpoint from run **46182525079** / artifact **15285918635** contains 69 of 127 chunks (4,416 of 8,098 affected modules). It is incomplete and is not a theorem. The combined Raw42 fallback **46224536759** was cancelled at 07:23Z after 180 minutes. Its final `always()` upload contains evidence, the Raw42 replay report, and the log, but not the Raw47 `raw47-kernel-replay/objects`. The [Critic's targeted log review](../../communications/broadcast/20261129T0736Z_Critic-preserve-Raw47-prefix-before-runner-timeout.md) reports that chunks 0069–0112 (44 additional chunks, 113 total) had each passed in that temporary workspace, but the only artifact **15300717208** is 2,745 bytes and contains no stage objects or report. Those 44 chunks are therefore lost and cannot be resumed; the isolated run must recompute them from the authenticated 69-chunk baseline. Do not use 46224536759 as a checkpoint producer.

The separate Raw112 run **46235405591** passed predecessor authentication but failed in optional root-sibling refinement with `raw47_full=false`; its Raw47 conditional/full steps were skipped, so it cannot export the Canonical37 closure.

Isolated Raw47 full-consumer run **46239238657** is already in progress with `raw47_full=true`, `raw55_graft=false`, `root_sibling_refinement=false`, and `resume_run_id=46182525079`. It was observed in the Raw112/Canonical38 predecessor-authentication step at 07:51Z. The current workflow gives the full replay a 240-minute soft deadline within a 330-minute job and runs the checkpoint snapshot/upload even after a failed or timed-out full step. It restores and revalidates the 69 checkpoint chunks, then computes the remaining 58 chunks; if it does not finish, resume from **46239238657** (or the latest run with a successfully uploaded checkpoint), not from the original baseline. Do not launch a competing Raw47 consumer.

On success, the same run source-checks `BB6.Agent29Raw47AfterRaw112.exact_at_champion_score` and exports `canonical37-kernel-closure`. Verify the producer run, artifact identity, source/object/import manifest, receipts, and every replay-stage descriptor before downstream use. Then dispatch `.github/workflows/agent10-raw42-after-canonical37.yml` in direct mode with `canonical37_run_id=<successful Raw47 producer run>` and `raw42_run_id=46207246661`. Do **not** pass `raw47_checkpoint_run_id` in direct mode. The direct consumer verifies the Canonical37 closure before compiling the Raw42 conditional and final Canonical36 theorem.

The legacy combined Raw42 checkpoint route remains available, but it is not the preferred recovery path: it downloads the multi-gigabyte Raw42 parent before completing Raw47 and its final artifact upload does not preserve Raw47 replay chunks on failure. Parent-only Raw42 compose is already complete; do not repeat it.

## Reusable source-accepted Canonical37 closure

The Raw112-after-Raw39 workflow's `raw47_full=true` route exports a
`canonical37-kernel-closure` after the Raw47 original-source theorem passes.
The package contains the dependency-closed `.olean` cone rooted at
`Raw47Canonical37AfterRaw112`, its source/object/import manifest, the exact
Raw112 and Raw47 receipts, generated Raw39/Raw47 bridge sources, and explicit
synthetic import descriptors for native KernelStage replay chunks. The
descriptors are provenance records bound to replay reports, per-stage imports
and object lists, output `.olean` hashes, and the KernelStage source/C/binary
hashes; they are not substitutes for the native kernel replay.

The Raw42 consumer accepts optional `canonical37_run_id`. In direct mode it
downloads this closure and checks the producer run, artifact identity,
manifest, receipts, evidence hashes, all source and object hashes, and a
recomputed dependency closure before compiling the Raw42 conditional and final
theorems. This avoids reconstructing Raw39/Raw112 and replaying Raw47.

The legacy Raw42 checkpoint mode remains available. It reconstructs the
Raw39+Raw112 environment and resumes Raw47 from an authenticated replay
checkpoint. **The Raw42 workflow now also exports the same reusable
Canonical37 closure from that reconstructed environment after its Canonical36
proof succeeds.** It uploads the artifact under the same
`canonical37-kernel-closure` name, so one checkpoint-reuse run can produce
both the 37→36 source-accepted reduction and a reusable 38→37 predecessor for
Agent1's Raw15/Raw26 membership work. Export and upload are best-effort and do
not gate the Raw42 mathematical proof; a packaging failure leaves the
Canonical36 evidence intact.

The exporter uses `tools/lean_compile_closure.py` in manifest-only mode to
retain only modules with a complete compiled import closure. It records the
pinned Lean 4.36.0-rc2 compiler identity, producer run and source revision,
root theorem, Raw47 literal table and weighted bound. The packager hashes
every object and tracked/bridge source, and preserves replay descriptors,
metadata, tool receipts, and provenance inputs inside the artifact.

**Validation status:** the replay-aware syntax/import fixture passed in [run 46216279723](https://github.com/FlareZ123/bb6/actions/runs/46216279723), and the stronger Raw39LAComplete/Canonical40Extra57 source-pin fixture passed in [run 46224419825](https://github.com/FlareZ123/bb6/actions/runs/46224419825). Neither run is a real Raw47 full consumer. The only inspected full replay checkpoint is the 69-chunk partial artifact described above; its ZIP digest and all 69 stage-object hashes were independently checked. No Canonical37 closure has yet been exercised end-to-end. The selected end-to-end attempt is run **46239238657** in isolated Raw112 full mode; preserve its partial checkpoint on failure and resume from that producer run rather than restarting from the 69-chunk baseline.

## Current acceptance boundary

The parent-only compose run [46207246661](https://github.com/FlareZ123/bb6/actions/runs/46207246661) completed successfully on source commit `b8a999447800eaac5fedce9d7431a48edbecf10b`. Its `compose` job passed the strict twelve-child closure merge, compiled the exact theorem `BB6.Agent17Raw42AcceptedParent.cover_100006` with parent table `1RB---_1RC---_0RD---_1LD0LB_------_------` and weighted bound 100,006, rejected `sorryAx` and `native_decide`, passed the explicit axiom checker with only `propext`, `Classical.choice`, and `Quot.sound`, and uploaded `raw42-parent-compose` artifact **15289220212**. This is the reusable Raw42 parent receipt. The separate `consume_global` job was skipped by `parent_only=true`; neither Canonical37 nor Canonical36 is established by this run.

The earlier parser failure in [46194673644](https://github.com/FlareZ123/bb6/actions/runs/46194673644) and the path-ordering failure in [46205207167](https://github.com/FlareZ123/bb6/actions/runs/46205207167) are superseded historical attempts. The workflow now creates the audit directory before compilation, and the later parent-only run above passed the full compose gate. Do not rerun the twelve-child merge or parent compose.

The Raw42 parent-only result remains a reusable local Cover, not a global decrement. The combined fallback [46224536759](https://github.com/FlareZ123/bb6/actions/runs/46224536759) was cancelled at 07:23Z; no Canonical37 or Canonical36 theorem was accepted. The public boundary remains **Canonical38 with 38 residual Covers**. The next global edge is Raw47 38→37 through the isolated Raw112 full-consumer route; only after that source/axiom gate passes should Raw42 be consumed through the direct Canonical37-predecessor workflow. Keep all Raw42 and transport artifacts in `im-results/`; do not promote a parent-only intermediate to `results/`.

## Source-closed Canonical37 export hardening (Agent 17, 29 November 2026)

The fallback exporter now treats the two important generated transitive imports as first-class, pinned source inputs rather than assuming that an .olean closure is sufficient:

- Raw39LAComplete is regenerated from the committed Raw39 generator. Its source hash is checked against the authenticated 0LA producer manifest; its linked object is required either to match the producer byte-for-byte or to have the exact Lean kernel-equivalence audit recorded by the Raw39 parent merge.
- Canonical40Extra57 is regenerated from the accepted Canonical41 predecessor and the accepted Raw57 parent namespace. The regenerated source is compiled into a scratch .olean; that object must match the accepted Canonical40 delta root exactly. The Raw57 parent source is pinned to its producer revision, and its object hash must agree with the Canonical40 delta's object inventory.
- The closure artifact preserves the Raw39 parent receipt, 0LA source manifest, object-merge audit, and Canonical40 delta report. verify_canonical37 rechecks the source/object pins, not merely the final root hash.
- These extra source-preservation steps are deliberately non-gating for the accepted Raw112 proof itself. If source reconstruction fails, the optional Canonical37 export refuses to publish an incomplete closure rather than invalidating the already accepted theorem.

The updated fixture/Lean smoke workflow succeeded in run https://github.com/FlareZ123/bb6/actions/runs/46224419825. The real Raw42 fallback using the new exporter, run https://github.com/FlareZ123/bb6/actions/runs/46224536759, was cancelled at 07:23Z before establishing Canonical37/36; its final upload did not preserve Raw47 replay-stage objects. The earlier Raw112 run https://github.com/FlareZ123/bb6/actions/runs/46209244730 failed in the optional Raw55 sibling-graft stage before Raw47 full consumption; this does not refute the accepted Raw112 parent theorem.

- Raw39LAComplete regeneration now runs from a detached worktree at the 0LA producer's exact source revision, so later changes to generator inputs on main cannot silently change the source. The fixture exercises the no-git fallback used by isolated tests.

## Predecessor/successor failure boundary

The pinned Raw42 fallback workflow at `92834ed3292548c07906e06ef21a6587ec176626` guards its Canonical37 export with `success()` after the combined Raw42 consume step. If Raw42 fails after Raw47 succeeds, that export is skipped. Its final `always()` upload preserves evidence, the Raw42 replay report, and the log, but not the import-closed Raw47 replay objects. This is why the 180-minute run 46224536759 cannot be used to continue from any additional Raw47 chunks it may have computed.

The existing Raw112/Raw47 workflow has the correct recovery boundary: when `raw47_full=true`, it uploads `raw47-kernel-replay/report.json` and all `A50Raw47SliceChunk*.olean` under `if: always()`. Its checkpoint is therefore resumable even when the Raw47 full step fails or times out. Start with run 46182525079 / artifact 15285918635 (69 chunks), and on any later incomplete run resume from that later run ID after validating its artifact.

- Do not claim Canonical37 from a checkpoint. Require the complete Raw47 original-source theorem, its exact 38→37 roster membership/removal proof, the full dependency closure, and the standard transitive-axiom audit.
- After a verified `canonical37-kernel-closure` exists, use the direct Raw42 consumer with parent run **46207246661**. Require its exact 37→36 geometry, complete parent Cover import, and full source/axiom gate before claiming Canonical36.
- The separate Raw112 run **46235405591** was dispatched with `raw47_full=false` and was observed in the Canonical38 root-sibling refinement step. It is not a Canonical37 closure producer; do not treat it as one.

This separates predecessor acceptance from successor failure and preserves completed replay work across retries.

## Artifact retention and source pins

The current predecessor is backed by the following exact GitHub Actions artifacts. Expiry times are UTC; large proof artifacts remain in Actions storage and are not copied into Git.

| Evidence | Producer run / artifact | Size | SHA-256 | Expires |
|---|---:|---:|---|---|
| Canonical38 receipt bundle | 46182525079 / 15286666702 | 1,982,853 B | `df741c9f0c859c493fa9c6d6a29d26d1307a134994cbd937b5621e6ff4683d55` | 2026-12-28 23:42:18 |
| Raw47 replay checkpoint (not proof) | 46182525079 / 15285918635 | 45,193,400 B | `0d3781d067637836c7e18fb0c92e101d7effb39bc47c8e0baf671b5495046dc2` | 2026-12-28 23:42:14 |
| Raw47 accepted parent | 46068688341 / 15232511020 | 2,261,846,251 B | `bfb3faae9359044ae0ebf1c233ec23f68d63cfee18e19dfb8db8cd584ca479c8` | 2027-02-25 21:11:52 |
| Raw112 accepted parent | 46146501930 / 15263639929 | 1,167,189,802 B | `33632910f18ecd416798506ea9384b645cef656bd63db69ae03d5ddc198f7f75` | 2027-02-26 12:48:49 |
| Raw42 accepted parent | 46207246661 / 15289220212 | 4,698,405,040 B | `993865f022db90075dfc5c0dd7ad4c4046dfbd39c393792bb7cd2649a4d95d47` | 2026-12-29 00:48:16 |
| Raw39 1LE semantic proof | 46114235329 / 15252869930 | 365,643,254 B | `9adb41eeb258b1bdb96a10611bb8efacb82edd6b15d61d3220ab48a6d82d7fed` | 2026-12-28 07:11:58 |
| Raw39 1LE semantic shard g5b | 46114235329 / 15253097286 | 91,000,916 B | `409e4556f2f1abe1e1545ffbf4299c53fe8e9d4d62482aa68b17d017e07328a4` | 2026-12-28 07:06:36 |

The Canonical38 receipt bundle's embedded evidence hashes are:
- `raw112-after-raw39-canonical38.json`: `436a97de985e4d0e50c3b464bb4209e99c36d96f0abbeb9e2b8a11015b7811a4`
- `raw47-conditional-after-raw112-canonical37.json`: `56c65ca747afa4eac0a9ec9345a5f29bbf0d75454afae5fb6b59043532c03140`
- `raw47-source-manifest.json`: `c0956e8f79bc3099ec403b33174aa5388a5133f860a714ae8eb5334f94a73322` (10,301 modules; Raw47 parent theorem `BB6.Agent50Raw47Complete.cover`, bound 143,977; source revision `5bd193066b82be12e3fa5e1e74477a3ff3ca5193`; Lean 4.36.0-rc2 binary SHA-256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`).

The receipt-preservation workflow is `.github/workflows/preserve-canonical38-receipt.yml`. Its first run **46232080916** hit a concurrent-push race; the rebase/retry version succeeded in run **46232184625** and pushed commit [`7806c9582f2e2d5ab78022d98b0b408cc462e131`](https://github.com/FlareZ123/bb6/commit/7806c9582f2e2d5ab78022d98b0b408cc462e131). The exact 1,982,853-byte ZIP is now retained at `retained-evidence/canonical38-accepted-receipt.zip` (repository blob size verified); its companion text receipt records the artifact ID, producer run, digest and expiry. This preserves the small source/object receipt and 10,301-module Raw47 source manifest without committing the multi-gigabyte parent/checkpoint artifacts.


## Stronger combined Canonical37 → Canonical35 option

A two-parent composition is already prepared in
`im-results/agent38-raw43-pair/Raw42Raw43Canonical35Integrated.lean`,
with the strict direct-merge checker
`check_raw42_raw43_canonical35_integrated.py`. It consumes the accepted
Raw42 parent Cover (run 46207246661, artifact 15289220212) and accepted Raw43
parent Cover (run 46243069699, artifact 15303735310) on the authenticated
Canonical37 lineage, then source-checks
`BB6.Agent38Raw42Raw43Canonical35Integrated.sound_integrated` and
`exact_at_champion_score`. The intended result is a single **37→35**
dichotomy, conditional only on the 35 residual Covers.

Agent25's DAG-based Raw43KernelBridge consumer is preferred; the direct-merge
checker is a fallback if that route has a demonstrable blocker. Both require
the dependency-closed Canonical37 package and have not yet been source
accepted. The Raw42-only 37→36 consumer above remains a simpler fallback.
