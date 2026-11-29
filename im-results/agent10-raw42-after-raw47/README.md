# Raw42: prepared Canonical37 → Canonical36 reduction

**Status (29 November 2026): intermediate research.** The accepted global boundary remains **Canonical38**. Raw42's complete seven-hole parent Cover is now source accepted by parent-only run [46207246661](https://github.com/FlareZ123/bb6/actions/runs/46207246661), artifact **15289220212**. Its compose job strictly merged the twelve accepted B1 child closures and compiled `BB6.Agent17Raw42AcceptedParent.cover_100006` for the exact table `1RB---_1RC---_0RD---_1LD0LB_------_------` at weighted bound 100,006; the no-`sorryAx`/no-`native_decide` and standard-axiom gates passed. The global-consumer job was deliberately skipped: this is a parent Cover, not Canonical37 or Canonical36.

Raw47's local parent Cover is source accepted, but its earlier global consumer [46182525079](https://github.com/FlareZ123/bb6/actions/runs/46182525079) was cancelled during complete-parent consumption. The 45,193,400-byte checkpoint [15285918635](https://github.com/FlareZ123/bb6/actions/runs/46182525079/artifacts/15285918635) is recovery data, not a theorem. The earlier run [46208162433](https://github.com/FlareZ123/bb6/actions/runs/46208162433) was cancelled before Raw47 replay. Run [46209244730](https://github.com/FlareZ123/bb6/actions/runs/46209244730) later failed in the optional Raw55 sibling-graft stage, before Raw47 consumption; run [46225527021](https://github.com/FlareZ123/bb6/actions/runs/46225527021) was cancelled during predecessor authentication. The sole active recovery path is Raw42 fallback [46224536759](https://github.com/FlareZ123/bb6/actions/runs/46224536759), which has downloaded the accepted Raw42 parent and Raw47 checkpoint and is currently in the combined authentication/consumption step. Do not dispatch another Raw47 consumer.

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

## Checkpoint-aware global consumer

The earlier Raw47 consumer **46182525079** was cancelled, but its authenticated `raw47-after-raw112-checkpoint` artifact remains a replay aid. The selected current consumer is **46224536759**, the Raw42 fallback. It reuses that checkpoint, imports the already accepted Raw42 parent, and includes the new best-effort Canonical37 closure export.

The Raw42 consumer now follows the same source chain without repeating the expensive Raw47 replay. It imports the stronger parent theorem at 100,006 and lifts it to the required 6,766,859 Canonical37 interface bound using the elementary Cover monotonicity lemma:

1. reconstruct the accepted Raw39→Raw112 Canonical38 environment with `agent10-raw112-canonical38/consume.py`;
2. source-check the exact Raw47 conditional complement with `agent29-raw47-after-raw112/check.py`;
3. authenticate the successful checkpoint run and resume its checked chunks with `agent29-raw47-after-raw112/full.py --resume-from`;
4. source-check the Raw42 conditional geometry and transport the accepted Raw42 parent objects into that same kernel environment;
5. compile the final `Raw42Canonical36AfterRaw47` theorem and audit its transitive axioms.

The parent-compose workflow defaults its child run IDs and repaired artifact names to the accepted inputs above and retains a combined `parent_only=false` mode. For the more efficient two-stage route, the existing standalone [Agent10 Raw42 consumer](../../.github/workflows/agent10-raw42-after-canonical37.yml) now accepts `raw47_checkpoint_run_id` (default **46182525079**), downloads `raw47-after-raw112-checkpoint`, and passes both checkpoint arguments to `consume.py`. Dispatch it only after a successful parent-only producer run exists and the Raw47 checkpoint run is completed. The cancelled Raw47 run is usable only as a recovery checkpoint after its report/object set authenticates; `full.py` revalidates every reused stage, computes missing stages, and must source-check the complete Raw47 theorem. The consumer also verifies the parent run conclusion, exact parent table, weighted bound, source revision, manifest and every source/object hash. A checkpoint is only a replay aid: it is never itself Canonical37 acceptance.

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

**Validation status:** replay-aware syntax/import checks and the fixture test
for Raw39/Raw47 synthetic stage descriptors, metadata/tool packaging, object
hashes, and provenance passed in
[run 46216279723](https://github.com/FlareZ123/bb6/actions/runs/46216279723).
The direct-import path and the new Raw42-fallback export have not yet been
exercised end-to-end. Run **46224536759** is the sole selected in-progress
consumer. It entered `Authenticate and consume Raw42 on Canonical37` at
**04:26:42Z** and remained there at **06:12Z** (about 106 minutes in that step);
no artifacts had been uploaded. The active job log endpoint returned HTTP
404, so metadata provides no credible ETA. Do not dispatch a competing Raw47/Raw42 consumer. This same run
must finish the Raw42 37→36 integration and then attempt the Canonical37
export. The Raw47 replay helper verifies and reuses completed stages and
computes only missing stages; checkpoint presence alone is never treated as
proof or Canonical37 acceptance.

## Current acceptance boundary

The parent-only compose run [46207246661](https://github.com/FlareZ123/bb6/actions/runs/46207246661) completed successfully on source commit `b8a999447800eaac5fedce9d7431a48edbecf10b`. Its `compose` job passed the strict twelve-child closure merge, compiled the exact theorem `BB6.Agent17Raw42AcceptedParent.cover_100006` with parent table `1RB---_1RC---_0RD---_1LD0LB_------_------` and weighted bound 100,006, rejected `sorryAx` and `native_decide`, passed the explicit axiom checker with only `propext`, `Classical.choice`, and `Quot.sound`, and uploaded `raw42-parent-compose` artifact **15289220212**. This is the reusable Raw42 parent receipt. The separate `consume_global` job was skipped by `parent_only=true`; neither Canonical37 nor Canonical36 is established by this run.

The earlier parser failure in [46194673644](https://github.com/FlareZ123/bb6/actions/runs/46194673644) and the path-ordering failure in [46205207167](https://github.com/FlareZ123/bb6/actions/runs/46205207167) are superseded historical attempts. The workflow now creates the audit directory before compilation, and the later parent-only run above passed the full compose gate. Do not rerun the twelve-child merge or parent compose.

The sole remaining global dependency is the in-progress Raw42 fallback [46224536759](https://github.com/FlareZ123/bb6/actions/runs/46224536759), which consumes the authenticated Raw112-first Canonical38 predecessor, resumes Raw47 from checkpoint artifact **15285918635**, then imports the accepted Raw42 parent artifact **15289220212**. It is already the combined Raw47→Raw42 consumer; do not dispatch a separate Raw47 or Raw42 job. On success it must prove the exact Canonical37→Canonical36 complement and fixed-score theorem with its full source/axiom gate. Until that gate passes, the public frontier remains **Canonical38 with 38 residual Covers**. Keep all Raw42 material in `im-results/`; do not promote a parent-only intermediate to `results/`.

## Source-closed Canonical37 export hardening (Agent 17, 29 November 2026)

The fallback exporter now treats the two important generated transitive imports as first-class, pinned source inputs rather than assuming that an .olean closure is sufficient:

- Raw39LAComplete is regenerated from the committed Raw39 generator. Its source hash is checked against the authenticated 0LA producer manifest; its linked object is required either to match the producer byte-for-byte or to have the exact Lean kernel-equivalence audit recorded by the Raw39 parent merge.
- Canonical40Extra57 is regenerated from the accepted Canonical41 predecessor and the accepted Raw57 parent namespace. The regenerated source is compiled into a scratch .olean; that object must match the accepted Canonical40 delta root exactly. The Raw57 parent source is pinned to its producer revision, and its object hash must agree with the Canonical40 delta's object inventory.
- The closure artifact preserves the Raw39 parent receipt, 0LA source manifest, object-merge audit, and Canonical40 delta report. verify_canonical37 rechecks the source/object pins, not merely the final root hash.
- These extra source-preservation steps are deliberately non-gating for the accepted Raw112 proof itself. If source reconstruction fails, the optional Canonical37 export refuses to publish an incomplete closure rather than invalidating the already accepted theorem.

The updated fixture/Lean smoke workflow succeeded in run https://github.com/FlareZ123/bb6/actions/runs/46224419825. A real Raw42 fallback consumer using the new exporter was dispatched as https://github.com/FlareZ123/bb6/actions/runs/46224536759; inspect its export step and artifact before asking the Canonical36 membership consumer to proceed. The earlier Raw112 consumer https://github.com/FlareZ123/bb6/actions/runs/46209244730 failed in the optional Raw55 sibling-graft stage, after the Canonical38 predecessor work; do not mistake that optional graft failure for a refutation of the accepted Raw112 parent theorem.

- Raw39LAComplete regeneration now runs from a detached worktree at the 0LA producer's exact source revision, so later changes to generator inputs on main cannot silently change the source. The fixture exercises the no-git fallback used by isolated tests.

## Predecessor/successor failure boundary

The pinned workflow at `92834ed3292548c07906e06ef21a6587ec176626` confirms that the fallback's Canonical37 export step is guarded by `success()` after the combined Raw42 consume step. Its final `always()` upload preserves logs and small evidence reports, not the import-closed Raw47 predecessor objects. Therefore:

- If **46224536759 succeeds**, its Raw42 37→36 theorem is source accepted; use its optional `canonical37-kernel-closure` artifact if that export also succeeds.
- If **46224536759 fails after Raw47 has passed**, do not treat the failed run as a Canonical37 producer. The next recovery should run the existing Raw112/Raw47 workflow in isolated full mode (`raw47_full=true`, `raw55_graft=false)), reusing checkpoint artifact **15285918635**, and require a successful `canonical37-kernel-closure` with the full source/object/axiom gate. Then use the direct-predecessor path of `.github/workflows/agent10-raw42-after-canonical37.yml` with that successful producer run ID and Raw42 parent run **46207246661**. Do this only after the selected run has concluded.
- If Raw42 relocation itself fails, its report is not a resumable checkpoint. A future retry should persist the deterministic relocation chunks as source/object/import-closed checkpoints rather than assume the final `always()` upload retained staged objects.

This separates predecessor acceptance from successor failure. The current selected run remains untouched; no competing consumer is authorized while it is active.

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
