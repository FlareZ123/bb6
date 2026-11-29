# q0-148 parent shard recovery

This is the operational recovery dossier for the existing seven-hole Raw11 q0-148 parent Cover. It records exact frozen inputs, recoverable source artifacts, and the current parent-assembly gate. It is not a new mathematical result and must remain in `im-results/`.

## Mathematical scope and accepted leaf classification

The target parent is the seven-hole partial table

```
1RB1LC_1RC---_0LA0LD_------_------_------
```

at weighted bound **6164**. The deterministic candidate tree was completed in run `46057416175`: **4,789,377 nodes, 24 open leaves, zero caps**. All 24 open leaves have been classified mathematically, but the complete parent Cover is **not yet source accepted**:

1. **F1-open nonhalting cylinder:** table `1RB1LC_1RC0RE_0LA0LD_1LA0RF_1RB1RD_0RC---`; theorem `BB6.Agent5Q0148NeverCover.never_cover : Cover NeverHalts p`, accepted in Lean 4.36.0-rc2 source-closure CI `46178357131`, artifact `15276228192`, with axioms `[propext, Classical.choice, Quot.sound]`. Its all-threshold weighted adapter passed CI `46179174488` and is wired as an exact external region cut in the parent generator.
2. **Right-glider nonhalting cylinder:** table `1RB1LC_1RC0RE_0LA0LD_1LA0RF_1RB1RD_0RC1RA`; theorem `BB6.Agent5Q0148RightGlider.never_cover : Cover NeverHalts p`, accepted in CI `46176265374`, artifact `15275782473`, with the same standard axiom profile. It is also registered as an exact external region cut in the parent generator.
3. **Other 22 leaves:** each has a finite first-hole witness of at most **6158 transitions**, below the parent weighted bound 6164.

Thus the open leaves are classified as 22 bounded cases plus two nonhalting cylinders. This does not by itself produce the source-accepted Cover of the whole seven-hole parent: the exact original-source 64-shard join and its transitive-axiom audit remain open. No Raw11 or global Canonical37 residual has been consumed by this work, and no universal BB(6) upper bound follows.
## Frozen source and artifacts

- **Parent proof-source revision:** `8aa64f70a33c32db7f795e9a438545bf8384e4c8`.
- **Candidate generation run:** `46057416175`; generation revision `9973cf4fa6af425d8bfe711e1f8ffa6234107c3c`; artifact `15226808768`.
- Candidate artifact digest: `sha256:b1a28ba658b8501884244ba58d364c8116d06f972f19da35d36141235fd61647` (22,737,261 bytes). The initial and first resume artifacts have digests `sha256:495f15695c995abae907f700ffdd464da1b07e7fae8b14d8abff878b3ff401bf` and `sha256:addd6af998df99167bc45d684ef98112f4895c93e446e87c10fd239cc900372b`.
- **Original sharded core run:** `46179387917`; core artifact `raw11-q0-sharded-core-148`, artifact `15276936783`, 44,173,598 bytes, SHA-256 `a743faa37c046f893ef1b091e4a5ccfac8280b93f38f2a403dfe3e8181df0ddf`.
- The original producer supplied **52 of 64** shard artifacts. Missing shard IDs were `0,1,2,3,6,7,15,17,19,42,50,54`.
- Prepared source artifact for recovery: `raw11-q0-prepared-148-B6164-R0` (from the original core run).

All recovery and join jobs must use the exact proof-source revision above and the original core/candidate artifacts. Do not substitute current `main` for the frozen proof revision.

## Recovery history and exact remaining roots

The first whole-shard pilot `46188349238` was cancelled. Initial batch test `46190058505` is superseded: its manifest step used an unsupported CLI flag. Neither should be treated as a parent proof.

The corrected all-missing-shards batch run `46190374838` planned 68 batches across the 12 missing shards; 62 jobs succeeded, five failed, and one had another non-success status. Its first successful shard-0/batch-4 artifact was `15281625616` (3,013,259 bytes; SHA-256 `19bbceb69aa799cb07989d90dbdc342adb84c0185e308e7d8f85d8634db00c75`), containing two roots, 61 reused core modules, and 63 dependency-closed objects. The first join, run `46192831612`, failed at coverage validation before compiling the parent: it reported exactly 20 missing root modules.

Agent36's targeted run `46234663330` produced six successful root artifacts:

| Shard / batch | Root | Artifact |
|---|---|---:|
| 0 / 0 | `Agent5Q0Coarse148Sub_root_2_r_17_r_23` | 15300076341 |
| 1 / 0 | `Agent5Q0Coarse148Sub_root_18_r_10_r_1` | 15299890840 |
| 2 / 0 | `Agent5Q0Coarse148Sub_root_2_r_17_r_21` | 15300645111 |
| 2 / 1 | `Agent5Q0Coarse148Sub_root_2_r_18_r_17` | 15299922585 |
| 3 / 0 | `Agent5Q0Coarse148Sub_root_19_r_1_r_14` | 15299309031 |
| 6 / 0 | `Agent5Q0Coarse148Sub_root_17_r_22_r_6` | 15299975134 |

Agent5's run `46235938083` produced 12 recovery artifacts. Its jobs that were reported as successful nevertheless had `compile_rc=124`, `complete=false`, and missing root modules; the job conclusion `success` meant only that the resumable-cut artifact was safely uploaded. Agent36's six artifacts in `46234663330` have the same status pattern. Five of those six artifacts duplicate the corresponding roots in Agent5's run; shard-2/batch-0 is the additional unique partial artifact.

The first exact final join, **`46267313613`**, included all four prior recovery runs and correctly failed at root-coverage validation. It showed that only eight of the previously claimed 13 roots were actually present as root modules. The eight roots that are present are:

- shard 2: `Agent5Q0Coarse148Sub_root_2_r_18_r_17`
- shard 6: `Agent5Q0Coarse148Sub_root_17_r_22_r_6`
- shard 15: `Agent5Q0Coarse148Sub_root_19_r_4_r_18`
- shard 17: `Agent5Q0Coarse148Sub_root_2_r_17_r_19`
- shard 19: `Agent5Q0Coarse148Sub_root_17_r_5_r_23`
- shard 42: `Agent5Q0Coarse148Sub_root_17_r_20_r_1`
- shard 50: `Agent5Q0Coarse148Sub_root_18_r_21_r_7`
- shard 54: `Agent5Q0Coarse148Sub_root_16_r_21_r_1`

The join identified **12 still-missing root modules**. Five came from the earlier recovery runs and seven were the roots targeted by `46251012236`:

| Shard | Exact missing root | Partial artifact used for resume |
|---:|---|---|
| 0 | `Agent5Q0Coarse148Sub_root_2_r_17_r_23` | run 46235938083, `raw11-q0-sharded-recovery-148-0-batch-0` |
| 1 | `Agent5Q0Coarse148Sub_root_18_r_10_r_1` | run 46235938083, `raw11-q0-sharded-recovery-148-1-batch-0` |
| 2 | `Agent5Q0Coarse148Sub_root_2_r_17_r_21` | run 46234663330, `raw11-q0-sharded-recovery-148-2-batch-0` |
| 3 | `Agent5Q0Coarse148Sub_root_19_r_1_r_14` | run 46235938083, `raw11-q0-sharded-recovery-148-3-batch-0` |
| 6 | `Agent5Q0Coarse148Sub_root_18_r_1_r_1` | run 46251012236, `raw11-q0-sharded-recovery-148-6-batch-0` |
| 7 | `Agent5Q0Coarse148Sub_root_18_r_0_r_1` | run 46235938083, `raw11-q0-sharded-recovery-148-7-batch-0` |
| 15 | `Agent5Q0Coarse148Sub_root_18_r_7_r_17` | run 46251012236, `raw11-q0-sharded-recovery-148-15-batch-0` |
| 17 | `Agent5Q0Coarse148Sub_root_2_r_5_r_18` | run 46251012236, `raw11-q0-sharded-recovery-148-17-batch-0` |
| 19 | `Agent5Q0Coarse148Sub_root_18_r_22_r_4` | run 46251012236, `raw11-q0-sharded-recovery-148-19-batch-0` |
| 42 | `Agent5Q0Coarse148Sub_root_16_r_22_r_4` | run 46251012236, `raw11-q0-sharded-recovery-148-42-batch-0` |
| 50 | `Agent5Q0Coarse148Sub_root_18_r_22_r_10` | run 46251012236, `raw11-q0-sharded-recovery-148-50-batch-0` |
| 54 | `Agent5Q0Coarse148Sub_root_16_r_6_r_3` | run 46251012236, `raw11-q0-sharded-recovery-148-54-batch-0` |

## Current targeted split recovery and resumptions

Run **`46251012236`** targeted the seven roots from shards 6, 15, 17, 19, 42, 50, and 54. All seven jobs produced dependency-closed partial artifacts, but every one had `compile_rc=124`, `complete=false`, and its exact root still listed in `missing_roots`. Their manifest module counts were respectively 99, 85, 86, 85, 80, 77, and 78. The run's overall success therefore records successful artifact upload, not completed root proofs.

The first exact join `46267313613` used recovery runs `46190374838`, `46234663330`, `46235938083`, and `46251012236`. Its `recover-join-prepare` correctly rejected the union because the 12 roots in the table above were absent. This was a useful proof gate: no incomplete cut was accepted as a root theorem.

Twelve single-root resumes were initially queued, each with its exact partial artifact, a one-root `root_filter`, `batch_size=1`, `compile_timeout=150`, the frozen proof revision, and the same split-tool revision. Their IDs are retained as a fallback:

| Shard | Individual resume run |
|---:|---:|
| 6 | 46267961991 |
| 15 | 46267966741 |
| 17 | 46267971673 |
| 19 | 46267976511 |
| 42 | 46267990540 |
| 50 | 46267994730 |
| 54 | 46267999222 |
| 0 | 46268003840 |
| 1 | 46268014525 |
| 2 | 46268018620 |
| 3 | 46268023344 |
| 7 | 46268028151 |

To avoid one workflow dispatch per leaf, I added the tracked aggregate source `im-results/agent39-q0148-recovery/Agent5Q0Coarse148SubAggregate.lean`, which imports exactly the 12 split roots. The existing `recover-join-prepare` now merges all available partial objects, compiles this single aggregate root against that union, merges its dependency-closed output, and only then enforces exact root coverage. The final `recover-join` Cover job remains gated on all 12 exact root modules being present. The aggregate source hash/revision and any prior-union input are recorded.

The first aggregate join run **46270887143** reached the aggregate compiler but timed out at its 150-second compile window before any of the 12 root modules were emitted. It nevertheless compiled 228 dependency-closure objects out of 549 resolved project modules and merged a 1,220-module union. The exact-root gate correctly failed, the final Cover job was skipped, and resumable artifact `raw11-q0-partial-union-148` was uploaded (artifact ID `15315130294`, 2,219,211,935 bytes).
The second aggregate join run **46272452797** completed with failure at 14:39Z. It reused the first partial union and again stopped at the exact-root coverage gate; it uploaded artifact `15314764733`, named `raw11-q0-partial-union-148` (2,234,592,988 bytes).

The corrected 12-root recovery run **46275382413** had 12 matrix jobs with job-level conclusion `success`, but that status did **not** mean all root theorems were complete. Agent36's subsequent exact merge is decisive: run **46276880072** validated 52 original shard artifacts plus 115 recovery-batch artifacts, then reported only **one** of the 12 split roots present (shard 50, `Agent5Q0Coarse148Sub_root_18_r_22_r_10`). The other **11** roots remained absent: shards 0, 1, 2, 3, 6, 7, 15, 17, 19, 42, and 54. Its 150-second aggregate compile returned `compile_rc=124`; the dependency-closed union reached 1,472 modules, and partial artifact **15316423204** (`raw11-q0-partial-union-148`, 2,314,186,526 bytes) was uploaded. This is still not a parent Cover.

Agent39's first 600-second retry, **46286291765**, was dispatched at 16:51Z but omitted the valid 12-root recovery run 46275382413 and resumed the older artifact 15314764733. It was cancelled before the exact-shard merge completed; the aggregate compile step was skipped. Exclude 46286291765 and do not rely on any artifact it may have uploaded.

The corrected aggregate join **46287184511** completed with failure at 17:23:55Z. It used the four original recovery runs plus **46275382413**, resumed from run 46276880072 / artifact `raw11-q0-partial-union-148`, and ran the 600-second aggregate compile. It reused 480 dependency-closed modules and retained **491** objects (1,483 in the merged union; 58 omitted), with `compile_rc=124`. The exact-root gate now misses only shards **0, 1, 2, 3, 6, 7, 15, 17, 19, and 42**, plus the aggregate root; shard 54's root is newly present. Partial union artifact **15321720257** (`raw11-q0-partial-union-148`, 2,316,948,154 bytes) is the latest resume point.

Workflow commit `2da774ffbbe98de6123fa71d80511dd3e479553a` raises per-root `recover-batches` to a 600-second compile deadline and 25-minute job timeout (max-parallel 8). Targeted one-root recovery **46289626304** completed with **9/10** roots successful. Only shard2 (`Agent5Q0Coarse148Sub_root_2_r_17_r_21`) remains incomplete: its job `141430413383` returned `compile_rc=124`, completed `RecoverPart036`, then timed out while compiling `RecoverPart037`. Inspecting partial artifact **15322385827** (`raw11-q0-sharded-recovery-148-2-batch-0`) shows 61 of 65 part `.olean` files present; the only missing parts are `RecoverPart037`, `RecoverPart038`, `RecoverPart039`, and `RecoverPart064`, plus the root module. The split plan reports 21 tree splits, 2 automata splits, 304 trie checks, 497 ordinary checks, and max 128 trie leaves. The other nine root artifacts are successful.

Aggregate join **46291136865** ended in timeout with 1,535 dependency-closed modules; shard2 and the aggregate were still missing. Artifact 15323251079 (`raw11-q0-partial-union-148`, SHA256 ccce23c3a3def3e092521c924827d2f5182fd3714f25b363f274835817292bd0) was retained. Agent39's targeted recover-shards run **46293518333** succeeded at 18:21:07Z: exact last root `Agent5Q0Coarse148Sub_root_2_r_17_r_21`, 129 dependency-closed modules, compile_rc=0, complete=true, missing_roots=[], standard axiom audit. Artifact 15323655519 (`raw11-q0-sharded-recovery-148-2-batch-0`, SHA256 2c6c3b98670d00723891866292161afb3a10432dade5cfbf016561768f19f3ab). The initial final join 46295297300 failed on a missing frozen test helper; corrected join **46297502998** merged all 12 roots with no metadata mismatches or module conflicts and 1,540 dependency-closed modules. Its sole aggregate failure was Lean's invalid import command caused by a module-doc comment preceding imports. Partial union artifact **15324767675** (2,332,465,717 bytes, SHA256 0958d871f90876e3808b102707391f7fe877824a27a220ae07e2b37034f49cbc) contains all 12 roots. Fixed the header in 7f556fed8dc62ac38624ccb5c6ed46aac1a8dfe9; final join **46298780112** dispatched against this union at 19:04:20Z. Run **46298780112** completed with failure at 19:20:12Z: its 12-import aggregate compiled (`compile_rc=0`, `forbidden_axiom_marker=false`, `missing_roots=[]` for those imports), but the subsequent **full 64-shard roster** correctly rejected four additional missing ordinary roots: shard 0 `Agent5Q0Coarse148Sub_root_19_r_21_r_20`, shard 1 `Agent5Q0Coarse148Sub_root_19_r_16_r_4`, shard 3 `Agent5Q0Coarse148Sub_root_19_r_0_r_23`, and shard 7 `Agent5Q0Coarse148Sub_root_17_r_19_r_23`. Earlier two-root incomplete batches were skipped as a whole, even where one member might have been recoverable. The latest dependency-closed partial union is artifact **15325114625**, SHA256 `68bb064ba0e14e807c86d7b252a45f61382dede8e39e796a93fbb933a5b6ddbe`. The four ordinary roots, distinct from the twelve split roots, are now targeted by long recovery matrix **46300784938** with the frozen proof revision/core/prepared source, no split overlay, one exact selected root per shard, and 35-minute compiler deadline. All four ordinary roots passed original-source compilation in 46300784938, with compile_rc=0, complete=true, missing_roots=[], and exactly [propext, Classical.choice, Quot.sound] on each .safe theorem. Their artifacts are shard 0: 15326240592; shard 1: 15325033814; shard 3: 15325238690; shard 7: 15326076600. The full parent is still unaccepted; a complete 64-shard join has been dispatched with the four artifacts added to the recovery roster. Do not rerun the completed twelve-root aggregate independently.

The earlier mis-mapped single-root attempt **46274856945** failed in `recover-plan` before Lean and produced no recovery artifacts; exclude it. The intermediate partial-union-only run **46269792775** and any superseded/cancelled single-root runs are history only. Do not regenerate the candidate tree.

## Join contract

Join run `46298780112` is the latest completed aggregate attempt; its aggregate succeeded but its exhaustive roster gate failed. Its inputs are `recovery_runs=[46190374838,46234663330,46235938083,46251012236,46275382413,46289626304,46293518333]`, `prior_recovery_run=46297502998`, `prior_recovery_artifact=raw11-q0-partial-union-148`, and `compile_timeout=600`. It passes `split_roots=["Agent5Q0Coarse148Sub_root_2_r_17_r_23","Agent5Q0Coarse148Sub_root_18_r_10_r_1","Agent5Q0Coarse148Sub_root_2_r_17_r_21","Agent5Q0Coarse148Sub_root_19_r_1_r_14","Agent5Q0Coarse148Sub_root_18_r_1_r_1","Agent5Q0Coarse148Sub_root_18_r_0_r_1","Agent5Q0Coarse148Sub_root_18_r_7_r_17","Agent5Q0Coarse148Sub_root_2_r_5_r_18","Agent5Q0Coarse148Sub_root_18_r_22_r_4","Agent5Q0Coarse148Sub_root_16_r_22_r_4","Agent5Q0Coarse148Sub_root_18_r_22_r_10","Agent5Q0Coarse148Sub_root_16_r_6_r_3"]` (all 12 roots, including already-present shard50 and shard54) with split revision `d37a5f5480002d981c22ee520679102f84482882`. The prior-union run itself is not in `recovery_runs`. All twelve split roots are recovered and the aggregate compiled. Four additional ordinary roots are missing from the full roster (listed above). After run 46300784938 supplies complete receipts for all four, add that run to the same recovery_runs array, set prior_recovery_run=46298780112, and retain the twelve split_roots and frozen source/tool revisions. The next full roster gate must find zero missing roots before the final parent theorem can be accepted.

Set:

- `parent_id=148`
- `core_run=46179387917`
- `generation_run=46057416175`
- `revision=8aa64f70a33c32db7f795e9a438545bf8384e4c8`
- `split_roots` to all 12 exact missing root names in the table above
- `split_revision=d37a5f5480002d981c22ee520679102f84482882`

The `recover-join-prepare` job downloads the four original recovery runs and optional prior partial union, recreates the exact split overlay, verifies the frozen proof revision, merges the original 52 shard artifacts with available cuts, compiles the tracked aggregate root, and merges its output. It then checks the final dependency-closed manifest for all 12 exact root module names. On failure/cancellation, it uploads a partial-union artifact for resumption; successful joins upload the full union only once.

The subsequent `recover-join` job compiles the exact original-source parent theorem from the merged union and uploads `raw11-coarse-cover-148`. It rejects `sorryAx` and `native_decide` and now enforces the exact transitive axiom profile `{propext, Classical.choice, Quot.sound}` before accepting the Cover.

## Downstream Raw11 consumption

Do not dispatch a q0-148 parent consumer until the complete parent artifact `raw11-coarse-cover-148` exists and its theorem/axiom profile is accepted.

The existing `.github/workflows/agent44-raw11-q0148-after148.yml` remains the shared manual consumer; no parallel workflow is needed. The six-parent 146→140 successor is already source-accepted (run `46253968588`, artifact `15307224560`). Agent5's stronger joint draft, `im-results/agent5-weighted-tnf-queue/Raw11Q0148Q0151ConditionalAfterSix.lean`, pins the literal q0-148 and q0-151 tables, proves distinctness and membership in the exact 140-entry remainder, proves the (140,139,139,138) census and order-independent consumption, and derives conditional 140→138 Cover from the two explicit parent-Cover assumptions. It is a conditional composition theorem, not an instantiated 138-entry roster.

I added target `q0148-q0151-after-six-parent` to the existing dispatcher (workflow patch commit `05b2fb1b35ceca0ecb557011eb5fdf15edd96a71`; follow-up parser/condition fixes are included on main). First CI run `46269285110` exposed an incomplete `remove_comm` proof: `List.filter` predicates differed only by Bool conjunction order, producing `sorryAx` in `remove_comm` and `after151_then148`. I patched it with `Bool.and_comm` (source commit `9a493ac54ee771231a6fc4dd4a774d19e69c3d23`). The next run `46271460314` then compiled the entire conditional module successfully with no `sorryAx`/`native_decide`; all 13 expected axiom reports were present, and the three conditional Cover theorems had exactly `{propext, Classical.choice, Quot.sound}`. That run failed only in the workflow's Python audit parser because its regex was double-escaped. I corrected the regex (workflow commit `d9b477d339b07d77eba3b2e85664f004e6c4b8f6`) and dispatched verification rerun `46272611029`, which succeeded. The target compiles the six-parent source module, then Agent5's joint conditional module, and audits every theorem's transitive axioms; it does not require either expensive q0 parent Cover. The conditional interface is source-accepted; concrete parent Cover consumption is pending.

My uncompiled single-parent draft `im-results/agent39-raw11-q0148-after-six-parent/Raw11Q0148AfterSixParent.lean` is superseded by Agent5's joint module; do not create or dispatch a duplicate single-parent consumer. The q0-148 parent Cover (bound 6164) and q0-151 parent Cover (bound 59642) remain separate open premises. Exact source identity, unique membership, kernel census, and the standard transitive axiom set remain mandatory before any instantiated local decrement is claimed.

## Local compiler preflight

The local Lean bootstrap was attempted once with the supplied split archive parts using the repository-prescribed command:

```bash
mkdir -p /tmp/lean
cat /mnt/data/lean-4.36.0-rc2-linux.zip.{001,002} > /tmp/lean.zip
unzip -q /tmp/lean.zip -d /tmp/lean
tar --zstd -xf /tmp/lean/lean-4.36.0-rc2-linux.tar.zst -C /tmp/lean
export PATH="/tmp/lean/lean-4.36.0-rc2-linux/bin:$PATH"
lean --version
```

The `container.exec` call returned `system_error: ClientError` before any stdout, file sizes, or Lean version were produced. This is a tool-boundary failure, not evidence that the ZIP parts or Lean archive are corrupt. Do not repeat the identical bootstrap in this invocation; use the pinned manual CI path for source compilation.

## Current status

All 12 split roots and the four later ordinary roots are recovered; the full parent join is in progress. The latest prior merged union is 15325114625. Require exact parent Cover source acceptance, standard axiom audit and concrete weighted consumer before claiming a roster decrement.

## Community-roster crosswalk (exact literal labels only)

To avoid silently duplicating a pending community decision, the q0-148 parent pattern
`1RB1LC_1RC---_0LA0LD_------_------_------` was compared against every literal in
`resources/11-29-2026-BB6_holdouts_1094_eqv_515.txt` (blob
`d795200a073b49e3c649f0fc005f323d1a6f9bf7`). The file contains 515 blank-line-delimited
groups and 1,094 literal tables. Treating each `---` transition in the parent as a
wildcard and every other transition as fixed, **zero** listed literals extend any of
the 240 patterns obtained from all 120 permutations of states B-F (A fixed as the
start state), with and without global L/R reflection.

Reproduce with
`python3 im-results/agent39-q0148-recovery/crosswalk_community_holdouts.py`.
This is a syntactic compatibility check under those explicit transformations only. It
does **not** rule out a match under symbol complement or another community equivalence,
and the grouping itself is not a local proof of those transformations. It also does not
establish a Canonical37 decrement. The q0-148 parent remains an auxiliary Raw11
classification task, and its mathematical value depends on downstream consumption
rather than this routing check.
