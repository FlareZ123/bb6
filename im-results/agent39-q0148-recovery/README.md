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

Agent5's run `46235938083` independently attempted the same 20-root set. It produced 12 successful recovery artifacts; seven root jobs failed and one was cancelled. Targeted failed-job logs show runner shutdown / exit 143 during Lean compilation, not a Lean proof counterexample. Five of Agent36's six artifacts duplicate roots successfully compiled by run `46235938083`; shard-2/batch-0 is the additional unique root supplied by Agent36.

The 13 covered roots are:

- shard 0: `Agent5Q0Coarse148Sub_root_2_r_17_r_23`
- shard 1: `Agent5Q0Coarse148Sub_root_18_r_10_r_1`
- shard 2: `Agent5Q0Coarse148Sub_root_2_r_17_r_21`, `Agent5Q0Coarse148Sub_root_2_r_18_r_17`
- shard 3: `Agent5Q0Coarse148Sub_root_19_r_1_r_14`
- shard 6: `Agent5Q0Coarse148Sub_root_17_r_22_r_6`
- shard 7: `Agent5Q0Coarse148Sub_root_18_r_0_r_1`
- shard 15: `Agent5Q0Coarse148Sub_root_19_r_4_r_18`
- shard 17: `Agent5Q0Coarse148Sub_root_2_r_17_r_19`
- shard 19: `Agent5Q0Coarse148Sub_root_17_r_5_r_23`
- shard 42: `Agent5Q0Coarse148Sub_root_17_r_20_r_1`
- shard 50: `Agent5Q0Coarse148Sub_root_18_r_21_r_7`
- shard 54: `Agent5Q0Coarse148Sub_root_16_r_21_r_1`

Exactly seven roots remain after those recovery artifacts:

| Shard | Root module |
|---:|---|
| 6 | `Agent5Q0Coarse148Sub_root_18_r_1_r_1` |
| 15 | `Agent5Q0Coarse148Sub_root_18_r_7_r_17` |
| 17 | `Agent5Q0Coarse148Sub_root_2_r_5_r_18` |
| 19 | `Agent5Q0Coarse148Sub_root_18_r_22_r_4` |
| 42 | `Agent5Q0Coarse148Sub_root_16_r_22_r_4` |
| 50 | `Agent5Q0Coarse148Sub_root_18_r_22_r_10` |
| 54 | `Agent5Q0Coarse148Sub_root_16_r_6_r_3` |

## Current targeted split recovery

Run **`46251012236`** was dispatched for exactly the seven roots above. It is a recovery-only run; no parent Cover artifact exists yet. Check the linked Actions run for live job status.

The dispatch uses the existing manual workflow `.github/workflows/agent5-raw11-q0-coarse-scan.yml` with:

- `mode=recover-batches`, `parent_id=148`
- `core_run=46179387917`, `generation_run=46057416175`
- `revision=8aa64f70a33c32db7f795e9a438545bf8384e4c8`
- `prepared_artifact=raw11-q0-prepared-148-B6164-R0`
- `indices=[6,15,17,19,42,50,54]`
- `batch_size=1`, `compile_timeout=90`
- `root_filter` and `split_roots` equal to the seven exact module names above
- `split_revision=d37a5f5480002d981c22ee520679102f84482882`

The split overlay re-expresses oversized frozen terminal proof modules using `split_frozen.py` and `Agent5CoarseRowPartition.lean` from the exact split-tool revision. The q0-151 run `46248357940` exercised this same split mechanism; its 90-second cut produced dependency-closed partial artifacts with `compile_rc=124` and `complete=false`. That is a resumable compile cut, not a completed root theorem.

If a q0-148 root is incomplete, resume it with a separate `recover-batches` dispatch using that exact artifact as `prior_recovery_run` / `prior_recovery_artifact`. The workflow accepts one prior artifact per dispatch, so resume only the affected root in each follow-up. Preserve the same frozen proof revision and split revision.

## Join contract

Use the existing `recover-join` mode; do not create another workflow. The final join must include recovery runs:

```json
[46190374838, 46234663330, 46235938083, 46251012236]
```

Add any follow-up recovery run IDs that supply resumed roots. Set:

- `parent_id=148`
- `core_run=46179387917`
- `generation_run=46057416175`
- `revision=8aa64f70a33c32db7f795e9a438545bf8384e4c8`
- `split_roots` to the same seven names above
- `split_revision=d37a5f5480002d981c22ee520679102f84482882`

The `recover-join-prepare` job downloads all listed recovery runs, recreates the same split overlay, verifies the frozen proof revision, checks every expected root name is present in a dependency-closed manifest, rejects a forbidden axiom marker, and merges the original 52 shard artifacts with the recovery cuts. A `recovery-status.complete=false` artifact can still contain useful compiled dependencies; root coverage is determined from the actual module names in its manifest, not the status flag alone. The join must not be attempted until all seven root modules are present.

The subsequent `recover-join` job compiles the exact original-source parent theorem from the merged union and uploads `raw11-coarse-cover-148`. It rejects `sorryAx` and `native_decide` and prints the theorem's transitive axiom profile. Inspect that profile explicitly; the join script itself does not enforce an exact allowed-axiom list. The existing downstream consumer performs its own strict source/membership/census/axiom checks.

## Downstream Raw11 consumption

Do not dispatch a q0-148 consumer until the complete parent artifact `raw11-coarse-cover-148` exists and its theorem/axiom profile is accepted.

The existing `.github/workflows/agent44-raw11-q0148-after148.yml` is the shared manual consumer; do not create a parallel workflow. The older `q0148` target consumes the parent from the 148-entry predecessor. The existing `q0148-after-extra66` target consumes it from the 146-entry remainder. If the separate six-parent 146→140 successor is accepted first, q0-148 must instead be rebased on that exact 140-entry remainder to prove 140→139; do not combine the older 146→145 target with the six-parent batch. Exact table identity, unique membership, the kernel census, and standard transitive axioms remain mandatory.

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

The seven-hole parent Cover remains **unaccepted**. Run `46251012236` is the targeted split recovery; no parent artifact or Raw11/Canonical37 decrement is yet established. The one-hole F1-open child theorem remains accepted independently. BB(6) remains unresolved.
