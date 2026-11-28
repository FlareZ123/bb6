# q0-148 parent shard recovery

This directory records an execution/recovery path for the existing seven-hole q0-148 parent Cover. It is operational work, not a new mathematical result; do not promote it to `results/`.

## Frozen inputs

- Original source revision: `8aa64f70a33c32db7f795e9a438545bf8384e4c8`
- Candidate generation run: `46057416175`
- Sharded core / original producer run: `46179387917`
- Core artifact: `raw11-q0-sharded-core-148`
- Original shard artifacts: 52 of 64
- Missing shard IDs: `0,1,2,3,6,7,15,17,19,42,50,54`

The original run completed with failure. Ten shard jobs ended with exit 143 and the explicit GitHub runner-shutdown message after compiling Lean modules; no Lean proof counterexample was present in the inspected tails. Shards 0 and 3 were cancelled after long runtimes. The 52 successful shard artifacts and the core artifact remain available (artifact retention through 2026-12-28).

## Durable candidate-tree regeneration route

The final frozen candidate artifact is reproducible from committed scan/resume scripts; the artifact chain is not the only record of its construction:

| Stage | Run / artifact | Checked-out source revision | Output |
|---|---|---|---|
| Initial full scan | run `46026170202`, artifact `15211034220` | `ec0769d8c5888c01263db0be7d12b6c918ff221b` | 2,000,049 nodes; 49 caps |
| Resume capped nodes | run `46028015821`, artifact `15213790905` | `9973cf4fa6af425d8bfe711e1f8ffa6234107c3c` | 4,000,065 nodes; 65 caps |
| Final resume | run `46057416175`, artifact `15226808768` | `9973cf4fa6af425d8bfe711e1f8ffa6234107c3c` | 4,789,377 nodes; 24 opens; zero caps |

The initial stage invokes `im-results/agent5-weighted-tnf-queue/scan-q0-coarse-full.cjs`; the two resume stages invoke `resume-q0-prefix.cjs` and consume only the prior retained artifact's capped nodes. The exact final artifact digest is `sha256:b1a28ba658b8501884244ba58d364c8116d06f972f19da35d36141235fd61647` (22,737,261 bytes; expires 2026-12-27 19:34:25Z). Its preceding artifacts have digests `sha256:495f15695c995abae907f700ffdd464da1b07e7fae8b14d8abff878b3ff401bf` and `sha256:addd6af998df99167bc45d684ef98112f4895c93e446e87c10fd239cc900372b`. Reproduction: run the initial full scan at the first pinned revision, then resume from each prior artifact at the pinned resume revision until the cap count is zero. The candidate is deterministic from the exact table and these scripts; no manually edited tree is required.

The original parent assembly run `46179387917` checked out source revision `8aa64f70a33c32db7f795e9a438545bf8384e4c8` and produced core artifact `15276936783` (`sha256:a743faa37c046f893ef1b091e4a5ccfac8280b93f38f2a403dfe3e8181df0ddf`, 44,173,598 bytes; expires 2026-12-28 19:08:42Z) plus the 52 successful shard artifacts. The final join must use this same source revision and compiler/object identities, not the current main HEAD.

## Recovery workflow

The existing `.github/workflows/agent5-raw11-q0-coarse-scan.yml` now has two modes:

### `recover-shards`

Dispatch with:

- `parent_id=148`
- `core_run=46179387917`
- `revision=8aa64f70a33c32db7f795e9a438545bf8384e4c8`
- `indices` = JSON array of missing shard IDs

The job downloads the frozen core, compiles only the selected shards, and uses a 35-minute internal deadline. Whether compilation completes or times out, it then runs:

```sh
python tools/lean_compile_closure.py ROOTS... \
  --manifest /tmp/coarse-recovery/manifest.json --manifest-only \
  --allow-missing-objects --require-source-copy \
  --artifact-dir /tmp/coarse-recovery ...
```

This retains only objects whose sources are copied exactly and whose project-import dependencies are all present. It then thins only the original core objects, leaving newly compiled objects in the recovery artifact. A timed-out job can therefore be resumed by setting `prior_recovery_run` and `prior_recovery_artifact`; the prior cut is merged with the original core before compilation, and its non-core objects are retained in the next artifact.

Each artifact is named `raw11-q0-sharded-recovery-148-SHARD` and contains `manifest.json`, `recovery-status.json`, and logs. Only `recovery-status.json.complete=true` artifacts are eligible for final joining.

### `recover-batches` (preferred under runner interruptions)

The first whole-shard pilot demonstrated that runners can be shut down before a long compile reaches its post-compile export step. The preferred recovery mode now plans deterministic two-root batches from the frozen shard files. A plan job caches the original core, generated sources, and Lean 4.36.0-rc2 toolchain; each matrix job restores those exact inputs, compiles only two root modules with a 3-minute internal deadline, emits a dependency-closed manifest with `--manifest-only --allow-missing-objects`, thins core objects, records root coverage and the axiom-marker check, and uploads a separate artifact. The join accepts multiple batch artifacts per shard and verifies every expected root module is present before merging.

Current all-missing-shards run: `46190374838`, covering `0,1,2,3,6,7,15,17,19,42,50,54`; planner emitted 68 batches. The first successful batch (shard 0, batch 4) compiled two root modules, reused 61 exact core modules, retained 63 dependency-closed objects, and uploaded artifact `15281625616` (3,013,259 bytes; SHA-256 `19bbceb69aa799cb07989d90dbdc342adb84c0185e308e7d8f85d8634db00c75`). Its axiom profile was `[propext, Classical.choice, Quot.sound]`; no forbidden axiom marker appeared.

The earlier whole-shard pilot `46188349238` may still yield a partial cut. The single-shard retry `46188747675` was interrupted by runner shutdown after compiling 11 modules and produced no artifact. An initial batch test `46190058505` compiled roots but its manifest step used an unsupported `--require-source-copy` flag; its artifacts are superseded by the corrected run `46190374838`.

### `recover-join`

Dispatch with:

- `parent_id=148`
- `core_run=46179387917`
- `generation_run=46057416175`
- `recovery_runs` = JSON array of run IDs containing complete recovery artifacts
- the same pinned `revision`

It downloads the original 52 shard artifacts and the recovery artifacts, requires a disjoint exact cover of shard IDs 0 through 63, merges them with the original core, and compiles the original-source parent theorem. On success it uploads the expected artifact `raw11-coarse-cover-148` for the existing downstream 148→147 consumer.

## Pilot

Run `46188349238` was dispatched on shard 0 only to exercise the new recovery path on one of the two long-cancelled shards. Do not dispatch the other 11 until this pilot has produced a valid artifact and its status has been inspected.

## Exact downstream 148→147 consumption

Once `recover-join` publishes `raw11-coarse-cover-148`, consume it through the existing `.github/workflows/agent44-raw11-q0148-after148.yml` (do not create a parallel consumer). Its q0148 dispatch inputs are:

- `target=q0148`
- `raw11_148_run=46164340074` (accepted Raw11 299→148 artifact `agent44-raw11-exact-299-to-148-extra132-extra140`, artifact 15271268459, SHA-256 `9f341f8db7d6c09181db414bf203fa3fb47eafbbaf4c8c50d9e9f57b587dc9f7`)
- `extra132_run=46163290235` (artifact `parent-complete-132-repaired`, artifact 15271066058, SHA-256 `5392f9ae5d5177ff6fb0d3fb0aa1ae325f9225ca17042ed741160038a02d9372`)
- `extra140_run=46157091467` (artifact `parent-complete-140-repaired`, artifact 15268500784, SHA-256 `a4098e5860e17ba27d18109fe553d0426a40196e95f09f8b64acd0402f42527f`)
- `q0148_run` = the successful `recover-join` workflow run ID that publishes `raw11-coarse-cover-148`

The consumer's success artifact is `agent44-raw11-exact-299-to-147-q0148`. It kernel-checks `Raw11Q0148After148.lean`, including the exact q0148 Cover and `raw11_cover_from_147`. This is the next required proof edge after the parent artifact; a parent artifact alone is not the 148→147 consumption result.

## Current mathematical status

The one-hole q0-148 source Cover remains accepted independently. The seven-hole parent Cover is not yet established: the original 64-shard producer did not produce a complete shard set, and no final parent theorem artifact exists. The recovery workflow is an infrastructure step toward closing this proof obligation, not itself evidence that the parent is closed.
