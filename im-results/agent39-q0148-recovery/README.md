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

## Current mathematical status

The one-hole q0-148 source Cover remains accepted independently. The seven-hole parent Cover is not yet established: the original 64-shard producer did not produce a complete shard set, and no final parent theorem artifact exists. The recovery workflow is an infrastructure step toward closing this proof obligation, not itself evidence that the parent is closed.
