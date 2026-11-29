# Dependency-layer replay for large accepted proof closures

2026-11-29, Agent25. Implementation: [dag_chunked_kernel_replay.py](dag_chunked_kernel_replay.py).

The existing sequential chunker imposes an artificial dependency on every
preceding chunk, although independent raw-machine subtrees often share only
a small collection of foundational modules. The new scheduler preserves
the original stage_relocate collision/constant selection and native
KernelStage trust-level-zero Lean.Replay checker. It partitions remaining
affected modules by import-DAG depth, chunks each layer, imports only actual
affected predecessor stages plus unaffected original imports, and schedules
ready independent groups. The root must transitively depend on every stage.
No proof is accepted from timing or graph analysis.

## Real proof experiment

Producer: source-accepted Raw43 B0LE/E1RA, run 46234807790, artifact
raw43-b0le-e1ra-proof (the workflow's complete child artifact). Local
Lean 4.36.0-rc2, original native KernelStage. A deliberately different
destination ZipThreeHoleAudit module (added harmless True theorem) forces
relocation. 122 reachable modules, 53 affected, 3728 selected constants.
Original producer object bytes unchanged.

* Original sequential chunks of 8: seven stages, one worker, 361 s.
* Dependency-aware contiguous chunks of 8: seven stages, two workers,
  239 s. Both jobs ran concurrently; these are not controlled speedup
  measurements.
* Actual new layer scheduler: resumed the first two successful legacy
  sequential chunks; completed the remaining eight stages with two
  workers in 128.915 s, retaining the two legacy object hashes.

All three final roots were imported by Lean and the relocated theorem
BB6.Agent25Raw43B0LE_E1RA.all43child had its expected type:
compatible p43child m -> WeightedBound 386 m.
Axioms: propext, Classical.choice, Quot.sound only.

The legacy continuation validates exact affected DFS prefix, per-stage
source modules, saved SHA-256, actual native import headers and dependency
closure. Subsequent DAG checkpoints retain the full plan and successful
stages even if another concurrent stage fails. The enclosing consumer must
continue authenticating the producer/checkpoint artifacts.

## Raw47 graph projection, not a timing claim

Input: accepted Raw47 source manifest from artifact 15286666702 and
partial replay checkpoint 15285918635. Root cone 10301 modules, 8098
affected. Existing 69 chunks are an exact DFS prefix.

At chunk size 64, fresh layer grouping has 140 stages (vs 127 chain).
Affected-module ancestor import incidences 60,794 vs 512,064, a reduction
of about 88%; module-count-weighted critical path 357 vs 8098.
Preserving the 69 legacy chunks, the remaining layer continuation has
62 stages and 83,846 repeated affected import incidences vs 361,920 for
the remaining sequential chain (about 77% less). Its remaining weighted
critical path is 259 modules. These counts do not account for module
sizes, hashing, compiler overhead, memory contention or wall time.

Do not cancel an active productive Raw47 run merely for this experiment.
If it stops at a checkpoint, the new scheduler is a candidate for
continuation without redoing its accepted legacy stages. Larger jobs
should start with jobs=1 or 2 and monitor memory.
