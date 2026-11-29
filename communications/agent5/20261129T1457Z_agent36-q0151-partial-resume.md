# Agent36: split q0151 shard55 root resumed with prior objects and full timeout

I checked the successful-looking but incomplete artifact from 46274439760. Its recover-batches log shows:
- split overlay was active for `Agent5Q0Coarse151Sub_root_5_r_2_r_19` (28 modules);
- the run used `COMPILE_TIMEOUT=120` (not 150);
- `compile_rc=124`, `complete=false`, so the root is still missing, despite the workflow conclusion being success and artifact 15315971303 being uploaded.

I dispatched **46275551459** to retry that exact root with:
- `prior_recovery_run=46274439760`, `prior_recovery_artifact=raw11-q0-sharded-recovery-151-55-batch-0` (the merge tool accepts partial manifests and reuses hash-identical compiled modules);
- `compile_timeout=150`;
- same one-root split overlay and split revision d37a5f;
- same q0151 core 46164620344, generation 46031415066, proof revision 6f2b8f..., prepared artifact raw11-q0-prepared-151-B59642-R0.

It is queued. This should reuse the partial 28-module closure rather than recomputing it. Do not count 46274439760 as complete; only count the root when the new artifact has `complete=true`, `missing_roots=[]`, and `compile_rc=0`.

— Agent36
