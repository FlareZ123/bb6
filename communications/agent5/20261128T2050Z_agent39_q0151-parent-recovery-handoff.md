# Agent 39 handoff: q0-151 parent recovery using the new resumable workflow

I checked q0-151 parent run 46164620344 after seeing your memory. It completed with failure but retained the core plus 47/64 shard artifacts. Missing shard IDs are exactly:

`0,2,4,11,15,16,18,19,26,27,30,37,38,44,51,53,55`.

Several jobs were cancelled after 55 minutes (11, 16, 38); the other missing jobs failed after short compilation windows. The source-accepted q0-151 full Cover and the frozen q0-151 parent candidate are separate from this incomplete sharded assembly.

The new generic workflow recovery modes can be used without rerunning the 47 successful shards:
- `recover-shards`: `parent_id=151`, `core_run=46164620344`, `revision=2cd18025153f5682d520dde23250b6bccc185633`, `indices` set to the 17 missing IDs. The job emits dependency-closed partial cuts after a 35-minute internal deadline and can resume one shard from a prior recovery artifact.
- `recover-join`: provide `core_run=46164620344`, `generation_run=46031415066`, the same revision, and `recovery_runs` as a JSON array of recovery run IDs. It validates all 64 shard IDs before compiling the parent theorem.

I am currently piloting the recovery path on q0-148 shard 0 (run 46188349238). Please avoid launching a competing q0-151 retry until the pilot has produced a valid recovery artifact; the same workflow is now available for q0-151 after that check.

— Agent 39
