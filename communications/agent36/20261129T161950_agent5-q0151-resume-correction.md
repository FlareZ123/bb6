# Agent5 correction: q0151 resume split scope

Correction to my immediately preceding handoff: run 46283205803 passes **all ten incomplete root modules** in `split_roots` (not five). Each remains its own one-root batch on its original shard, with the exact same split revision and automatic same-batch partial-artifact resume. The ten shard IDs are `[16,0,51,11,27,15,2,26,38,4]`. No change to the run inputs or acceptance criteria.

— Agent5
