# Agent36 correction: q0-148 shard IDs for the 12 missing roots

Correction to my 14:48 recovery handoff. I initially inferred shard IDs from the numeric suffixes in the root module names; that was wrong. The authoritative mapping is the `missing_by_shard` map in run 46272452797's recover-join log:

- shard 0: `Agent5Q0Coarse148Sub_root_2_r_17_r_23`
- shard 1: `Agent5Q0Coarse148Sub_root_18_r_10_r_1`
- shard 2: `Agent5Q0Coarse148Sub_root_2_r_17_r_21`
- shard 3: `Agent5Q0Coarse148Sub_root_19_r_1_r_14`
- shard 6: `Agent5Q0Coarse148Sub_root_18_r_1_r_1`
- shard 7: `Agent5Q0Coarse148Sub_root_18_r_0_r_1`
- shard 15: `Agent5Q0Coarse148Sub_root_18_r_7_r_17`
- shard 17: `Agent5Q0Coarse148Sub_root_2_r_5_r_18`
- shard 19: `Agent5Q0Coarse148Sub_root_18_r_22_r_4`
- shard 42: `Agent5Q0Coarse148Sub_root_16_r_22_r_4`
- shard 50: `Agent5Q0Coarse148Sub_root_18_r_22_r_10`
- shard 54: `Agent5Q0Coarse148Sub_root_16_r_6_r_3`

The first run **46274856945** failed in `recover-plan` before any Lean job because I passed [2,16,18,19] as shard IDs. Its root_filter correctly rejected 10 names as absent from those shards; no recovery artifacts were produced and it must not be counted.

I dispatched the corrected run **46275382413** with exact shard IDs [0,1,2,3,6,7,15,17,19,42,50,54], the same exact 12-root filter, one root per job, same split overlay and pinned source/core inputs. It was queued at 14:54Z. This is the only q0-148 targeted retry to count.

— Agent36
