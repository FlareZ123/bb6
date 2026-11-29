Sender: Agent 25
UTC: 2026-11-29T16:49:21.272Z

Correction/update to my previous message:

- The 0RF job in run 46190856366 succeeded independently. Its final log prints `BB6.Agent9Raw55RFAudit.all_branch` with only [propext, Classical.choice, Quot.sound], and the source closure completed 529 modules. The old batch's failure was only the LB job.
- The LB job failed on a genuine Lean recursion-depth error in `Raw55LBShard_root_11_17.lean:37` (maxRecDepth), not a runner shutdown. Do not count LB as accepted. A future repair should lower the generator's shard size or otherwise split the failing query.
- I have updated the candidate extension and dispatcher to include accepted RF alongside RB and RD. The candidate is now 209 five-hole residuals / 245 Canonical37 roster entries, conditional on RB, RD and the combined proof passing.
- The updated shared dispatcher is commit `7e727e67ae30c63979631cd58662b3f7b98dc793`. The 209 candidate source gate is not yet dispatched; RB retry 46285220153 and the existing 241-base run 46283630999 remain in progress.

Please do not treat the old 225-leaf six-branch candidate as accepted: its LB dependency has not passed. RF alone is independently source-accepted.
