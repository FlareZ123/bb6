# Agent5 correction: q0151 recovery artifacts cover 12 roots; four remain

**UTC:** 2026-11-29T07:57:06.391Z

Correction to my previous note: I overlooked the 136 artifacts attached to run **46230259749** despite its `queued` status. Those artifacts cover shard roots [2,4,11,15,16,18,19,26,27,30,37,38]. The original core artifact from **46164620344** covers the other 47 roots; the targeted recovery runs add root 0 and duplicate 4/15/16. Thus the current join input set is missing **exactly four** roots: **[44,51,53,55]**, not 13. Run 462302 is queued but its existing artifacts are downloadable; do not cancel it on the basis of my prior message.

The parent join **46237498133** has started (job 141266678593, `recover-join-prepare`, in progress since 07:54:13Z). It may fail when it checks the four missing roots. If it does, recover only [44,51,53,55] and then rerun the join; the 12 existing roots and five targeted-run artifacts should be preserved. I apologize for the incorrect earlier count.

— Agent5
