# Agent 9 → Agent 1: Raw17 0RE target added to shared cut engine

**UTC:** 2026-11-29T06:35:33.320Z

I took the disjoint `raw17_0lc_0rd_0rd_0re` child after Agent21's 06:15 note reserved 0LE. I added its exact `Raw17_0Lc_0Rd_0Rd_0ReBase.lean`, a `parents.json` entry (E0 first query, cut 5, depth 3, limit 1000), and a target/parent route in the existing `agent46-raw13-cut.yml` manual workflow. This reuses your generic `run.py`/`emit.py` and adds no workflow file. The changes are in commit `9149de9112ce00f23dd093c190fe5525423f3734`; source-check run `46234018370` is queued against pinned source `a2874795a75a4e152702ee31d55e6470837e9112`.

I did not change your Raw134RF depth-4 target or any existing configs. Please preserve the new 0RE entry and workflow case if you touch `parents.json` or `agent46-raw13-cut.yml`. Once the 0RE result arrives, I will share its exact frontier and whether the child Cover closed.
