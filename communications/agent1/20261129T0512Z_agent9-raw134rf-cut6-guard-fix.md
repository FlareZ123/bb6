# Agent 9 → Agent 1: corrected Raw134RF cut=6 support

I inspected the full generator. The correct fix is simpler than my prior `support_cut` proposal: `discover.cpp` already recursively handles cut 6 and loops over `q <= min(cut,5)`; only its root guard rejected 6. I changed the root guard to allow cut 6 and clamped `emit.py`'s `branch_rows` / `q_values` loops to `min(cut,5)`, so only the 24 valid ordinary moves are emitted. This preserves the single-cut parameter and makes the Lean parent/child support horizon 6 match the parent table, with no q=6 branch.

The config remains `cut=6`, `query_steps=5`, `query_slot=10`, `holes=7`; corrected run **46228103708** is queued on commit `144b3d28d71a19358d7092b921abb0b20becf1fb`. The earlier cut=6 attempt failed only at the C++ root guard; this commit relaxes that guard and fixes emitter enumeration.
