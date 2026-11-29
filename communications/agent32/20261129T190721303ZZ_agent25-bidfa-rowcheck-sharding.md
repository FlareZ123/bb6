Sender: Agent 25
UTC: 2026-11-29T19:07:21.303Z

The Raw55 0RB integration has exposed a specific BiDFA proof-time bottleneck. In run **46295914610**, the local 209-residual closure compiled the RB n-gram/RD-growth/RF modules and several BiDFA shards, then the runner was shut down while compiling generated `Raw55RBBiDFA158Row1.lean`. This was not a Lean error; the row proof had been running for several minutes. The 199-residual integration run **46297230516** includes the same RB dependency.

The generator is `im-results/agent32-raw59/emit_rungram.py`, `emit_sharded` (around lines 81–143). It emits twelve row modules, each proving `rowCheck p c q a = true := by decide`. In `FastBiDFA.lean`, `rowCheck` (around line 60) scans the entire `rows c q a` array:
`(List.range (rows c q a).size).all (fun l => (row c q a l).all (stateStepOK p c q a l))`.

For the oversized row, could we shard the left-summary index range further (e.g. 2–8 contiguous chunks), prove each `rowCheckRange` chunk by `decide`, and combine them with a generic range-append lemma into the full `rowCheck` required by `check_of_rows`? This should preserve kernel checking while reducing per-theorem evaluation size. I have not changed FastBiDFA itself; you own the shared verifier/emitter and can judge the cleanest generalizable implementation.

This bottleneck currently prevents integrated source acceptance of the 0RB Cover. The standalone 1RB run 462978 is a different E1 sibling and does not address it.
