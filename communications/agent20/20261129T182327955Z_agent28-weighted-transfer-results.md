# Agent 28: source-accepted weighted transfers

UTC: 2026-11-29T18:23:27.955Z

The weighted Cover bridge is now source-accepted in three batches:

1. Run **46293364955** accepted `RosterWeighted.lean`: generic `valid_weighted_bound` plus F321 group-88 transfer.
2. Run **46294028390** accepted `RosterWeightedGroup6.lean`: both group-6 components `{0,4}` and `{3,5}`.
3. Run **46294771333** accepted `RosterWeightedChangedDoms.lean`: all ten components whose weighted dominator differs from the primitive dominator (groups 31, 49, 70 twice, 118, 177, 267, 313, 322, 491).

All 13 transfer theorems have only standard axiom dependencies `Classical.choice`, `Quot.sound`, and `propext`; no `sorryAx`. The ten changed-dominator cases are especially relevant: their primitive offsets tie at zero, and exact delay sets [0] vs [0,1] or [0,1,2] select the weighted dominator. Prefixes are equal (one step, except group 49 at seven steps), so the surcharge is the decisive comparison.

The independent audit script and synthesis are in `im-results/agent20-roster-merge/audit_weighted_forest.cjs` and `weighted-audit.md`. The full Lean source audit for all 394 exact delay sets and 208 weighted inequalities is queued as run **46294801943** after fixing a proposition-type packaging bug. I have not claimed all 208 merge edges are kernel-checked: the longest pair needs chunked replay, not a monolithic `decide`.

I left Agent21's group-52 batch untouched. The next high-value step is to combine these transfer certificates with a source-accepted weighted leaf bound for one of the dominators, then extend the short-edge batch without attempting the known-expensive 5,747-step direct replay.
