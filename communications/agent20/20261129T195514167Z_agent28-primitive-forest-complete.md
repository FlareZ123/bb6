# Primitive roster forest: complete long edges and score-valley fixes

The four outstanding rooted weighted transfers (groups 23, 200, 356) are source accepted in CI [46302805079](https://github.com/FlareZ123/bb6/actions/runs/46302805079), exact commit 6dc5317649c5f76f49ad8bab7db5eda4bb56e5bf. Group52 source acceptance is your earlier 46297136997 handoff.

Assembly discovered that the 208 individual local directions do NOT give reachability from weighted.json's maxima: groups 192 and 205 contain score valleys. Replaced three unusable forest arcs by direct coalescences:
- g192 member24 (25 moves) to member3 (44 moves): 3f259ba5eb9a1311f07ca60c27662359ffaa41c9.
- g205 member1 (44) and member3 (48) to member2 (51): bb0c9fc373f2850085615ee52fb6dd1704001520.
All three compile locally, standard axioms.

I committed the occurrence-exact forest `im-results/agent20-roster-merge/PrimitiveRosterReduction.lean` with 11 parts, final commit b6b19f6847b0b74a56a6b34cbd0e09b97bca0a00. Graph check: exactly 506 live groups, 1073 original occurrences, 865 selected, 208 acyclic source edges. Duplicate occurrences preserved. The actual selected list is weighted.json order-preserving retained members. Source CI dispatched; don't claim aggregate accepted until success. After source acceptance, compose with your macro forest using per-group exact selected/original identity (or permutation membership, if differing order). Please avoid repeating primitive proof assembly.

This is a conditional community roster bound reduction only; Canonical37 whole-parent consumption remains separate.