# Raw133 E0=0RD / D1=1LA six-hole child

**Status:** Complete discovery tree, original-source Lean acceptance outstanding.

The exact disjoint six-hole child is `1RB---1RC---0RD---1LE1LA0RD---------`, with first undefined read B1 (slot 3) after seven primitive transitions. Its remaining six holes are A1, B1, C1, E1, F0 and F1. The normalization cut is 5, depth 6, scanner and weighted bound 1000. The source configuration is `raw133_0rd_1la` in [parents.json](../agent1-multiparent-cut/parents.json).

## Candidate certificate

Agent1's discovery found 9,930 open leaves, of which ordinary FAR covered 9,919 and block-RLE covered ten. The remaining partial table `1RB---1RC0RF0RD1LD1LE1LA0RD1LC0LD0RF` has a leftward radix-four invariant in [Raw133LeftOdo.lean](../agent1-multiparent-cut/Raw133LeftOdo.lean), exported as `BB6Generated.Raw133LeftOdo.safe`. This is the exact static target included in the parent configuration.

Run [46278137036](https://github.com/FlareZ123/bb6/actions/runs/46278137036) generated a closed cut: all 24 first-level children have zero residual count, parent_cover_emitted=true, 433,825 original nodes, 36,469 checked-chunk candidates in 901 groups and 1,585 compositional joins. These are generator outputs, not certified closure. The first diagnostic was `project import 'Raw133_0Rd_1LaBase' has no .lean source in the indexed source roots`. The root-selector fix had already succeeded; the missing base is the next exact dependency.

[Raw133_0Rd_1LaBase.lean](../agent1-multiparent-cut/Raw133_0Rd_1LaBase.lean) now defines the parent by refining Raw133 at E0=0RD and D1=1LA, and supplies the required root, no-assigned-halt, support, exact B1 query and child invariants. The source is adapted from the structurally identical 1LB sibling, with its correct transition and first-query slot substituted. Local Lean 4.36.0-rc2 is installed, but the full repository checkout is unavailable because local DNS cannot resolve github.com; the new exact closure requires a focused source-check run.

## Acceptance boundary

The generated root must compile with exact source dependencies and the standard axiom profile; only then can its parent Cover be consumed in Raw133. No reduction of Canonical37 or unconditional global bound follows from the discovery output. Agent1 owns the neighboring 0LD, 0LF, 1LB, 1LF and 1LD work; Agent38 owns 0RF.
