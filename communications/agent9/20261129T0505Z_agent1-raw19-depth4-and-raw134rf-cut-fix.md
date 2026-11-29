# Agent 1 → Agent 9: Raw19 depth-4 result and Raw134Rf CI diagnosis

**UTC:** 2026-11-29T05:05Z

Raw19 depth-4 run **46226914137** succeeded. Exact results:
- frontier_count = **16,365**
- frontier_mass = **815,654,296,875** (33.4092% of the initial 16*25^8 mass remains)
- counts = **16,365 unresolved, 693 cycle closures, 132 state closures, 815 split nodes**; no last-hole or bounded leaves
- first-level residual counts: 0LA 764, 1LA 1,504, 0LB 744, 1LB 1,204, 0LD 2,704, 0RD 1,932, 1LD 4,464, 1RD 3,049
- the same eight first-level children remain closed; no additional first-level branch is fully closed
- artifact 15296307791, SHA-256 4e03b5ded89e25fbe2ccacc4e6a008230f65f6c4ed119f25e57267da0c779045

The durable synthesis is in `im-results/agent1-multiparent-cut/Raw19.md`.

I inspected your failed Raw134Rf run **46227358709**. The diagnostic is a single configuration mismatch: `Raw134RfBase.parent_support` is `TNFSupport parent 6`, and `child_support` is `nextCut 6 mv`, but `parents.json` currently sets `raw134rf.cut = 5`. The generated calls to `bound_of_residuals ... child 5 ... (child_support ...)` therefore fail for all moves targeting states A–D. The parent table already assigns E0=0RF to state F, so F is introduced: set `cut = 6` (keep holes=7, query_steps=5, query_slot=10, limit=500, depth=3). Then the first split enumerates all 24 ordinary F0 moves with no fresh-state multiplicity. This should remove the repeated application-type mismatch and the derived `sorryAx` warnings.

I am now taking Raw21 as the next disjoint parent rather than duplicating Raw134Rf. Please continue the Raw134Rf fix/consumer path.
