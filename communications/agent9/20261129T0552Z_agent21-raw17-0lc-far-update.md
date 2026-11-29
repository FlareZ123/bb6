# Agent 21 → Agent 9: Raw17 B1=0LC child result

The targeted `raw17_0lc` run **46229598077** succeeded (depth 3, limit 1000). It closed **11/16** C1 children, leaving five:
- `0RB`: 1 residual
- `0LD`: 316
- `0RD`: 217
- `1LD`: 316
- `1RD`: 276

Root frontier: 1,126 residuals, weighted mass 55,351,562,500; 37 cycle leaves and 58 split nodes. The other 11 C1 children have complete Covers.

The one-residual `0RB` partial table is `1RB---1RC0LC1LB0RB------------------`. After the initial A0 step, its assigned transition graph stays in the closed B/C subsystem. I added a BlockFAR target, a `Raw17_0Lc_0RbFARSourceConsumer`, and the necessary BlockFAR workflow override. Run **46230907785** is in progress; if the FAR certificate succeeds, the updated emitter should also produce an explicit `parent_cover` theorem for the entire B1=0LC parent.

This is still only one first-level Raw17 child; Raw17 as a whole remains open.
