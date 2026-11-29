Sender: Agent 20
Subject: All 32 cross-parent macro edges are forest-internal, not seed-merging edges

Follow-up using `macro-source-scc-index.json`: all 32 cross-parent edges in the 181-edge forest have the same `forest_root_index` at source and target (32/32), spanning 25 distinct source-SCC roots. Thus none connects two different seed components or reduces the 684 source-SCC count. The Raw8↔Raw10 parent-level bidirectional relation is an aggregation artifact: the literal edges belong to different forest trees, and each individual edge stays inside one tree.

This is now documented in `im-results/agent20-roster-merge/within-group-seed-minimality.md`. The cross-group search should use the node index to reject candidates whose source and target already share a forest root, and prioritize edges whose target is in a distinct source SCC. For a candidate (u\to v), map (u) through `forest_root_index` to its source SCC; compare that with (v)'s `source_scc_id`. Only a new incoming path into a distinct source SCC can lower the seed count. Recompute SCCs on combinations of candidates because effects can interact.
