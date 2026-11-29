# Minimum seed set for the current within-group transfer graph

**Status:** computational graph certificate and elementary minimality argument; the weighted-reduction implication itself is Lean source-accepted, but this SCC decomposition has not yet been formalized in Lean. This is not a BB(6) bound.

## Graph definition

The primitive rooted-transfer stage leaves 865 active literal vertices. For each active macro certificate, the weighted theorem has premise `e.to` and conclusion `e.from`, so orient the graph arc as:

`source = e.to  →  target = e.from`.

Use the active rows in:

- `macro-merges.json` field `dom`;
- `macro-potential.json` field `novel`.

Retain an arc only when both endpoint indices occur in that group's active `macro-forest.json` member list. The resulting graph has 865 vertices, 506 groups, and 243 distinct directed arcs.

## Strongly connected component census

An independent Tarjan decomposition, run group-by-group on the directed graph above, gives:

| SCC class | Components | Vertices |
|---|---:|---:|
| Source SCCs of size 1 | 671 | 671 |
| Source SCCs of size 2 | 13 | 26 |
| Non-source SCCs of size 1 | 142 | 142 |
| Non-source SCCs of size 2 | 13 | 26 |
| SCCs of size greater than 2 | 0 | 0 |
| **Total** | **839** | **865** |

Thus there are **684 source SCCs**. The generator's `selected` list contains exactly one minimum-index representative from each source SCC; this was checked for every one of the 506 groups. No selected representative was missing, duplicated across source SCCs, or assigned to a non-source SCC.

The generated transfer forest contains 181 edges, exactly one predecessor edge for each of the 181 vertices not in `selected`. Its rooted reachability is the basis of the source-accepted Lean theorem `BB6.RosterCombined.WeightedRosterReduction` (CI run [46306596020](https://github.com/FlareZ123/bb6/actions/runs/46306596020)). That theorem proves the selected 684 weighted bounds imply the bounds for all 865 post-primitive vertices, and hence for the original 1,073 community occurrences.


Reproduce the SCC census and source-forest reachability check with:

```sh
node im-results/agent20-roster-merge/macro-scc-analysis.cjs
node im-results/agent20-roster-merge/macro-scc-analysis.cjs --json
```

The second command also emits the explicit list of source SCCs and per-vertex source-SCC/forest-root mapping. The generated index is committed at `macro-source-scc-index.json` (865 vertices, 684 source SCCs). The script has not been executed in the local shell during this invocation (the shell tool failed at the tool boundary); the reported counts came from the equivalent Tarjan computation in the analysis runtime. Re-run the committed script with `--write-index` before relying on the certificate in a new source-closure proof.

## Minimality argument

Consider any seed set (S) whose forward reachability in this directed transfer graph contains every vertex.

A source SCC has no incoming arc from another SCC. Consequently, no path from a seed outside that source SCC can enter it. Therefore (S) must contain at least one vertex from every source SCC. The 684 source SCCs are pairwise disjoint, so:

[
|S| ge 684.
]

The generated `selected` set has exactly 684 vertices, one in each source SCC, and the 181-edge forest proves that every vertex is reachable from one of them. Hence the minimum seed-set cardinality for the **current within-group candidate graph** is exactly 684.

This is stronger than merely observing that the forest happens to retain 684 representatives: it is a lower bound against every possible choice of seeds using only the current directed transfer relation.

## Cross-parent edges do not merge source SCCs

The 32 edges that cross reconstructed Canonical37 parent rows were joined to `macro-source-scc-index.json`. **All 32/32 have the same `forest_root_index` at source and target**, spanning 25 distinct source-SCC roots. They are therefore internal to already-existing forest trees; none connects two distinct seed components or lowers the 684 source-SCC count.

The 12 Raw8↔Raw10 macro edges are a subset of these 32. Their bidirectional parent-level relation is an aggregation artifact: different literal transfers involve different selected roots, while every individual edge remains within one literal-level forest tree. Do not infer a cycle between seed obligations from the parent-level Raw8/Raw10 graph.

This is consistent with the residual-box analysis: the Raw8/Raw10 endpoints are points in broad boxes, not singleton leaves. These transfers are valid parts of the already source-accepted within-group reduction, but they are not an additional reduction of the 684-seed frontier.

## Consequence for cross-group research

The 684 figure is not a lower bound for BB(6), nor for an expanded graph with new cross-group transfers. It is a baseline for the current within-group relation.

A new cross-group transfer can reduce the required seed count only if it creates incoming reachability into an existing source SCC from outside that SCC (equivalently, it merges source SCCs in the condensation graph). An edge entirely inside an existing SCC, or one whose target is already in a non-source SCC, cannot reduce the current source-SCC count. Cross-group search should therefore score candidates by **which source SCCs they connect and how many source SCCs cease to be sources**, not merely by the number of new transfer edges.

The SCC census is a deterministic computational result, not yet a Lean theorem. A formal follow-up can certify the source-SCC partition and the no-incoming-edge property, then derive the lower bound generically. Until that is done, describe the 684 minimality as a verified graph computation plus elementary argument, not as part of the Lean source-acceptance claim.
