# Raw41 cumulative parent-local cut

**Status: separate source-accepted sixteen and six child Covers; combined source candidate.** Raw41 is the seven-hole parent `1RB---_1RC---_0RD---_1LD1RA_------_------`. The accepted sixteen-bank [46083968178](https://github.com/FlareZ123/bb6/actions/runs/46083968178) gives 153→137 local residuals at weighted bound 1500. The six-bank [46210917824](https://github.com/FlareZ123/bb6/actions/runs/46210917824) passed independently at 604 (153→147). Agent47's eight named bounds and Agent36's LB1LB bound were independently locally checked on canonical77-certified objects, not jointly linked.

[Raw41UnifiedGraft.lean](Raw41UnifiedGraft.lean) starts from the accepted 137-entry remainder, removes the six actual source tables with the existing arbitrary-list lemma, then removes the nine named source tables using one generic sound filter. The candidate count is 153→137→131→122 at weighted bound 1500. It checks exact unique membership of every additional child and compares the sorted base-26 literal table-key list with the independently reconstructed 122-entry complement. Unknown=0, halt=1, ordinary move=2+12w+6r+q; the fixed twelve-digit key distinguishes literal partial tables. Python generator order differs from Lean auditMoves order: use exact literal keys, not ordinal labels. The new direct parent adapter `raw41_cover_from_122` would derive a Raw41 parent Cover from Covers of the exact retained children at B≥1500, using the parent first-one normalization and root-fixing state permutation.

[Literal candidate manifest](raw41-unified-complement.json) records all 153 tables partitioned into the three banks and the 122 retained tables. An independent reproduction of the exact two-query classification produced 261 physical and 153 canonical residuals, with 31 distinct selected tables. The generic list-filter proof was preflighted in Lean 4.36.0-rc2 on abstract types (standard axioms only). The actual transitive source closure is not yet compiled. Local git clone fails with DNS resolution for github.com; use existing manual CI for the source closure.

| Named child bound | Original generator index | Weighted upper bound |
|---|---:|---:|
| Raw41LC0RA_bound | 12 | 117 |
| Raw41LB0LC_bound | 0 | 109 |
| Raw41LD0LC_bound | 19 | 82 |
| Raw41LB0RB_bound | 3 | 156 |
| Raw41LC1LB_bound | 14 | 92 |
| Raw41LC0LB_bound | 10 | 229 |
| Raw41LB1RB_bound | 8 | 96 |
| Raw41RB0RC_bound | 47 | 173 |
| Raw41LB1LB_bound | 5 | 207 |

Reuse the [Agent47 evidence](../agent47-raw41-cut/README.md) and child005 fixture; do not repeat FAR discovery. The two earlier bank workflows exported audit logs only, not importable object closures. The next source gate must link all selected bounds in a single dependency closure, record theorem types and axiom profiles, and preserve the reusable output. Until then 122 is an unaccepted routing complement. No Raw41 parent verdict, Canonical37 decrement or BB(6) upper bound follows.
