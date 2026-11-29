# D0=18, E0=18 — complete direct witness discovery

**Proof status:** every first-hole leaf has a computational candidate witness; no kernel-accepted `sourceBound` yet. The authentic source replay is [run 46263415136](https://github.com/FlareZ123/bb6/actions/runs/46263415136), source revision `cac1a2ef94de5bc1f6089991fdbe1c1151f13cdb`. It uses the existing direct proof tree route enabled by [1323747b](https://github.com/FlareZ123/bb6/commit/1323747bb0879dc71379887b325434d7edff2ed5), not a new workflow.

The exact encoded cylinder is `[8,-1,11,-1,1,13,18,-1,18,-1,-1,-1]`, where 0 is halt and -1 is an unassigned row. It is `Box33D0.child 18 18` and contains 25^6 = 244,140,625 total tables.

## Complete disjoint first-hole census

| Terminal class | Leaves or last-row decisions | Completion mass |
|---|---:|---:|
| Halt | 54,664 | 14,929,000 |
| Full or translated cycles | 131,042 | 224,566,850 |
| Last-row nonhalt alternatives | 169,032 | 4,056,768 |
| Open at 127 moves | 6,031 | 588,007 |
| Total | | 244,140,625 |

At a single remaining unassigned row with no assigned halt, the 24 ordinary choices cannot halt; the halt choice is separately explored. The first-hole split otherwise visits all 25 choices. The n-gram pass closes 5,436 open leaves (mass 526,188), leaving 595 partial leaves (mass 61,819).

Extended exact trace and additional first-hole splitting resolve a further 576 no-halt alternatives, 50 halt leaves (mass 74), 18 translated cycles and one full cycle. The largest halt query is after 483 ordinary transitions. The remaining 550 leaves have mass 61,150. Symmetric lag/RLE saturation closes all 550 with maximum relation size 2,441; 539 need only the cheap parameter grid. No asymmetric RLE or custom macro is necessary.

These are deterministic witness discovery counts, not a trusted upper bound. The source theorem is targeted at WeightedBound 1,000,000, compatible with the existing parent. The observed 483+6=489 bound is only a tighter candidate until a kernel check with that parameter succeeds.

## Reproduction and proof obligation

Run `python im-results/agent13-raw10-box33/replay_cylinder.py --d0 18 --second 18 --bound 1000000` in a working checkout. The direct generator independently builds the complete first-hole tree, uses exact compatibility, and emits finite Lean certificate checks. The local discovery reused its precise first-hole, n-gram, extended-trace and lag/RLE algorithms (with reverse DFS traversal order); local Git clone was unavailable due to DNS. Final acceptance requires the full transitive Lean closure, exact identity with the source child, and the standard axiom audit of `BB6.Agent13.Box33D18V18.sourceBound`. No parent Cover, canonical roster decrement, or BB(6) exact value is implied by this discovery.
