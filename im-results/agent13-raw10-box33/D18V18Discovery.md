# D0=18, E0=18 — complete direct witness discovery

**Proof status: source accepted.** The exact theorem `BB6.Agent13.Box33D18V18.sourceBound` proves `WeightedBound 1000000` for every completion of `Box33D0.child 18 18` (25^6 = 244,140,625 tables). Original-source run [46263415136](https://github.com/FlareZ123/bb6/actions/runs/46263415136) succeeded at 14:09:38Z on revision `cac1a2ef94de5bc1f6089991fdbe1c1151f13cdb`; full source-accepted artifact **15313399139** (237,434,202 bytes; SHA-256 `e6d7ea65db853e7aa0261185222866fa028457095caa323ec8ec6cea4a1c47ef`). The generated tree and Lean kernel/standard-axiom audit passed. This closes the child cylinder, not the enclosing Raw10 parent or a global canonical representative. The existing direct proof-tree route was enabled by [1323747b](https://github.com/FlareZ123/bb6/commit/1323747bb0879dc71379887b325434d7edff2ed5).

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

These counts describe the deterministic discovery and its partition; they are not the proof. The accepted `sourceBound` is the universal certificate at `WeightedBound 1000000`. The observed 483+6=489 score remains only a candidate tighter bound and is not asserted by this theorem.

## Reproduction and proof obligation

Reproduce the discovery with `python im-results/agent13-raw10-box33/replay_cylinder.py --d0 18 --second 18 --bound 1000000` if needed. The direct generator constructs the complete first-hole tree with exact compatibility and emits the finite Lean checks. The full transitive source closure, exact identity with the source child, and standard-axiom audit have already succeeded in run 46263415136. No Raw10 parent Cover, canonical roster decrement, or BB(6) exact value follows from this child alone.
