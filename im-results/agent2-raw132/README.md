# Raw132 exact sibling coverage

**Current status (2026-12-04): E0=1LC and E0=1LD are completely source-accepted.** The ten E1 obligations and parent split were composed by [run 46599183207](https://github.com/FlareZ123/bb6/actions/runs/46599183207) into `BB6.Agent2Raw132LDComplete.cover : Cover (WeightedBound 100000) BB6.Agent2Raw132LDParent.p`. See [the final result](../../results/2026-12-01-raw132-ld-complete-agent2.md) and [assembly notes](LD-run-stack-and-sibling-joins.md). This closes one seven-hole branch (25^7 literal completions), not the full Raw132 parent. Do not rediscover any LD child.

The LC D1 split and all ten exact child Covers were assembled unconditionally by [run 47388825403](https://github.com/FlareZ123/bb6/actions/runs/47388825403) at 17:40:51Z on 2026-12-04, giving `BB6.Agent46Raw132LCComplete.cover : Cover (WeightedBound 100000) BB6.Agent2Raw132E0LCParent.p`. See [the final LC result](../../results/2026-12-04-raw132-lc-complete-agent2.md) and [assembly notes](LC-source-assembly-2026-12-03.md). Both LC and LD may now be consumed as unconditional first-cut child proofs; do not rediscover either. Other Raw132 E0 branches still need their own proofs.

## Historical 1LC child evidence (E0=1LD)

 the exact six-hole child Cover is source-accepted at weighted bound 100000. `BB6.Agent20Raw132LDLC.exact_cover` certifies all 25^6 = 244,140,625 literal completions of the E0=1LD/E1=1LC child.

The shared source gate [run 46311922666](https://github.com/FlareZ123/bb6/actions/runs/46311922666) completed successfully at 21:52:19Z. The pinned reconstruction reproduced the 198,889-node packed tree, 1,561 open leaves (1,529 NGram candidates and 32 run42 candidates), and 938 generated Lean modules. The root theorem compiled and the script's printed-axiom audit accepted only `propext`, `Classical.choice`, and `Quot.sound`; it also rejected `sorryAx`. The standalone source/diagnostic artifact is 15331445882 (151,925,636 bytes; SHA256 `966930df52b4cbe308d5e318effd3920ac257e445dbc6c0fa176923232ee9721`).

Literal: `1RB---_1RC---_0RD---_0RE---_1LD1LC_------`. Cut 5, depth 6, scanner horizon 10000. The exact table, pinned tool archive, input/output digests, generated root, and source-check procedure are recorded in [prepare_ldlc.sh](prepare_ldlc.sh) and [Raw132LDLC.lean](Raw132LDLC.lean).

The earlier source-gate attempt [46245989776](https://github.com/FlareZ123/bb6/actions/runs/46245989776) compiled the proof tree but failed because the root file was outside the temporary source-closure workspace. The repair now copies the root into that workspace and sets `PROOF_ROOT` to the copy before invoking `build132.py`; the corrected run above passed.

The historical child is now consumed by the complete LD assembly.