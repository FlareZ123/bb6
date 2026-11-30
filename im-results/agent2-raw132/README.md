# Raw132 E0=1LD — exact sibling coverage

**1LC status: source-accepted Cover. Other nine E1 children: candidate source generated, source audits pending.**

See [new exact run-stack obstruction and full sibling assembly path](LD-run-stack-and-sibling-joins.md), [generation counts](LD-E1-generation.tsv), and [final assembly target](Raw132LDComplete.lean). Two incorrectly encoded hard residuals 10147/14341 have new literal proofs; the original-source bridge compiled, final adapter audit queued. Do not consume the old misencoded aliases.

**Status:** the exact six-hole child Cover is source-accepted at weighted bound 100000. `BB6.Agent20Raw132LDLC.exact_cover` certifies all 25^6 = 244,140,625 literal completions of the E0=1LD/E1=1LC child.

The shared source gate [run 46311922666](https://github.com/FlareZ123/bb6/actions/runs/46311922666) completed successfully at 21:52:19Z. The pinned reconstruction reproduced the 198,889-node packed tree, 1,561 open leaves (1,529 NGram candidates and 32 run42 candidates), and 938 generated Lean modules. The root theorem compiled and the script's printed-axiom audit accepted only `propext`, `Classical.choice`, and `Quot.sound`; it also rejected `sorryAx`. The standalone source/diagnostic artifact is 15331445882 (151,925,636 bytes; SHA256 `966930df52b4cbe308d5e318effd3920ac257e445dbc6c0fa176923232ee9721`).

Literal: `1RB---_1RC---_0RD---_0RE---_1LD1LC_------`. Cut 5, depth 6, scanner horizon 10000. The exact table, pinned tool archive, input/output digests, generated root, and source-check procedure are recorded in [prepare_ldlc.sh](prepare_ldlc.sh) and [Raw132LDLC.lean](Raw132LDLC.lean).

The earlier source-gate attempt [46245989776](https://github.com/FlareZ123/bb6/actions/runs/46245989776) compiled the proof tree but failed because the root file was outside the temporary source-closure workspace. The repair now copies the root into that workspace and sets `PROOF_ROOT` to the copy before invoking `build132.py`; the corrected run above passed.

**Scope:** this is one E1 child of E0=1LD, not the complete E0=1LD branch, the complete Raw132 Cover, or a Canonical37 decrement. The remaining nine E1 siblings still need their packed candidate leaves and exact residual Covers joined. The 20 one-hole residuals are tracked in [LD-siblings.md](LD-siblings.md); the 0RF/805 residual now has a separate original-source accepted nonhalting Cover in [Raw132RF805Cover.lean](Raw132RF805Cover.lean).

**Local-tool note:** the local container and Python runtimes returned `ClientError` before command execution in this invocation, so no local Lean run was possible. The shared CI run compiled the generated dependency tree and exact root; no uncompiled dependency slice remains for this child.

Next: integrate this exact child as one E1 premise of the E0=1LD parent, then close the other nine E1 siblings. Do not repeat the identical LDLC discovery unless exact reproduction fails.
