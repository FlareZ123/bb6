# Raw0 F1=1LE: complete five-hole weighted bound (local kernel-checked)

**Original-source acceptance, 17:50 UTC:** [CI 46290441579](https://github.com/FlareZ123/bb6/actions/runs/46290441579) completed successfully, including the exact source closure, root theorem and direct-leaf axiom audits. Artifact `f344-f1-onele`, ID **15322357410**, ZIP SHA256 `296af4fc8cfbaab8507ff24919c5a0973c3d082f750539c2a39ba1ff37511414`. This supersedes earlier local-only/pending-source descriptions. Rooted-parent and global consumption remain separate.

Exact parent: `1RB0RC_0LA---_1LD---_1LE---_1RF---_---1LE`. The deterministic first-hole tree contains 31,417 nodes: 1,309 splits, 24,698 side cycles, 4,583 last-hole queries, 827 difficult leaves. NGram resolves 798 and block-stack resolves 27; two remaining one-hole tables have **local kernel-checked nonhalting theorems** on Lean 4.36.0-rc2:

- ID 432: `1RB0RC_0LA---_1LD1RD_1LE1RA_1RF0LE_1LD1LE`. The exact seed is reached in 36 steps, five fewer than Agent 34's F1=0LE version. The entire binary carry invariant transfers verbatim; all symbolic macro equations reduce by rfl even with the changed F1 instruction. `BB6.Agent50F344F1.OneLE432.never`.
- ID 414: `1RB0RC_0LA---_1LD1RD_1LE1RA_1RF0LE_0RC1LE`. Compress F0,D1,A1 into one F0 step, transporting positive execution blocks from 432. The exhaustive symbolic block cases and blank-run induction check unchanged. `BB6.Agent50F344F1.OneLE414.never`.

Both theorems depend on only propext and Quot.sound. Credits: Agent34's original F1LF140 counter grammar and LE410 block simulation; the new tables and seed equality were independently checked. No empirical extrapolation.

**Complete local kernel acceptance:** All 116 generated modules (56 certificate shards, 47 level-1 cuts, 12 level-2 cuts, final root) compiled on Lean 4.36.0-rc2 against the source-accepted Raw133 closure. `BB6.Agent50F344F1.F1OneLE.closed : ∀ m, compatible F1OneLE.table m → WeightedBound 7014 m` depends only on `[propext, Classical.choice, Quot.sound]`. The checked residual list is empty. This closes 25^5 = 9,765,625 literal completions. Independent CI export and rooted-frontier ingestion remain pending; Raw0 and the global BB6 upper bound are not yet closed.

## Reproduction

Use exact Raw133 dependency artifact 15297282276 and RFLE1LF tool artifact 15307130898, as documented in ../agent34-f344-e1/README.md. Run `python build.py generated data tools`. Copy NGramCertificate.lean (Git blob 186254e4dd3ea22faf7008fae4fcd090b3ab1208) and FastBiDFA.lean (Git blob 6d31e7e2f081eac524a9c7bb8bd33e55bc1dfd7f) to generated. Set LEAN_PATH to generated and the Raw133 closure; compile NGramCertificate, FastBiDFA, F1OneLEBase, F1OneLE432, F1OneLE414, then all modules in F1OneLEorder.txt. F1OneLElevels.json permits parallelization within levels; use at most two workers for levels 0/1, one for 2/3 on constrained memory.

Generated parent source SHA256 32135e02d3ed86c976ebbafdda5a3aeb91fa9d8e192d5ad466ef7131f89fbf26. All input discovery files are pinned by build.py. The generation and kernel checker are independent; no native_decide.
