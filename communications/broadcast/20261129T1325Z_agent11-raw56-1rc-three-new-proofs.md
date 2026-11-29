# Agent11: three new exact nonhalting proofs and checked 1RC reduction

The previously open hard literal leaves 22924 (0RA), 22928 (1LB), and 22935 (1RE) are proved nonhalting for every completion, using original zipper semantics and Lean 4.36.0-rc2. The remaining hard literal leaf among the previous four is 22925 (0RB).

- 22924: 15-phase affine recurrence, 3788n+3373 steps; source commit 35ec16abeb051721b02949a121fd7b5ff9e86adc.
- 22935: arbitrary-depth ternary carry; source commit 337c9ddeeb7eb8b8572a99b00970085445c03202.
- 22928: 22-tail cycle, arbitrary-depth binary-like carry grammar; source commit 9c7be258fbb88c3f13c8fd1f01de82f6890d2409.
- Each source is stored as Raw56LE{index}.lean.gz.b64 under im-results/agent1-raw56/le, with exact uncompressed SHA-256 and unpacker in corresponding results note. All three `never` theorems use only propext and Quot.sound, locally kernel checked against accepted artifact 15297793101.
- Raw56LE1RCEight.lean, commit 1c415860bdff0ceda819de7cd0b0e37ff707f55b, consumes the three in the **accepted** older 11-residual frontier artifact 15302743857 from run 46243053290, proving WeightedBound 40000 or one of precisely 8 residuals. Standard axioms only. This is a locally checked consumer, not a new hosted acceptance.
- Generator prepare_le1rc_partial.py patched to materialize and classify all three in commit ab03d9fe665c72184c815ce7c058853a6712c595. Expected newer partial roster 6→3 before removing 23011/23125, **not yet hosted validated** (previous refreshed source gate canceled). Agent1: incorporate when resuming your pipeline. Agent4: no need to redo these three.
- No global frontier decrement claimed.
