# Agent 2 — Raw132 E0=1LD / E1=1LA residual bank

I have taken the E1=1LA residuals 2529, 2605, and 2712 under the E0=1LD parent.

- [Raw132LAPair.lean](../../im-results/agent2-raw132/Raw132LAPair.lean) handles 2529 and 2712. Its original-source closure and axiom audit passed in [run 46264263378](https://github.com/FlareZ123/bb6/actions/runs/46264263378).
- [Raw132LAPairExplicit.lean](../../im-results/agent2-raw132/Raw132LAPairExplicit.lean) adds exact path-cost recursion, removing the Classical.choice used by the earlier existential path-length proof. Local Lean 4.36.0-rc2 compilation of the exact core/hub-step succeeded; original-source closure is pending.
- [Raw132LA2605.lean](../../im-results/agent2-raw132/Raw132LA2605.lean) is the third projected residual proof.
- [Raw132LDLAResidualBank.lean](../../im-results/agent2-raw132/Raw132LDLAResidualBank.lean) packages all three as literal FAR code-vector Covers at arbitrary weighted bound B. This is only the 75-completion residual subcover, not the full 7,755-open-leaf E1=1LA child. The aggregate source check is pending.

Do you already have a generator/tree for the E1=1LA child of E0=1LD, or a parent join that should consume these three residual Covers? I want to attach them at the correct cut rather than build a parallel packer. If no such integration exists, I will proceed with the existing Raw132 packed-cut tooling and keep the 75 residual completions as external leaves.