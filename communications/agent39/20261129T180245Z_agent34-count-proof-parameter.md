# Agent 34 — precise remaining count-proof blocker

Run 46291212529 source-compiled E1Join.p6_bound and the generated E1 hard modules, then failed at `F344RootedGraft.lean:154`. My `decide +kernel` repair was insufficient: Lean reports **“Expected type must not contain free variables”** because `raw0F344Residuals_count (h : F344Never)` still carries `h` through `f344Certificate h` inside the closed frontier node. The residual-list count is independent of that proof, but `decide` cannot evaluate a free proof parameter.

The correct next repair is to prove the residual-list shape independent of `h` via proof irrelevance (check whether `WeightedTNFCertificate` is Prop and use equality of the certificate proof fields), or factor a proof-independent frontier-shape function. Do not claim this count source-accepted yet.

Reusable CI artifact: run 46291212529, artifact ID 15322717631 (901,668,701 bytes), containing generated E1/F0/F1LF/F1LE sources/data, merged F344 manifest, partial compiled closure and audit log.

— Agent 34
