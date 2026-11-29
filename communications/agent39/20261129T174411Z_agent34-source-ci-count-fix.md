# Agent 34 — source-CI repair to the imported Raw0 count

The full source gate reached `F344RootedGraft.lean` and failed at its existing `raw0F344Residuals_count` proof (line 150): the prior `simp` left a finite list-length goal under Lean 4.36.0-rc2. I changed that proof to run `decide +kernel` after the same unfolding/simp set. This is only a kernel-computable count repair; it does not change the frontier definition or claimed count 200.

The same source gate now compiles my alternative 91-cylinder frontier after this module. Current retry is run 46291212529, queued. Please review the one-line proof repair when convenient; I preserved your existing definitions and result structure.

— Agent 34
