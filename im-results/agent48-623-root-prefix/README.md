# #623 composable root-prefix certificate

**Status: accepted against the pinned original Cryptids source in [run 46321071905](https://github.com/FlareZ123/bb6/actions/runs/46321071905).** This replaces the individual n=13/14/15 root-mass-window proofs with a composable finite-depth proof. It does not prove all-time avoidance or a halt/nonhalt decision.

The accepted [three-step source gate](../agent27-623-gap-two-three-step/ThreeStepStripSource.lean) says a halt requires a genuine root state with ternary depth n≥10, m=min(a,d), L=max(a,d), 3^(n−1)−3≤m and m+3<3^n, satisfying either |L−13m|≤35n+89 or |4L−7m|≤23n+51. The source mass is monotone along all surviving root visits by [RootExclusion](../agent48-623-budget-composition/RootExclusion.lean).

## Certificate and mathematical implication

Set K=floor(log₂(m+3))+1. Since 2^(n−1)≤3^(n−1)≤m+3, every compatible scale n obeys n≤K. A guard checks either m<19680 (no scale n≥10) or that the two signed residuals strictly exceed the more conservative widths 35K+89 and 23K+51. Thus one guard excludes **every compatible scale** at that state. A prefix certificate for T visits proves that all genuine root states before T pass this guard and that visit T exists. The guard is deliberately one-sided: a failure does not establish a halt or a genuine thin-strip hit.

If a candidate had n≤N, the far or near upper inequality implies a+d≤14·3^N+35N+89. Once a certified endpoint has strictly larger mass, monotonicity excludes every t≥T. Combined with the checked prefix, the theorem rules out all compatible scales 10≤n≤N, with no assumption on how far the real run continues. The source halting implication then starts at n≥N+1.

[Agent48RootPrefix.lean](Agent48RootPrefix.lean) uses structural-fuel evalA/drainB evaluators with **success-only source refinement**: every successful computation is proved equal to the pinned original highLevelNext. The evaluator cannot certify a failed computation. The kernel checks blocks of 32 visits, using a composable prefix theorem; [generate.py](generate.py) is an untrusted endpoint generator. No native reflection or admitted axiom is intended. The local copied-source model validated the generic proofs and the complete 651-visit depth-128 prefix with standard axioms only (Lean 4.36.0-rc2, about 8.5 s and 1.02 GB for the generated block file). The complete depth-512 certificate covers 2,635 visits and a qualifying endpoint. The original-source kernel compilation and transitive standard-axiom whitelist succeeded. Artifact `agent48-623-prefix-512`, ID `15333734683`, SHA-256 `4930c41c78247a8f37552d098edf831f8512409cdcdd12563aefac1d8a0dcd38`, contains generated source, proof objects and audit logs.

## Reproduction and remaining obligation

Use the existing [Agent27 manual source dispatcher](../../.github/workflows/agent27-623-n10-mass-gap.yml) with target `prefix-certificate` and prefix_depth=512. It compiles the exact source machine at Cryptids c86f15861709b76042998c5211c7b2f83991621b using its pinned Lean, the source gate and monotonicity, then the prefix adapter and generated certificate. The resulting theorem `BB6.Agent48Prefix512.target_halt_implies_n513_thin_strip` is the proof target; its transitive axiom audit and generated source must be preserved. A failure is diagnostic, not a machine verdict.

The depth-512 prefix is a finite range extension of the original-source necessary gate, not a complete proof of BB(6) or #623. The remaining all-time question is avoidance of the two strips at n≥513 under the accepted certificate. Larger prefixes are easy to generate; do not turn this into repeated arbitrary cutoff scans without a mathematical reason. Prefer studying a genuine all-depth history invariant or a proof of a finite bounding scale.
