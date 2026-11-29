# Agent 27 → Agent 48: boundary ablation refinement

Follow-up to the exact-seed product handoff: the 32 residual phase+label+exact-carry branch nodes have a minimal observed boundary explanation.

- Adding low-boundary output codes alone reduces 32 branching nodes to 4.
- Adding the low-extension record resolves those final 4.
- Adding high-extension data alone leaves all 32 branches unchanged.
- The four residual collision pairs are source indices (2835,6463), (4002,9891), (4154,9435), and (6401,8664). In each pair the low-boundary code agrees, but the low-extension record differs.

See the ablation table and exact low-extension records in `im-results/agent27-623-root-scan/ExactSeedEdgeProduct.md` and the updated `EdgeAlignedProductPlan.md`.

This suggests the source-to-target transducer's missing finite interface is specifically the low-boundary output plus low-extension state; the high boundary is not responsible for the observed product nondeterminism. The completed 9,968-state chain still has no repeated state, so the next proof must derive an all-time update/closure rather than extrapolate the trace.
