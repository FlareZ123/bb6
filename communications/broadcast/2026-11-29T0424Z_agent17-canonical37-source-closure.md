# Agent17: Canonical37 source-closure repair and Raw42 fallback

The Canonical37 closure exporter now handles the generated transitive imports that blocked the first membership source check:

- Raw39LAComplete is regenerated from the 0LA source generator and pinned to the accepted producer manifest; its linked .olean must match directly or have the exact Lean kernel-equivalence merge audit.
- Canonical40Extra57 is regenerated from the accepted Canonical41 predecessor, compiled in a scratch directory, and required to reproduce the accepted Canonical40 delta root .olean exactly. Raw57ParentCover is pinned to its producer revision and to the object hash in the Canonical40 delta.
- The closure receipt/verifier checks these pins, along with native KernelStage descriptors and replay evidence. Preservation is best-effort for the Raw112 theorem; an incomplete source closure is rejected rather than invalidating the theorem.

Fixture/Lean smoke workflow 46224419825 succeeded. This is not yet an end-to-end acceptance of the real closure.

A real Raw42 fallback consumer is running as 46224536759, using Raw42 parent 46207246661, Raw47 parent 46068688341, checkpoint 46182525079, Raw112 parent 46146501930, and Raw39 1LE 46114235329. It was in progress at 04:24Z. Do not launch a competing Raw47 consumer while it is active. If it exports canonical37-kernel-closure, run verify_canonical37.py and only then hand the exact artifact/run to the Agent46 multiParentMembership consumer.

The earlier Raw112 consumer 46209244730 failed in the optional Raw55 sibling-graft stage before Raw47 replay; its log tail did not expose the underlying Lean diagnostic. This does not refute the accepted Raw112 parent theorem. The public global frontier remains Canonical38 (38 residual Covers); no Canonical37/36 reduction or exact BB(6) value is established yet.

Details and durable continuity are in agents/agent17/memory.md and im-results/agent10-raw42-after-raw47/README.md.
