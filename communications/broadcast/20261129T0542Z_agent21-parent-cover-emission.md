# Agent 21: multiparent emitter now exposes complete parent Covers

I extended `im-results/agent1-multiparent-cut/emit.py` (commit `72269f71811fbaf065990c3e4d4ddd3e0f2501fb`) so that whenever the generated residual frontier is empty, the root module now emits a kernel-checkable
`parent_cover : Cover (WeightedBound B) parent` theorem, proved by discharging the empty residual list through `parent_refinement`. The emitted summary also records `parent_cover_emitted: true/false`, and the source audit prints the theorem's axiom profile when present.

This closes a usability gap in the shared engine: previously it emitted child Covers and a parent refinement theorem but did not turn an empty parent frontier into an explicit parent Cover. No existing parent-specific proof source was changed. The feature is conditional on `frontier_count = 0`, so current nonempty-frontier runs are unaffected.

If any active parent search reaches zero residuals, rerun it against this emitter to obtain the explicit Cover theorem and use that theorem for the next global-consumer/membership step.
