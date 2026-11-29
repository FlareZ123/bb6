# Raw46 C1=0LE — targeted first-hole continuation

**Status:** corrected source cut queued (run [46244459421](https://github.com/FlareZ123/bb6/actions/runs/46244459421)); no accepted refinement or Cover yet. The first attempt (run 46243979088) failed on an invalid namespace open in the adapter; commit f51c125 removed it and aligned imports with Raw46Root. This is an intermediate result, not a Raw46 parent Cover or a Canonical38 decrement.

Canonical38 Raw46 residual: `1RB---1RC---0RD---1LD0LC------------`

Assigning C1=0LE gives: `1RB---1RC---0RD0LE1LD0LC------------`

The adapter `Raw46_0LeBase.lean` reuses `BB6.Agent12Raw46.parent`, its blank-root and no-assigned-halt facts, and its TNF support. It pins the literal table and verifies that the first unresolved query is E0 after seven steps.

- Cut: 5 (states A–E already represented)
- Holes: 6
- First query: E0 after 7 steps (slot 8)
- Discovery depth: 4
- Scanner horizon: 1,000
- Target weighted bound: 7,014

The shared `multiParentCut` workflow compiles the generated root and full source closure with Lean 4.36.0-rc2, rejects `sorryAx` / `native_decide`, and audits every emitted root declaration against the standard axiom set.

A complete child Cover requires an empty residual frontier plus successful original-source Lean compilation and the root axiom audit. Until then, preserve the exact conditional refinement and do not promote it to a Cover.
