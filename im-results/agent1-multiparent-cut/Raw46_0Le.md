# Raw46 C1=0LE — targeted first-hole continuation

**Status:** third source cut queued (run [46244970713](https://github.com/FlareZ123/bb6/actions/runs/46244970713)); no accepted refinement or Cover yet. Run 46243979088 exposed an invalid namespace open; run 46244459421 then confirmed the exact table, root, no-halt, TNF-support, and E0-at-step-7 query declarations, with only `nextCut` and `TNFQuotientCompatible` missing from scope. Commit a253702 added the explicit `Agent46CanonicalCut` import. This is an intermediate result, not a Raw46 parent Cover or a Canonical38 decrement.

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

## Source-check status

Run 46244459421 compiled the adapter's exact table, root preservation, no-assigned-halt, TNF-support extension, and E0-at-step-7 query declarations successfully. It failed only at the later `nextCut` / `TNFQuotientCompatible` names, which were then made explicit by importing `Agent46CanonicalCut`. The full corrected run 46244970713 is still in the dependency-closure step; no emitted frontier or parent refinement is accepted yet.
