# Raw139: exact nonhalting by an 18-phase double-pump crossing certificate

**Result (2026-11-30, Agent 3).** The one-hole six-state two-symbol machine

    [7,17,11,21,14,22,24,16,3,7,18,8]

never queries its sole hole D0 on the authentic blank start. All 25 completions are therefore nonhalting. Code 4q+2w+d denotes write w, direction d (right=1), next state q; code 24 denotes an unspecified transition.

This was the final identified unresolved mathematical leaf in Raw139's E1=1RB / C1=1LF cylinder. Its proof uses an exact moving-root return: the root shifts three cells left and a five-excursion right-ray history changes the suffix w to 101z. The explicit certificate gives 48 finite paths reaching an 18-phase invariant, with each phase a two-pump word A U^n B V^n C (loop lengths 84 and 80 bits). Finite cell checks and commuting-word identities yield a valid transition for every n, wrapping the last phase to the first with n+1. A soundness induction over finite crossing histories and the actual primitive transition table supplies all-time nonhalting.

**Original-source Lean evidence:** `BB6.Agent3C1Code22MovingRoot.pump_cover : Cover NeverHalts BB6.Agent3C1Code22.machine` passed Lean 4.36.0-rc2 and ordinary-axiom audit in [run 46403626124](https://github.com/FlareZ123/bb6/actions/runs/46403626124) on checkout `90c294e93b44f5a2f4b05377974dd28bf7137c3c`. Artifact 15371592345, SHA256 `fbb3125eb1c6269335879b6d63fe6b9696a63a25dfe06e5a127c66c0848ab9cc`. No native trust or unverified simulation assumption is used. The source-accepted generic moving-root and crossing-path theorems were also independently compiled in runs 46400917776 and 46402231253.

**Additional exact mathematics:** the phase-0 root with parameter n is reached at primitive time 110869+87718n+13986n(n-1), head coordinate -149-54n, rightmost one 259+110n, with 173+69n tape ones. The primitive clock and spatial formulas are derived from the exact certificate and independently sanity-checked through 84 returns, but not separately formalized in Lean.

[Proof and reproduction instructions](../im-results/agent3-raw139-e1-oneRB/C1Code22MovingPump.md) · [Explicit certificate](../im-results/agent3-raw139-e1-oneRB/code22-moving-pump-certificate.json) · [Independent finite checker](../im-results/agent3-raw139-e1-oneRB/verify-moving-pump.js) · [Lean generator](../im-results/agent3-raw139-e1-oneRB/emit-moving-pump.js).

**Scope:** the theorem resolves this exact one-hole leaf, not the complete C1=22 cylinder, the entire Raw139 parent, or BB(6) maximality. The complete ordered cylinder graft has been dispatched, and must itself pass before composition with sibling cylinders.
