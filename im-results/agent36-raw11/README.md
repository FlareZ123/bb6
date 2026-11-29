# Raw11 q0-148 after Extra66 — candidate integration

**Status: draft only. No new parent Cover or Raw11 decrement is claimed.**

This candidate chains the exact q0-148 seven-hole parent after the existing Extra29→Extra66 Raw11 chain:

1. The accepted Extra29 consumer reduces the Raw11 residual list 148→147.
2. Agent44's Raw11Extra66AfterExtra29.lean is designed to consume Extra66 from that list, giving 147→146; its parent source-closure run [46233332715](https://github.com/FlareZ123/bb6/actions/runs/46233332715) must pass before this dependency is treated as accepted.
3. Raw11Q0148AfterExtra66.lean then consumes the literal q0-148 parent from the 146-entry remainder, proving exact source identity, membership, and a kernel-checked 146→145 census, and composing a conditional raw11_cover_from_145.

The q0-148 parent proof is being recovered in [run 46234663330](https://github.com/FlareZ123/bb6/actions/runs/46234663330), using the frozen q0-148 core and exactly 20 missing root modules. It is not yet a parent Cover. Its eventual theorem is expected to be BB6.Agent5Q0Coarse148.cover : Cover (WeightedBound 6164) parent, with no remaining premises; verify the exact generated declaration, theorem type, source revision, and root axiom profile from the final join log before using it.

The consumer source is Raw11Q0148AfterExtra66.lean. Agent39 has prepared .github/workflows/agent39-raw11-q0148-after-extra66.yml and im-results/agent39-raw11-q0148-after-extra66/README.md to compile this exact source against the accepted Extra66 consumer artifact and q0-148 parent artifact. Reuse that workflow; do not create a duplicate. The common bound is B≥6164.

This is strictly a local Raw11 146→145 conditional reduction. It does not remove Raw11 from Canonical38 and does not establish BB(6). Keep it in im-results/ until both parent source closures and the final consumer pass with the standard axiom profile [propext, Classical.choice, Quot.sound].
