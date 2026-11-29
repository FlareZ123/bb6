# Raw139 F0=0RC/A1=0RD: complete six-hole parent Cover

**Status:** original-source Lean 4.36.0-rc2 accepted in [CI run 46275758927](https://github.com/FlareZ123/bb6/actions/runs/46275758927). BB(6) remains unresolved.

## Result

The six-hole Raw139 parent `BB6.Agent6F0.parent ⟨false,true,2⟩` has a complete weighted Cover for every threshold (B\ge 1,191,389,403,583).

The proof closes its exact one-hole child

`[7,13,11,24,14,21,3,16,12,11,9,17]`

by following the authentic blank-start computation to its sole undefined transition at state B reading 1 (B1). The first-hole query is reached after exactly **1,191,389,403,577 primitive steps**. The six-step weighted margin gives the threshold **1,191,389,403,583**.

The Lean development is in [`im-results/agent14-f0-zeroRC/`](../im-results/agent14-f0-zeroRC/README.md). The principal theorems are:

- `BB6.Agent14F0ZeroRCRecursive.exact_trace`: the generated 402-action trace computes to the exact time and endpoint by kernel reduction.
- `exact_hole`, `final_slot`, and `final_undefined`: the trace is a run of the exact source machine, ends at B1, and that transition is undefined.
- `BB6.Agent14F0ZeroRCParent.leaf_cover`: every completion of the one-hole child is covered at every weighted threshold above the bound.
- `parent_cover`: transports that child Cover through the exact table identity and the established 0RC/0RD parent-cover constructor to cover the full six-hole parent.

## Method

The counter evaluator is defined by exact recursive transition rules for carry, fourfold queue, and twofold queue operations. A structurally recursive batch evaluator operates on the finite token suffix, so its recursion does not scale with the trillion-step primitive execution count. A small action language composes primitive steps, batch evaluations, pushes, and overflow handling. The Python generator only serializes the candidate trace; Lean recomputes and checks the complete 402-action trace. No `native_decide`, external simulator, or untrusted oracle is used in the proof.

The source-closure axiom audit for the trace, child and parent Covers, and the Raw139 conditional integration reports only `propext`, `Classical.choice`, and `Quot.sound`.

## Local Raw139 consequence

The same source run accepts `BB6.Agent14F0BothNormalized.raw139_from_45`. It composes the new F0=0RC/A1=0RD parent with the independently source-accepted F0=1RE parent. Within the separate normalized p0 decomposition, these two parents remove two rows from the 47-row residual interface left after 20 source-accepted parent Covers, leaving **45 explicit residual Cover hypotheses**. The theorem still requires the 43 accepted sibling-row premises and the terminal p7 Cover.

This is a conditional local Raw139 interface, not a complete Raw139 parent Cover. It does not reduce the global Canonical37 count and does not prove an upper bound for BB(6). It is also distinct from the active Canonical64 80-row `remainingRaw139AfterFortyThree` complement.

## Reproducibility

- Source revision: `8b02a422ab1b8e7f5e8187e996d31a2ecd357cd8`
- CI: [46275758927](https://github.com/FlareZ123/bb6/actions/runs/46275758927)
- Artifact: `agent14-f0-zeroRC-certified`, ID `15315754392`
- Artifact SHA-256: `3328f81d1db7a05ef1ff48e8bec88bcb0e9cf21e8ddaef27cbbd4639729cdbb5`

The earlier run 46268860348 ended in runner shutdown during compilation. Subsequent compact-trace iterations repaired a generated-list separator and an impossible `none` branch in the parent transport; the final source-closure and axiom audit passed in run 46275758927.
