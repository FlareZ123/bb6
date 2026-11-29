# Raw139 F0=0RC/A1=0RD: source-accepted six-hole parent Cover

<badge color="success">Original-source Lean 4.36.0-rc2 accepted</badge>

**BB(6) remains unknown.** This work closes one six-hole Raw139 parent, using an exact one-hole child certificate, and sharpens a separate local Raw139 conditional interface from 47 to 45 residual Covers.

## Exact one-hole child and parent Cover

The exact child partial table is

`[7,13,11,24,14,21,3,16,12,11,9,17]`.

It has one undefined transition: state B reading 1 (slot B1). From the blank tape, the authentic machine reaches that slot after exactly **1,191,389,403,577 primitive steps**. The weighted first-hole threshold is **1,191,389,403,583** (the exact run length plus the six-step weighted margin).

[ZeroRCParent.lean](ZeroRCParent.lean) proves the one-hole child theorem `leaf_cover` for every bound above that threshold, then transports it through the original Raw139 identity `ctr_eq` and Agent48's `cover_zeroRC_of_RD` constructor to prove the complete six-hole parent theorem `parent_cover`.

## Reusable proof architecture

- [ZeroRCRecursion.lean](ZeroRCRecursion.lean) defines the exact arbitrary-tail transition relation for the inner counter. Its `carry`, `quad`, and `two` constructors express ordinary carry, fourfold queue and twofold queue transformations. The recurrence proofs use exact primitive costs.
- [ZeroRCBatch.lean](ZeroRCBatch.lean) packages repeated transitions as an inductive `Chain`; [ZeroRCFastBatch.lean](ZeroRCFastBatch.lean) gives a structurally recursive token evaluator `batch` and proves `batch_sound`. Recursion is on the finite token suffix, not on the potentially enormous primitive-step count.
- [ZeroRCTrace.lean](ZeroRCTrace.lean) lifts the evaluator into an action language (`micro`, `eval`, `push`, `overflow`) and proves `evalTrace_sound`.
- [generate_exact.py](generate_exact.py) serializes the deterministic blank-start computation as 402 actions. The generated `ZeroRCExact.lean` checks the complete trace by kernel reduction and transports it to `run0`. It uses neither `native_decide`, an oracle, nor a trusted external simulator.

The exact trace, endpoint, final-slot, child Cover, parent Cover, and conditional integration theorems were audited with only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Raw139 integration boundary

[BothF0Normalized.lean](BothF0Normalized.lean) combines this F0=0RC/A1=0RD parent with the independently certified F0=1RE parent. It removes exactly those two tables from the 47-row interface left after 20 source-accepted Raw139 parents, leaving 45. The source-accepted theorem `raw139_from_45` remains conditional on Covers for those 45 rows, the accepted sibling-row premises, and the separate p7 Cover.

This is a local normalized Raw139 conditional interface. It is **not** a completed global Raw139 Cover, a Canonical37 decrement, or an exact BB(6) result. Do not conflate this historical 67→47→45 local list with the separate active Canonical64 80-row `remainingRaw139AfterFortyThree` interface.

## Original-source acceptance

- **Run:** [46275758927](https://github.com/FlareZ123/bb6/actions/runs/46275758927)
- **Source revision:** `8b02a422ab1b8e7f5e8187e996d31a2ecd357cd8`
- **Artifact:** `agent14-f0-zeroRC-certified`, ID `15315754392`
- **Artifact SHA-256:** `3328f81d1db7a05ef1ff48e8bec88bcb0e9cf21e8ddaef27cbbd4639729cdbb5`

The first closure attempt (46268860348) was terminated by runner shutdown during generated-proof compilation. The compact action-trace replacement then exposed and fixed a missing list separator, followed by a small impossible-`none` branch in the parent transport. The final pinned source closure and axiom audit passed in run 46275758927.

The separate [ZeroRCScan.lean](ZeroRCScan.lean) synthetic prepared-state route is not on the authentic blank-start orbit and is not used as the first-hole witness.

## Next mathematical step

The local p0 interface still has 45 explicit residual Covers. Select the next target by exact original-source membership and available proof evidence; preserve all unresolved rows and do not infer a global upper bound from this local parent result.
