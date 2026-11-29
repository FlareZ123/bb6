# Raw139 F0=0RC/A1=0RD: exact first-hole certificate

**Current status: the full blank-start path and conditional Cover are implemented, but original-source acceptance is still pending.** BB(6) remains unresolved.

The exact six-hole child is the partial table

`[7,13,11,24,14,21,3,16,12,11,9,17]`

with the remaining first-hole query at state B, reading 1 (slot B1). The candidate blank run reaches that undefined transition after exactly **1,191,389,403,577 primitive steps**. The resulting weighted Cover threshold is **1,191,389,403,583**.

## Proof architecture

- [ZeroRCRecursion.lean](ZeroRCRecursion.lean) defines the exact arbitrary-tail transition relation for the inner counter. Its `carry`, `quad`, and `two` constructors express the ordinary carry, fourfold queue, and twofold queue transformations. The proofs `dPush`, `dCarry`, `fPopRun`, `eval_sound`, and `boundary_eval` use exact primitive costs and have only `propext` and `Quot.sound` in the copied-model preflight.
- [ZeroRCBatch.lean](ZeroRCBatch.lean) packages repeated transitions as an inductive `Chain`; [ZeroRCFastBatch.lean](ZeroRCFastBatch.lean) gives a structurally recursive token evaluator `batch` and proves `batch_sound`. Recursion is on the finite token suffix, not on the potentially enormous number of primitive counter calls.
- [ZeroRCTrace.lean](ZeroRCTrace.lean) lifts the batch evaluator into an action language (`micro`, `eval`, `push`, `overflow`) and proves `evalTrace_sound`. [generate_exact.py](generate_exact.py) serializes the deterministic blank-start computation as 402 actions. The generated `ZeroRCExact.lean` checks the complete action trace by kernel reduction and transports it to `run0`; it does not use `native_decide`, an oracle, or a trusted external simulator.
- [ZeroRCParent.lean](ZeroRCParent.lean) transports the exact first-hole run through the weighted TNF embedding and proves `leaf_cover` and the enclosing `parent_cover` for every bound at least 1,191,389,403,583. The parent identity is checked against the original Raw139 child by `ctr_eq`.
- [BothF0Normalized.lean](BothF0Normalized.lean) combines this child with the independently certified F0=1RE child. It removes exactly those two tables from the 47-row interface left after 20 source-accepted Raw139 parents, leaving 45. The theorem `raw139_from_45` remains conditional on Covers for those 45 rows, the accepted-row premises, and the separate p7 Cover. It is not a closed Raw139 parent or a global Canonical decrement.

## Source acceptance and evidence boundary

The first full closure attempt, [CI 46268860348](https://github.com/FlareZ123/bb6/actions/runs/46268860348), compiled the source dependencies through `ZeroRCBatch` and began `ZeroRCExact`, but the hosted runner received a shutdown signal (exit 143) during that generated proof. This is an infrastructure interruption, not a Lean diagnostic or mathematical refutation.

The current compact action-trace implementation is being checked against the original source closure in [CI 46274804723](https://github.com/FlareZ123/bb6/actions/runs/46274804723), pinned to source revision `d1836d7772d496b5fae1d296ad96abaebaaa20d7`. Until that run produces a successful source-closure artifact and the required theorem axiom audit, the trillion-step path and Covers remain **candidate formalization**, not source-accepted results. The earlier local preflight compiled the recurrence against copied exact `move0/step0/run0/sweep` definitions; it did not establish original-source acceptance.

The separate [ZeroRCScan.lean](ZeroRCScan.lean) proves an arbitrary-length queue scan and a synthetic prepared-state route to an undefined transition. That synthetic configuration is not on the authentic blank-start orbit and is not used as the first-hole witness.

## Next mathematical step

First finish the pinned original-source gate. If accepted, the local Raw139 interface improves from 47 to 45 conditional rows. Then select the next exact residual by its original-source membership and reusable proof mechanism; do not treat the remaining 45 Covers as discharged or infer a global BB(6) upper bound.
