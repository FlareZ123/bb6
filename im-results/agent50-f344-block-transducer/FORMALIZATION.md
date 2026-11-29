# F344 finite certificate formalization

This supplements MultiPhasePump.md. The main mathematical result is a concrete finite path to a translated pump; the first exceptional G return disproves the old infinite-G premise. The new Lean development removes that premise entirely.

## Source-checked generic reductions

- FiniteCalls.lean: finite relational paths and splitting; exact P/Q/R call counts for a finite GPath, including arbitrary untouched suffixes.
- SegmentCalls.lean: alternating X/Y phases, tripling interior nines, finite segment chains and closed finite instantiations.
- FiniteCertificateCore.lean: both frontier modes A and B. The latter uses the B1 head and implicit zero at the unvisited outermost cell.
- PumpTail.lean: guarded left-stack replay implies arbitrary-tail replay, then a translated pump and all-time nonhalting under the finite-entry and guarded-replay hypotheses.

The original repository-source closure and standard-axiom audit passed for [finite controller run 46232913650](https://github.com/FlareZ123/bb6/actions/runs/46232913650) and [guarded pump run 46233199286](https://github.com/FlareZ123/bb6/actions/runs/46233199286). These prove reductions, not the concrete machine decision.

## Concrete finite paths

gen_finite_calls.py emits four Lean proof DAGs based on the independently reconstructed seeds and finite regular segment accelerator. gen_phase_prefixes.py emits four symbolic frontier-to-exception proofs, conditional on the associated successful GPaths. All four frontier-prefix proofs and all four full GPath certificates passed local Lean 4.36.0-rc2 with only propext and Quot.sound, using exact extracted semantics and literal table; the original dependency closure is being checked separately. Phase 2 was killed by the 4 GiB local memory limit while the pump generator ran concurrently, then passed in isolation in 230.77s (peak 3577656 KiB).

Generated full paths, excluding the final exceptional call:

| Phase | Successful G calls | Final proof declaration |
|---|---:|---|
| 0 | 23572119537 | Phase0.p1558 |
| 1 | 1654991711 | Phase1.p1623 |
| 2 | 910086158572 | Phase2.p2805 |
| 3 | 30698655160585 | Phase3.p2900 |

Regenerate with python3 gen_finite_calls.py OUTPUT_DIRECTORY and python3 gen_phase_prefixes.py OUTPUT_DIRECTORY/PhasePrefixes.lean. The source-check workflow agent50-f344-finite-certificates.yml completed successfully as [46233244008](https://github.com/FlareZ123/bb6/actions/runs/46233244008). It compiles one phase per job, at most two concurrent, and preserves exact generated sources and audit logs. All four phase jobs succeeded. Individual concrete GPaths and prefix theorems are original-source accepted; their endpoint composition remains to be checked.

## Remaining source obligations

1. Compose concrete GPath certificates with the phase prefix theorems. BlankPadding.lean supplies a locally checked semantic equivalence and composition law for explicit trailing zeros, so finite-word alignment differences need not be treated as machine differences.
2. Certify the direct initial anchor and three finite interphase bridges, plus the final direct entry into the pump window. The C++/Python independent replay already verifies the corresponding concrete states; this is not yet a Lean bridge.
3. Certify the concrete guarded period. PumpWitness.lean names the 153-bit explicit left stack (the other three bits of the 156-bit window are implicit zeros to the right), exact 1540-bit appended word and 22213032-step period. pump_local.cpp directly checks this isolated period with a lower-head guard and exact endpoint word. The source-level finite replay is still open. The hierarchical finite-block route below replaces the failed monolithic replay.

## Hierarchical primitive certificate (current concrete pump route)

`HierBlock.lean` proves generic single-cell soundness, half-block lifting with arbitrary left/right tails, and exact child-chain and binary-bank soundness. `hierarchical_replay.cpp` generates a finite DAG from the literal table; `gen_hier.py` emits kernel-checked proof chunks with explicit start/end words, head offsets, and costs. The default 2,048-cell pump region begins at physical h−152. The generator obtains 104,455 distinct nodes, 483,163 child references, and root cost 22,213,032; the root goes from B at offset 152 to B at 1692. Each macro may exit one cell beyond a child region, but a further call is accepted only when the parent head remains internal. An unresolved slot fails the single-cell gate. The generator is untrusted; the checker verifies every declared edge and cost.

The complete generated bank through width 2048 and root `pump_hier_summary` and `padded_period` passed local Lean 4.36.0-rc2 at 07:03 UTC against exact relevant SweepPumping/table excerpts. Root axiom profiles are `[propext, Classical.choice, Quot.sound]`. Original-source closure remains pending. `HierPumpEndpoint.lean` separately checks all four exact start/end word identities against the independent pump literal and lifts the root certificate to an arbitrary left suffix. `HierPumpGrowth.lean` transports the padded right tape to the genuine implicit-blank semantics and proves arbitrary live prefixes from any finite entry into the pump. Both compiled locally against the exact relevant semantics excerpts. `HierPumpAccepted.lean` joins them to the generated 2048-cell bank; the complete local compilation succeeded. Reproduce with `g++ -std=c++20 -O3 hierarchical_replay.cpp -o hierarchical_replay && ./hierarchical_replay dag.txt` followed by `python3 gen_hier.py dag.txt OUTPUT_DIRECTORY --chunk 64 --group 8`. Generated modules are ordered by width; import the final `HierPumpW2048` module to get the root bank. The root is tied to the literal pump word and empty-right tape by the checked endpoint and growth modules. The same mechanism accepts a supplied bounded tape input for the finite bridges.

No global cover decrement, no exact BB(6) claim, and no certified unconditional F344 NeverHalts claim are made here. The previously published paper-level finite path and independent local pump check supply the mathematical/computational candidate; the remaining work is source certification and integration.

## Blank-entry compression breakthrough (07:11 UTC)

Removing the unnecessary single-alignment restriction in the primitive frontier scan reveals 173 valid B0 frontier configurations before the 251,499,091-step anchor. Earlier long C/3 runs are the same 6-run ternary controller in shifted block coordinates. A finite-plan experiment uses 29 complete frontier macros, 19 exceptional prefixes, and 144 direct gaps: only 351,323 primitive steps remain for direct replay (0.14% of the anchor). The longest interval, 102,351,244 steps, compresses to a 3,415-call successful prefix and 1,272 direct steps. This is an exact computational plan, not yet a checked Lean entry certificate. Next emit all finite GPath proofs and compose with packed direct-gap replay modulo blank padding.

## Source-CI checkpoint (2026-11-29)

- Workflow run [46241841837](https://github.com/FlareZ123/bb6/actions/runs/46241841837), on source commit `934a37418aff23fdc62c73a0419b4d74015b2d76`, completed successfully. The original-source Lean compilation and configured axiom audits passed for the hierarchical pump endpoint, including the `padded_period` and `pump_hier_summary` interfaces. This verifies the finite 22,213,032-step pump period and its 1,540-cell translation certificate in Lean source. It does **not** establish reachability from blank.

- The general growth-to-nonhalting bridge is now exposed as `never_of_eq_growth`, and `f344_never_of_entry` has the exact conditional interface required by Agent 39's `F344Never`: an `EqExec` from blank to the pump family base implies `NeverHalts` for every compatible completion. Its source audit is queued in run [46244095053](https://github.com/FlareZ123/bb6/actions/runs/46244095053).

- A separate `entry0` workflow is queued in run [46244101134](https://github.com/FlareZ123/bb6/actions/runs/46244101134). It replays the 251,499,091-step blank anchor in a 4096-cell window, generates a hierarchical Lean bank and endpoint theorem, then composes that anchor with the phase-zero GPath to the first exceptional pre-event. The explicit four-zero sentinel in the anchor frontier matches the `Phase0Calls.finalBits` convention. This run is pending; no source-acceptance claim is made yet.

- Remaining gap: connect the phase-zero pre-event through the inter-phase bridges and later phase prefixes to the pump-family base. The local pump theorem and root-graft interface are not a complete BB(6) proof.

- Workflow run [46244974858](https://github.com/FlareZ123/bb6/actions/runs/46244974858) completed successfully. The independently generated 4096-cell input for the 34,674,122-step first inter-phase bridge passed hierarchical replay, and the DAG root matched the block-transducer endpoint exactly in start/end state, head, full tape word, and step count. This is a reproducible computational cross-check; its Lean source certificate is not yet accepted.

- Added `gen_bridge0_endpoint.py` and an `entry1` workflow to turn that DAG into a Lean `Good` certificate, align it with the phase-zero pre-event and phase-one frontier, and compose the blank-to-phase-one prefix. It depends on the pending `f344-blank-to-phase0` artifact from run [46244101134](https://github.com/FlareZ123/bb6/actions/runs/46244101134). No blank-to-phase-one source-acceptance claim is made yet.
