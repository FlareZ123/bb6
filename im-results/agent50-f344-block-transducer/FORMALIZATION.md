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

Regenerate with python3 gen_finite_calls.py OUTPUT_DIRECTORY and python3 gen_phase_prefixes.py OUTPUT_DIRECTORY/PhasePrefixes.lean. The source-check workflow agent50-f344-finite-certificates.yml is queued as [46233244008](https://github.com/FlareZ123/bb6/actions/runs/46233244008). It compiles one phase per job, at most two concurrent, and preserves exact generated sources and audit logs. Do not infer a pass from queue status.

## Remaining source obligations

1. Compose concrete GPath certificates with the phase prefix theorems. BlankPadding.lean supplies a locally checked semantic equivalence and composition law for explicit trailing zeros, so finite-word alignment differences need not be treated as machine differences.
2. Certify the direct initial anchor and three finite interphase bridges, plus the final direct entry into the pump window. The C++/Python independent replay already verifies the corresponding concrete states; this is not yet a Lean bridge.
3. Certify the concrete guarded period. PumpWitness.lean names the 153-bit explicit left stack (the other three bits of the 156-bit window are implicit zeros to the right), exact 1540-bit appended word and 22213032-step period. pump_local.cpp directly checks this isolated period with a lower-head guard and exact endpoint word. The source-level finite replay is still open. The hierarchical finite-block route below replaces the failed monolithic replay.

## Hierarchical primitive certificate (current concrete pump route)

`HierBlock.lean` proves generic single-cell soundness, half-block lifting with arbitrary left/right tails, and exact child-chain and binary-bank soundness. `hierarchical_replay.cpp` generates a finite DAG from the literal table; `gen_hier.py` emits kernel-checked proof chunks with explicit start/end words, head offsets, and costs. The default 2,048-cell pump region begins at physical h−152. The generator obtains 104,455 distinct nodes, 483,163 child references, and root cost 22,213,032; the root goes from B at offset 152 to B at 1692. Each macro may exit one cell beyond a child region, but a further call is accepted only when the parent head remains internal. An unresolved slot fails the single-cell gate. The generator is untrusted; the checker verifies every declared edge and cost.

The generic soundness theorems and concrete levels through width 16 passed local Lean 4.36.0-rc2 against exact SweepPumping/table excerpts, with standard axioms only. The full bank and the original-source closure remain to be accepted. `HierPumpEndpoint.lean` separately checks all four exact start/end word identities against the independent pump literal and lifts the root certificate to an arbitrary left suffix. `HierPumpGrowth.lean` transports the padded right tape to the genuine implicit-blank semantics and proves arbitrary live prefixes from any finite entry into the pump. Both compiled locally against the exact relevant semantics excerpts. `HierPumpAccepted.lean` joins them to the generated 2048-cell bank; the full compilation remains pending. Reproduce with `g++ -std=c++20 -O3 hierarchical_replay.cpp -o hierarchical_replay && ./hierarchical_replay dag.txt` followed by `python3 gen_hier.py dag.txt OUTPUT_DIRECTORY --chunk 64 --group 8`. Generated modules are ordered by width; import the final `HierPumpW2048` module to get the root bank. The root must still be tied to the literal pump word and the empty-right tape via the existing padding relation. The same mechanism accepts a supplied bounded tape input for the finite bridges.

No global cover decrement, no exact BB(6) claim, and no certified unconditional F344 NeverHalts claim are made here. The previously published paper-level finite path and independent local pump check supply the mathematical/computational candidate; the remaining work is source certification and integration.
