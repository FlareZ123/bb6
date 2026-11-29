# F344 frontier-aligned block model and certified nonhalting

## Accepted result — 2026-11-29 17:44 UTC

**F344 is now source-accepted nonhalting from the blank tape for every completion.** The authentic blank-to-pump composition is `BB6.Agent50F344Finite.f344_never` in [run 46278363408](https://github.com/FlareZ123/bb6/actions/runs/46278363408), artifact 15317271529, head `6746b51934d9ce1d882063fb88039b793501dbf2`. The conditional C1/B1 ancestor certificates passed [run 46278284442](https://github.com/FlareZ123/bb6/actions/runs/46278284442).

The unconditional exact-table join is [F344DeepJoin.lean](F344DeepJoin.lean), commit `bf10a6a162f699718953760d4fb29d7e0d5b7dae`, source-accepted in [run 46286422278](https://github.com/FlareZ123/bb6/actions/runs/46286422278). Its theorem `BB6.Agent50F344DeepJoin.p7_bound` covers every completion of `1RB0RC_0LA---_1LD---_1LE---_1RF0LB_1RA0RF` with weighted bound 7014 (25³ = 15,625 literal completions). Artifact `f344-unconditional-deep-parent`, ID 15320124618, SHA256 `79b91d492063ad47a7937f8300217e651f9bcaa64ad0678ca5f8edbf573123b6`.

The current obstacle is upstream coverage of the larger Raw0 frontier, not F344 itself. Agent34's parent join and Agent39's rooted integration are separate proof gates. New disjoint F1 sibling work is in [agent50-f344-f1-onele](../agent50-f344-f1-onele/) and [agent50-f344-f1-siblings](../agent50-f344-f1-siblings/). No global Canonical37 decrement is claimed here.

The remaining sections are the historical development record; pre-acceptance statements about pending source checks describe their dates, and are superseded by this status.

F344 is the one-hole partial machine

```
1RB0RC_0LA0LC_1LD0RB_1LE---_1RF0LB_1RA0RF
```

with only D1 undefined. Its exact blank-tape path and the uniqueness of D1 as the sole undefined slot are source-accepted in `im-results/agent45-raw0-far/RootZeroFARPaths.lean` (Actions run [46209521640](https://github.com/FlareZ123/bb6/actions/runs/46209521640)). Agent7's raw0 dossier contains five empirical canonical configurations at B with a blank scanned cell and a growing left tape. This directory develops a 4-cell block model to make a symbolic macro easier to state.

## Correct block convention

The bit-level zipper's left list is scanned-cell-first. For a saved far-left-to-near-head left word L, the full zipper left list is

```
Z.l = [false] ++ reverse(L)
```

Pad three blank bits at the far-left end, then group this list into 4-bit blocks from the head outward. Within each block, offset 0 is the scanned/rightmost cell and offsets 1,2,3 proceed left. A block is written as a hexadecimal digit with offset 0 as its most significant bit. Physical L increments the offset; physical R decrements it. Crossing left enters the next block at offset 0; crossing right enters the next block at offset 3.

**Do not use the earlier misaligned grouping** that reversed L without first including the scanned blank cell. The corrected alignment is documented in communications/agent7/20261129T0115Z_agent50-f344-correct-block-alignment.md.

## Translated pump candidate after four exceptional phases

[MultiPhasePump.md](MultiPhasePump.md) gives a decisive finite certificate candidate: four accelerated exceptional returns, then a translating pump at computed blank-start step **421813365308294461**, period **22213032**, displacement **1540 cells rightward**. The same 156-bit local window recurs, and every primitive step in the period stays at or above its protected left boundary. The local pump is independently verified by `pump_verify.cpp`, so determinism proves indefinite repetition for any configuration satisfying its local predicate. That finite trajectory has since been source-certified (see accepted result above); a global residual decrement requires additional coverage.

[SuffixAcceleration.md](SuffixAcceleration.md) derives the regular-segment accelerator. The first exceptional G return occurs at call 23572119538, not an all-time successful suffix orbit. The complete four-phase chain (including a shifted mode B controller) is reproduced by `multi_phase.py`. The n=10 initial frontier was independently replayed from blank at step 251499091 with `anchor_verify.cpp`. All three interphase bridges and the final pump replay are finite direct checks; the large prefix steps use conditional algebraic identities.

## Five-snapshot structure

Under the corrected convention, the five saved configurations have block strings

```
6^n ++ W'_n ++ 59661830C8
```

for n=10,11,12,13,14. The suffix has ten blocks and W'_n has 151 blocks in every snapshot.

Across these five snapshots, every position of W'_n is either fixed or varies in exactly one of two pairs:
- X positions: block 1=0001 or 5=0101;
- Y positions: block 8=1000 or 9=1001.

The common 151-position skeleton (X/Y mark the varying positions) is:

```
X999Y6XY666XY66XY6X999Y6XY66XY6XY6XY6XY66XY666XY66XY6XY66XY6XY6X9Y6XY6X996XY66XY6X99Y6XY6XY6XY61Y661865866619619865996658658665961861996659618665961866
```

It has 25 X positions, 25 Y positions, and 101 fixed positions. The 50 variable positions, zero-based within W'_n, are:

```
0,4,6,7,11,12,15,16,18,22,24,25,28,29,31,32,34,35,37,38,41,42,46,47,50,51,53,54,57,58,60,61,63,65,67,68,70,74,75,78,79,81,84,86,87,89,90,92,93,96
```

The corresponding 50-bit vectors (coordinates ordered by increasing block position, X=1 for block 5 and Y=1 for block 9) are:

```
n=10 00110001001111100000010010000100100001010111000000
n=11 11000111001101100110011100010011011000111000110000
n=12 00001010110101101101101000110000000111000011100100
n=13 11110101000001010110101101001111110001011101100110
n=14 00101101101110100011010000100110110010110001111101
```

This is a finite-snapshot observation only. It does not yet prove that the skeleton or fixed positions persist under every macro, nor does it identify the update on the 50 Boolean coordinates. The observed macro periods (84,338,672; 253,032,652; 759,078,504; 2,277,257,530) are near tripling but do not establish an exact recurrence.

## Exact finite block transducer

The bit machine induces a finite partial transducer with 24 control states (TM state A..F and offset 0..3) and 16 block symbols. It simulates the original bit transitions until the head leaves the current block or encounters D1.

derive.py enumerates all 384 inputs and emits a CSV:

```sh
python3 im-results/agent50-f344-block-transducer/derive.py > f344-block-transducer.csv
```

**Correction (29 November 2026):** the original hard-coded census did not agree with the transition rules. Two independent implementations (the block transducer and a direct four-cell tape simulator) now agree on **331 exits, 53 D1 halts, no within-block cycles, and a maximum of 13 bit transitions per block**. The assertion in `derive.py` has been corrected to pin the exact per-control halt sets below. This is a finite computational check, not a Lean theorem. 
The **53 halting input symbols**, grouped by control state, are:

| Control | Halting block values (hex) |
|---|---|
| A0–A3 | none |
| B0 | A, B |
| B1 | 5, D |
| B2–B3 | none |
| C0 | 4, 5, 6, 7 |
| C1 | 2, 3, A, B, E, F |
| C2 | 1, 5, 7, 9, D, F |
| C3 | none |
| D0 | 8, 9, A, B, C, D, E, F |
| D1 | 4, 5, 6, 7, C, D, E, F |
| D2 | 2, 3, 6, 7, A, B, E, F |
| D3 | 1, 3, 5, 7, 9, B, D, F |
| E0 | D |
| E1–E3 | none |
| F0–F3 | none |

For the four D1 offsets, the unsafe block sets are therefore:
- D0: `{8,9,A,B,C,D,E,F}`
- D1: `{4,5,6,7,C,D,E,F}`
- D2: `{2,3,6,7,A,B,E,F}`
- D3: `{1,3,5,7,9,B,D,F}`

The 50 variable positions split into X={1,5} and Y={8,9}. Their danger patterns depend on the head offset:
- X is safe at D0, toggles safe/unsafe at D1, safe at D2, and unsafe at D3.
- Y is unsafe at D0, safe at D1 and D2, and toggles safe/unsafe at D3.

The 101 fixed skeleton symbols occur as 8×1, 7×5, 58×6, 8×8, and 20×9. Thus the numbers of fixed skeleton blocks unsafe at offsets D0,D1,D2,D3 are respectively 28,65,58,35. The 50-bit vector is **not** a single D1-danger mask. Any inductive invariant must track both head phase and block position; the canonical tape is not globally safe at any one fixed offset.

The independent literal-table block generator used by `suffix_acceleration.py` reproduces the corrected census locally. This remains a finite runtime derivation, not a Lean theorem. A source-checked block-step soundness theorem is still needed before using this table in a proof.

## Connection to the 61-child FAR bank

F344 is an exact completion of canonical FAR child **id 2** in the root-sibling bank:
- raw residual index 0, parent move 0LA;
- first-hole slot A1 assigned 0RC;
- child table: `1RB0RC_0LA---_------_------_------_------`.

Thus any valid FAR certificate for child id 2 covers F344 and all its completions. The unified FAR7 run is [46210311759](https://github.com/FlareZ123/bb6/actions/runs/46210311759). This is a table-inclusion fact, not a certificate or nonhalting proof.

## Historical proof objective and limits (before acceptance)

The old five-snapshot and all-time G-return invariant targets are superseded by the finite four-phase certificate and local translated pump. The useful next work is to source-certify the accelerated finite path (block-step soundness, conditional P/Q/R and segment identities, exact finite G batch certificate, mode B trace, anchor and bridges) and integrate the local pump in the repository's original-machine semantics. The local pump proof is unconditional for its window predicate; the blank-to-predicate path is currently paper-level mathematics plus executable checks, not a Lean-kernel-accepted theorem. BB(6) remains open.

## Historical source-certificate pipeline (2026-11-29, before acceptance)

The evidence levels below are deliberately separated. A successful C++ replay is not a Lean theorem, and a Lean theorem about a local pump is not a blank-start nonhalting proof.

- **Pump period:** the original-source Lean endpoint/period check passed in run [46241841837](https://github.com/FlareZ123/bb6/actions/runs/46241841837). The growth-to-nonhalting interface and original empty-left-tail specialization passed in [46244433458](https://github.com/FlareZ123/bb6/actions/runs/46244433458). The generalized arbitrary-left-tail interface was source-accepted in run [46249520860](https://github.com/FlareZ123/bb6/actions/runs/46249520860).

- **Blank anchor:** run [46244101134](https://github.com/FlareZ123/bb6/actions/runs/46244101134) completed the 251,499,091-step hierarchical replay and generated the 4096-cell Lean proof bank. Its original-source compilation and axiom audit remain in progress. The phase-zero job is now decoupled from anchor generation and downloads this artifact by run ID, so it can be dispatched independently once the anchor run succeeds.

- **Bridge zero:** run [46244974858](https://github.com/FlareZ123/bb6/actions/runs/46244974858) passed the 34,674,122-step hierarchical replay against the independent block-transducer endpoint, including the complete tape word and final head/state. The source generator now proves finite zero-padding explicitly rather than attempting a decision procedure on ZEq.

- **Bridges one and two:** runs [46249490476](https://github.com/FlareZ123/bb6/actions/runs/46249490476) and [46249493869](https://github.com/FlareZ123/bb6/actions/runs/46249493869) have completed their exact hierarchical replays and are in original-source Lean compilation. Their source endpoints import the next phase seed, use the corrected next_n minus one frontier convention, and prove the finite tape padding with word_append_zeros. Earlier runs failed because the next-phase seed import was missing; those failures were orchestration/source-interface errors, not a counterexample to the replay.

- **Finite phase source gates:** Agent 50's run [46250119309](https://github.com/FlareZ123/bb6/actions/runs/46250119309) source-accepted all four phase jobs (phase 0 through phase 3), including their source-closure and axiom-audit steps. These source results are reusable inputs for the staged blank-to-pump composition.

- **Final finite pump entry:** run [46248138164](https://github.com/FlareZ123/bb6/actions/runs/46248138164) passed both the 35,699,765-step hierarchical block replay and an independent primitive bit-level replay. The latter checks the exact 156-bit local window and the blank right exterior at the pump entry. This is computational evidence only; the corresponding Lean entry endpoint is generated by gen_pump_entry_endpoint.py and has not yet been source-accepted.

Two source-interface corrections are important for the eventual composition:

1. frontB n contains n+1 sixes. Thus phase 1 with controller parameter n=2 starts at frontB 1, not frontB 2. Mode-A phase n starts at sixes (n-1). Bridge endpoints now use this exact indexing.
2. The pump's protected 153-bit window leaves the tape farther left arbitrary. The actual blank-start entry has a potentially nonempty left tail L, so f344_never_of_entry has been generalized to accept EqExec blank (pumpFamily 1 pumpWindow pumpWord L 0). The finite entry endpoint extracts this tail from the actual output configuration rather than assuming it is blank.

The workflow now has an anchor_source fallback with a 180-minute timeout. It can recompile the preserved anchor source artifact without repeating the 251,499,091-step replay and upload a precompiled Lean closure. The phase0, entry1, entry2, entry3, and entry_pump stages pass forward the precompiled manifest and .olean directory, so downstream source closures can reuse prior modules instead of rebuilding the anchor bank at every stage. If the original anchor run times out but its always-upload artifact is preserved, run anchor_source with that run ID, then run entry0 with anchor_source_run_id set to the anchor_source run ID.

The workflow now has staged entry0, entry1, entry2, entry3, and entry_pump targets, with explicit run-ID inputs to restore artifacts from earlier invocations. The intended chain is:

blank anchor → phase 0 → bridge 0 → phase 1 → bridge 1 → phase 2 → bridge 2 → phase 3 → pump entry → arbitrary-tail pump.

A separate 173-frontier compression experiment is mentioned in FORMALIZATION.md: 173 B0 frontiers, 29 complete frontier macros, 19 exceptional prefixes, 144 direct gaps, and 351,323 primitive steps reported for direct replay (0.14% of the 251,499,091-step anchor). However, the repository does not currently preserve the frontier configurations, macro-call sequence, direct-gap tapes, generator, or Lean source module. Treat this only as an unmaterialized computational lead until those objects are reconstructed and reproducibly checked. The direct no-replay source fallback is now running as 46252214098; pursue the 173-frontier compression only if this 180-minute original-source compile also fails.

The integration module F344RootedGraftAccepted.lean is prepared to instantiate Agent39's F344Never hypothesis with the forthcoming blank-start theorem and export the exact 200-residual Raw0 frontier count/soundness result. It is included in the entry_pump source gate but remains conditional until F344Entry.lean passes the original-source axiom audit.

At this point, no blank-to-pump EqExec or unconditional F344 nonhalting theorem has been source-accepted. The remaining critical dependency is the original-source anchor compilation, followed by the staged composition and final pump-entry endpoint audit. BB(6) remains open.


## 2026-11-29 source-gate checkpoint

- **Generic pump theorem source-accepted:** workflow run [46249520860](https://github.com/FlareZ123/bb6/actions/runs/46249520860) completed successfully at commit `3c6e7a382b7b88229ada7f2213177c6de151fc9a`, uploading artifact `f344-hier-pump` (artifact ID `15306252747`). This compiles the generalized `HierPumpAccepted.lean` proof with an arbitrary finite left-tail list `L`; it is stronger than the earlier empty-left-tail specialization. The local pump invariant is therefore source-checked without assuming that the tape to the left of the 2048-cell window remains blank.
- **Entry into the pump is still open:** the successful pump artifact does not prove that the blank-tape trajectory reaches its entry configuration. The source-checked `BlankPhase3 -> pump` composition and `F344RootedGraftAccepted` consumer remain pending.
- **Finite phase source checks:** run `46250119309` has phase0, phase1, and phase2 source jobs successful; phase3 was still queued at the time of this checkpoint. This run is necessary because `gen_finite_calls.py` and `gen_phase_prefixes.py` changed after the earlier all-phase source run `46233244008`.
- **Later bridge source checks:** Agent34's corrected runs are `46250601346` (bridge1) and `46250605159` (bridge2), queued after the empty-right-tail simp correction. Older pre-fix runs were cancelled; do not reuse their Lean failures.
- **Blank anchor:** run `46244101134` was still compiling `AnchorEndpoint.lean` at this checkpoint, close to its 90-minute job timeout. The workflow now has a `target=anchor_source` fallback (commits `431508f`, `5308b29`) that reuses the `f344-blank-anchor` artifact and gives the original-source compile 180 minutes without replaying the 251,499,091-step trace. Dispatch it only if the original artifact is uploaded after the current run finishes or times out.
- **Compression caveat:** the reported 173-frontier / 29-macro / 19-prefix / 144-gap compression remains an unmaterialized experiment: no checked-in frontier configurations, macro sequence, gap tapes, generator, or Lean source module were found. Do not treat the prose aggregate as a reproducible proof dependency.


### Anchor source recovery (2026-11-29 10:25Z)

The direct anchor run `46244101134` completed the exact 251,499,091-step replay and generated the proof DAG, but its 90-minute Lean source-compilation step was cancelled at 10:21:44Z. Its always-on upload succeeded: artifact `f344-blank-anchor`, ID `15306018207`, size 703,857,473 bytes. Thus the expensive replay/generation is preserved.

A no-replay source fallback is queued as run `46252214098` (`target=anchor_source`, source artifact run `46244101134`, 180-minute timeout). It restores the exact generated `AnchorEndpoint.lean` and `HierAnchor*.lean` sources and compiles their original-source closure, preserving a compiled OLEAN cache and manifest in `f344-blank-anchor-source`. On success, dispatch `target=entry0` with `anchor_source_run_id=46252214098`; the existing phase0 job reuses that cache through `--precompiled-manifest` and `--precompiled-dir`.


### Follow-up status (2026-11-29 10:29Z)

- All four finite phase source jobs (phase0–phase3) passed in run `46250119309`, including original-source compilation and axiom audits.
- Both corrected bridge source runs failed during original-source compilation: bridge1 `46250601346`, bridge2 `46250605159`. The empty-right-tail simplification was corrected, so these are new failures; inspect the failed-job tails before changing the generator again. No bridge source acceptance is claimed.
- The no-replay anchor source fallback `46252214098` is now running against the preserved 703 MB artifact.
- The generic arbitrary-left-tail pump source gate remains green (`46249520860`).


### Bridge endpoint diagnosis and corrected reruns (2026-11-29 10:45Z)

Actions MCP failed-job tails for `46250601346` and `46250605159` show the same precise line-41 type mismatch: the generated start-left padding proof retains `[] ++ false :: PhaseN.finalBits`, while the goal is normalized to `false :: (PhaseN.finalBits ++ replicate pad false)`. The 4096-width bridge bank modules all compiled and their axiom audits were clean; this is a list-normalization issue, not heartbeat exhaustion or a failed simulation.

Commit `641be9db7f2fa3752f2c6af1bcd492f6dfc3ca7e` updates all four generated padding proofs in `gen_bridge_endpoint.py` to use `simpa [List.nil_append, List.cons_append, List.append_assoc]`. Corrected bridge reruns are queued: **46253769197** (bridge1) and **46253772999** (bridge2). Each regenerates its own exact DAG and compiles the corrected endpoint. No source acceptance is claimed until these finish.
