# F344 frontier-aligned 4-cell block model (intermediate)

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

[MultiPhasePump.md](MultiPhasePump.md) gives a decisive finite certificate candidate: four accelerated exceptional returns, then a translating pump at computed blank-start step **421813365308294461**, period **22213032**, displacement **1540 cells rightward**. The same 156-bit local window recurs, and every primitive step in the period stays at or above its protected left boundary. The local pump is independently verified by `pump_verify.cpp`, so determinism proves indefinite repetition for any configuration satisfying its local predicate. The remaining obligation is to source-certify the finite trajectory from blank to this predicate; do not claim a global Canonical38 decrement yet.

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

## Proof objective and limits

The old five-snapshot and all-time G-return invariant targets are superseded by the finite four-phase certificate and local translated pump. The useful next work is to source-certify the accelerated finite path (block-step soundness, conditional P/Q/R and segment identities, exact finite G batch certificate, mode B trace, anchor and bridges) and integrate the local pump in the repository's original-machine semantics. The local pump proof is unconditional for its window predicate; the blank-to-predicate path is currently paper-level mathematics plus executable checks, not a Lean-kernel-accepted theorem. BB(6) remains open.

## Current source-certificate pipeline (2026-11-29)

- **Pump:** the original-source Lean endpoint/period check passed in run [46241841837](https://github.com/FlareZ123/bb6/actions/runs/46241841837). A second run, [46244433458](https://github.com/FlareZ123/bb6/actions/runs/46244433458), is compiling the generic `EqExec` growth-to-nonhalting theorem and the exact conditional `f344_never_of_entry` interface. The first attempt exposed a missing zipper import and misplaced print command; both were corrected before this rerun.

- **Blank anchor:** run [46244101134](https://github.com/FlareZ123/bb6/actions/runs/46244101134) completed the 251,499,091-step hierarchical replay and generated the 4096-cell Lean proof bank. Original-source compilation and axiom audit are in progress; phase-zero composition follows only if that job succeeds.

- **Bridge zero:** run [46244974858](https://github.com/FlareZ123/bb6/actions/runs/46244974858) passed the 34,674,122-step hierarchical replay against the independent block-transducer endpoint, including the complete tape word and final head/state. The source-composition generator and `entry1` workflow are now available to combine this bridge with the phase-zero artifact and the phase-one GPath.

These are distinct evidence levels: the pump and anchor/phase prefixes are intended for Lean source acceptance; bridge-zero currently has a successful independent computational cross-check but still awaits its Lean source certificate. The complete blank-to-pump `EqExec` remains open, as do the later inter-phase bridges and the final connection to the pump family.
