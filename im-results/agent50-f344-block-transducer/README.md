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

The independently computed finite census is 320 exits, 64 D1 halts, no within-block cycles, and a maximum of 31 bit transitions per block. The script asserts this census and prints the per-control halt symbols to stderr. 
The 64 halting input symbols, grouped by control state, are:

| Control | Halting block values (hex) |
|---|---|
| A0 | none |
| A1 | 1, 5, 9 |
| A2 | 7 |
| A3 | none |
| B0 | 1, 5, A, B, D |
| B1 | 5, D |
| B2 | none |
| B3 | none |
| C0 | 1, 4, 5, 6, 7 |
| C1 | 2, 3, 5, A, B, E, F |
| C2 | 1, 5, 7, 9, D, F |
| C3 | none |
| D0 | 8, 9, A, B, C, D, E, F |
| D1 | 4, 5, 6, 7, 9, C, D, E, F |
| D2 | 2, 3, 6, 7, A, B, E, F |
| D3 | 1, 3, 5, 7, 9, B, D, F |
| E0 | D |
| E1–E3 | none |
| F0–F2 | none |
| F3 | 6 |

At control D1 / offset 1, the unsafe block set is `{4,5,6,7,9,C,D,E,F}`; the safe complement is `{0,1,2,3,8,A,B}`. Consequently, each variable pair is an exact safe/unsafe toggle at this control: X={1,5} (1 safe, 5 unsafe) and Y={8,9} (8 safe, 9 unsafe). The 101 fixed skeleton symbols comprise 7×5, 58×6, 20×9 (85 unsafe) and 8×1, 8×8 (16 safe). The 50-bit vector is therefore a D1-danger mask on variable positions. A plausible invariant must track head phase/position: the canonical tape is not globally D1-safe, so merely restricting its block alphabet cannot prove avoidance.

The script has not yet been executed in this invocation's local shell or CI; the census is a finite runtime derivation, not a Lean theorem. A source-checked block-step soundness theorem is still needed before using this table in a proof.

## Connection to the 61-child FAR bank

F344 is an exact completion of canonical FAR child **id 2** in the root-sibling bank:
- raw residual index 0, parent move 0LA;
- first-hole slot A1 assigned 0RC;
- child table: `1RB0RC_0LA---_------_------_------_------`.

Thus any valid FAR certificate for child id 2 covers F344 and all its completions. The unified FAR7 run is [46210311759](https://github.com/FlareZ123/bb6/actions/runs/46210311759). This is a table-inclusion fact, not a certificate or nonhalting proof.

## Proof objective and limits

The useful next target is a Lean block zipper whose cells are Fin 16, with control (q,offset), and a theorem relating one block transition to at most 31 steps of the existing bit-level SparseZipper. Then identify and prove an inductive update on the 50 Boolean coordinates in W'_n, including exact macro duration. Only after those steps can the D1-avoidance argument yield NeverHalts for F344.

The five snapshots, near-tripling periods, fixed skeleton, and transducer census do **not** prove nonhalting or a BB(6) bound.