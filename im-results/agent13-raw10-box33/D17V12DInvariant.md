# D17/E0=12: Machine D resolved by a six-phase block-language invariant

**Status:** exact nonhalting for the literal machine, locally checked with Lean 4.36.0-rc2 in the original repository's `BB6Coverage` semantics. This is a leaf result; the entire D17/E0=12 cylinder still requires the direct coverage-tree replay.

## Exact table

```
[8,24,11,8,1,13,17,18,12,5,2,0]
1RB1RF_1LC1RB_0LA0LD_0LE0RE_1RC0LB_0RA---
```

The right stream contains the scanned cell and both streams are nearest-first. Let `a=001, b=0001, c=00011, d=000111, e=0001111`. At state A with an all-zero left stream, use the following phase prefixes, followed by a nonempty arbitrary list T of c/e blocks, then an all-zero suffix.

| Phase | Current | Next |
|---|---|---|
| 0 | ad T | abac e T |
| 1 | abac T | abcb ce T |
| 2 | abcb T | abaaac ecec T |
| 3 | abaaac T | abab ccccccccce T |
| 4 | abab T | abd cc T |
| 5 | abd T | ad ccce T |

Each row is a theorem for **every** nonempty finite list T, with an explicitly witnessed positive successful run length. The blank machine enters phase 1 with T=ccc after 368 ordinary moves. One complete six-phase round prepends 23 bulk blocks (17 c and 6 e), retaining all old blocks. This proves all-time nonhalting via strong induction on primitive time, rather than finite extrapolation.

## Unbounded sweep

Represent c by false and e by true, with the following words:
| block | scanBlock | xBlock | pBlock | forward cost | blank-back cost | back cost |
|---|---|---|---|---:|---:|---:|
| c | 011 | 01001 | 1010001 | 13 | 7 | 15 |
| e | 01111 | 0100111 | 101000111 | 15 | 33 | 41 |

The forward step moves through scanBlock plus two zeros, prepending xBlock to the left stream. The backward step restores the next whole bulk block, replacing the current xBlock by pBlock on the right. The base case uses the all-zero right stream. These equations hold with arbitrary surrounding streams, not only simulated words.

For a nonempty list b::xs, the theorem `roundtrip` returns from the scan representation to `pBlock b ++ bulk xs`, with the **same arbitrary left stream**. The exact cost satisfies
```
roundCost b [] = forwardCost b + blankBackCost b
roundCost b (d::ds) = forwardCost b + roundCost d ds + backCost b
```
The finite cores in the phase table are checked by definitional equality, and the sweep theorem supplies arbitrary-length traversal. No bound on T is assumed. `phase_progress`, `good_never` and `neverBlank_D` complete the language argument.

## Reproduction and integration

```sh
cd im-results/agent13-raw10-box33
python3 unpack_d_macro.py
export LEAN_PATH=.:../agent8-coverage-contract
lean -o Box33D17V12DMacro.olean Box33D17V12DMacro.lean
# Compile the repository's Frontier.lean before using it as an import.
lean Box33D17V12DSource.lean
```

The source archive reconstructs SHA256 `a63e414d362c5333ff75c977eb23405022bd4e446d56bf54dd0b00ce9b03e3b4`. The exact original Frontier source blob is `115438c4f244b5416a91be4dd7a3f12103d5448d`; it was compiled locally before checking the bridge. The local checks of `MacroD.neverBlank_D`, `BB6.Agent13.Box33D17V12D.source_never` and `compatible_never` reported only [propext, Classical.choice, Quot.sound]. There is no sorryAx or native_decide.

Machine I's previous language proof and its exact source bridge were also compiled successfully against the same Frontier source, with the same axiom profile. The replay generator now registers both exact tables and restores their hash-pinned sources before generating the parent certificate. The previous finite discovery bank can therefore consume these two previously outstanding exact tables without another holdout search. No source-accepted parent bound or change to Canonical38 is claimed yet.
