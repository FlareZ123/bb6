# F412 Raw10 open-leaf translation cycle

**Status:** formal Lean certificate and 112-table parent consumer committed; source-closure CI pending. This is an intermediate result, not yet a source-accepted Raw10 parent Cover.

## The remaining partial table

The sole leaf left by the F412 112-table split is `BB6.Agent26F412TreeReduction.fOpenLeaf`. Its 11 assigned transitions are:

| Slot | Transition |
|---|---|
| A0 | 1RB |
| A1 | 0LD |
| B0 | 1LC |
| B1 | 0RF |
| C0 | 1RF |
| C1 | 0RD |
| D0 | 0RE |
| D1 | 1LB |
| E0 | 1RC |
| E1 | unassigned |
| F0 | 1LD |
| F1 | 0RA |

A direct simulator enumerated all 25 possibilities for E1 through 100,000 steps. None read E1; all followed the same translating pattern. The formal proof does not rely on that bounded simulation.

## Exact translating period

From the blank-tape start, after 8 transitions the zipper configuration is
`(state D, head 0, left=[0,1], right=[0])`.
The next eight transitions are:

`D0 → E0 → C0 → F0 → D1 → B1 → F1 → A1 → D0`.

The head positions relative to the period start are
`0, 1, 2, 3, 2, 1, 2, 3, 2`.
Thus the machine returns to state D with the same retained right half-line, translated two cells to the right. The period remains entirely on the half-line beginning at boundary 0. In particular, E is only entered reading 0, so E1 is never queried.

The bounded diagnostic is reproducible in `f412_openleaf_cycle_check.js`: all 25 E1 completions remain unhalted for 100,000 steps, record zero E1 reads, and keep the 8-step cycle on the right half-line. This is experimental support only; the proof is the finite Lean zipper certificate below.\n\nThis is exactly the repository's generic zipper-cycle certificate:

`BB6Coverage.Agent10ZipAudit.zipCycle fOpenLeaf 8 8 true 0 = true`.

The new theorem `fOpenLeaf_never` applies `zipCycle_sound`, proving that **every** total machine compatible with the partial table is nonhalting, independent of the transition eventually assigned to E1. `fOpenLeaf_weighted` then obtains `WeightedBound B` for every natural bound B via `weighted_never`.

## Parent integration

`F412Raw10RefinedGraft.lean` now defines:

- `cutsWithF412112`: the original Agent49 cuts plus the 112 F412 tables;
- `refinedWithF412112` and `openBoxesWithF412112`: the exact remainder after those cuts and the accepted Box5/7/6 rectangles;
- `parentCoverWithF412112`: a conditional Cover of the exact Agent13 Raw10 B0=1LC parent, with only the new residual open boxes as hypotheses.

The 112th table's former open-leaf premise is discharged by the translating-cycle theorem. The 111-table theorem is retained for comparison.

## Verification and next work

The theorem and a push-triggered reusable source-closure workflow are committed. The workflow uses the accepted Raw10 Box5/6/7 precompiled closure, the pinned Box18–24 source archive, and the Agent13 BlockFAR source override. The current CI run must still establish that the complete import closure compiles, the `zipCycle` Boolean reduces to true in Lean, and the axiom audit of `parentCoverWithF412112` is clean.

After CI, record the actual `openBoxesWithF412112` cardinality and volume. The remaining open boxes still require independent weighted bounds; this result does **not** by itself close the Raw10 parent or reduce the global Canonical38 roster.
