# Raw19 C1=0LA isolated child

**Status:** discovery cut generated; corrected Lean verification in Actions run `46235766142` (source ref includes the A1 child bridge).

## Exact root

The Raw19 parent is `1RB---1RC---0LC---------------------`. Its C1=0LA child is

`1RB---1RC---0LC0LA------------------`

The first unassigned query is A1 at step 4. The Lean base is `Raw19_0LaBase.lean`; it inherits the exact Raw19 root/no-halt/support facts, then defines the local A1 refinement and its support/root/no-halt lemmas.

## Discovery profile

The isolated depth-4 run used cut 3 and search limit 1000. It split A1 into 16 moves. Eleven subtrees closed by the existing side scanner/state/last-hole cut machinery; five remain:

| A1 move | Residual cylinders | Branch weighted mass |
|---|---:|---:|
| 1LA | 865 | 1,604,296,875 |
| 0LD | 1,337 | 1,003,515,625 |
| 0RD | 992 | 750,000,000 |
| 1LD | 2,617 | 1,866,015,625 |
| 1RD | 1,868 | 1,378,125,000 |

Total remaining frontier: **7,679 cylinders**, weighted mass **16,597,265,625**. The raw sum of branch masses is smaller because each fresh-state q=3 branch carries the unused-label multiplicity 3.

The profile was first produced by discovery run `46235102261`; its Lean attempt failed because the pinned source revision predated the local A1 child bridge. The corrected run `46236164274` subsequently verified the emitted cut, branch counts, and masses.

## Next proof step

Close the five residual sets with source-checked finite-stack automata / packed leaf certificates, then feed each exact residual table to `Agent46CanonicalCut.Cut.bounded`. Agent49's `Box27SliceCore` exposes generic `Good`, `Tree`, `audit`, `audit_sound`, and `split_good`; its generator is a candidate reusable leaf producer. Agent32's Raw30 packed/NGram/run-block/FastFAR pipeline is the other priority. Do not expand depth blindly.


## Lean-verified result

Corrected CI run `46236164274` passed. The root module compiled successfully together with 74 project modules; the generated theorem audit reported no `sorryAx` dependency.

The following eleven A1 subchildren have explicit `Cover (WeightedBound 1000)` theorems in `BB6.Agent1Raw19_0La`:

`child_cover00`, `child_cover06`, `child_cover18`, `child_cover01`, `child_cover07`, `child_cover13`, `child_cover19`, `child_cover02`, `child_cover08`, `child_cover14`, `child_cover20`.

The verified `parent_refinement`, `frontier_count`, and `frontier_mass` theorems establish the remaining frontier as 7,679 cylinders of weighted mass 16,597,265,625. The only open A1 transitions are 1LA, 0LD, 0RD, 1LD, and 1RD. The artifact is `15300326686` (`multiparent-raw19_0la-cut-certified`).

This is a formal refinement with eleven closed second-level children, not yet a Cover of the entire C1=0LA child. The next step is to supply checked `.bounded` certificates for the five open branch frontiers.


## Terminal-bank pilot

The first integration attempt (`46236803289`) reached the residual generator and found an automata certificate immediately, but failed while rendering it: the older `generate_slice.term` encoder did not handle the automata leaf tag. The next attempt (`46237327577`) used the Agent49 `far` leaf format and emitted the exact bounded target table `1RB1LA1RC0LD0LC0LA---1RA------------` (five holes, weighted cylinder mass 29,296,875). Its second discovery pass reduced the frontier from 7,679 to 7,678 residuals. Lean source indexing then failed because the generated module was nested under `BB6Generated/`; the module has since been moved to the flat indexed source root with an explicit import name. Corrected retry: `46237633543`.

No whole-child Cover is claimed yet, and no Canonical38 decrement is claimed.
