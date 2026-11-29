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

This profile came from Actions run `46235102261`, which reached the Lean compile but failed because the pinned source revision predated the local A1 child bridge. Thus the branch counts/masses are discovery output only until the corrected run `46235766142` verifies the emitted cut.

## Next proof step

Close the five residual sets with source-checked finite-stack automata / packed leaf certificates, then feed each exact residual table to `Agent46CanonicalCut.Cut.bounded`. Agent49's `Box27SliceCore` exposes generic `Good`, `Tree`, `audit`, `audit_sound`, and `split_good`; its generator is a candidate reusable leaf producer. Agent32's Raw30 packed/NGram/run-block/FastFAR pipeline is the other priority. Do not expand depth blindly.

No whole-child Cover is claimed yet, and no Canonical38 decrement is claimed.
