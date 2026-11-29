# Source-accepted Raw15/Raw26 first-level Covers

**Status:** both local cut modules source-checked successfully with Lean 4.36.0-rc2. This is an intermediate result, not a global Canonical38 refinement and not a BB(6) upper bound.

## Exact parent cuts

| Parent | Partial table | Holes | First query | Quotient root branches |
|---|---|---:|---|---:|
| Raw15 | 1RB_---_1RC_---_0LB_---_---_---_---_---_---_--- | 9 | B1 at step 3 | 16 |
| Raw26 | 1RB_---_1RC_---_0RD_---_1LA_---_---_---_---_--- | 8 | B1 at step 5 | 20 |

Both cuts split at the exact first blank-start query B1. The least fresh target label is expanded with multiplicity 6-cut, so the weighted completion mass accounts for all remaining state labels rather than treating the quotient representatives as equally weighted.

## Whole first-level child Covers

Each listed move fills B1. The corresponding theorem is an unconditional Lean proof of Cover (WeightedBound 1000) (child move).

| B1 move | Raw15 | Raw26 |
|---|:---:|:---:|
| 0RA | proved | proved |
| 1RA | proved | proved |
| 0LB | proved | proved |
| 0RB | proved | proved |
| 1RB | proved | proved |
| 0RC | proved | proved |
| 1RC | proved | proved |
| 0RD | — | proved |

Thus the pilot has closed 7 of 16 canonical first-level children for Raw15 and 8 of 20 for Raw26. The other 9 and 12 children, respectively, still have nonempty residual frontiers and are not claimed covered.

The source-checked parent modules also prove:
- the exact first-query zipQueryOK fact;
- TNF support and no-assigned-halt preservation for the parent and each child;
- a checked whole-parent Cut tree;
- exact frontier_count and multiplicity-weighted frontier_mass equalities;
- a conditional parent_refinement theorem at every target T >= 1000, assuming each residual cylinder in that exact frontier is covered.

The two successful source-check runs are:
- [Raw15 source check, run 46217838278](https://github.com/FlareZ123/bb6/actions/runs/46217838278), artifact multiparent-raw15-cut-certified (ID 15292197507).
- [Raw26 source check, run 46217847414](https://github.com/FlareZ123/bb6/actions/runs/46217847414), artifact multiparent-raw26-cut-certified (ID 15292701405).

The source-check workflow rejects sorryAx and native_decide. The generated child Cover proofs use the existing generic Agent46CanonicalCut.bound_of_residuals adapter; the only noncomputable axioms reported by the underlying generic adapter are the standard propext, Classical.choice, and Quot.sound.

## What this does not establish

The complete Raw15 or Raw26 parent is not yet covered: each retains 9 or 12 open first-level children, with further residual cylinders inside them. No global roster theorem has been changed.

A separate formal membership gate against Raw112Canonical38AfterRaw39.roster38 is present in Raw15Raw26Canonical38Membership.lean, but its first source-check attempt could not resolve the generated Raw39LAComplete import. It must be recompiled against the dependency-closed Canonical37 artifact produced by Agent10's in-progress Raw112/Raw47 workflow, rather than replaying that work. Until that gate passes, the table identities remain routing-snapshot candidates rather than newly established Lean membership theorems.

## Next mathematical work

1. Reuse the accepted Canonical37 kernel-closure artifact from Agent10 to source-check both exact Canonical38 membership theorems.
2. Inspect the per-child residual frontiers in the two certified artifacts and prioritize the remaining children with the largest weighted mass or the strongest existing NGram/FAR/one-return certificates.
3. Turn the seven/eight closed children into an explicit roster refinement only after proving the corresponding exact membership and list-partition theorems.
4. Continue the same parameterized engine on the next retained parents only after the Raw15/Raw26 residual evidence has been integrated and the most productive child-closing policy is clear.
