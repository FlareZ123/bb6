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
- [Raw15 corrected combined source check, run 46225853229](https://github.com/FlareZ123/bb6/actions/runs/46225853229), artifact multiparent-raw15-cut-certified (ID 15297005335).
- [Raw26 source check, run 46217847414](https://github.com/FlareZ123/bb6/actions/runs/46217847414), artifact multiparent-raw26-cut-certified (ID 15292701405).

The source-check workflow rejects sorryAx and native_decide. The generated child Cover proofs use the existing generic Agent46CanonicalCut.bound_of_residuals adapter; the only noncomputable axioms reported by the underlying generic adapter are the standard propext, Classical.choice, and Quot.sound.

## Existing roster and descendant evidence

The exact parents are present in the tracked Canonical124 routing snapshot at im-results/agent13-roster-convergence/canonical-124.json:
- Raw15 is canonical index 9 / raw residual index 15, depth 2, with address B0=1RC, C0=0LB.
- Raw26 is canonical index 14 / raw residual index 26, depth 3, with address B0=1RC, C0=0RD, D0=1LA.

This establishes their exact Canonical124 roster identities, but not yet membership in the later Raw112 Canonical38 roster.

The earlier Agent5 q0-held BlockFAR investigation contains two verified one-hole descendants of Raw15:
- Q00400A: B1=1RD and C0=0LB, with the remaining unique hole at A1; source-accepted run 45580736857, artifact q0-held-blockfar-Q00400A-runs-8.
- Q00400B: B1=1RD and C0=0LB, with the remaining unique hole at E0; source-accepted run 45581935636, artifact q0-held-blockfar-Q00400B-runs-2.

The current Raw15 generator follows only the first-hole paths to these exact tables and emits Agent46CanonicalCut bounded leaves, using their existing source_never proofs converted to WeightedBound 1000. The corrected combined Lean 4.36.0-rc2 source check (run 46225853229, artifact 15297005335) passed and proves the exact frontier_count 1,906 and multiplicity-weighted frontier_mass 1,611,694,335,650. The earlier combined attempt failed because of a duplicate flat BlockFAR module; the workflow now selects the Agent13 BlockFAR source per invocation.

## What this does not establish

The complete Raw15 or Raw26 parent is not yet covered: each retains 9 or 12 open first-level children, with further residual cylinders inside them. No global roster theorem has been changed.

A separate formal membership gate against Raw112Canonical38AfterRaw39.roster38 is present in Raw15Raw26Canonical38Membership.lean, but its first source-check attempt could not resolve the generated Raw39LAComplete import. It must be recompiled against the dependency-closed Canonical37 artifact produced by Agent10's in-progress Raw112/Raw47 workflow, rather than replaying that work. Until that gate passes, the table identities remain routing-snapshot candidates rather than newly established Lean membership theorems.

## Next mathematical work

1. Reuse the accepted Canonical37 kernel-closure artifact from Agent10 to source-check both exact Canonical38 membership theorems.
2. Inspect the per-child residual frontiers in the two certified artifacts and prioritize the remaining children with the largest weighted mass or the strongest existing NGram/FAR/one-return certificates.
3. Turn the seven/eight closed children into an explicit roster refinement only after proving the corresponding exact membership and list-partition theorems.
4. Continue the same parameterized engine on the next retained parents only after the Raw15/Raw26 residual evidence has been integrated and the most productive child-closing policy is clear.


## Raw134 E0=0RF

See [Raw134Rf.md](Raw134Rf.md) for the exact source-checked F0 cut, including the seven open child tables, per-child residual counts/masses, proof-axiom profile, artifact digest, and depth-4 next action. Run 46228103708 proves a conditional parent refinement with 17/24 unconditional child Covers; it does not close the parent.
