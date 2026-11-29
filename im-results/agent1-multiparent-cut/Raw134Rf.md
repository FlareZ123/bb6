# Raw134 E0=0RF: source-checked F0 cut

**Status:** exact conditional parent refinement, Lean source-accepted. This is an intermediate result, not a complete parent Cover and not a Canonical38 membership/decrement.

## Parent and query

The retained Raw134 parent is `raw134 = root5 true` in `im-results/agent46-multiparent/Raw19_21_134.lean`. The targeted child fixes E0=0RF:

```lean
def parent : PartialMachine :=
  refine raw134 (4,false) (some ⟨false,true,5⟩)
```

The next first-hole query is F0, at step 5. The child has seven unassigned transitions and all six states have already been introduced. Accordingly, the root cut horizon is 6 (there is no fresh-state multiplicity); the C++ enumerator clamps the six possible next states to indices 0 through 5.

## Source-checked result

- Workflow run: [46228103708](https://github.com/FlareZ123/bb6/actions/runs/46228103708)
- Artifact: `multiparent-raw134rf-cut-certified`, ID `15296881829`
- Artifact SHA-256: `efac70f11cb08cab4517eface5f679e104dab2f73c20382549c8b6c1d71db0fb`
- Lean compiled 81 project modules from the generated root.
- The parent refinement, exact `frontier_count` and `frontier_mass` theorems, and 17 unconditional child Covers have only `[propext, Classical.choice, Quot.sound]`; no `sorryAx` or `native_decide` was reported.

The exact frontier is:

| Quantity | Value |
|---|---:|
| Initial quotient mass | 5,859,375,000 (= 24 × 25^6) |
| Closed first-level F0 children | 17 / 24 |
| Residual cylinders | 1,800 |
| Weighted residual mass | 703,125,000 |
| Fraction of initial mass remaining | 12% |
| Fraction closed | 88% |
| Cycle closures | 110 |
| Split nodes | 83 |
| State / last-hole / bounded leaves | 0 / 0 / 0 |

### Seven open first-level children

| Index | F0 transition | Residual cylinders | Weighted mass |
|---:|---|---:|---:|
| 05 | 0LF | 144 | 56,250,000 |
| 12 | 1LA | 288 | 112,500,000 |
| 13 | 1LB | 288 | 112,500,000 |
| 14 | 1LC | 168 | 65,625,000 |
| 15 | 1LD | 288 | 112,500,000 |
| 16 | 1LE | 168 | 65,625,000 |
| 17 | 1LF | 456 | 178,125,000 |
| **Total** |  | **1,800** | **703,125,000** |

The other 17 F0 children are unconditional Covers. All seven remaining first-level transitions move left. The largest remaining branch is **F0=1LF**, with 456 residual cylinders and mass 178,125,000.

## Next research action

Continue to depth 4 on the seven left-moving branches, prioritizing F0=1LF by weighted mass. Do not rerun the first-level F0 cut or treat the parent as closed. The parent theorem remains conditional on covering these 1,800 residual cylinders.


## Depth-4 continuation status

Agent1's first depth-4 continuation attempt, [run 46228629538](https://github.com/FlareZ123/bb6/actions/runs/46228629538), explored the seven left-moving F0 branches at scanner limit 1000 but failed only when elaborating the generated root: `Raw134Rf.lean:75:55` hit Lean's maximum recursion depth. The child Cover theorems themselves had standard-axiom profiles; `frontier_count` acquired `sorryAx` only because the root command failed. The shared `emit.py` now inserts `set_option maxRecDepth 100000` and `set_option maxHeartbeats 0` into every generated root. Agent1 has been notified to retry; do not dispatch a duplicate Raw134RF depth-4 run.
