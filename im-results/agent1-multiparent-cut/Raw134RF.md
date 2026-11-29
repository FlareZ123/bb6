# Raw134 E0=0RF first-hole refinement

**Status:** depth 3 is source-checked by Lean 4.36.0-rc2 in CI. This is a conditional refinement of the Raw134 child E0=0RF, not a complete Cover of that child or of Raw134, and not a Canonical38 decrement.

## Exact parent and cut

The partial table is

`1RB---1RC---0RD---1RE---0RF---------`

with A0=1RB, B0=1RC, C0=0RD, D0=1RE, E0=0RF and seven unassigned transitions. This is the Raw134 residual child E0=0RF. Its first blank-start query is F0 at step 5. Since the table already names all six states A–F, the quotient cut is 6: all 24 ordinary F0 moves are enumerated and there is no fresh-state multiplicity.

The Lean base is `Raw134RfBase.lean`; the shared driver and configuration are `run.py raw134rf OUTPUT_DIR` and `parents.json`. The initial cut mass is exactly `24*25^6 = 5,859,375,000`.

## Depth-3 source-checked result

- CI run: [46228103708](https://github.com/FlareZ123/bb6/actions/runs/46228103708)
- Source commit: `144b3d28d71a19358d7092b921abb0b20becf1fb`
- Artifact: `multiparent-raw134rf-cut-certified`, ID `15296881829`, SHA-256 `efac70f11cb08cab4517eface5f679e104dab2f73c20382549c8b6c1d71db0fb` (5,155,511 bytes)

Lean compiled 81 project modules from one root. `parent_refinement`, `frontier_count`, `frontier_mass`, and all 17 generated `child_coverNN` theorems have only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or `native_decide` was reported.

The tree has 83 split nodes, 110 translated-cycle closures, and 1,800 unresolved residual cylinders. There are no state-closed, last-hole, or bounded leaves. The 17 unconditional first-level child Covers are:

`0LA, 0RA, 1RA, 0LB, 0RB, 1RB, 0LC, 0RC, 1RC, 0LD, 0RD, 1RD, 0LE, 0RE, 1RE, 0RF, 1RF`.

Only seven F0 moves remain open, and every one moves left:

| F0 child | Residual cylinders | Weighted residual mass |
|---|---:|---:|
| 0LF | 144 | 56,250,000 |
| 1LA | 288 | 112,500,000 |
| 1LB | 288 | 112,500,000 |
| 1LC | 168 | 65,625,000 |
| 1LD | 288 | 112,500,000 |
| 1LE | 168 | 65,625,000 |
| 1LF | 456 | 178,125,000 |
| **Total** | **1,800** | **703,125,000** |

Thus exactly 12% of the initial quotient mass remains and 88% is closed. The seven open-branch masses sum exactly to the parent frontier mass because cut 6 has no fresh-state multiplicity.

The parent theorem `parent_refinement` is conditional on Covers for all 1,800 residual cylinders (four unassigned transitions each). This is a substantial reduction of the E0=0RF branch, but it does not prove `Cover _ (Raw134 child E0=0RF)` or close Raw134 itself. Exact membership in the source-accepted Canonical38 roster is also a separate, unverified gate.

## Next work

The remaining first-level moves all head left. Prioritize F0=1LF (largest mass, 456 residuals) and then the other six left-moving branches. A depth-4 continuation should target this seven-branch frontier rather than restarting Raw134's already-closed right-moving children.
