# Raw19 first-hole parent refinement

**Status:** depth 4 is source-checked by Lean 4.36.0-rc2 in CI. This is a conditional parent refinement, not a complete Raw19 Cover and not a Canonical38 decrement.

## Exact parent and cut

The retained partial table is

`1RB---1RC---0LC---------------------`

with A0=1RB, B0=1RC, C0=0LC and nine unassigned transitions. Its first blank-start query is C1 at step 3. The quotient cut introduces states A–D (root cut 3), so the first split has 16 canonical children and a fresh-state multiplicity of 3.

The reusable driver is `run.py raw19 OUTPUT_DIR`; its Raw19 configuration is in `parents.json`. The Lean base module `Raw19Base.lean` reuses Agent46's exact `raw19`, TNF support, no-assigned-halt, and first-hole proof facts from `Raw19_21_134.lean`. Discovery is by the existing exact side-cycle scanner; every emitted Cut node and residual count/mass equality is rechecked by Lean.

## Depth-3 baseline

- CI run: [46226550630](https://github.com/FlareZ123/bb6/actions/runs/46226550630)
- Code commit: `1136e8e0cbdf5823f38b441a36870a92cee884dd`
- Artifact: `multiparent-raw19-cut-certified`, ID `15296098353`, SHA-256 `c36057e0b03c65e5a82423f714915ce7dd4bb9668f894ba1a7b18f0891388401`

The tree has 82 split nodes, 79 translated-cycle closures, and 1,480 unresolved residual cylinders; it has no state closures, last-hole leaves, or bounded leaves. The 8 first-level Covers are exactly the already-known children 0RA, 1RA, 0RB, 1RB, 0LC, 0RC, 1LC, and 1RC. Thus 71 cycle closures occur strictly below the first-level split; no additional first-level branch is fully covered.

| Remaining first-level child | Residual cylinders after depth 3 |
|---|---:|
| C1=0LA | 96 |
| C1=1LA | 160 |
| C1=0LB | 96 |
| C1=1LB | 144 |
| C1=0LD | 256 |
| C1=0RD | 156 |
| C1=1LD | 336 |
| C1=1RD | 236 |
| **Total** | **1,480** |

The depth-3 residual completion mass is `1,435,546,875,000`, versus the initial quotient mass `16*25^8 = 2,441,406,250,000`. Exactly 58.8% remains after depth 3.

## Depth-4 extension

- CI run: [46226914137](https://github.com/FlareZ123/bb6/actions/runs/46226914137)
- Run source revision: `0dfdb8ced26507801c19ac484435662b7926a6cc`
- Artifact: `multiparent-raw19-cut-certified`, ID `15296307791`, SHA-256 `4e03b5ded89e25fbe2ccacc4e6a008230f65f6c4ed119f25e57267da0c779045` (5,894,914 bytes)

The depth-4 tree has 815 split nodes, 693 translated-cycle closures, 132 state-closed nodes, and 16,365 unresolved residual cylinders; it has no last-hole or bounded leaves. The same 8 first-level children are fully covered, so the new work is deeper inside the other 8 children. Relative to depth 3, this adds 614 cycle closures and 132 state closures.

| Remaining first-level child | Residual cylinders | Weighted residual mass |
|---|---:|---:|
| C1=0LA | 764 | 35,859,375,000 |
| C1=1LA | 1,504 | 61,875,000,000 |
| C1=0LB | 744 | 35,156,250,000 |
| C1=1LB | 1,204 | 51,328,125,000 |
| C1=0LD | 2,704 | 146,250,000,000 |
| C1=0RD | 1,932 | 106,171,875,000 |
| C1=1LD | 4,464 | 222,187,500,000 |
| C1=1RD | 3,049 | 156,826,171,875 |
| **Total** | **16,365** | **815,654,296,875** |

The weighted residual mass now equals 33.4092% of the initial `2,441,406,250,000`; the cut has removed 66.5908%. Branch masses include the fresh-state multiplicity (3 for the D-target branches). The largest remaining weighted cylinders are under C1=1LD, 1RD, 0LD, and 0RD.

Both CI runs compiled 73 project modules. The reported theorem dependencies are only `propext`, `Classical.choice`, and `Quot.sound`; the workflow rejects `sorryAx` and `native_decide`.

The depth-4 parent theorem `parent_refinement` is still conditional on Covers for all 16,365 residual cylinders (five unassigned transitions each). It does not establish `Cover _ raw19`, a universal upper bound, or any BB(6) result.

## External-cycle reuse confirmation

- CI run: [46228155583](https://github.com/FlareZ123/bb6/actions/runs/46228155583)
- Artifact: `multiparent-raw19-cut-certified`, ID `15296536923`, SHA-256 `98bdf0645890ad4dc4e8dce3a28454849c5af1cb58df7ea3997238995df9dd04`.

This run supplied the eight already-proved first-level Raw19 cycle witnesses through the new `external_cycles` configuration. The scanner skips those exact child tables; Lean still checks each emitted cycle Cut node. The resulting depth-4 frontier is exactly unchanged: 16,365 residuals and mass 815,654,296,875, with 693 cycle closures, 132 state closures, and 815 splits. This validates reuse without repeating the known first-level searches.

## Earlier hard-child discriminator

Agent9's Lean search (run `46226123795`, artifact `15295933183`) tested only the simple translated-cycle family for C1=0LA and C1=0LB with entry 0–32, period 1–16, both directions, and boundary [-16,16]. Both candidate lists were empty. This is only a bounded negative search. The generic depth-3 and depth-4 cuts proceed by exact first-hole splitting rather than repeating that cycle search; the depth-4 tree leaves 764 and 744 residuals under those two children.

## Next work

Prioritize a targeted continuation of the high-mass branches C1=1LD, 1RD, 0LD, and 0RD rather than increasing the entire parent tree uniformly. Agent9 is pursuing the disjoint Raw134 E0=0RF target; Raw21 now has its own depth-4 result in [Raw21.md](Raw21.md). Exact membership of Raw19 in the source-accepted Canonical38 roster remains unverified and is a separate gate.
