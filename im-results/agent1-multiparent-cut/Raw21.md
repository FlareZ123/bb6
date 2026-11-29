# Raw21 first-hole parent refinement

**Status:** depth 4 is source-checked by Lean 4.36.0-rc2 in CI. This is a conditional parent refinement, not a complete Raw21 Cover and not a Canonical38 decrement.

## Exact parent and cut

The retained partial table is

`1RB---1RC---1LC---------------------`

with A0=1RB, B0=1RC, C0=1LC and nine unassigned transitions. Its first blank-start query is C1 at step 3. The quotient cut introduces states A–D (root cut 3), so the first split has 16 canonical children and a fresh-state multiplicity of 3.

The reusable driver is `run.py raw21 OUTPUT_DIR`; its configuration is in `parents.json`. The Lean base module `Raw21Base.lean` reuses Agent46's exact `raw21`, TNF support, no-assigned-halt, and first-hole proof facts from `Raw19_21_134.lean`. Discovery is by the existing exact side-cycle scanner; every emitted Cut node and residual count/mass equality is rechecked by Lean.

## Depth-4 source-checked result

- CI run: [46227640825](https://github.com/FlareZ123/bb6/actions/runs/46227640825)
- Source commit: `e74b789bd31907c4a7a708e6407ddea5dc61b605`
- Artifact: `multiparent-raw21-cut-certified`, ID `15296269429`, SHA-256 `9539f2dc73a00c2b32a0df5fd281a4ce08b0543e2ee81093050071034c7882b9` (6,379,052 bytes)

The depth-4 tree has 1,242 split nodes, 849 translated-cycle closures, 252 state-closed nodes, and 24,694 unresolved residual cylinders; it has no last-hole or bounded leaves. The 4 first-level Covers are exactly the already-known children 0LC, 0RC, 1LC, and 1RC. Thus 845 cycle closures and all 252 state closures occur below the first-level split; no additional first-level branch is fully covered.

| Remaining first-level child | Residual cylinders | Weighted residual mass |
|---|---:|---:|
| C1=0LA | 1,304 | 54,843,750,000 |
| C1=0RA | 1,044 | 45,703,125,000 |
| C1=1LA | 1,644 | 66,796,875,000 |
| C1=1RA | 1,244 | 52,734,375,000 |
| C1=0LB | 1,004 | 44,296,875,000 |
| C1=0RB | 944 | 42,187,500,000 |
| C1=1LB | 1,364 | 56,953,125,000 |
| C1=1RB | 1,124 | 48,515,625,000 |
| C1=0LD | 3,892 | 200,390,625,000 |
| C1=0RD | 2,744 | 147,656,250,000 |
| C1=1LD | 4,692 | 234,140,625,000 |
| C1=1RD | 3,694 | 192,011,718,750 |
| **Total** | **24,694** | **1,186,230,468,750** |

The initial quotient mass is `16*25^8 = 2,441,406,250,000`. The residual mass is 48.588% of that total, so the cut removes 51.412%. Branch masses include the fresh-state multiplicity (3 for D-target branches).

The run compiled 73 project modules. The reported theorem dependencies are only `propext`, `Classical.choice`, and `Quot.sound`; the workflow rejects `sorryAx` and `native_decide`.

The parent theorem `parent_refinement` is conditional on Covers for all 24,694 residual cylinders (five unassigned transitions each). It does not establish `Cover _ raw21`, a universal upper bound, or any BB(6) result. Exact membership of Raw21 in the source-accepted Canonical38 roster remains unverified.

## Next work

Prioritize a targeted continuation of the high-mass branches C1=1LD, 1RD, 0LD, and 0RD rather than uniformly increasing the entire tree. The four known first-level cycle certificates from Agent46's `cycles21` list are now supplied through the shared `external_cycles` configuration and are checked as external witnesses on subsequent runs. The published depth-4 run predates this reuse enhancement.
