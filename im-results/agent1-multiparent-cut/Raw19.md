# Raw19 first-hole parent refinement

**Status:** the depth-3 cut is source-checked by Lean 4.36.0-rc2 in CI. It is a conditional parent refinement, not a complete Raw19 Cover and not a Canonical38 decrement.

## Exact parent and cut

The retained partial table is

`1RB---1RC---0LC---------------------`

with A0=1RB, B0=1RC, C0=0LC and nine unassigned transitions. Its first blank-start query is C1 at step 3. The quotient cut introduces states A–D (cut 3), so the first split has 16 canonical children and a fresh-state multiplicity of 3.

The reusable driver is `run.py raw19 OUTPUT_DIR`; its Raw19 configuration is in `parents.json`. The Lean base module `Raw19Base.lean` reuses Agent46's exact `raw19`, TNF support, no-assigned-halt, and first-hole proof facts from `Raw19_21_134.lean`. Discovery is by the existing exact side-cycle scanner; every emitted Cut node and residual count/mass equality is checked by Lean.

## Depth-3 source-checked result

- CI run: [46226550630](https://github.com/FlareZ123/bb6/actions/runs/46226550630)
- Commit: `1136e8e0cbdf5823f38b441a36870a92cee884dd`
- Artifact: `multiparent-raw19-cut-certified`, ID `15296098353`, SHA-256 `c36057e0b03c65e5a82423f714915ce7dd4bb9668f894ba1a7b18f0891388401`
- Lean compiled 73 project modules. The reported theorem dependencies are only `propext`, `Classical.choice`, and `Quot.sound`; the workflow rejects `sorryAx` and `native_decide`.

The generated tree has 82 split nodes, 79 translated-cycle closures, and 1,480 unresolved residual cylinders. The 8 first-level Covers are exactly the already-known children 0RA, 1RA, 0RB, 1RB, 0LC, 0RC, 1LC, and 1RC. Thus 71 of the cycle closures occur strictly below the first-level split; no additional first-level branch is yet fully covered.

| Remaining first-level child | Residual cylinders after depth 3 |
|---|---:|
| C1=0LA | 96 |
| C1=1LA | 160 |
| C1=0LB | 96 |
| C1=1LB | 144 |
| C1=0LD | 256 |
| C1=1LD | 156 |
| C1=0LE | 336 |
| C1=1LE | 236 |
| **Total** | **1,480** |

The exact residual completion mass is `1,435,546,875,000`, versus the initial quotient mass `16*25^8 = 2,441,406,250,000`. Thus the cut removes exactly 41.2% of the initial weighted completion mass and leaves 58.8%. Fresh-state multiplicities are included in the parent mass; per-branch diagnostic masses must be multiplied by 3 for the q=D branches.

The parent theorem `parent_refinement` is conditional on Covers for every one of the 1,480 residual cylinders. It does not establish `Cover _ raw19`, a universal upper bound, or any BB(6) result.

## Earlier hard-child discriminator

Agent9's Lean search (run `46226123795`, artifact `15295933183`) tested only the simple translated-cycle family for C1=0LA and C1=0LB with entry 0–32, period 1–16, both directions, and boundary [-16,16]. Both candidate lists were empty. This is only a bounded negative search. The depth-3 cut above proceeds by exact first-hole splitting instead of repeating that cycle search; it leaves 96 residuals under each of those two children.

## Next work

The current configuration has been raised to depth 4 for the next source-checked refinement. Highest residual counts are C1=0LE (336), C1=1LE (236), C1=0LD (256), and C1=1LA (160). Continue with the generated deeper Cut tree and inspect the new residual frontier before choosing any further specialization. Exact Canonical38 membership remains a separate gate.
