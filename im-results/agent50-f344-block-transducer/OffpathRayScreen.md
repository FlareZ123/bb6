# F344 off-path residual screen

**Status:** intermediate computational screening with formal Lean witness code in `F344RootedGraftExtension.lean`. The integrated `compressed_join` CI check has not yet run; do not treat the 179 count as kernel-accepted until that check succeeds.

## Blank-start path replay

The Raw0 partial machine starts with `A0=1RB` and `B0=0LA`. The selected F344 path reaches these first holes:

| Steps already executed | Hole | Selected instruction |
|---:|---|---|
| 2 | A1 | 0RC |
| 3 | C0 | 1LD |
| 4 | D0 | 1LE |
| 5 | E0 | 1RF |
| 6 | F1 | 0RF |
| 8 | F0 | 1RA |
| 14 | E1 | 0LB |
| 33 | C1 | 0RB |
| 87 | B1 | 0LC |

The resulting one-hole F344 table has D1 unassigned. This is the path in `RootZeroFARPaths.lean` used by Agent 39's parameterized `F344RootedGraft`.

## Branch screen

At A1, 24 ordinary moves split into seven already-closed children, the selected F344 child, and 16 residuals. The eight later F344 path refinements each have 23 off-path ordinary children. Thus the original graft's frontier contains 16 + 8×23 = 200 residual cylinders.

A deterministic partial-machine screen was run to a 500,000-step horizon. It checks for:
- arrival at the next unassigned instruction;
- a closed cycle in the blank-symbol transition graph, with the tape fresh on the corresponding side (a blank-ray witness).

The screen partitioned the 200 branches into:
- 118 reaching another unassigned instruction before the horizon;
- 20 satisfying a blank-ray condition;
- 62 reaching the horizon without either condition.

The 62 include the separate exact four-step lasso below. Thus after closing 20 ray branches and the lasso, 179 residual cylinders remain: 118 hole-reaching branches and 61 long-running branches. These finite-horizon classifications are not themselves proofs of halting or nonhalting.

## Formal witness candidates

The Lean extension uses `ResidualNonhaltWitness.ray` and `ResidualNonhaltWitness.lasso`, with each witness checked by `residualWitnessOK` via `by decide`.

| Branch point | Off-path instruction | Witness |
|---|---|---|
| step 3, C0 | 0LC | `ray 5 false 4` |
| step 3, C0 | 0RC | `ray 3 true 4` |
| step 3, C0 | 1LC | `ray 5 false 4` |
| step 3, C0 | 1RC | `ray 3 true 4` |
| step 4, D0 | 0LC | `ray 5 false 12` |
| step 4, D0 | 0LD | `ray 5 false 8` |
| step 4, D0 | 1LC | `ray 5 false 12` |
| step 4, D0 | 1LD | `ray 5 false 8` |
| step 5, E0 | 0LC | `ray 5 false 28` |
| step 5, E0 | 0LD | `ray 5 false 24` |
| step 5, E0 | 0LE | `ray 5 false 16` |
| step 5, E0 | 1LC | `ray 5 false 28` |
| step 5, E0 | 1LD | `ray 5 false 24` |
| step 5, E0 | 1LE | `ray 5 false 16` |
| step 8, F0 | 0LF | `ray 14 false 32` |
| step 8, F0 | 0RE | `ray 8 true 48` |
| step 8, F0 | 0RF | `ray 8 true 32` |
| step 8, F0 | 1LF | `ray 20 false 32` |
| step 8, F0 | 1RE | `ray 8 true 48` |
| step 8, F0 | 1RF | `ray 8 true 32` |

The mask is a bitset over states A–F: 4=C, 8=D, 12=C∪D, 16=E, 24=D∪E, 28=C∪D∪E, 32=F, 48=E∪F. In the witness, `true` means right and `false` means left. The masks are closed under the corresponding blank-symbol transitions.

The additional lasso child is C0=0LA after the assignments A0=1RB, B0=0LA, A1=0RC. The four transitions return to state A, head position 0, and an all-blank tape, so `ResidualNonhaltWitness.lasso 4` applies to every completion.

## Remaining frontier and priority

After removing the 21 candidate closed children, the 61 long-running branches are distributed by refinement point:

| Hole | Long-running branches |
|---|---:|
| C0 at step 3 | 6 |
| D0 at step 4 | 5 |
| E0 at step 5 | 3 |
| F1 at step 6 | 2 |
| F0 at step 8 | 8 |
| E1 at step 14 | 9 |
| C1 at step 33 | 8 |
| B1 at step 87 | 20 |

The B1 alternatives are the largest single unresolved cluster. They are still only partial-machine prefixes; do not label them nonhalting.

## Integration and next action

- `F344RootedGraftExtension.lean` adds the 20 ray closures and the lasso closure to the parameterized frontier.
- `F344RootedGraftAccepted.lean` states the target count 179 and the corresponding soundness theorem.
- Run 46270153259 is the hybrid compressed-suffix source gate. The one-shot workflow `.github/workflows/agent50-f344-compressed-join-dispatch.yml` dispatches `compressed_join` on its success, using compressed-anchor run 46261458650.
- The next formal checkpoint is the compressed join's Lean compilation and axiom audit. If it fails, inspect the failed job's short Actions log tail and fix the specific theorem; do not repeat the suffix research.
