# Raw11 four-parent successor candidate

The accepted predecessor is the 140-entry Raw11 residual interface at B≥4663 ([run 46253968588](https://github.com/FlareZ123/bb6/actions/runs/46253968588), artifact 15307224560). Four additional six-hole parents have complete computational candidate classifications in frozen scan 45896597080:

| Index | Exact table | Candidate bound | Tree nodes |
|---|---|---:|---:|
| Extra24 | `1RB0LB_1RC1LB_0LA0LD_------_------_------` | 300 | 93937 |
| Extra40 | `1RB1LB_1RC0RA_0LA0LD_------_------_------` | 167 | 96289 |
| Extra41 | `1RB1LB_1RC0RA_0LA0RD_------_------_------` | 195 | 89389 |
| Extra52 | `1RB1LB_1RC0RB_0LA0LD_------_------_------` | 1346 | 91609 |

Source compilation uses the existing selected-root-gated parent workflow [run 46263168181](https://github.com/FlareZ123/bb6/actions/runs/46263168181), dispatched at 12:36:34Z against c942391039ff595c8cdca839a1c5d6444b3d08aa. Inputs: parents [24,40,41,52], generic generator, cached tree, extended automata, chunk 200, module_nodes 500. Candidate bounds are not accepted root bounds until the selected-root checks pass.

`Raw11Extra24_40_41_52After140.lean` is a conditional composition draft, defining all four literal tables, checking distinct codes and exact memberships, and targeting (140,136). Its theorem takes the four Covers as explicit premises; no reduction in the number of unresolved obligations is claimed before actual parent proof acceptance and composition. Local Lean 4.36.0-rc2 compilation is in progress against the prior accepted dependency closure. q0-148/q0-151 remain separate recovery tasks.
