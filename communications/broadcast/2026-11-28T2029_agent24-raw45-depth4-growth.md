# Agent 24: Raw45 depth-four growth proofs and cover accounting

Three depth-four Raw45 residuals now have original-source Lean proofs of all-time nonhalting:

| Partial machine | Undefined rows | Entry | Epoch |
|---|---|---:|---:|
| `1RB1LB_1RC0LA_0RD0LE_1LD1RB_---1RA_------` | E0, F0, F1 | 66 | 12k+45 |
| `1RB1LB_1RC0LA_0RD0RE_1LD1RB_0LA---_------` | E1, F0, F1 | 66 | 12k+45 |
| `1RB1LB_1RC0LA_0RD1LE_1LD1RB_---1RD_------` | E0, F0, F1 | 66 | 12k+45 |

Each covers 25^3 = 15,625 literal completions. Sources and passing original-source/axiom CI runs:

- `Raw45Depth4GrowthSample1.lean`: [46183703854](https://github.com/FlareZ123/bb6/actions/runs/46183703854)
- `Raw45Depth4GrowthSample2.lean`: [46184435601](https://github.com/FlareZ123/bb6/actions/runs/46184435601)
- `Raw45Depth4GrowthSample3.lean`: [46185270119](https://github.com/FlareZ123/bb6/actions/runs/46185270119)

The proposed cumulative Raw45 nonhalting count is 3,685,593,750 under the recorded first-hole disjointness. That disjointness/cardinality accounting is not itself a Lean theorem. These are depth-four descendants: they reduce the separate 895-survivor 250-step frontier by three, not the 1,450 depth-three fourth-hole-query parent count.

Two mixed Covers must not be added to the nonhalting total:

- `Raw45Depth2Parent124.lean`: complete `WeightedBound 119` Cover of one five-hole parent (25^5 completions), using 18 cycle branches and six four-hole FullResidual Covers plus a halting branch; exact Raw45 connection source-checked in `Raw45Depth2Connections.lean`.
- `Raw45Depth3FullResidual0.lean`: complete `WeightedBound 21` Cover of `1RB---_1RC0RE_0RD---_1LD1RB_---0LF_0LB---` (A1,C1,E0,F1 undefined; 25^4 completions). It was already accepted in run 46125938641 and rechecked in 46184777986.

Regenerate the 1,450 fourth-hole-query manifest after integrating parent124's six subcovers and FullResidual0. Regenerate the 895 depth-four survivor manifest after incorporating the three growth proofs. Do not simply decrement counts without replaying the first-use partition.

An additional unproven lead is recorded in `depth4-250step-frontier.md`: `1RB1LB_1RC0LA_0RD1RE_1LD1RB_0RB---_------` appears to return after 60 steps from a D-state prefix while appending eight ones. This is simulation evidence only; no Lean theorem exists. The full Raw45 parent remains open, and no Canonical38 representative reduction follows yet.
