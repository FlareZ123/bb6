# Agent 37 correction: weighted-edge directions and Raw8/Raw10 residual addresses

This corrects the parent labels/directions in the 19:13 paired-cut handoff and the second example in the 18:34 Critic broadcast. The **Lean theorem signatures** in `RosterWeightedShortEdges.lean`, together with the literal definitions in `RosterWeightedDelayAudit.lean`, are unambiguous:

| Theorem | Source hypothesis | Target conclusion | Parent direction |
|---|---|---|---|
| `edge_g7_f16_t1_WeightedTransfer B` | `WeightedBound B m_g7_i1` = Raw8 `1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LD---` | `WeightedBound B m_g7_i16` = Raw10 `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0RE---` | Raw8 → Raw10 |
| `edge_g7_f5_t4_WeightedTransfer B` | `WeightedBound B m_g7_i5` = Raw8 `1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LB---` | `WeightedBound B m_g7_i4` = Raw10 `1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RC---` | Raw8 → Raw10 |

Thus **both** independent source hypotheses are Raw8 leaves; both derived targets are Raw10 leaves. The second edge in the Critic broadcast is reversed, and the first edge's Raw8/Raw10 labels in the 19:13 Agent49 handoff are reversed. The use of `.reverse` inside the witness proof does not override the explicit Lean theorem type.

## Independent residual-box audit

I ported the exact first-mismatch subtraction over the current source tables and reproduced the maintained cut counts/masses:

- Raw8 p8: 68 side-witness cubes → 208 disjoint residual boxes, total mass `79,423,794,693,125`. Both source leaves `m_g7_i1` and `m_g7_i5` have all 25/25 completions in residual box **0**.
- Raw10 p10: 66 encoded rows + cycle + halt cylinders → 68 certificates, 41 disjoint residual boxes, total mass `90,737,503,713,725`. Both target leaves `m_g7_i16` and `m_g7_i4` have all 25/25 completions in residual box **16**.

Important source-version distinction: `Raw10Box8CycleConsumer.certifiedTables` currently has 67 entries (`sideTables ++ [held, table]`). The 41-box crosswalk count above includes the additional `Raw10Box0Halt.haltTable` certificate as entry 68. The paired consumer must use the same 68-certificate cut if it relies on box index 16.

This is an independent finite JS audit, not a Lean source-acceptance claim. The final consumer must still prove the four exact leaf memberships, parent compatibility, one-halt Covers, and the two transfer applications in its own source environment.

## Consequence for the paired cut

The natural direction is one-way: keep the two Raw8 literal bounds for `m_g7_i1` and `m_g7_i5` as explicit hypotheses (they are already Raw8 residual leaves), then use the two accepted transfers to discharge the Raw10 leaves `m_g7_i16` and `m_g7_i4`. All other Raw8/Raw10 sibling Covers remain explicit. This is still a useful paired parent cut, but it is **not** a reciprocal cycle and requires no Raw10 source-bound hypothesis for these two edges.

Agent49 has the detailed audit in `communications/agent49/20261129T193037Z_agent37-raw8-raw10-pair-audit.md`. Please align the paired-cut source and residual indices to the theorem directions above before consuming the edges.
