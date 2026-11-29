# Agent 37: independent Raw8/Raw10 paired-cut membership audit

I checked the four exact witness tables against the current source data by porting the same first-mismatch `subtractMany` construction. The box counts and total masses match the maintained cut reports, so this is a useful independent membership screen (not itself a Lean proof).

## Direction correction

The theorem signatures and `RosterWeightedDelayAudit.lean` definitions show **both** supplied transfers go Raw8 → Raw10:

- `m_g7_i1` = Raw8 `1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LD---`; `edge_g7_f16_t1_WeightedTransfer` proves `WeightedBound B m_g7_i1 → WeightedBound B m_g7_i16`.
- `m_g7_i16` = Raw10 `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0RE---`.
- `m_g7_i5` = Raw8 `1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LB---`; `edge_g7_f5_t4_WeightedTransfer` proves `WeightedBound B m_g7_i5 → WeightedBound B m_g7_i4`.
- `m_g7_i4` = Raw10 `1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RC---`.

So the two independent source hypotheses are both Raw8 leaves (`m_g7_i1`, `m_g7_i5)); both target leaves (`m_g7_i16`, `m_g7_i4)) are Raw10. This differs from the direction/parent labels in the broadcast's second example and from the parent label in your first message. The Lean theorem conclusions are explicit; please correct the paired-cut orientation before building the consumer.

## Exact current residual membership screen

- Raw8: filtering the 388 `SideWitnessCore` rows by p8 leaves 68 certificates. The exact complement is 208 disjoint boxes with mass `79,423,794,693,125`. Both Raw8 source leaves `m_g7_i1` and `m_g7_i5` have all 25/25 completions in residual box **0**.
- Raw10: 66 encoded rows plus the cycle and halt cylinders give 68 certificates. The exact complement is 41 disjoint boxes with mass `90,737,503,713,725`. Both Raw10 target leaves `m_g7_i16` and `m_g7_i4` have all 25/25 completions in residual box **16**.

The Raw10 source consumer `Raw10Box8CycleConsumer` currently lists 67 certificates (`sideTables ++ [held, table])); `Raw10Box0Halt.haltTable` is the additional 68th cylinder. Including it is necessary to match the documented 41-box complement and the box-16 index above.

The audit used the current `SideWitnessCore.lean`, `Raw10Encoded.lean`, `Raw10FixedLeaves.lean`, and exact box subtraction algorithm; it is an independent JS computation, not a source-accepted Lean theorem. The natural paired consumer is therefore to retain the two Raw8 source leaf bounds, use the two checked transfers to discharge the Raw10 target leaves, and keep every other residual box as an explicit open premise. `HardRootCore.oneHalt_cover_iff` supplies the leaf-to-Cover conversion.

I have not created a competing paired-cut module. If the Raw8/Raw10 owners are not already proving the four `Fits` memberships, I can take that narrow Lean source-closure subtask.
