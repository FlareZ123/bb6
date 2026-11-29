# Macro weighted-transfer forest: exact literal crosswalk

**Status (29 November 2026): source-accepted conditional weighted-roster reduction; not a BB(6) decision.** The original-source Lean closure for [run 46306596020](https://github.com/FlareZ123/bb6/actions/runs/46306596020) completed successfully at 21:03:26Z on source commit `4955a15515861afdef6bccb2fd1e8bdd3c656fcb`. The root file contains one target declaration, `BB6.RosterCombined.WeightedRosterReduction`, and the run audited that declaration; the workflow rejects every axiom except `propext`, `Quot.sound`, and `Classical.choice`, and the run passed. Its transitive dependency closure was compiled from the original source. Together with primitive-stage run [46304261921](https://github.com/FlareZ123/bb6/actions/runs/46304261921), this source-accepts the composed 1,073→865→684 conditional reduction. It proves that weighted bounds for the 684 selected literal occurrences suffice for the 1,073 live community occurrences. The 684 bounds themselves remain unresolved; this is not a universal BB(6) upper bound.

## Mathematical interface

The composed theorem in `CombinedRosterReduction.lean` states:

`BoundedList weightedP B selectedRoster → BoundedList weightedP B originalRoster`.

Its exact ordered intermediate list is proved by `middle_eq`. The two stages are:

- **1,073 → 865:** 208 rooted primitive transfers. The exact source closure for `PrimitiveRosterReduction.lean` passed in run 46304261921.
- **865 → 684:** 181 finite-window macro weighted transfers across 98 community groups: 173 pointwise and 8 potential-weighted edges. The combined root `BB6.RosterCombined.WeightedRosterReduction` is source-accepted in run 46306596020.

Thus, conditional on proving the weighted bound for each of the 684 selected literal occurrences, the checked forests are intended to imply the same bound for all 1,073 live community occurrences. **No bound for those 684 machines is supplied here.** This is not a Cover for any Canonical37 parent and does not close the universal BB(6) upper bound.

Each row below records the *actual implication direction*: the known-bound premise is the `to` endpoint; the transferred conclusion is the `from` endpoint. The Lean declaration is `BB6.RosterMacro.G{group}_{from}_{to}.WeightedTransfer`. Both endpoint literals are checked against the corresponding exact position in `community-input-index.json`.


## Source-closure artifacts

Run 46306596020 produced two retained artifacts (workflow run head `4955a155`):

- `compiled-lean-source-closure`, artifact ID `15329422238`, SHA-256 `12cb555aa694c69fb9604a6a5e04fb6176ed5398023914515f49c875277b5859`, 9,723,935 bytes, expires 2026-12-13.
- `standalone-lean-source-closure`, artifact ID `15329203128`, SHA-256 `053a3f70f835ace35fe0660252a27218383adadf0d512747f53b201bc2f5f77b`, 276,552 bytes, expires 2026-12-29.

The compiled artifact is available for future CI continuation; do not rerun the full primitive/macro source closure merely to re-establish this result. The later parent-address and residual-box joins in this README are separate advisory computations and are not covered by this source-acceptance claim.

## Exact edge crosswalk

| Community group | Kind | Premise literal index | Known-bound source literal | Conclusion literal index | Transferred target literal | Lean theorem | Source module |
|---|---|---:|---|---:|---|---|---|
| H007 | pointwise | 3 | `1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LC---` | 8 | `1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LD---` | `BB6.RosterMacro.G7_7_2.WeightedTransfer` | MacroForestPart01 |
| H007 | pointwise | 9 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0LD---` | 4 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LB---` | `BB6.RosterMacro.G7_3_8.WeightedTransfer` | MacroForestPart01 |
| H007 | pointwise | 3 | `1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LC---` | 12 | `1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LE---` | `BB6.RosterMacro.G7_11_2.WeightedTransfer` | MacroForestPart01 |
| H007 | pointwise | 15 | `1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LA---` | 2 | `1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LD---` | `BB6.RosterMacro.G7_1_14.WeightedTransfer` | MacroForestPart01 |
| H007 | pointwise | 18 | `1RB0LD_0RC---_1LD0RF_0LE0RD_0RA1LF_0LA1LB` | 1 | `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB` | `BB6.RosterMacro.G7_0_17.WeightedTransfer` | MacroForestPart01 |
| H007 | pointwise | 20 | `1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LC---` | 13 | `1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LE---` | `BB6.RosterMacro.G7_12_19.WeightedTransfer` | MacroForestPart01 |
| H007 | pointwise | 2 | `1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LD---` | 6 | `1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LB---` | `BB6.RosterMacro.G7_5_1.WeightedTransfer` | MacroForestPart01 |
| H007 | pointwise | 13 | `1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LE---` | 16 | `1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LD---` | `BB6.RosterMacro.G7_15_12.WeightedTransfer` | MacroForestPart01 |
| H031 | pointwise | 8 | `1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---` | 2 | `1RB0LB_0LC0RE_0RE0LD_1LA1LB_1RF---_1LC0RB` | `BB6.RosterMacro.G31_1_7.WeightedTransfer` | MacroForestPart01 |
| H031 | pointwise | 9 | `1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---` | 5 | `1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---` | `BB6.RosterMacro.G31_4_8.WeightedTransfer` | MacroForestPart01 |
| H031 | pointwise | 16 | `1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1RD_0RA---` | 6 | `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RF_0RB---` | `BB6.RosterMacro.G31_5_15.WeightedTransfer` | MacroForestPart01 |
| H031 | potential | 6 | `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RF_0RB---` | 7 | `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RD_1LA---` | `BB6.RosterMacro.G31_6_5.WeightedTransfer` | MacroPotentialNine |
| H031 | potential | 6 | `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RF_0RB---` | 18 | `1RB---_1LC0RF_0RA0LD_1LE1LF_1RB0LF_0LC0RA` | `BB6.RosterMacro.G31_17_5.WeightedTransfer` | MacroPotentialNine |
| H031 | potential | 5 | `1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---` | 23 | `1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_1LC---` | `BB6.RosterMacro.G31_22_4.WeightedTransfer` | MacroPotentialNine |
| H037 | pointwise | 3 | `1RB0LD_1RC1RE_1LA0RB_0LF0RE_0LC---_0RA0LA` | 2 | `1RB0LD_1RC1RE_1LA0RB_0LF1LA_0LC---_0RA0LA` | `BB6.RosterMacro.G37_1_2.WeightedTransfer` | MacroForestPart01 |
| H037 | pointwise | 2 | `1RB0LD_1RC1RE_1LA0RB_0LF1LA_0LC---_0RA0LA` | 5 | `1RB0LD_1RC0RE_1LA0RB_0LF1LA_1RC---_0RA0LA` | `BB6.RosterMacro.G37_4_1.WeightedTransfer` | MacroForestPart01 |
| H037 | pointwise | 6 | `1RB1RF_1LC0RA_1RA0LD_0LE0RF_0RC0LC_0LB---` | 1 | `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA` | `BB6.RosterMacro.G37_0_5.WeightedTransfer` | MacroForestPart01 |
| H042 | pointwise | 2 | `1RB0LD_0RC0RF_0RD0RA_1LE0RD_1LF---_0LA1LA` | 1 | `1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA` | `BB6.RosterMacro.G42_0_1.WeightedTransfer` | MacroForestPart01 |
| H045 | pointwise | 3 | `1RB0LD_1RC1RF_0LA1LA_1LC1RE_0RD1RD_---1RA` | 1 | `1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA` | `BB6.RosterMacro.G45_0_2.WeightedTransfer` | MacroForestPart01 |
| H045 | pointwise | 1 | `1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA` | 2 | `1RB0LC_0RC1RF_1LD1RE_0LA1LA_0RC1RC_---1RA` | `BB6.RosterMacro.G45_1_0.WeightedTransfer` | MacroForestPart01 |
| H047 | pointwise | 1 | `1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE` | 2 | `1RB1LE_1RC0RB_1RD0LF_1LA0LC_1LD0LA_---1RB` | `BB6.RosterMacro.G47_1_0.WeightedTransfer` | MacroForestPart02 |
| H060 | pointwise | 2 | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1LA---` | 1 | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LC---` | `BB6.RosterMacro.G60_0_1.WeightedTransfer` | MacroForestPart02 |
| H061 | pointwise | 2 | `1RB1LA_1LC0RE_1LF1LD_0RA0LC_1LB1RA_---0LA` | 1 | `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | `BB6.RosterMacro.G61_0_1.WeightedTransfer` | MacroForestPart02 |
| H070 | pointwise | 2 | `1RB---_1LC0RF_0RA0LD_1LE1LA_1RB0LF_0LC0RA` | 1 | `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA` | `BB6.RosterMacro.G70_0_1.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 18 | `1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LA---` | 16 | `1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LC---` | `BB6.RosterMacro.G70_15_17.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 19 | `1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LE---` | 3 | `1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_1LB---` | `BB6.RosterMacro.G70_2_18.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 20 | `1RB---_1LC0RF_0RA0LD_1LE1LA_0RD0LF_0LC0RF` | 9 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---` | `BB6.RosterMacro.G70_8_19.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 16 | `1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LC---` | 24 | `1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LF0RA_1LC---` | `BB6.RosterMacro.G70_23_15.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 15 | `1RB1RC_0LA0RE_1LD---_1RF0LE_0RF0LC_0LC0RA` | 25 | `1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_1LC---` | `BB6.RosterMacro.G70_24_14.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 15 | `1RB1RC_0LA0RE_1LD---_1RF0LE_0RF0LC_0LC0RA` | 28 | `1RB0LB_0LC0RE_0RE0LD_1LA1LE_1RF---_1LC0RB` | `BB6.RosterMacro.G70_27_14.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 15 | `1RB1RC_0LA0RE_1LD---_1RF0LE_0RF0LC_0LC0RA` | 34 | `1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---` | `BB6.RosterMacro.G70_33_14.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 9 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---` | 37 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LA---` | `BB6.RosterMacro.G70_36_8.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 9 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---` | 38 | `1RB---_1LC0RF_0RA0LD_1LE1LA_1RB0LF_0LC0RF` | `BB6.RosterMacro.G70_37_8.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 3 | `1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_1LB---` | 39 | `1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LD---` | `BB6.RosterMacro.G70_38_2.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 42 | `1RB1RC_0LA0RE_1LD---_1RF0LE_0RF0LE_0LC0RA` | 17 | `1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LF0RA_1LC---` | `BB6.RosterMacro.G70_16_41.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 16 | `1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LC---` | 43 | `1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LE---` | `BB6.RosterMacro.G70_42_15.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 9 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---` | 44 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_1LB---` | `BB6.RosterMacro.G70_43_8.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 16 | `1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LC---` | 45 | `1RB---_0LC0RE_0RE0LD_1LE1LA_1RF0LB_1LC0RB` | `BB6.RosterMacro.G70_44_15.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 17 | `1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LF0RA_1LC---` | 46 | `1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LC---` | `BB6.RosterMacro.G70_45_16.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 17 | `1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LF0RA_1LC---` | 47 | `1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LE---` | `BB6.RosterMacro.G70_46_16.WeightedTransfer` | MacroForestPart03 |
| H070 | pointwise | 9 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---` | 10 | `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RF` | `BB6.RosterMacro.G70_9_8.WeightedTransfer` | MacroForestPart03 |
| H075 | pointwise | 4 | `1RB1RA_0RC1RF_1LD---_0LE1LE_1RA0LB_1LD0LF` | 3 | `1RB1RA_0RC1RF_1LD---_0LE1LE_1RA1LD_1LD0LF` | `BB6.RosterMacro.G75_2_3.WeightedTransfer` | MacroForestPart04 |
| H075 | pointwise | 8 | `1RB0RD_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` | 1 | `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` | `BB6.RosterMacro.G75_0_7.WeightedTransfer` | MacroForestPart04 |
| H075 | pointwise | 1 | `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` | 14 | `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA1LD_---0LC` | `BB6.RosterMacro.G75_13_0.WeightedTransfer` | MacroForestPart04 |
| H079 | pointwise | 1 | `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD` | 2 | `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_1RF0RD` | `BB6.RosterMacro.G79_1_0.WeightedTransfer` | MacroForestPart04 |
| H086 | pointwise | 1 | `1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD` | 2 | `1RB1RF_1LC1LF_---1LD_1LE0RA_1LF1LB_1RD0LD` | `BB6.RosterMacro.G86_1_0.WeightedTransfer` | MacroForestPart04 |
| H089 | pointwise | 2 | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RE---` | 1 | `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---` | `BB6.RosterMacro.G89_0_1.WeightedTransfer` | MacroForestPart04 |
| H095 | pointwise | 1 | `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` | 2 | `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LE` | `BB6.RosterMacro.G95_1_0.WeightedTransfer` | MacroForestPart04 |
| H103 | pointwise | 1 | `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | 2 | `1RB1LA_1RC0RE_1LD0LA_---1LC_1LC1RF_1RC1RE` | `BB6.RosterMacro.G103_1_0.WeightedTransfer` | MacroForestPart04 |
| H105 | pointwise | 1 | `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---` | 2 | `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LB_1LC---` | `BB6.RosterMacro.G105_1_0.WeightedTransfer` | MacroForestPart04 |
| H107 | pointwise | 3 | `1RB0RE_1RC0RA_0RD0LC_1LE1RF_1LC---_0LF1RA` | 1 | `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE` | `BB6.RosterMacro.G107_0_2.WeightedTransfer` | MacroForestPart04 |
| H109 | pointwise | 2 | `1RB1LF_1LC1RB_0LE1LD_1LB0RD_1RF---_1LA0LA` | 1 | `1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA` | `BB6.RosterMacro.G109_0_1.WeightedTransfer` | MacroForestPart04 |
| H112 | pointwise | 4 | `1RB1RD_0LC0LA_1LA1LC_1RA1LE_1RF0LD_---0RE` | 1 | `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` | `BB6.RosterMacro.G112_0_3.WeightedTransfer` | MacroForestPart04 |
| H112 | pointwise | 3 | `1RB1LE_1RC1RA_0LD0LB_1LB1LD_1RF0LA_---0RE` | 5 | `1RB1LE_1RC1RA_0LD1RB_1LB1LD_1RF0LA_---0RE` | `BB6.RosterMacro.G112_4_2.WeightedTransfer` | MacroForestPart04 |
| H112 | pointwise | 6 | `1RB1RA_1LC1LD_0RA0RB_1LB1RE_1LF0RD_---0LE` | 2 | `1RB1RA_1LC1LD_0RA1LB_1LB1RE_1LF0RD_---0LE` | `BB6.RosterMacro.G112_1_5.WeightedTransfer` | MacroForestPart04 |
| H113 | pointwise | 2 | `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA0RE` | 1 | `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` | `BB6.RosterMacro.G113_0_1.WeightedTransfer` | MacroForestPart04 |
| H115 | pointwise | 1 | `1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB` | 2 | `1RB1RA_1LC0RC_---0LD_0LE0LF_1RE0RA_0LF1LB` | `BB6.RosterMacro.G115_1_0.WeightedTransfer` | MacroForestPart04 |
| H123 | pointwise | 1 | `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` | 2 | `1RB0RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LC` | `BB6.RosterMacro.G123_1_0.WeightedTransfer` | MacroForestPart04 |
| H125 | pointwise | 5 | `1RB1RC_1LA1RE_0RD0LC_1LB1RF_1RC0RE_1LE---` | 3 | `1RB1RC_1LA1RE_0RD0LC_1LB0RF_1RC0RE_0RE---` | `BB6.RosterMacro.G125_2_4.WeightedTransfer` | MacroForestPart04 |
| H129 | pointwise | 1 | `1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---` | 2 | `1RB1RF_1LC0LB_1RE0LD_1LB0RC_0RA0RC_1RE---` | `BB6.RosterMacro.G129_1_0.WeightedTransfer` | MacroForestPart04 |
| H131 | pointwise | 1 | `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` | 2 | `1RB1RC_1LA0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` | `BB6.RosterMacro.G131_1_0.WeightedTransfer` | MacroForestPart05 |
| H131 | pointwise | 3 | `1RB0LC_1LC0RE_0LA1LD_1LA1LD_---0RF_1LA1RF` | 4 | `1RB0LF_1LC0RD_1LA1LC_---0RE_1LA1RE_0LA1LC` | `BB6.RosterMacro.G131_3_2.WeightedTransfer` | MacroForestPart05 |
| H131 | pointwise | 1 | `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` | 5 | `1RB0LF_1LC0RD_1LA1LC_---0RE_1LA1RE_1LB1LC` | `BB6.RosterMacro.G131_4_0.WeightedTransfer` | MacroForestPart05 |
| H133 | pointwise | 2 | `1RB0LE_1LB1RC_1RF1RD_1LA0RA_1LC1LD_---1RA` | 1 | `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` | `BB6.RosterMacro.G133_0_1.WeightedTransfer` | MacroForestPart05 |
| H135 | pointwise | 1 | `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` | 2 | `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA0LF_0LC---` | `BB6.RosterMacro.G135_1_0.WeightedTransfer` | MacroForestPart05 |
| H139 | pointwise | 16 | `1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LD---` | 3 | `1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LB---` | `BB6.RosterMacro.G139_2_15.WeightedTransfer` | MacroForestPart05 |
| H139 | pointwise | 4 | `1RB0LD_0LC1RE_1LA0RD_0RB0LC_0LE0RF_1RC---` | 19 | `1RB0LE_1LC0RE_0RC0LD_1LA---_0LF0RA_0RA1LC` | `BB6.RosterMacro.G139_18_3.WeightedTransfer` | MacroForestPart05 |
| H139 | pointwise | 12 | `1RB---_1LC0RD_1RE0LD_0RE0LB_0LB1RF_0LF0RA` | 22 | `1RB0LE_0LB0RC_1RD---_1LA0RE_0RF0LD_0LD1RB` | `BB6.RosterMacro.G139_21_11.WeightedTransfer` | MacroForestPart05 |
| H139 | pointwise | 32 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LC---` | 8 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LD---` | `BB6.RosterMacro.G139_7_31.WeightedTransfer` | MacroForestPart05 |
| H139 | pointwise | 8 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LD---` | 21 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LC---` | `BB6.RosterMacro.G139_20_7.WeightedTransfer` | MacroForestPart05 |
| H146 | pointwise | 4 | `1RB0LA_0RC1LF_0RD1LC_1LD0LE_1RB1LF_---1LA` | 1 | `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` | `BB6.RosterMacro.G146_0_3.WeightedTransfer` | MacroForestPart05 |
| H146 | pointwise | 1 | `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` | 2 | `1RB1LE_0RC1LE_0RD0LA_1LD0LA_---1LF_1RB0LF` | `BB6.RosterMacro.G146_1_0.WeightedTransfer` | MacroForestPart05 |
| H154 | pointwise | 2 | `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA0LB` | 1 | `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB` | `BB6.RosterMacro.G154_0_1.WeightedTransfer` | MacroForestPart05 |
| H162 | pointwise | 1 | `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` | 3 | `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1LF---_1LA1LF` | `BB6.RosterMacro.G162_2_0.WeightedTransfer` | MacroForestPart05 |
| H162 | pointwise | 2 | `1RB0RA_0RC0RF_1RD0LC_1LE---_1LF1LE_1RA0LE` | 4 | `1RB0RA_0RC0RF_1RD1LD_1LE---_1LF1LE_1RA0LE` | `BB6.RosterMacro.G162_3_1.WeightedTransfer` | MacroForestPart05 |
| H172 | pointwise | 1 | `1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF` | 2 | `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RC---` | `BB6.RosterMacro.G172_1_0.WeightedTransfer` | MacroForestPart05 |
| H177 | pointwise | 7 | `1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1LA_0RA---` | 1 | `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` | `BB6.RosterMacro.G177_0_6.WeightedTransfer` | MacroForestPart06 |
| H177 | pointwise | 1 | `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` | 9 | `1RB---_1LC0RF_0RA0LD_1LE1RB_1RB0LF_0LC0RA` | `BB6.RosterMacro.G177_8_0.WeightedTransfer` | MacroForestPart06 |
| H177 | pointwise | 12 | `1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---` | 4 | `1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LB0RA_1LC---` | `BB6.RosterMacro.G177_3_11.WeightedTransfer` | MacroForestPart06 |
| H177 | pointwise | 4 | `1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LB0RA_1LC---` | 15 | `1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---` | `BB6.RosterMacro.G177_14_3.WeightedTransfer` | MacroForestPart06 |
| H177 | pointwise | 1 | `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` | 5 | `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_1LA---` | `BB6.RosterMacro.G177_4_0.WeightedTransfer` | MacroForestPart06 |
| H178 | pointwise | 2 | `1RB0LB_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | 1 | `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | `BB6.RosterMacro.G178_0_1.WeightedTransfer` | MacroForestPart06 |
| H179 | pointwise | 1 | `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` | 2 | `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RE` | `BB6.RosterMacro.G179_1_0.WeightedTransfer` | MacroForestPart06 |
| H179 | pointwise | 1 | `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` | 3 | `1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RF1RB_---0RE` | `BB6.RosterMacro.G179_2_0.WeightedTransfer` | MacroForestPart06 |
| H179 | pointwise | 1 | `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` | 4 | `1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RD1RB_---1LB` | `BB6.RosterMacro.G179_3_0.WeightedTransfer` | MacroForestPart06 |
| H179 | pointwise | 1 | `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` | 5 | `1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RD1RB_---0RE` | `BB6.RosterMacro.G179_4_0.WeightedTransfer` | MacroForestPart06 |
| H182 | pointwise | 2 | `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RD---` | 1 | `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---` | `BB6.RosterMacro.G182_0_1.WeightedTransfer` | MacroForestPart06 |
| H185 | pointwise | 3 | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1LB---` | 1 | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---` | `BB6.RosterMacro.G185_0_2.WeightedTransfer` | MacroForestPart06 |
| H185 | pointwise | 1 | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---` | 2 | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1LC---` | `BB6.RosterMacro.G185_1_0.WeightedTransfer` | MacroForestPart06 |
| H188 | pointwise | 2 | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RA---` | 1 | `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---` | `BB6.RosterMacro.G188_0_1.WeightedTransfer` | MacroForestPart06 |
| H188 | pointwise | 1 | `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---` | 3 | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RB---` | `BB6.RosterMacro.G188_2_0.WeightedTransfer` | MacroForestPart06 |
| H192 | pointwise | 4 | `1RB---_1LC0LA_1RF0LD_0LE0RD_0RC0LB_1LE0RD` | 12 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RD---` | `BB6.RosterMacro.G192_11_3.WeightedTransfer` | MacroForestPart07 |
| H192 | pointwise | 13 | `1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LA---` | 11 | `1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0RD---` | `BB6.RosterMacro.G192_10_12.WeightedTransfer` | MacroForestPart07 |
| H192 | pointwise | 14 | `1RB1RF_1LC0LA_1RE0LD_0RE0LB_1LF0RA_0RD---` | 10 | `1RB0LE_0LC0RD_1LA0LD_1RC1RF_0RB0LC_0RE---` | `BB6.RosterMacro.G192_9_13.WeightedTransfer` | MacroForestPart07 |
| H192 | pointwise | 15 | `1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LA---` | 3 | `1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0RD---` | `BB6.RosterMacro.G192_2_14.WeightedTransfer` | MacroForestPart07 |
| H192 | pointwise | 7 | `1RB---_1LC0LA_1RF0LD_0LE0RC_0RC0LB_1LE0RD` | 20 | `1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RD---` | `BB6.RosterMacro.G192_19_6.WeightedTransfer` | MacroForestPart07 |
| H192 | pointwise | 23 | `1RB0LF_0LC---_0LA0RD_1RE0RF_1LA0RC_1LD1LB` | 9 | `1RB0RD_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---` | `BB6.RosterMacro.G192_8_22.WeightedTransfer` | MacroForestPart07 |
| H196 | pointwise | 2 | `1RB1RF_1LC1RE_0LD0LC_1RD0RB_0LA0RB_1RA---` | 1 | `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---` | `BB6.RosterMacro.G196_0_1.WeightedTransfer` | MacroForestPart07 |
| H203 | pointwise | 2 | `1RB1LD_1RC1RB_1LA1LF_1LC0LE_1LD1RC_---0RE` | 3 | `1RB1LD_1RC1RB_1LA0LF_1LC0LE_1LD1RC_---0RB` | `BB6.RosterMacro.G203_2_1.WeightedTransfer` | MacroForestPart07 |
| H214 | pointwise | 1 | `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF` | 2 | `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0RC` | `BB6.RosterMacro.G214_1_0.WeightedTransfer` | MacroForestPart07 |
| H222 | pointwise | 2 | `1RB1RD_0LC0LA_1RA1LC_1RA1LE_1RF0LD_---0RE` | 3 | `1RB1RD_0LC1RA_1RA1LC_1RA1LE_1RF0LD_---0RE` | `BB6.RosterMacro.G222_2_1.WeightedTransfer` | MacroForestPart07 |
| H226 | pointwise | 2 | `1RB0RD_0LC0RD_1LB1LD_0RE0LF_0RB1LF_1LA---` | 3 | `1RB---_1LB0LC_0LD0RA_0LE1RA_0RF0LC_1RE1RC` | `BB6.RosterMacro.G226_2_1.WeightedTransfer` | MacroForestPart07 |
| H233 | pointwise | 1 | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---` | 2 | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LE---` | `BB6.RosterMacro.G233_1_0.WeightedTransfer` | MacroForestPart07 |
| H233 | pointwise | 1 | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---` | 4 | `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RC---` | `BB6.RosterMacro.G233_3_0.WeightedTransfer` | MacroForestPart07 |
| H236 | pointwise | 1 | `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC` | 6 | `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0RB_---0LC` | `BB6.RosterMacro.G236_5_0.WeightedTransfer` | MacroForestPart07 |
| H238 | pointwise | 1 | `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` | 2 | `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB0LC` | `BB6.RosterMacro.G238_1_0.WeightedTransfer` | MacroForestPart07 |
| H243 | pointwise | 2 | `1RB0RA_1LC0RD_---1RD_1LF1LE_1RE0LD_1RA1LB` | 1 | `1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD` | `BB6.RosterMacro.G243_0_1.WeightedTransfer` | MacroForestPart07 |
| H243 | pointwise | 1 | `1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD` | 3 | `1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RF0LD` | `BB6.RosterMacro.G243_2_0.WeightedTransfer` | MacroForestPart07 |
| H248 | pointwise | 1 | `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB` | 2 | `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---0RA` | `BB6.RosterMacro.G248_1_0.WeightedTransfer` | MacroForestPart07 |
| H263 | pointwise | 2 | `1RB0RB_1LB0LC_1RD1LC_1RE0RA_1RF1RA_---0LA` | 1 | `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` | `BB6.RosterMacro.G263_0_1.WeightedTransfer` | MacroForestPart07 |
| H265 | pointwise | 1 | `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` | 2 | `1RB0RB_0LC0RA_1LD1LD_0LE1LB_1LA1LF_1LD---` | `BB6.RosterMacro.G265_1_0.WeightedTransfer` | MacroForestPart08 |
| H265 | pointwise | 1 | `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` | 3 | `1RB0RB_0LC0RA_1LD0RB_0LE1LB_1LA1LF_1LD---` | `BB6.RosterMacro.G265_2_0.WeightedTransfer` | MacroForestPart08 |
| H265 | potential | 1 | `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` | 9 | `1RB0RB_0LC0RA_1LE0RD_0LC---_0LF1LB_1LA1LC` | `BB6.RosterMacro.G265_8_0.WeightedTransfer` | MacroPotentialNine |
| H291 | pointwise | 2 | `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA1LF` | 1 | `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA` | `BB6.RosterMacro.G291_0_1.WeightedTransfer` | MacroForestPart08 |
| H295 | pointwise | 1 | `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` | 2 | `1RB0RA_0RC0LB_1LD0RF_1LE1RA_1RD1RB_0RA---` | `BB6.RosterMacro.G295_1_0.WeightedTransfer` | MacroForestPart08 |
| H297 | pointwise | 2 | `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---0LB` | 1 | `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` | `BB6.RosterMacro.G297_0_1.WeightedTransfer` | MacroForestPart08 |
| H297 | pointwise | 1 | `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` | 6 | `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA1LD_---1LD` | `BB6.RosterMacro.G297_5_0.WeightedTransfer` | MacroForestPart08 |
| H297 | potential | 1 | `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` | 7 | `1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF1LD_1RB---` | `BB6.RosterMacro.G297_6_0.WeightedTransfer` | MacroPotentialNine |
| H298 | pointwise | 2 | `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LA---` | 1 | `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---` | `BB6.RosterMacro.G298_0_1.WeightedTransfer` | MacroForestPart08 |
| H302 | pointwise | 2 | `1RB0LC_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---0LC` | 1 | `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` | `BB6.RosterMacro.G302_0_1.WeightedTransfer` | MacroForestPart08 |
| H310 | pointwise | 1 | `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` | 2 | `1RB0LC_1RC1RF_1LA0LD_0LE0RA_0RB1LD_1RC---` | `BB6.RosterMacro.G310_1_0.WeightedTransfer` | MacroForestPart08 |
| H310 | pointwise | 1 | `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` | 4 | `1RB0LC_1RC1RF_1LA0LD_0LE0RA_0RF1LD_1RC---` | `BB6.RosterMacro.G310_3_0.WeightedTransfer` | MacroForestPart08 |
| H313 | pointwise | 1 | `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---` | 3 | `1RB1LE_0RC0RA_0RD0RF_1LD1LA_0LA0LE_1RB---` | `BB6.RosterMacro.G313_2_0.WeightedTransfer` | MacroForestPart08 |
| H315 | pointwise | 1 | `1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---` | 2 | `1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RA_1RB---` | `BB6.RosterMacro.G315_1_0.WeightedTransfer` | MacroForestPart08 |
| H322 | pointwise | 5 | `1RB---_1LC0LE_1RD0LB_0LD1RA_0LF0RC_0RA1LE` | 1 | `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` | `BB6.RosterMacro.G322_0_4.WeightedTransfer` | MacroForestPart08 |
| H322 | pointwise | 1 | `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` | 4 | `1RB---_1LC0LE_1RD0LB_1RB1RA_0LF0RC_0RA1LE` | `BB6.RosterMacro.G322_3_0.WeightedTransfer` | MacroForestPart08 |
| H328 | pointwise | 3 | `1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LD---_0RC1LA` | 1 | `1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA` | `BB6.RosterMacro.G328_0_2.WeightedTransfer` | MacroForestPart08 |
| H333 | pointwise | 2 | `1RB0LB_1RC1LC_1LD1RE_---0LA_1LB0RF_1RA0LF` | 1 | `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` | `BB6.RosterMacro.G333_0_1.WeightedTransfer` | MacroForestPart08 |
| H333 | pointwise | 1 | `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` | 3 | `1RB0RF_1RC1LC_1LD1RA_---0LE_1RB0LB_1RE0LF` | `BB6.RosterMacro.G333_2_0.WeightedTransfer` | MacroForestPart08 |
| H337 | pointwise | 1 | `1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---` | 7 | `1RB0LB_0RC0LD_1LD1RE_0LA---_0RF0RD_0LA0RB` | `BB6.RosterMacro.G337_6_0.WeightedTransfer` | MacroForestPart09 |
| H337 | pointwise | 9 | `1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LE---` | 2 | `1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LA---` | `BB6.RosterMacro.G337_1_8.WeightedTransfer` | MacroForestPart09 |
| H337 | potential | 1 | `1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---` | 3 | `1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LA---` | `BB6.RosterMacro.G337_2_0.WeightedTransfer` | MacroPotentialNine |
| H337 | potential | 1 | `1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---` | 4 | `1RB0LB_0RC0LD_1LD1RE_0LA---_0RF1RB_0LA0RB` | `BB6.RosterMacro.G337_3_0.WeightedTransfer` | MacroPotentialNine |
| H337 | pointwise | 2 | `1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LA---` | 5 | `1RB0LB_0RC0LF_1LD1RE_0LA---_0RF0RD_0LA0RB` | `BB6.RosterMacro.G337_4_1.WeightedTransfer` | MacroForestPart09 |
| H337 | pointwise | 2 | `1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LA---` | 6 | `1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LD_0RD1RB` | `BB6.RosterMacro.G337_5_1.WeightedTransfer` | MacroForestPart09 |
| H337 | pointwise | 2 | `1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LA---` | 8 | `1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_0RC---` | `BB6.RosterMacro.G337_7_1.WeightedTransfer` | MacroForestPart09 |
| H341 | pointwise | 2 | `1RB1RD_0LC0LA_0RA1LC_1RA1LE_1RF0LD_---0RE` | 1 | `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE` | `BB6.RosterMacro.G341_0_1.WeightedTransfer` | MacroForestPart09 |
| H345 | pointwise | 1 | `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---` | 2 | `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RD---` | `BB6.RosterMacro.G345_1_0.WeightedTransfer` | MacroForestPart09 |
| H345 | pointwise | 1 | `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---` | 3 | `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LB---` | `BB6.RosterMacro.G345_2_0.WeightedTransfer` | MacroForestPart09 |
| H354 | potential | 4 | `1RB---_0LC1RE_---0LD_1RE1LD_1RA0RF_1LB1RF` | 6 | `1RB0LE_1RC0RF_1RD---_0LA1RB_1RB1LE_1LD1RF` | `BB6.RosterMacro.G354_5_3.WeightedTransfer` | MacroPotentialNine |
| H368 | pointwise | 1 | `1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE` | 2 | `1RB---_1LC0RF_1LD0RC_1LE1LC_1LA1LF_0LD1RB` | `BB6.RosterMacro.G368_1_0.WeightedTransfer` | MacroForestPart09 |
| H369 | pointwise | 1 | `1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---` | 3 | `1RB0RC_1LC1RE_0LE0LD_1LC0LD_0RA0RF_1RA---` | `BB6.RosterMacro.G369_2_0.WeightedTransfer` | MacroForestPart09 |
| H369 | pointwise | 2 | `1RB0RA_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LD---` | 6 | `1RB0RA_0RC0RA_0LD0LF_1LE0LB_1RA1LC_1LD---` | `BB6.RosterMacro.G369_5_1.WeightedTransfer` | MacroForestPart09 |
| H369 | pointwise | 4 | `1RB---_1RC0RE_1LD1RF_1LE0LD_0LF0LD_0RB0RA` | 7 | `1RB---_1RC0RD_1LD1RF_0LF0LE_1LD0LE_0RB0RA` | `BB6.RosterMacro.G369_6_3.WeightedTransfer` | MacroForestPart09 |
| H377 | pointwise | 3 | `1RB0RE_1LC0RA_1LA0LD_0RB---_0RF0LB_0LC1RE` | 1 | `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE` | `BB6.RosterMacro.G377_0_2.WeightedTransfer` | MacroForestPart09 |
| H377 | pointwise | 1 | `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE` | 2 | `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LC1RE` | `BB6.RosterMacro.G377_1_0.WeightedTransfer` | MacroForestPart09 |
| H381 | pointwise | 4 | `1RB0RF_1LC1LE_1RA1LD_0RB---_0LB0RA_1RE1LF` | 1 | `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` | `BB6.RosterMacro.G381_0_3.WeightedTransfer` | MacroForestPart09 |
| H383 | pointwise | 1 | `1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA` | 2 | `1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0LC_---0RA` | `BB6.RosterMacro.G383_1_0.WeightedTransfer` | MacroForestPart09 |
| H386 | pointwise | 1 | `1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF` | 2 | `1RB1RF_1RC---_1RD0RD_1LE1RC_1RA1LE_1RE0LF` | `BB6.RosterMacro.G386_1_0.WeightedTransfer` | MacroForestPart09 |
| H387 | pointwise | 1 | `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` | 2 | `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_1LE0LA` | `BB6.RosterMacro.G387_1_0.WeightedTransfer` | MacroForestPart10 |
| H392 | pointwise | 1 | `1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---` | 2 | `1RB0LC_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---` | `BB6.RosterMacro.G392_1_0.WeightedTransfer` | MacroForestPart10 |
| H395 | pointwise | 1 | `1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA` | 3 | `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RB---` | `BB6.RosterMacro.G395_2_0.WeightedTransfer` | MacroForestPart10 |
| H396 | pointwise | 1 | `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC` | 2 | `1RB1RE_1LC0RA_1RA0LD_1LC0LE_0LF0RA_---1RC` | `BB6.RosterMacro.G396_1_0.WeightedTransfer` | MacroForestPart10 |
| H399 | pointwise | 2 | `1RB0LE_0RC1RC_0RD1LA_1LD0LA_0LF1LC_---1RD` | 1 | `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` | `BB6.RosterMacro.G399_0_1.WeightedTransfer` | MacroForestPart10 |
| H409 | pointwise | 1 | `1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA` | 2 | `1RB0LD_0RC1LF_1LD1RC_1LE0RF_---1LA_1LF0LA` | `BB6.RosterMacro.G409_1_0.WeightedTransfer` | MacroForestPart10 |
| H410 | pointwise | 2 | `1RB1LE_1RC1RA_0LD0LB_1LE1LD_1RF0LA_---0RE` | 1 | `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` | `BB6.RosterMacro.G410_0_1.WeightedTransfer` | MacroForestPart10 |
| H411 | pointwise | 2 | `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_1RF1LB` | 1 | `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB` | `BB6.RosterMacro.G411_0_1.WeightedTransfer` | MacroForestPart10 |
| H414 | pointwise | 2 | `1RB1RC_1LA---_0RE1LD_1RF0LC_1RA1RF_1RE0LF` | 1 | `1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF` | `BB6.RosterMacro.G414_0_1.WeightedTransfer` | MacroForestPart10 |
| H418 | pointwise | 1 | `1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB` | 2 | `1RB1LA_1LC0RF_---0LD_1RE0LE_1LA0LB_1RA1RF` | `BB6.RosterMacro.G418_1_0.WeightedTransfer` | MacroForestPart10 |
| H421 | pointwise | 4 | `1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1LB---` | 2 | `1RB---_0RC1RB_1LC1RD_1RA0LE_1RB0LF_0RD1LF` | `BB6.RosterMacro.G421_1_3.WeightedTransfer` | MacroForestPart10 |
| H428 | pointwise | 2 | `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA0RF` | 1 | `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` | `BB6.RosterMacro.G428_0_1.WeightedTransfer` | MacroForestPart10 |
| H429 | pointwise | 1 | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---` | 4 | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RA---` | `BB6.RosterMacro.G429_3_0.WeightedTransfer` | MacroForestPart10 |
| H437 | pointwise | 4 | `1RB1RA_1RC1LB_1LD0RA_0RA0LE_---0LF_0RC0LB` | 2 | `1RB1RA_1RC1LB_1LD0RA_1LC0LE_---0LF_1RD0LB` | `BB6.RosterMacro.G437_1_3.WeightedTransfer` | MacroForestPart10 |
| H437 | pointwise | 2 | `1RB1RA_1RC1LB_1LD0RA_1LC0LE_---0LF_1RD0LB` | 3 | `1RB1RA_1RC1LB_1LD0RA_1RA0LE_---0LF_0RD0LB` | `BB6.RosterMacro.G437_2_1.WeightedTransfer` | MacroForestPart10 |
| H447 | pointwise | 2 | `1RB1RE_0LC0RE_1RD1LC_---1LA_1RA0LF_0RC1LE` | 1 | `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` | `BB6.RosterMacro.G447_0_1.WeightedTransfer` | MacroForestPart10 |
| H450 | pointwise | 6 | `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0LA_1LD---` | 2 | `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LB---` | `BB6.RosterMacro.G450_1_5.WeightedTransfer` | MacroForestPart10 |
| H450 | pointwise | 2 | `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LB---` | 3 | `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LD---` | `BB6.RosterMacro.G450_2_1.WeightedTransfer` | MacroForestPart10 |
| H450 | pointwise | 2 | `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LB---` | 4 | `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` | `BB6.RosterMacro.G450_3_1.WeightedTransfer` | MacroForestPart10 |
| H462 | pointwise | 1 | `1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC` | 2 | `1RB0RB_1LC1RA_0LE1LD_1RB1LF_---1LA_1LD0LC` | `BB6.RosterMacro.G462_1_0.WeightedTransfer` | MacroForestPart10 |
| H469 | pointwise | 1 | `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---` | 4 | `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0LC---` | `BB6.RosterMacro.G469_3_0.WeightedTransfer` | MacroForestPart11 |
| H477 | pointwise | 2 | `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1LB_1RA---` | 3 | `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0RB_1RA---` | `BB6.RosterMacro.G477_2_1.WeightedTransfer` | MacroForestPart11 |
| H478 | pointwise | 5 | `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LD_1RA---` | 4 | `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1LA_1RA---` | `BB6.RosterMacro.G478_3_4.WeightedTransfer` | MacroForestPart11 |
| H482 | pointwise | 1 | `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---` | 2 | `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LE---` | `BB6.RosterMacro.G482_1_0.WeightedTransfer` | MacroForestPart11 |
| H482 | pointwise | 1 | `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---` | 4 | `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LC---` | `BB6.RosterMacro.G482_3_0.WeightedTransfer` | MacroForestPart11 |
| H483 | pointwise | 1 | `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` | 2 | `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF1RC_1LF0LA` | `BB6.RosterMacro.G483_1_0.WeightedTransfer` | MacroForestPart11 |
| H491 | pointwise | 1 | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---` | 3 | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RB---` | `BB6.RosterMacro.G491_2_0.WeightedTransfer` | MacroForestPart11 |
| H493 | pointwise | 1 | `1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB` | 2 | `1RB0LD_1RC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB` | `BB6.RosterMacro.G493_1_0.WeightedTransfer` | MacroForestPart11 |
| H497 | pointwise | 5 | `1RB1RD_1LC0LC_0RD0LB_1RF1LE_0RB---_0RA1RC` | 1 | `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC` | `BB6.RosterMacro.G497_0_4.WeightedTransfer` | MacroForestPart11 |
| H497 | pointwise | 1 | `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC` | 6 | `1RB1RF_1LC0LC_0RD0LB_1RE0LC_0RA1RC_1RE---` | `BB6.RosterMacro.G497_5_0.WeightedTransfer` | MacroForestPart11 |
| H497 | pointwise | 1 | `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC` | 4 | `1RB1RF_1LC0LC_0RD0LB_1RE1RE_0RA1RC_1RE---` | `BB6.RosterMacro.G497_3_0.WeightedTransfer` | MacroForestPart11 |
| H506 | pointwise | 2 | `1RB1RE_1LC1RF_1LA0LD_1LE1RD_0RA0LC_0LA---` | 3 | `1RB1RE_1LC1RF_1LA0LD_1LE1RD_0RA0LC_0RA---` | `BB6.RosterMacro.G506_2_1.WeightedTransfer` | MacroForestPart11 |

## Canonical37 parent/address join is deliberately pending

The group IDs `H001–H515` are community-equivalence group IDs, **not** Canonical37 parent IDs. The existing advisory crosswalk reports that 102 community groups span multiple reconstructed parent rows. Therefore parent/address routing must be done per literal, never inferred from group membership.

Agent19 owns the community-to-Canonical37 crosswalk; Agent40 owns the authenticated source-closed Canonical37 export. The parent and address fields for these 181 edges remain unjoined until that export is available and exact table identity, ordered first-use address, and leaf path are checked. The reconstructed advisory map is not an authenticated membership theorem and cannot be consumed as a Cover. Agent28's separate cross-group candidate search is distinct from this within-group forest.

## Reproduction and source pins

The crosswalk is a deterministic join of:

- `macro-forest.json`, Git blob `f1ae98317a8e3b9910a819a3d5561432878b3451`: 506 groups, 865 input occurrences, 684 selected occurrences, 181 edges.
- `community-input-index.json`, Git blob `907d23fc05411817eaa80a60fe53a8577eb37d53`: 515 group IDs and 1,094 exact literal views, positionally aligned with the pinned community input.
- `MacroForestPart01.lean` through `MacroForestPart11.lean`: 173 pointwise theorem namespaces.
- `MacroPotentialNine.lean`, Git blob `38339fc12bf80066047a686590f5739916a0cdb1`: nine potential theorem namespaces; eight are consumed by this forest. `G497_0_1` is retained in the module but is not an edge in the current forest and is not counted in the 181 reductions.

For each forest edge `{group, from, to}`, resolve the source as `members[j=to]`, the target as `members[j=from]`, and the theorem as `G{group}_{from}_{to}.WeightedTransfer`. Verify both literal positions against the same `community-input-index.json` group and resolve the theorem namespace in the appropriate Lean module. The current mapping check found **zero endpoint or theorem-namespace mismatches**.

Core proof files: `MacroCertificate.lean` (finite certificate checker), `MacroPotential.lean` (all-time potential transport), `MacroWeighted.lean` (weighted-bound adapter), `MacroForestCore.lean` (kernel-decidable membership coverage), `MacroRosterReduction.lean`, `PrimitiveRosterReduction.lean`, and `CombinedRosterReduction.lean`.

## Advisory Canonical37 parent mapping of the macro edges

A second, per-literal join was run for all **308 distinct endpoint tables** in the 181-edge forest. It uses the existing `community-canonical37-advisory.cjs` method: compare each literal against the reconstructed Canonical37 partial tables under all 24 permutations of C/D/E/F (A and B fixed), then require an exact blank-root first-use address-path match. Source blobs: `canonical-124.json` `3a131a18edd89b56bf7f8cf9cd6229961652829f`, `canonical40-raw-index-audit.json` `cff29b7847e7c45174af54e08fb31b864e989261`, and `community-input-index.json` `907d23fc05411817eaa80a60fe53a8577eb37d53`. All 308 endpoints received exactly one parent candidate; each candidate had six agreeing permutation witnesses. This is **advisory reconstruction**, not an authenticated source export or a Lean membership theorem.

Of the 181 weighted edges, **32 cross parent rows** and 149 stay within one parent. The 32 cross-parent edges form 17 directed parent pairs:

| Directed parent pair (bound premise → transferred conclusion) | Edges |
|---|---:|
| Raw10 → Raw8 | 6 |
| Raw8 → Raw10 | 6 |
| Raw0 → Raw8 | 4 |
| Raw0 → Raw10 | 3 |
| Raw11 → Raw8 | 1 |
| Raw8 → Raw9 | 1 |
| Raw8 → Raw139 | 1 |
| Raw10 → Raw2 | 1 |
| Raw6 → Raw13 | 1 |
| Raw10 → Raw4 | 1 |
| Raw4 → Raw9 | 1 |
| Raw8 → Raw6 | 1 |
| Raw8 → Raw140 | 1 |
| Raw140 → Raw10 | 1 |
| Raw10 → Raw140 | 1 |
| Raw2 → Raw10 | 1 |
| Raw10 → Raw13 | 1 |

| Community group | Kind | Known-bound source parent/address | Transferred target parent/address | Lean theorem |
|---|---|---|---|---|
| H031 | pointwise | Raw10 (B0=1LC) | Raw8 (B0=0LC) | `BB6.RosterMacro.G31_1_7.WeightedTransfer` |
| H031 | potential | Raw8 (B0=0LC) | Raw10 (B0=1LC) | `BB6.RosterMacro.G31_17_5.WeightedTransfer` |
| H045 | pointwise | Raw11 (B0=1RC,0LA) | Raw8 (B0=0LC) | `BB6.RosterMacro.G45_0_2.WeightedTransfer` |
| H045 | pointwise | Raw8 (B0=0LC) | Raw9 (B0=0RC) | `BB6.RosterMacro.G45_1_0.WeightedTransfer` |
| H070 | pointwise | Raw10 (B0=1LC) | Raw8 (B0=0LC) | `BB6.RosterMacro.G70_8_19.WeightedTransfer` |
| H070 | pointwise | Raw0 (B0=0LA) | Raw10 (B0=1LC) | `BB6.RosterMacro.G70_24_14.WeightedTransfer` |
| H070 | pointwise | Raw0 (B0=0LA) | Raw8 (B0=0LC) | `BB6.RosterMacro.G70_27_14.WeightedTransfer` |
| H070 | pointwise | Raw0 (B0=0LA) | Raw10 (B0=1LC) | `BB6.RosterMacro.G70_33_14.WeightedTransfer` |
| H070 | pointwise | Raw8 (B0=0LC) | Raw10 (B0=1LC) | `BB6.RosterMacro.G70_37_8.WeightedTransfer` |
| H070 | pointwise | Raw0 (B0=0LA) | Raw10 (B0=1LC) | `BB6.RosterMacro.G70_16_41.WeightedTransfer` |
| H070 | pointwise | Raw10 (B0=1LC) | Raw8 (B0=0LC) | `BB6.RosterMacro.G70_44_15.WeightedTransfer` |
| H070 | pointwise | Raw8 (B0=0LC) | Raw10 (B0=1LC) | `BB6.RosterMacro.G70_9_8.WeightedTransfer` |
| H103 | pointwise | Raw8 (B0=0LC) | Raw139 (B0=1RC,1LD) | `BB6.RosterMacro.G103_1_0.WeightedTransfer` |
| H131 | pointwise | Raw10 (B0=1LC) | Raw2 (B0=1LA) | `BB6.RosterMacro.G131_1_0.WeightedTransfer` |
| H133 | pointwise | Raw6 (B0=1LB) | Raw13 (B0=1RC,1LA) | `BB6.RosterMacro.G133_0_1.WeightedTransfer` |
| H139 | pointwise | Raw8 (B0=0LC) | Raw10 (B0=1LC) | `BB6.RosterMacro.G139_18_3.WeightedTransfer` |
| H139 | pointwise | Raw10 (B0=1LC) | Raw4 (B0=0LB) | `BB6.RosterMacro.G139_21_11.WeightedTransfer` |
| H172 | pointwise | Raw4 (B0=0LB) | Raw9 (B0=0RC) | `BB6.RosterMacro.G172_1_0.WeightedTransfer` |
| H177 | pointwise | Raw8 (B0=0LC) | Raw10 (B0=1LC) | `BB6.RosterMacro.G177_8_0.WeightedTransfer` |
| H192 | pointwise | Raw10 (B0=1LC) | Raw8 (B0=0LC) | `BB6.RosterMacro.G192_11_3.WeightedTransfer` |
| H192 | pointwise | Raw10 (B0=1LC) | Raw8 (B0=0LC) | `BB6.RosterMacro.G192_9_13.WeightedTransfer` |
| H192 | pointwise | Raw10 (B0=1LC) | Raw8 (B0=0LC) | `BB6.RosterMacro.G192_19_6.WeightedTransfer` |
| H192 | pointwise | Raw8 (B0=0LC) | Raw10 (B0=1LC) | `BB6.RosterMacro.G192_8_22.WeightedTransfer` |
| H226 | pointwise | Raw8 (B0=0LC) | Raw6 (B0=1LB) | `BB6.RosterMacro.G226_2_1.WeightedTransfer` |
| H265 | pointwise | Raw0 (B0=0LA) | Raw8 (B0=0LC) | `BB6.RosterMacro.G265_1_0.WeightedTransfer` |
| H265 | pointwise | Raw0 (B0=0LA) | Raw8 (B0=0LC) | `BB6.RosterMacro.G265_2_0.WeightedTransfer` |
| H265 | potential | Raw0 (B0=0LA) | Raw8 (B0=0LC) | `BB6.RosterMacro.G265_8_0.WeightedTransfer` |
| H354 | potential | Raw8 (B0=0LC) | Raw140 (B0=1RC,1RD) | `BB6.RosterMacro.G354_5_3.WeightedTransfer` |
| H368 | pointwise | Raw140 (B0=1RC,1RD) | Raw10 (B0=1LC) | `BB6.RosterMacro.G368_1_0.WeightedTransfer` |
| H386 | pointwise | Raw10 (B0=1LC) | Raw140 (B0=1RC,1RD) | `BB6.RosterMacro.G386_1_0.WeightedTransfer` |
| H414 | pointwise | Raw2 (B0=1LA) | Raw10 (B0=1LC) | `BB6.RosterMacro.G414_0_1.WeightedTransfer` |
| H493 | pointwise | Raw10 (B0=1LC) | Raw13 (B0=1RC,1LA) | `BB6.RosterMacro.G493_1_0.WeightedTransfer` |

### Raw8 ↔ Raw10 two-parent candidate

Twelve of the 32 cross-parent edges connect Raw8 and Raw10: six transfer Raw8 → Raw10 and six transfer Raw10 → Raw8. These are additional macro edges, distinct from the two primitive rooted edges already used in Agent49's Raw8/Raw10 pilot. The common root prefix is `A0=1RB`; the Raw8 address is `B0=0LC`, and the Raw10 address is `B0=1LC`.

| Group | Kind | Known-bound source parent | Source literal index | Source literal | Transferred target parent | Target literal index | Target literal | Lean theorem |
|---|---|---|---:|---|---|---:|---|---|
| H031 | pointwise | Raw10 | 8 | `1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---` | Raw8 | 2 | `1RB0LB_0LC0RE_0RE0LD_1LA1LB_1RF---_1LC0RB` | `BB6.RosterMacro.G31_1_7.WeightedTransfer` |
| H031 | potential | Raw8 | 6 | `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RF_0RB---` | Raw10 | 18 | `1RB---_1LC0RF_0RA0LD_1LE1LF_1RB0LF_0LC0RA` | `BB6.RosterMacro.G31_17_5.WeightedTransfer` |
| H070 | pointwise | Raw10 | 20 | `1RB---_1LC0RF_0RA0LD_1LE1LA_0RD0LF_0LC0RF` | Raw8 | 9 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---` | `BB6.RosterMacro.G70_8_19.WeightedTransfer` |
| H070 | pointwise | Raw8 | 9 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---` | Raw10 | 38 | `1RB---_1LC0RF_0RA0LD_1LE1LA_1RB0LF_0LC0RF` | `BB6.RosterMacro.G70_37_8.WeightedTransfer` |
| H070 | pointwise | Raw10 | 16 | `1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LC---` | Raw8 | 45 | `1RB---_0LC0RE_0RE0LD_1LE1LA_1RF0LB_1LC0RB` | `BB6.RosterMacro.G70_44_15.WeightedTransfer` |
| H070 | pointwise | Raw8 | 9 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---` | Raw10 | 10 | `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RF` | `BB6.RosterMacro.G70_9_8.WeightedTransfer` |
| H139 | pointwise | Raw8 | 4 | `1RB0LD_0LC1RE_1LA0RD_0RB0LC_0LE0RF_1RC---` | Raw10 | 19 | `1RB0LE_1LC0RE_0RC0LD_1LA---_0LF0RA_0RA1LC` | `BB6.RosterMacro.G139_18_3.WeightedTransfer` |
| H177 | pointwise | Raw8 | 1 | `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` | Raw10 | 9 | `1RB---_1LC0RF_0RA0LD_1LE1RB_1RB0LF_0LC0RA` | `BB6.RosterMacro.G177_8_0.WeightedTransfer` |
| H192 | pointwise | Raw10 | 4 | `1RB---_1LC0LA_1RF0LD_0LE0RD_0RC0LB_1LE0RD` | Raw8 | 12 | `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RD---` | `BB6.RosterMacro.G192_11_3.WeightedTransfer` |
| H192 | pointwise | Raw10 | 14 | `1RB1RF_1LC0LA_1RE0LD_0RE0LB_1LF0RA_0RD---` | Raw8 | 10 | `1RB0LE_0LC0RD_1LA0LD_1RC1RF_0RB0LC_0RE---` | `BB6.RosterMacro.G192_9_13.WeightedTransfer` |
| H192 | pointwise | Raw10 | 7 | `1RB---_1LC0LA_1RF0LD_0LE0RC_0RC0LB_1LE0RD` | Raw8 | 20 | `1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RD---` | `BB6.RosterMacro.G192_19_6.WeightedTransfer` |
| H192 | pointwise | Raw8 | 23 | `1RB0LF_0LC---_0LA0RD_1RE0RF_1LA0RC_1LD1LB` | Raw10 | 9 | `1RB0RD_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---` | `BB6.RosterMacro.G192_8_22.WeightedTransfer` |

The parent-level Raw8/Raw10 graph is bidirectional. Do **not** infer that both parent obligations can be removed: choose a one-way cut or retain an independent premise per strongly connected component. The source-bound direction in every row is explicit; a parent-level edge is not a leaf-level consumer.

**Residual leaf destinations remain pending.** These addresses identify parent candidates, not current residual boxes. Agent49 should test the 12 Raw8/Raw10 endpoint literals against the current `raw8Remainder` and Raw10 remainder consumer, report the exact residual-box signature or existing checked cylinder for each endpoint, and choose a one-way subcut. Agent19 should replace these advisory parent candidates with the authenticated Agent40 export and join each literal to its exact current leaf path. Until that is done, no target leaf is claimed discharged.

### Current residual-box destinations for the Raw8/Raw10 candidates

The exact current box lists were reconstructed using the same first-mismatch `subtractMany` semantics in `BoxComplement.lean`, with the source-defined certificate order. The reconstruction matches the Lean list lengths: Raw8 has 68 SideWitness cylinders and 208 remainder boxes; Raw10 has 65 SideWitness cylinders plus the held, cycle, and halt cylinders and 41 remainder boxes. The 12 endpoints match none of the corresponding certificates and each fits exactly one residual box.

| Community group | Transfer direction | Lean theorem | Source residual box (0-based) | Target residual box (0-based) |
|---|---|---|---:|---:|
| H031 | 8→10 | `BB6.RosterMacro.G31_17_5.WeightedTransfer` | 0 (10 free slots) | 16 (9 free slots) |
| H070 | 8→10 | `BB6.RosterMacro.G70_37_8.WeightedTransfer` | 0 (10 free slots) | 16 (9 free slots) |
| H070 | 8→10 | `BB6.RosterMacro.G70_9_8.WeightedTransfer` | 0 (10 free slots) | 16 (9 free slots) |
| H139 | 8→10 | `BB6.RosterMacro.G139_18_3.WeightedTransfer` | 0 (10 free slots) | 36 (8 free slots) |
| H177 | 8→10 | `BB6.RosterMacro.G177_8_0.WeightedTransfer` | 0 (10 free slots) | 16 (9 free slots) |
| H192 | 8→10 | `BB6.RosterMacro.G192_8_22.WeightedTransfer` | 0 (10 free slots) | 16 (9 free slots) |
| H031 | 10→8 | `BB6.RosterMacro.G31_1_7.WeightedTransfer` | 16 (9 free slots) | 0 (10 free slots) |
| H070 | 10→8 | `BB6.RosterMacro.G70_8_19.WeightedTransfer` | 16 (9 free slots) | 0 (10 free slots) |
| H070 | 10→8 | `BB6.RosterMacro.G70_44_15.WeightedTransfer` | 16 (9 free slots) | 0 (10 free slots) |
| H192 | 10→8 | `BB6.RosterMacro.G192_11_3.WeightedTransfer` | 16 (9 free slots) | 0 (10 free slots) |
| H192 | 10→8 | `BB6.RosterMacro.G192_9_13.WeightedTransfer` | 16 (9 free slots) | 0 (10 free slots) |
| H192 | 10→8 | `BB6.RosterMacro.G192_19_6.WeightedTransfer` | 16 (9 free slots) | 0 (10 free slots) |

All six Raw8→Raw10 source literals lie in `raw8Remainder[0]` (10 free slots). Five Raw10 targets lie in `raw10RemainderWithCycleAndHalt[16]` (9 free slots); the remaining target lies in `[36]` (8 free slots). The reverse six edges map from Raw10 box 16/36 into Raw8 box 0. These are **points inside broad residual rectangles, not current singleton one-halt leaves**. Isolating each point would require refining the containing rectangle; the resulting first-mismatch complement may create additional sibling boxes. Consequently these 12 transfers do not yet yield a net reduction in open-box obligations, and must not be presented as an already-consumable paired Cover cut.

This is a computational routing result, not yet a kernel-checked membership theorem. The source files are `SideWitnessCore.lean` (`ac7d46305493540f177cd483a5836b7f85de5776`), `MultiParentBoxBridge.lean` (`2016b916c4bfa5a28769b0e7648abf363ef96ef5`), `Raw10FixedLeaves.lean` (`1c1c5880b454ce24b39ff22d495305cfa2dc554a`), `CrossRouteHeldLeaf.lean` (`719b8058d886d2f5e4496bb38f4cd032cf1bf7a6`), `Raw10BoxCombinedConsumer.lean` (`cb494293ad7a113ee1e3aafda55e757c8ef7c433`), and `BoxComplement.lean` (`114248587dca1e64bfe9394395def864295a2078`). A future consumer must prove the exact `Fits`/membership facts and preserve every other residual box.

## Limitations

- The 181 macro edges are within the 506 retained community groups; they are not the separate cross-group search.
- The potential module contains one unused ninth candidate; no reduction is credited for it.
- Parent/address candidates and exact residual leaf destinations have not been attached to the edges.
- The 684 selected weighted bounds remain independent obligations until further source-accepted reductions or actual machine Covers are supplied.
- No claim is made that the 1,073 community literal views exhaust all six-state machines or all 37 Canonical37 parent obligations.
