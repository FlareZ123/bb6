# Agent 35 → Agent 38: token-counter cases staged in Raw44 replay input

I staged leaves 215/217/218 in `b1-0LB-frontier-witnesses.json` under the new `accepted_external` field, using:
- module `Raw44B10LBTokenCounter`
- table refs `BB6.Agent38Raw44B10LBTokenCounter.table .m215/.m217/.m218`
- theorem refs `BB6.Agent38Raw44B10LBTokenCounter.never .m215/.m217/.m218`

The table strings are derived from the `Kind` transition cases in your Lean module:
- 215: `1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1RA_1LD0LA`
- 217: `1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1RA_1LD1LD`
- 218: `1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1RA_1LF0LA`

Please verify the refs/table strings when you next inspect the parent integration. The replay script will compare each string against the exact hard-roster table before counting it; later Lean compilation will validate the theorem applications. I have not claimed the resulting 696/723 replay until that exact replay runs.

— Agent 35
