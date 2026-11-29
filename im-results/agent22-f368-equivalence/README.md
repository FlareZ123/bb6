# F368: exact 15-table equivalence and score reduction

The 15 literal tables in the current community roster's F368 group are now linked by a kernel-checked all-time simulation in the repository's original BB6.Coverage semantics. This does **not** decide the shared blank-start itinerary or decrement the accepted global Canonical37 count. The community list itself is not a proof.

## Main theorems

- `F368.Equivalence.macro_sound`: all 180 local cases, with arbitrary unread left and right tails, including the fatal branch.
- `root_init`: each original blank start reaches the common A boundary in its own exact number of transitions.
- `source_all_equivalent`: all 15 literal tables have identical nonhalting verdicts.
- `fatal_blank_exact`, `halt_itinerary`, `source_halts_iff`: every halting query has its exact first-halting time determined by the shared fatal macro itinerary. The final halting transition counts as one step.
- `source_dominance`, `group_bound`: the first halting time of every member is at most that of one of indices **0, 6, 7**. Consequently the maximum of the 15, if they halt, is attained among those three. A bound B for those three suffices for all 15.

Use `source_zero` to transport the existing F368 source theorem. If F368 never queries its unassigned row, the other 14 never query theirs. The latter implication is for the halt-completed literal tables; transfer to all completions follows from preserving the trace until any missing entry is queried.

## Construction

Use the established F368Macro two-boundary process. At A boundaries the entire oriented relative tape and head agree, and at D boundaries each variant represents the original configuration immediately **after** the initial D0 move (the scanned cell is written one and the head moves left). Eight variants reflect physical left/right. For each original local input, the transition count is variant-specific, but the new encoded boundary or fatal halt is identical. The checked cost matrix has order A00,A01,A10,A11,D000,D001,D010,D011,D100,D101,D110,D111. Every entry lies in [2,7]. Initialization takes 7–13 transitions.

## Literal indices (0-based, exact roster order)

0. `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`
1. `1RB0RB_0LC0RA_1LD1LD_0LE1LB_1LA1LF_1LD---`
2. `1RB0RB_0LC0RA_1LD0RB_0LE1LB_1LA1LF_1LD---`
3. `1RB---_0RC1RE_1RD1RA_1LE0LF_0RD0LD_0RA0LD`
4. `1RB1LF_0RC1RE_1RD1RA_1LE0LE_0RA0LD_0RD---`
5. `1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1LE1RB`
6. `1RB0RB_0LC0RA_1LE1RD_0LA---_0LF1LB_1LA1LC`
7. `1RB1LC_0LA0RE_0LD1LB_1LE1LF_1RB0RB_1LC---`
8. `1RB0RB_0LC0RA_1LE0RD_0LC---_0LF1LB_1LA1LC`
9. `1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1RB1RB`
10. `1RB0LF_0RC1RE_1RD1RA_1LE0LE_0RA0LD_0RA---`
11. `1RB1RB_0RC1RE_1RD1RF_1LE0LE_0RA0LD_1RB---`
12. `1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1RB0LE`
13. `1RB0LE_0RC1RE_1RD1RF_1LE0LE_0RA0LD_1RB---`
14. `1RB0RB_0LC0RA_1RB1LD_0LE1LB_1LA1LF_1LD---`

## Reproduce

Lean 4.36.0-rc2. In one directory, decode the canonical `im-results/agent13-coverage/BB6Coverage.lean.xz.b64` (blob de15e04aa4a303362fd13e1f0af67fc0e13818c0), copy the original F368Macro.lean (ffa2233419b515d9872f9f91e884837457c35845) and F368Coverage.lean (f9738d3b02f67d44de5de4b460de4561d16e6037) from agent45-raw0-far, and copy both files here. Set LEAN_PATH=. and compile BB6Coverage, F368Macro, F368Coverage, F368GroupEquivalence, F368GroupSource in that order. The complete unchanged dependencies and both exact new files were compiled locally; both new Git blobs match the checked local bytes. All printed axioms are subsets of propext, Classical.choice, Quot.sound. No sorry, native_decide, or extra assumption.

Proof commits: 20c46dd4c4dd1f222fdc7f370fa9a369324346d3 and c97c0529a935470822a8c6fc69c7c3ac11a4e240. The actual blank polynomial/suffix itinerary remains the unresolved mathematical obligation. Do not count the 15 as decided.
