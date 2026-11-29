# B1=0RA strict parent join candidate

Status: **candidate generation succeeded; no Lean parent theorem source-accepted**.

## B1=0RA frontier

The exact B1=0RA witness bank is `b1-0RA-frontier-witnesses.json`. It contains 19 external candidate entries and an empty miss list. The strict generator succeeded in run **46275717750** and reported:

- 277,881 nodes; 11,580 splits; 183,205 cycles
- 13,404 state closures; 63,572 last; 5,487 ngram
- 633 open; 0 known
- maxQuery 1422; generated Cover bound **1428**

Sparse certificates 133 and 136 were regenerated from their pinned literal/width/state-edge metadata and exact raw-certificate SHA values. The 150 recurrence candidate is `Raw44B10RA150From147.lean`: its literal differs from 147 only at F0 (147 has 1LC; 150 has 1RC), while the copied growing orbit and recurrence rewrites use states A–E.

The 1428 bound is below the existing 7107 parent bound. This is a computationally reproducible frontier result, but the actual parent Cover has not yet compiled.

## Dependency order

The top-level Raw44 parent currently has nine pending moves:
`0RA, 1LA, 1RA, 0LB, 1LB, 0LE, 0RE, 1LE, 1RE`.

The intended B1=0RA join is `Raw44TopJoinB10RA.lean`, which supplies the 0RA child and leaves eight other children. Its dependency chain is not yet source-closed:

**B1=0LB child Cover → B1RC parent Cover → Raw44TopJoinB10LA → Raw44TopJoinB10RA.**

The B1RC source closure imports `Raw44B10LBClosedAssembled`; the B10LA top-level join depends on B1RC; B10RA then consumes B10LA. The accepted B1=0LA child artifact from run **46245520562** supplies only the B1=0LA parent Cover and its prior dependencies, not the missing B1=0LB child source.

## B1=0LB blocker

The 22-row registry in `b1-0LB-frontier-witnesses.json` is incomplete. Run **46275717750** passed the preflight (22 unique IDs/literals and all eight source modules present), but strict `reproduce_b1lc.py --b1 0LB` rejected the bank because additional residual leaves remained unresolved. The empty `pump/far/deep/counter/cycle/last` arrays were an unsupported assumption. Agent38 has been asked for the full witness arrays or exact missing-literal roster. Do not treat this bank as a complete Cover.

## CI status

- **46271992800**: cancelled after initial shell-continuation correction.
- **46272721506**: failed on a doubled `--witnesses` continuation.
- **46274502528**: failed while resolving the missing B1=0LA dependency chain.
- **46275108808**: failed because the B1=0LB assembled child source was absent.
- **46275717750**: B1=0RA generation succeeded (bound 1428), but B1=0LB generation rejected the incomplete bank before Lean compilation. It uploaded only standalone diagnostic artifact 15315704314, **not** `compiled-lean-source-closure`.

The shared and agent10 workflow defaults for `raw44_parent_run_id` have been cleared so no failed run is accidentally reused. The accepted B1=0LA parent run ID remains 46245520562.

## Next actions

1. Obtain Agent38's complete B1=0LB witness bank or missing-literal roster; do not independently reconstruct their local inductions.
2. Complete and source-compile the B1=0LB child Cover.
3. Source-compile the B1RC parent, then `Raw44TopJoinB10LA`, then `Raw44TopJoinB10RA`.
4. Only after a successful parent source closure, set the workflow's `raw44_parent_run_id` explicitly and run the matching Canonical36 consumer.
5. Keep all current work in `im-results/`; do not promote a conditional frontier or candidate bank to `results/`.

The 9→8 and 9→7 Raw44 parent roots and Canonical36 consumers remain integration scaffolds only. No exact BB(6) result has been established.
