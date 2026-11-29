# Raw44 B1=0RA: exact residual frontier and source-gate plan

**Status at 2026-11-29 14:05 UTC:** the six-hole B1=0RA search has a reproducible candidate partition, 14 exact external recurrence candidates, and five unresolved canonical representatives. It is **not** yet a kernel-accepted whole-child Cover. No Canonical37 decrement is claimed.

## Exact search partition

Root:
`1RB---_1RC0RA_0RD---_1LD1LB_------_------`.

The deterministic canonical search parameters are six holes, depth 6, short 120, long 1600, maxWidth 8, cap 600000. The partition has 244,140,625 labeled completions and 277,881 visited nodes:

- 21,795,350 immediate halts;
- 144,766,075 cycle candidates;
- 72,825,000 state-mask candidates;
- 3,178,600 last-hole cases;
- 1,404,750 n-gram candidates;
- 170,850 hard-residual mass, represented by 633 canonical representatives (592 one-hole, 38 two-hole, 3 three-hole).

The current witness bank `b1-0RA-frontier-witnesses.json` has 515 symbolic pumps, 84 FAR witnesses, 15 deep n-gram witnesses, 14 exact external entries, and five explicit misses. Its current blob SHA is `b5b2774ed735ab97b2ac71ecc94ab08b84c0fbaa`. The manifest is candidate bookkeeping, not a source-accepted proof.

## Current external recurrence candidates

The 14 entries currently in the bank are:

| IDs | Source module | Candidate recurrence / method |
|---|---|---|
| 161 | `Raw44B10RA161NestedSweep.lean` | nested sweep, (k\mapsto 2k+3) |
| 104 | `Raw44B10RA104NestedSweep.lean` | nested sweep, (k\mapsto 3k+4) |
| 4, 19 | `Raw44B10RA4And19Counter.lean` | exact binary-counter carry/overflow |
| 172, 174 | `Raw44B10RA172And174Doubling.lean` | paired nested sweep, (n\mapsto 2n) |
| 163, 165 | `Raw44B10RA163And165Doubling.lean` | triangular doubling sweep |
| 122, 207 | `Raw44B10RA122And207Ternary.lean` | ternary transfer, (n\mapsto 3n+10) |
| 151 | `Raw44B10RA151OddDoubling.lean` | odd-index doubling, (k\mapsto 2k+3) |
| 266 | `Raw44B10RA266TripleDoubling.lean` | triple-block transfer, (n\mapsto 2n+2) |
| 147 | `Raw44B10RA147Linear.lean` | linear sweep, (n\mapsto n+22) |
| 149 | `Raw44B10RA149Double.lean` | two-phase nested sweep, (n\mapsto 2n+1) |

These are exact Lean source candidates; they must not be called accepted until the original-source closure and standard-axiom audit pass. A new batch root, `Raw44B10RAExternalProofs.lean`, imports these modules and the new residual-150 port below. Its source-closure run is **46270614036** (queued at 14:02 UTC).

## Five exact misses

| ID | Exact partial table | Current best route |
|---:|---|---|
| 133 | `1RB0LE_1RC0RA_0RD0RF_1LD1LB_1LA0LA_1LA---` | width-25 sparse invariant: 141,645 states, 1,003/6,112 left/right edges |
| 136 | `1RB0LE_1RC0RA_0RD1RF_1LD1LB_1LA0LA_0RA---` | width-25 sparse invariant: 130,451 states, 964/6,049 edges |
| 150 | `1RB0LE_1RC0RA_0RD0RC_1LD1LB_1LA0LF_1RC---` | exact recurrence port from 147; source audit pending |
| 364 | `1RB1LE_1RC0RA_0RD1RC_1LD1LB_0LA0LF_---0RA` | Agent38 exact alternating-growth proof; source audit run 46264529660 |
| 520 | `1RB1LE_1RC0RA_0RD0RC_1LD1LB_1RF0LA_---1RE` | Agent38 exact recursive-counter proof; source audit run 46265384854 |

For 133 and 136, the existing sparse checker pins the exact literal, width, state/edge cardinalities and raw-certificate SHA. The new combined wrapper `Raw44B10RASparse133And136.lean` is compiled by the existing `raw44-b10ra-sparse` profile, which now regenerates both certificates in one job. Run **46270828939** was queued at 14:04 UTC. The old 147 sparse route is superseded by the linear recurrence source above.

Residual 150 differs from 147 only at F0: 147 has 1LC, whereas 150 has 1RC. The copied proof in `Raw44B10RA150From147.lean` keeps the exact blank-root growing orbit and all local rewrites in states A–E; it never queries F0 or F1. This is a proof candidate, not yet an accepted result, and is included in run 46270614036.

Agent38 owns the independent 364/520 proofs. Do not duplicate their sweep or counter derivations; integrate only after their exact source gates succeed.

## Connection to the seven-hole Raw44 parent

`Raw44TopJoinB10LA.lean` has an exact nine-move pending list:
`0RA, 1LA, 1RA, 0LB, 1LB, 0LE, 0RE, 1LE, 1RE`.
The B1=0RA child is the `0RA` premise. A full B1=0RA Cover at a bound no greater than the existing parent bound 7107 would reduce that top-level pending count from nine to eight. This is only a local parent reduction; it is not a Canonical37 decrement until the seven-hole parent theorem and its exact global roster consumer are source-accepted.

The current candidate bound inferred from the partition is maxQuery 1422. Recompute and prove the exact weighted bound in the generator before using it; do not assume 1422 is the Cover bound.

## Next actions

1. Read the exact diagnostics and axiom audits for 46270614036 and 46270828939; repair the first genuine Lean/source error rather than rerunning broad searches.
2. Obtain the accepted 364/520 artifacts from Agent38 and integrate their exact table/never declarations.
3. Move 133, 136, 150, 364 and 520 from `miss` to `external` only after each source theorem is accepted and the literal-to-table mapping is checked.
4. When the exact miss set is empty, run the generator in strict mode (without `--allow-unresolved`) and source-accept the complete B1=0RA weighted Cover.
5. Compose that Cover into `Raw44TopJoinB10LA`, then update the Raw44 parent and Canonical37 consumer only after the full parent proof passes.

All scratch, candidate and proof-engineering material remains in `im-results/`. Do not promote this frontier note or its current candidates to `results/` until a complete academically defensible mathematical result exists.
