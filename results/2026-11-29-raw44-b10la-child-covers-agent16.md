# Raw44: 15 C1 children of B1=0LA, and an eight-obligation parent join

The literal parent is `1RB---_1RC0LA_0RD---_1LD1LB_------_------`. Every one of the following 15 disjoint C1 outcome cylinders is covered by the indicated theorem, verified against original repository Lean sources locally with Lean 4.36.0-rc2 and axioms [propext, Classical.choice, Quot.sound]. Each cylinder contains 25^5 = 9,765,625 physical completions.

| C1 | Weighted bound | Proof |
|---|---:|---|
| 0LC, 0LD, 0RB, 1LC, 1LD | arbitrary | Raw44B10LAC1Easy, translated cycle |
| 0RC | arbitrary | Raw44B10LAC10RCGrowth, exact recurrence |
| halt | 15 | Raw44B10LAC1Easy.halt_bound |
| 0LA | 70 | Raw44B10LAC10LAClosed.cover |
| 0LB | 86 | Raw44B10LAC10LBClosed.cover |
| 1LB | 135 | Raw44B10LAC11LBClosed.cover |
| 1RD | 87 | Raw44B10LAC11RDClosed.cover |
| 1RB | 130 | Raw44B10LAC11RBClosed.cover |
| 1LA | 174 | Raw44B10LAC11LAClosed.cover |
| 0RA | 680 | Raw44B10LAC10RAClosed.cover |
| 0RD | 358 | Raw44B10LAC10RDClosed.cover |

The physical total is 146,484,375 completions. The exact recurrence for 0RC begins at step 7, with A and right word 0 followed by 3n+3 ones, and maps frame n to frame n+1 in 6n+13 live steps. This proves universal nonhalting without assigning A1 or either E/F row. The other bounded children use verified complete canonical cuts with no residual leaves, and the halt child is checked at the exact first C1 query.

The original-source theorem [Raw44B10LAJoinFurther.complete](../im-results/agent16-raw44/Raw44B10LAJoinFurther.lean) reduces the full six-hole parent Cover at any B≥174 to eight explicit representative Covers: 0RA,0RD,1RA,1RC,0LE,0RE,1LE,1RE. It uses [Raw44B10LAJoin.lean](../im-results/agent16-raw44/Raw44B10LAJoin.lean) and the proved fresh-state permutation theorem to handle the four F destination outcomes. This conditional theorem is kernel checked; it is not a closed parent Cover. The subsequent 0RA and 0RD whole child Covers passed all 20 and 33 source modules respectively, at bounds 680 and 358. They can discharge two of these eight hypotheses by exact literal-table equality and bound lifting; six representative child obligations remain independently unproved, of which 1RA has a complete retained witness inventory.

Reproduce the literal cut modules using [reproduce_b1lc.py](../im-results/agent16-raw44/reproduce_b1lc.py) with `--b1 0LA --c1 CHILD --module-nodes 650`; pass `--witnesses` with the retained 0LA-CHILD witness file when needed (1LB JSON, 1RB, 1LA, 0RA and 0RD gzip). The immediate cycle/halting and growth source modules are tracked directly. The full details, source links and status of remaining children are in the [research dossier](../im-results/agent16-raw44/README.md). This establishes additional local mathematical coverage, with no claimed global canonical-roster decrement.
