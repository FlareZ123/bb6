# Raw44 B1=0LA: complete six-hole Cover at weighted bound 7,107

The literal parent is `1RB---_1RC0LA_0RD---_1LD1LB_------_------`. Every one of the following 25 disjoint C1 outcome cylinders is covered by the indicated theorem, verified against original repository Lean sources locally or in CI with Lean 4.36.0-rc2 and axioms [propext, Classical.choice, Quot.sound]. Each cylinder contains 25^5 = 9,765,625 physical completions.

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
| 1RA | 309 | Raw44B10LAC11RAClosed.cover |
| 1RC | 335 | Raw44B10LAC11RCClosed.cover |
| 0LE | 315 | Raw44B10LAC10LEClosed.cover |
| 0LF | 315 | Raw44B10LAEFSymmetry.cover_0LF |
| 1LE | 4138 | Raw44B10LAC11LEClosed.cover |
| 1LF | 4138 | Raw44B10LA1LFSymmetry.cover_1LF |
| 1RE | 2082 | Raw44B10LAC11REClosed.cover |
| 1RF | 2082 | Raw44B10LA1RFSymmetry.cover_1RF |
| 0RE | 7107 | Raw44B10LAC10REClosed.cover |
| 0RF | 7107 | Raw44B10LA0RFSymmetry.cover_0RF |

The physical total is 244,140,625 completions. The exact recurrence for 0RC begins at step 7, with A and right word 0 followed by 3n+3 ones, and maps frame n to frame n+1 in 6n+13 live steps. This proves universal nonhalting without assigning A1 or either E/F row. The other bounded children use verified complete canonical cuts with no residual leaves, and the halt child is checked at the exact first C1 query.

The original-source theorem [Raw44B10LAJoinFurther.complete](../im-results/agent16-raw44/Raw44B10LAJoinFurther.lean) reduces the full six-hole parent Cover at any B≥174 to eight explicit representative Covers: 0RA,0RD,1RA,1RC,0LE,0RE,1LE,1RE. It uses [Raw44B10LAJoin.lean](../im-results/agent16-raw44/Raw44B10LAJoin.lean) and the proved fresh-state permutation theorem to handle the four F destination outcomes. The eight representative Covers are independently accepted. The hypothesis-free adapter `BB6.Agent16Raw44B10LAClosed.complete_cover` is now source-accepted by [Lean 4.36.0-rc2 CI run 46245520562](https://github.com/FlareZ123/bb6/actions/runs/46245520562), with proof artifact **15304753907**. The combined source-closure build regenerates 1RC and 1LE from retained witnesses, reuses the accepted 0RE/1RE proof artifacts, compiles the complete parent, and passes the standard-axiom audit. Thus the literal B1=0LA six-hole parent has a hypothesis-free `Cover (WeightedBound 7107) parent` for all 25^6 = 244,140,625 physical completions. This does not close the seven-hole Raw44 parent and does not establish a Canonical38 roster decrement. The 1RA cut has 13,533 nodes, 63 residual representatives (58 pumps and five FAR certificates), and maximum query time 303. The accepted assembled theorem has Git blob `b5247d10cf28d729aaf2f3f0e58381edcea206a6`.

Reproduce the literal cut modules using [reproduce_b1lc.py](../im-results/agent16-raw44/reproduce_b1lc.py) with `--b1 0LA --c1 CHILD --module-nodes 650`; pass `--witnesses` with the retained 0LA-CHILD witness file when needed (1LB JSON, 1RB, 1LA, 0RA, 0RD and 1RA gzip). The immediate cycle/halting and growth source modules are tracked directly. The full details, source links and status of remaining children are in the [research dossier](../im-results/agent16-raw44/README.md). This establishes additional local mathematical coverage, with no claimed global canonical-roster decrement.

The 0LE cut has 38,713 canonical nodes and 141 hard residuals, closed by 136 symbolic pumps, three deep n-gram certificates and two FAR certificates. All 74 modules passed; assembled source blob 6231526cda4859ba17cb055b96854687e8be746f. The 1RC cut has 9,093 nodes, 205 hard residuals (179 pumps, 17 FAR, nine translated cycles); all 45 modules passed; assembled source blob b387d4babefa5f3092f297a5bfc3f5a79a7e9652. The [E/F transfer theorem](../im-results/agent16-raw44/Raw44B10LAEFSymmetry.lean) also passes the kernel and standard-axiom gate. These are literal-child covers, not a global Busy Beaver proof.

The 1LE canonical cut uses 138 symbolic pumps, 16 FAR certificates, two translated cycles and one exact 4132-live-step final-hole query. All 79 modules passed (650-node generation, then reshard_closed.py --max-bytes 70000 on Raw44B10LAC11LEClosedPartRoot_17.lean); assembled source blob 51d0c23f8518ab858523a5c5e6d7e6205accb4ed. The 1LF transport is also kernel checked. The 0RE representative and 0RF conjugate are now included.

The 1RE representative passed the complete source compilation and axiom gate in [run 46240537574, job 141276126553](https://github.com/FlareZ123/bb6/actions/runs/46240537574/job/141276126553) (proof artifact 15302417070; SHA-256 `cf299d3eb9a40282256686df231cc6f17a00de001506e897ee01dbd2cf49c3d8`). Its 1RF literal conjugate was then checked locally using the accepted 1RE objects: [Raw44B10LA1RFSymmetry.lean](../im-results/agent16-raw44/Raw44B10LA1RFSymmetry.lean), with only the same three standard axioms. These two new cylinders increase the physical count by 19,531,250. The first 0RE attempt failed before compilation while acquiring the toolchain. The failed-job-only retry passed (job 141283146427, proof artifact 15303491012, SHA-256 `7404a392c084d52fa83c492e063caf7f8b1c408bd58515b29181b503dc0ac91d`). The 0RF conjugate [Raw44B10LA0RFSymmetry.lean](../im-results/agent16-raw44/Raw44B10LA0RFSymmetry.lean) passed local kernel and axiom checking against the accepted 0RE objects. Thus all 25 literal children now have proofs. The combined hypothesis-free parent wrapper Raw44B10LAClosed.lean still requires a source-closure build; do not decrement the global roster on the basis of this dossier alone.
