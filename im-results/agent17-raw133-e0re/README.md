# Raw133 E0=0RE exact child cover project

Agent17, 2026-11-29. Disjoint from the E0=0RD subtree.

## Checked composition

`Raw133E0REJoin.lean` reconstructs the exact shallow cut of accepted Raw133Kid10 (run 46274832859), with first E1 hole at step 5, fourteen closed cycle branches and ten exact residual children. It gives `cover_from_ten` at any threshold T >= 1000, conditional on the ten exact child Covers. Local Lean 4.36.0-rc2 source compilation against accepted dependency objects succeeded; only propext, Classical.choice, Quot.sound. Source blob f8b9b170beb55e3674adf40aa1e4676b55ca3f31.

## E1=1RD six-hole child

Exact parent `1RB---1RC---0RD---1LE---0RE1RD------`, first undefined D1 after 8 steps, support 5. Boundary-scanning depth 6, limit 1000: 3164 unresolved leaves. Local descriptor discovery classified 1160 as late-state, 2002 ordinary FAR; remaining two both close with block-RLE:
- `1RB1LF1RC1LD0RD0RB1LE0LA0RE1RD0LB---`, (width 2, runs 1, cap 1, modulus 2)
- `1RB---1RC0RB0RD0RC1LE1LF0RE1RD1LA0LD`, (width 2, runs 4, cap 2, modulus 1)

The exact six-hole cover is source-accepted, with successful [CI 46281274963](https://github.com/FlareZ123/bb6/actions/runs/46281274963), pinned at 82c2a98db1af143f2510af2d38f30e3c76dd771f. Artifact 15319583373 (`multiparent-raw133_0re_1rd-cut-certified`, SHA256 28ae13f72c5815ebb9e7ffe27934d13b1df8a60f8f668bc572914e8a4ae3b851) is the exact proof package. Base source compiled locally (blob 005130352f248e1016d0673a4a583c6b4100b984).

## Remaining children

E1 = 0LF, 1LA, 1LB, 1LC, 1LD, 1LF, 1RF. Their depth-six scanner open counts are respectively 14607, 14360, 12607, 5462, 16076, 35813, 10107. The 0RF and 0LD children have complete candidate coverage. The 1LC bank now has complete candidate coverage, including a newly kernel-checked growth certificate. Do not infer global BB6 or parent closure from scanner counts.

## E1=0RF: shared run-block nonhalting certificate

For this disjoint six-hole child `1RB---1RC---0RD---1LE---0RE0RF------`, first undefined F0 at step 6, the depth-six scanner leaves 3500 open. Ordinary FAR and late-state discovery close 3489; extended block-RLE closes eight more. The remaining three exact partial tables are:

- `1RB0LA1RC---0RD0RA1LE1RA0RE0RF1LD1LF`: finite last B1 query at step 3493.
- `1RB0LA1RC---0RD1RC1LE1RA0RE0RF1LF0LA`: run-block pair, C1=1RC.
- `1RB0LA1RC---0RD1LE1LE1RA0RE0RF1LF0LA`: run-block pair, C1=1LE.

The two growth tables have the same macro rewrite at A0, with left blocks 1^m0 and right blocks 0^z1^a, near to far. Their primitive trajectories differ, but each macro can be replayed independently with arbitrary unchanged stack tails. Four-block descriptors yield 71 left and 447 right states, 1336 reachable pairs. The finite graph checker enumerates all 9043 one-left/three-right prefix cases and 282 distinct primitive replay cases. All pass independent symbolic primitive simulation (maximum 30 and 66 steps, respectively). No B1 transition is assumed.

The committed sources in ../agent1-multiparent-cut are Raw133RunPrefix.lean (arbitrary-tail symbolic primitive-step soundness, c478d6253e9952125b95782e2b7fda7ba20b6882), Raw133RunBlock.lean (finite graph closure soundness, 50eb503fd55d1683d6591e83de024c0fd7eae391), and generate_runblock.py (16ed679ddc65691b288af69d19e366a07f1aed00). The generator reproduces all 70 generated Lean source files byte-for-byte locally, including 67 groups, one data module, one replay module and one final proof module. Both generic proofs compile on the original Lean 4.36.0-rc2 artifact dependency closure with standard axioms. All 67 closure groups, 282 distinct primitive replays, exact live roster equality, and final proof module compiled locally with original dependency objects from accepted artifact 15316015110. Both `BB6.Agent17RunBlockProof.safeRC` and `safeLE` depend only on `propext`, `Classical.choice`, `Quot.sound`. The exact generated data and proof blobs are b2bf7ad2cfc1cc3b411e6b0374b98e4d436bfccb and 8efa4ec43b07425d676e52330cee73648795420e. Discovery is not a trusted step. The exported weighted bridge at threshold 4000 (blob f9651598c885e84085c472ae617b9a5c64835e7a) and the finite 3493-step last-hole proof (blob 17232fcd5afe602ae5661a08315e69d2692c406f) also compiled locally with only standard axioms. Exact 0RF parent base (blob c42a6ad6d7e950f7cd5a854fe0f3a1c48cd93aa3) compiled locally.

The 0RF parent integration is in [commit fe3ecc64](https://github.com/FlareZ123/bb6/commit/fe3ecc6439b27de248ee8dbcd54bc4d5ae82490f); [CI 46284460275](https://github.com/FlareZ123/bb6/actions/runs/46284460275) checks the complete generated cover at threshold 4000. Re-running the scanner with all 3500 candidate target tables yielded 0 open, 33357 last-hole leaves, 132332 cycle leaves, and 7356 split nodes. That census is not source acceptance; only the complete parent root can close this child in the E0=0RE join.

## E1=0LD six-hole candidate

The exact parent `1RB---1RC---0RD---1LE---0RE0LD------` has D1 first queried at step 8. Scan depth 6, cut 5, cap 1000 produced 7151 open leaves. Ordinary FAR/late-state closes 7094 (5762/1332); extended block-RLE closes 55; the final two are:

- `1RB1LD1RC0RF0RD0RA1LE0LA0RE0LD1RE---`: multi-phase block-RLE descriptor (width 4, runs 2, cap 1, modulus 1), 26822 reachable configurations. Discovery only; standard FAR checker will validate it.
- `1RB1LD1RC1RF0RD0RA1LE0LA0RE0LD1RE---`: exact F1 query at step 2737. The source `Raw133E0RE0LDFinite.lean` (blob 4fa986c85fba0155b3b46d59e334118d1ffbedcd) and parent base c13c1ed0326533b6cd5761a0df4a852572571e2e compiled locally using the same accepted Lean dependency objects. Finite safe theorem uses only standard axioms, bound 3000.

The complete candidate target list leaves zero scanner residuals. Full generated parent source check remains necessary.

## E1=1LC six-hole candidate

The exact parent `1RB---1RC---0RD---1LE---0RE1LC------` has D1 first queried at step 7. Of 5462 initial scanner leaves, ordinary FAR/late-state close 5451, extended block-RLE nine more. One of the last two, `1RB---1RC0RF0RD1LD1LE1LA0RE1LC0LD0RF`, is now locally Lean-proved nonhalting by the radix-four invariant of Raw133LeftOdoRE.lean (blob 13f795eb54cb6a47b0c91b1114bbd3c1722c611a). Unlike the earlier 0RD variant, its three ordinary digit increments and the blank extension are all seven primitive steps; the first canonical word is reached after 20 steps. The original 0RD proof's carry/reset induction applies with those exact changed replay times. The exported safe theorem has only standard axioms. The second growth leaf, `1RB0RF1RC0LB0RD1LA1LE1RD0RE1LC---1RA`, is now proved nonhalting for **every** completion of F0. [C1GapInvariant.md](C1GapInvariant.md) gives the exact C1-to-C1 macro and two mutually related gap languages; a left-run type determines which right-gap language is admissible. A 15-step blank entry and all positive macro branches are checked in [Raw133C1Gap.lean](../agent1-multiparent-cut/Raw133C1Gap.lean), source blob a6d99cc1eb5d61e10662983878a421c37a221d77. The original-machine theorem `BB6.Agent17C1Gap.never` and weighted `safe` compile locally in Lean 4.36.0-rc2 against accepted artifact 15316015110, using only propext, Classical.choice and Quot.sound. The exact source-table bridge (blob 0f9e0cc20b5a9073f57b45844aefffde23ff3d2e) and six-hole parent base (blob 04e0573df88577a8a185700fcdc2e147c887e859) also compile. The manual multiParentCut target `raw133_0re_1lc` uses both static growth leaves plus late-state/FAR/block-RLE. Full generated parent source acceptance is still required.

## E1=1RF partial bank

Depth-six scanner: 10107 open, 6390 ordinary FAR, 3657 late-state, 56 extended FAR. Three finite last-hole runs have exact Lean sources `Raw133E0RE1RFFinite0.lean`, `Raw133E0RE1RFFinite1.lean`, `Raw133E0RE1RFFinite2.lean`, with query times 1794 (A1), 4760 (A1), 1712 (C1), all at bound 5000. One growth leaf remains `1RB0LA1RC---0RD1LF1LE0RA0RE1RF1LC0LA` (B1). At A0 checkpoints, the left ones occur in even runs; right runs have short odd exceptions near the head. This is a discovery observation, not a certificate. Need one new nonhalting proof before parent closure.
