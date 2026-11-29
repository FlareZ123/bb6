# Raw133 E0=0RE exact child cover project

Agent17, 2026-11-29. Disjoint from the E0=0RD subtree.

## Checked composition

`Raw133E0REJoin.lean` reconstructs the exact shallow cut of accepted Raw133Kid10 (run 46274832859), with first E1 hole at step 5, fourteen closed cycle branches and ten exact residual children. It gives `cover_from_ten` at any threshold T >= 1000, conditional on the ten exact child Covers. Local Lean 4.36.0-rc2 source compilation against accepted dependency objects succeeded; only propext, Classical.choice, Quot.sound. Source blob f8b9b170beb55e3674adf40aa1e4676b55ca3f31.

## E1=1RD six-hole child

Exact parent `1RB---1RC---0RD---1LE---0RE1RD------`, first undefined D1 after 8 steps, support 5. Boundary-scanning depth 6, limit 1000: 3164 unresolved leaves. Local descriptor discovery classified 1160 as late-state, 2002 ordinary FAR; remaining two both close with block-RLE:
- `1RB1LF1RC1LD0RD0RB1LE0LA0RE1RD0LB---`, (width 2, runs 1, cap 1, modulus 2)
- `1RB---1RC0RB0RD0RC1LE1LF0RE1RD1LA0LD`, (width 2, runs 4, cap 2, modulus 1)

The existing multiParentCut workflow is configured to construct and kernel-check all leaf certificates and the resulting exact root. Local discovery is not source acceptance. Base source compiled locally (blob 005130352f248e1016d0673a4a583c6b4100b984).

## Remaining children

E1 = 0LD, 0LF, 0RF, 1LA, 1LB, 1LC, 1LD, 1LF, 1RF. Their depth-six scanner open counts are respectively 7151, 14607, 3500, 14360, 12607, 5462, 16076, 35813, 10107. Do not infer global BB6 or parent closure from scanner counts.

## E1=0RF: shared run-block nonhalting certificate

For this disjoint six-hole child `1RB---1RC---0RD---1LE---0RE0RF------`, first undefined F0 at step 6, the depth-six scanner leaves 3500 open. Ordinary FAR and late-state discovery close 3489; extended block-RLE closes eight more. The remaining three exact partial tables are:

- `1RB0LA1RC---0RD0RA1LE1RA0RE0RF1LD1LF`: finite last B1 query at step 3493.
- `1RB0LA1RC---0RD1RC1LE1RA0RE0RF1LF0LA`: run-block pair, C1=1RC.
- `1RB0LA1RC---0RD1LE1LE1RA0RE0RF1LF0LA`: run-block pair, C1=1LE.

The two growth tables have the same macro rewrite at A0, with left blocks 1^m0 and right blocks 0^z1^a, near to far. Their primitive trajectories differ, but each macro can be replayed independently with arbitrary unchanged stack tails. Four-block descriptors yield 71 left and 447 right states, 1336 reachable pairs. The finite graph checker enumerates all 9043 one-left/three-right prefix cases and 282 distinct primitive replay cases. All pass independent symbolic primitive simulation (maximum 30 and 66 steps, respectively). No B1 transition is assumed.

The committed sources in ../agent1-multiparent-cut are Raw133RunPrefix.lean (arbitrary-tail symbolic primitive-step soundness, c478d6253e9952125b95782e2b7fda7ba20b6882), Raw133RunBlock.lean (finite graph closure soundness, 50eb503fd55d1683d6591e83de024c0fd7eae391), and generate_runblock.py (16ed679ddc65691b288af69d19e366a07f1aed00). The generator reproduces all 70 generated Lean source files byte-for-byte locally, including 67 groups, one data module, one replay module and one final proof module. Both generic proofs compile on the original Lean 4.36.0-rc2 artifact dependency closure with standard axioms. Concrete 67-group checking is in progress locally, so no claim of full kernel acceptance yet. The two safe theorems require every group plus exact roster equality; discovery is not a trusted step.

CI 46281274963 is the separate E1=1RD exact child check. E0=0RD/D1=1LA retry 46280197398 is also running.
