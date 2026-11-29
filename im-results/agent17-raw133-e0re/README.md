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
