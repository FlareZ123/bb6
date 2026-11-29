# Raw133 E0=0RD/D1=0LD: source-accepted six-hole child Cover

**Status:** the complete six-hole child source gate [46276015659](https://github.com/FlareZ123/bb6/actions/runs/46276015659) succeeded at revision `27978777ccb2ecc85b3ac24b26b72463dac7fae8`; artifact `15318100504` (`multiparent-raw133_0rd_0ld-cut-certified`, SHA-256 `3fb1a7b3a1e9474db449c1c6932f87e4d1706f63df1979f34ca01fc209526df9`). All 4,412 discovery leaves are consumed in the exact selected-root gate. The child covers 25^6 labelled completions at weighted bound 1000; Raw133 itself remains open.

Parent `1RB---1RC---0RD---1LE0LD0RD---------`, cut 5, six holes, first query E1 after 7 primitive moves. Full-depth first-hole search at horizon 1000 gave:

| Terminal category | Count | Physical completion mass |
|---|---:|---:|
| Translated cycles | 231462 | 218665350 |
| Closed-state certificates | 6400 | 4000000 |
| Last hole | 55140 | 1378500 |
| Split immediate halt | 12931 | 19718875 |
| Open leaves | 4412 | 377900 |
| Total | | 244140625 |

Maximum encountered query clock: 223. The ordinary automata/state bank classified 4395 open leaves (1092 late-state, 3303 FAR); extended block-RLE descriptors classified 15 more. Discovery is untrusted; source acceptance is authoritative.

## Two final residuals: shared radix-four odometer

- `1RB---1RC1RB0RD1RA1LE0LD0RD1LF0RA0LF`
- `1RB---1RC0LC0RD1RA1LE0LD0RD1LF0RA0LF`

Only A1 is unspecified. Both start at A0 after ten moves with left zipper 00 and right zipper 110. Digits in head-near order, least significant digit first: 0=00000, 1=11000, 2=00110, 3=11010. A terminal 1 may also be represented by 110; an empty right tail is implicit zero padding. Local macros change 0 to 1 in 8 steps, 1 to 2 in 12 or 16 steps, 2 to 3 in 6, or carry past 3 in 5 or 9 steps. Each carry leaves five 1s behind; F1 sweeps them back into five 0s, then two steps return to A0. No bound on carry count is imposed.

[Raw133Odometer.lean](Raw133Odometer.lean) establishes `progress` by induction on the finite digit grammar, with arbitrary carried-prefix length, and `arbitrarilyLong` by induction over the requested live-prefix length. The macro section compiled locally with Lean 4.36.0-rc2 using reproduced definitions of Z0, run0, join0 and sweepL; arbitrarilyLong depends only on propext and Quot.sound. The tracked proof imports the original SweepPumping and WeightedTNF modules, adds the existing zipper-to-infinite-tape soundness bridge, and exports weighted bound 1000 for each exact residual. The original-source gate succeeded. No finite simulation bound is used as a nonhalting inference.

## Reproduction and acceptance

Run `python im-results/agent1-multiparent-cut/run.py raw133_0rd_0ld OUTPUT`. Config includes the two static odometer proofs, ordinary state/FAR generation, extended block-RLE fallback, and checked compositional emitter (125-node chunks, 500-node groups). The existing manual workflow agent46-raw13-cut.yml target multiParentCut and parent raw133_0rd_0ld verifies the exact original-source closure and root axioms. The accepted gate checks `BB6.Agent1Raw133_0Rd_0Ld.parent_cover` and the selected-root axiom audit. This is disjoint from Agent38's D1=0RF child. Raw133 itself remains open.
