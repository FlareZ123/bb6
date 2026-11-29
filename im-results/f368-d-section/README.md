# F368: complete integer D-section reduction

**Status:** Standalone literal-table model, kernel checked locally with Lean 4.36.0-rc2 (b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a). Not yet linked to the repository's original-source Cover semantics. No nonhalting verdict or global decrement follows.

## Exact orbit

The open Raw0 descendant F368 has table `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`. Its accepted first-hole path and unique D1 hole are in [RootZeroFARPaths](../agent45-raw0-far/RootZeroFARPaths.lean); the previous FAR attempts are documented [there](../agent45-raw0-far/README.md) and in [Agent 7's later experiments](../agent7-far/README.md).

Represent the two finite-support tape halves as nonnegative integers, nearest bit least significant. At D scanning zero, write the section as (L,R). The actual blank root reaches (0,0) after four primitive transitions. Let u=floor(L/8), v=floor(L/4). The following is a total return-or-terminal map with exact live costs:

| L mod 8 | Result | Primitive cost |
|---|---|---|
| 0 | sweep(16u+10,R) | 7 + sweep cost |
| 1 | (u,8R+6) | 7 |
| 2 | (u,8R+5) | 3 |
| 3 | sweep(8v,R) | 5 + sweep cost |
| 4 | sweep(16u+2,R) | 7 + sweep cost |
| 5 | (u,8R+6) | 5 |
| 6 | D1 query (terminal) | 3 live transitions, then halt query |
| 7 | sweep(8v,R) | 5 + sweep cost |

For sweep(l,r), the low bit of r is under the A head and higher bits are the right stack. While floor(r/2) mod 2 = 1, replace (l,r) by (4l+2(1-r mod 2),floor(r/4)), charging exactly two live steps. Otherwise return (l,floor(r/2)) at cost four if r is even, two if odd. The loop terminates for every input because r strictly decreases on recursive calls.

The sole terminal residue corresponds to the outward left word beginning 011. Every other row has a certified finite positive-cost path to another D0 section. Thus the actual blank-start table halts iff this exact integer orbit ever hits L=6 mod 8. This is an unbounded equivalence, not a simulation cutoff. The theorem is useful for a later arithmetic invariant or a proof-carrying inverse search; a nonhalting certificate must exclude this residue throughout the orbit from (0,0).

## Proof and reproducibility

Run `lean F368.lean` with Lean 4.36.0-rc2. The checked theorems `F368.macro_correct`, `F368.macro_stop` and `F368.blank_halts_iff` certify the whole recurrence, terminal query, and blank-root equivalence in the explicitly transcribed two-stack model. Axiom audit: macro_correct and blank_halts_iff use [propext, Classical.choice, Quot.sound]; macro_stop uses [propext, Quot.sound]. No sorryAx or native_decide.

This is a self-contained local restatement of the literal machine, not an imported original-source theorem. The remaining integration task is to prove its semantics commute with the existing partial-table runner, use the accepted F368 exact path, and discharge the all-time residue avoidance or actual halt. A successful nonhalting proof would cover the D1-hole cylinder. Raw0 itself and Canonical37 remain open.

## Research direction

Primitive n-gram abstractions and simple parity-augmented stack quotients did not return a certificate in local tests. A global invariant asserting all left-stack ones have the same parity at D is false (the primitive replay exhibits a mixed-parity left tape at time 806). The exact section recurrence avoids repeating those searches. A promising next step is a coupled invariant exploiting that direct returns shift three cells and push either 101 or 011 onto the right, while a sweep transfers pairs in the opposite direction.
