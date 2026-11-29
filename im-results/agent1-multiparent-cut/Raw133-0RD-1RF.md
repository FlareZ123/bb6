# Raw133 E0=0RD/D1=1RF — full-depth candidate and macro invariant

**Status:** exhaustive discovery route with a locally kernel-checked macro invariant. Original-source selected-root gate [46286384750](https://github.com/FlareZ123/bb6/actions/runs/46286384750) at commit `5b9eeef6263d42a58e5791b358073e9cf460bccb` is pending. No accepted child Cover or global decrement yet.

Exact parent: `1RB---1RC---0RD---1LE1RF0RD---------`; first F0 query at step 6, TNF support 6, 6 holes. Physical mass 25^6 = 244,140,625. At horizon 1000 the independent full-depth side scanner left 14,822 cylinders, mass 1,728,350. Late-state closure and standard FAR classified 14,793, extended RLE 26, leaving three. Two exact residuals first query C1 at steps 1034 and 1087:
- `1RB1LB1RC0LB0RD---1LE1RF0RD1LF1LE1RA`
- `1RB0LA1RC1RD0RD---1LE1RF0RD1LA0LE1RB`

Horizon 1200 leaves 14,817 scanner holdouts, mass 1,728,225, all a subset of the previous set. Use bound 2000 to absorb the late last-hole queries and blank-delay weight. The remaining growing residual is `1RB1LD1RC0LB0RD---1LE1RF0RD1RB1LA0RA`. C1 is the only hole.

At C0 let L be the tape strictly left of the head, nearest first, R the strictly right tape, nearest first. L begins with 1. Read R as a b c d e U with implicit zero padding. The exact macro returns are:

| Condition | Return |
|---|---|
| b=0 | enter B1 in 6 or 8 primitive steps with left stack 1::L and right stack 11::drop2 R; sweep B1 over leading ones of L, then return C0 |
| b=1,c=1 | L' = 1::L; R' = 01::drop3 R, cost 9 or 11 |
| b=1,c=0,d=1 | L' = 110::L; R' = 0::drop4 R, cost 7 or 9 |
| b=1,c=0,d=0,e=0 | L' = 11010::L; R' = drop5 R, cost 5 or 7 |
| b=1,c=0,d=0,e=1 | forbidden rejecting control 9 |

The variable B1 sweep terminates by induction on the finite left stack. All local returns are Lean definitional equalities over arbitrary untouched tails, including implicit zero-padding cases. The macro controller is finite, with 21 controls. Saturating two inverse-push stack relations with left descriptor five runs, right descriptor three runs, both cap 13 and modulus 1, yields 137 left states, 220 right states and 9,558 reachable (control,left,right) triples, none at control 9. The learned certificate is not trusted: check each transition, inverse-push edge, blank loop, and row mask independently. The row mask is proved equivalent to list membership; checking 16 consecutive left indices per chunk avoids repeated huge kernel reductions.

- `Raw133MacroStack.lean`: sound macro-stack certificate calculus, sparse checked row masks.
- `Raw133OneRfMacro.lean`: exact source-table local equations, sweep, progress, arbitrarilyLong.
- `generate_raw133_one_rf_macro.py`: reproducible untrusted discovery, emits 189 chunk proofs and combined certificate check. All passed local Lean against reproduced exact definitions; combined check uses only propext.
- `Raw133OneRfCertificate.lean`: original zipper bridge and `BB6Generated.Raw133OneRf.safe` at weighted bound 2000, awaits source gate.

The macro method is useful beyond this one residual: exact primitive return equations shrink an otherwise ineffective primitive FAR problem to a smaller stack language invariant. Any accepted parent theorem must consume the exact table equality in the selected-root cut. Do not count any discovered or locally reproduced evidence as a completed global reduction.
