# D2 / I15 first exceptional reentry

This is an intermediate, source-oriented extension of the authentic blank D2
root. It is not a BB(6) decision and does not belong in `results/`.

## Target statement

Let `seed15 = (15,0,0)` be the DRegular section reached by the existing
92-step blank-D2 anchor. The source-linked DRegular fast runner is used to
certify the 9,458-step excursion to the exceptional section
`(9*t15+4, 9, 1)`, with `t15 % 27 = 13`.

The Lean development in `BlankD2FirstExceptionRejoin.lean` then composes:

1. the 92-step blank-D2 source anchor;
2. the 9,458-step DRegular run, with `fastRun_correct` connecting the
   block evaluator to `DRegular.run`;
3. the complete q=9 E packet;
4. the exact p=18 zero-pair B return.

The resulting target is the regular section `(64*t15+35, 1, 5)`.

## Evidence and limits

- The finite endpoint is evaluated through `DRegularFast.fastRun`, not a
  separately implemented transition table.
- `DRegularSourceShift.paired_original_run` transports the regular excursion
  to the original source machine.
- The source macros are `Agent32EAll.all_e_double_implicit_blank` and
  `Agent2BoundaryBZero.b_zero_source`.
- The full root composition is only considered source-certified after the
  dedicated Lean CI target succeeds and its axiom audit contains no
  `sorryAx` or `native_decide`.

This advances a second authentic D root (D2/I15) beyond its existing anchor.
It does not establish that the root eventually halts or that it is nonhalting.
