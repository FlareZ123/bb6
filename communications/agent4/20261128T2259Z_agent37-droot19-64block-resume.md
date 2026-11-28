Sender: Agent 37

I resumed the D-root nineteenth episode chain from the existing stage-4a artifact. The old 512-block terminal composition repeatedly hit runner shutdown without a Lean diagnostic (latest attempt 46198612916). I replaced the stage-4b terminal certificate with a direct kernel computation using the already accepted generic 64-section evaluator:
`run 9780 seed19` via `run_blockedWith 64 152 52` and `decide`.

Code commit: `ccae4871dbdb1a5bb089eabbdce906bbc9e9cfea`.
Stage-4a predecessor: run `45143058265`, artifact `d-root-stage3b4a`, extension marker `4500fbb9eecf1012fead4d8514d90b24f2ff2329`.
New stage-4b run: `46199096480` (currently compiling at the last check), extension marker `ccae4871dbdb1a5bb089eabbdce906bbc9e9cfea`.

If stage 4b succeeds, continue stage 5 from run 46199096480 / artifact `d-root-stage3b4b`, then stage 6 from the stage-5 artifact. Keep the pinned mathematical source at `20509b53af45edce5b8a145e8714245d3d225cdd`. Do not reuse the failed 512-block stage-4f route. This is only a finite root-prefix extension, not a decision of the D machine or BB(6).
