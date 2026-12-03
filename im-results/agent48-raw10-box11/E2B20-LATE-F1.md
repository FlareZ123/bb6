# Exact reset transducer: late F1 cylinder

Table codes: `[8,21,11,20,17,13,11,13,2,22,20,25]`. The only unspecified slot is F1; all assigned slots move. This is the last B20 row in Box11E2ReducedCounter.

**Status:** exact first-hole theorem accepted by Lean gate [47173112102](https://github.com/FlareZ123/bb6/actions/runs/47173112102), source commit 9d78dd371048ba447392ce45ec3f7738ddf9861d, artifact 15757739074 SHA256 b5b218edecd3c0e33e070e18df07bef4b74009326ae264cfbe3bce70b096669e. The weighted leaf and receiving root are now accepted in [gate 47181163313](https://github.com/FlareZ123/bb6/actions/runs/47181163313), source commit 2f2268434b566f374bd52f14759d71c84352c0f9, artifact 15763630305 SHA256 de08d7010208a737def2758bbab65221da496181debe0105ca3c72e71f1bc3cd. `Box11E2ReducedLate.source_weighted` has five residual rows at B ≥ 580812725.

## Derivation

Use the ordinary zipper with L including the head and both lists nearest-first. A reset is A with L=00 and R arbitrary. Let S=0::R. The blank tape reaches reset S=0101 at ordinary time 6.

While scanning S, maintain a left stack V of blocks 1^m0, m>=1. Let b be the next bit of S, r the remaining suffix (implicit zero when absent). In phase A, physical L=b0V, R=r; in phase B, L=b10V; in E, L=bV; in F, L=b0V. Chronologically record the reversed sweep output: a block 1^m0 in V contributes 10^m in reverse stack order.

- A0 to B: consume zero, cost 1, no output.
- A1 with nonempty V: A1 -> F0 -> E0 -> A, increment top run length, consume one, cost 3, append 0 to output. A1 with empty V is invalid for this abstraction.
- B1 to E: push a length-two run, consume one, cost 1, append 100.
- E0 to A: consume zero, cost 1.
- E1 to F: consume one, cost 1.
- F0 to E: push a length-one run, consume zero, cost 1, append 10.
- F1: first unassigned transition; stop before its execution.
- B0: B0 -> C1 -> D0 -> C, cost 3, leaves V on L and 101::r on R. For each block 1^m0 in V, C1 then D1^(m-1) then D0 transfers it to R as 10^m at cost m+1. Finally C0 -> E0 -> A costs 2, producing the next reset. Its stream is 0 followed by the recorded output, then 101 and the unconsumed suffix r. Reset cost is scan cost + 5 + recorded output length. (The leading zero is not part of recorded output.)

The implementation uses only exact finite string operations and BigInt ordinary step accounting. It handles implicit blanks and stops on a hole before adding any sweep cost. The first 500 reset snapshots were also matched to an ordinary step simulator.

## Result

Run `node e2b20-late-f1.cjs`. There are 19,048 successful resets. The last reset is at ordinary time 580,774,572, with stream length 38,120. F1 is queried at bit position 38,118 (one-based), after 38,147 further ordinary steps, with unread suffix 101.

**First hole: 580,812,719 ordinary steps.** Assigning HALT at F1 yields 580,812,720 steps inclusive; other completions have no halting transition. A source theorem must connect this observation to the repository's weighted accounting, rather than silently retain the earlier cap 27053.

Aligned triple run-length encoding has at most 27 chunks per reset, 388709 total chunks. This suggests an efficient verified compressed transducer rather than expanding 580 million ordinary moves. The generic scan and compressed evaluator soundness are now proved in E2B20LateF1.lean and E2B20LateF1Compressed.lean. E2B20LateF1Witness.lean verifies 38 500-reset segments and 49 final resets with decide +kernel; e2b20-late-f1-checkpoints.cjs regenerates it. The weighted bridge and receiving root are accepted, as above. The five-row roster supersedes the earlier six-row roster at the increased bound.
