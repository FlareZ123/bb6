# F0-hole translated nonhalting cycle (candidate pending source gate)

Exact partial table [8,2,11,20,17,13,11,1,2,21,25,5]. The authentic orbit reaches state C on a fresh leftmost blank at step 108818, head -662. After 15902 ordinary steps it reaches C at head -754, another fresh leftmost blank. The maximum relative head position during this period is +299; the active 299-bit right prefix P is identical. Exact symbolic simulation with an opaque marker immediately after P yields (C, [], P ++ X ++ T) from (C, [], P ++ T), where X has 92 bits and T is arbitrary. No step reads the marker. Seed right tape has P ++ S, S length 464. Hence the family (C, [], P ++ X^n ++ S) has a positive period for every n, implying all compatible completions never halt. The standalone proof generator uses 500-step literal definitional equality shards, checked by Lean; generator is not trusted. Source CI target f0wave. Candidate receiving root Box11E2ReducedF0Wave.lean consumes it and leaves precisely H013 and H369 at the same cap 580812725. Do not claim source acceptance or global decrement until the appropriate gates pass.

Discovery: direct simulator ran from step 55900 with no further blank-right section return and linear leftward tape growth; record-minimum 512-bit window equality at 108818 and 124720 identified the wave, then exact replay reduced the active prefix to 299 bits. No exhaustive 5.8-billion-step simulation is needed for proof.

## Explicit finite witness (nearest-first, right of current cell)

```text
P=10101010101010110001010100010101100010101010101100010001010100010001000100010101011000101010001000101010101011010101101010001000101010101010100010101011000101010001000101010110001000101010001000101010001000101011010101100010101010101010110001010100010101000100010101000101011101010101010100010001010
X=10101010101100010001010100010101000101011010101010110001010100010101000101010001010100010101
S=10101010101100010001010100010101000101011010101010110001010100010101000101010001010100010101101010101011000100010101000101010001010110101010101100010101000101010001010100010101000101011010101010110001000101010001000100010001010101101010101000101010001000101010001010101010001010101010101010101010001000101010001010100010101100010101000100010101011000101010001010101010101000101010001000101011010100010001000100010001010101100010001010101010110001010101010001000101
```

Independent JS replay reproduced the seed and opaque-tail period. The first original-source run 47387456352 accepted all literal 500-step subproofs but reached maxRecDepth at nested composition elaboration. The explicit-join fix 1f218e7aac2ebd06db60485b52c69dbc7b9ae67c is under source gate 47388169395. The receiving consumer accepts a digest-pinned successful wave artifact via manual target e2waveparent. No source receipt claimed yet.
