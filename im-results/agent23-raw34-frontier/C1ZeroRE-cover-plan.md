# C1=0RE six-hole Cover (source accepted)

Parent codes `[21,0,22,0,11,12,16,23,0,0,0,0]`. E1 is first queried at transition 8. The eleven difficult E1 children (6,7,12,13,14,15,17,18,19,24,25) have 3,204 capped leaves at cap 300. Candidate ledger: 3,020 FAR4, 94 FAR5, one FAR6, 84 exact symbolic pumps, three extended side cycles (346,312,426), one late last-hole query at 383, and one nested unary return proof.

The unary row `[21,3,22,18,11,12,16,23,0,19,14,13]` enters A with L=1 and R=1^(2n+5), n=0, after 26 transitions. The unbounded return n→2n+1 is proved by nested drain induction in Agent23C1ZeroREUnary.lean; local Lean kernel check against copied exact primitives succeeded. The source-import bridge and whole parent passed the original-source gate.

The extra symbolic six-cell pump enters at step 220 and adds a copy of 110110 after 304+48n transitions, in the family R=0^10(110110)^(n+1)0. The bank contains 84 witnesses, decoded JSON SHA256 aee4ac910bc8009cb97fdde62bb530900a84592cf8a38933faa57735fa713234.

The accepted parent theorem is Cover (WeightedBound 400) in Raw34D1RDC1ZeroRE.lean, generator generate-c1zerore-e1child.mjs. Original-source CI: https://github.com/FlareZ123/bb6/actions/runs/46286955651. The original-source run completed successfully at 17:19:30 UTC; this is an accepted weighted Cover. No global BB(6) upper-bound claim.
