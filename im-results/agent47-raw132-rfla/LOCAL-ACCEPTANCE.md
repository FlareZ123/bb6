# Local kernel acceptance, 2026-11-29

Lean 4.36.0-rc2, pinned previously source-accepted dependency artifacts listed in README. Every theorem below printed exactly `[propext, Classical.choice, Quot.sound]`. The full six-hole Cover has **not** yet passed; CI [46254015554](https://github.com/FlareZ123/bb6/actions/runs/46254015554) is queued as of 10:57 UTC.

## Hard leaves resolved

`BB6.Agent47Raw132RFLACompact.M311.safe`, `M5642.safe`, and `M5664.safe` all prove the exact respective machine never halts (WeightedBound 0), using the verified BitsetBiDFA checker and asymmetric block2 witnesses. No assumed transition relation. Original symmetric block candidate had 37,109 pairs (4,952 minimized); asymmetric 19,882 (3,046 minimized). All three passed within 4 GiB memory.

| Leaf | Exact generated source SHA256 | Kernel seconds |
| --- | --- | ---: |
| 311 | 93b741f6541a071546f0c8461d2634e25a61b3af48b606f6a5dbac4bf53a659f | 367.08 |
| 5642 | 767720dfa5d5edee875310f6a274ecd69419bc9db100e23e5b405e151b48bb52 | 369.05 |
| 5664 | cd4275433b748fefe143ec2943094aac2601f3448d4bf0340d9f9d92bb95129f | 364.03 |

Generate with `python emit_bitset.py ID block2 4 5 3 1 1 4 5 3 1 3 19882` in the prepared scan directory, using the pinned emitter dependencies; compile the resulting module with BitsetBiDFA and the packed checker on LEAN_PATH. For 5642/5664, the checked source included `set_option exponentiation.threshold 10000` after maxHeartbeats. This option affects diagnostics, not theorem meaning.

## Complete five-hole child covers

`BB6.Agent20Raw132RFLA0LC.cover`, `RFLA0LD.cover`, `RFLA0LE.cover`, `RFLA0LF.cover` (same namespace prefix), each WeightedBound 10000; each exact child has 25^5 literal completions.

| B1 move | Modules checked | Root SHA256 |
| --- | ---: | --- |
| 0LC | 98/98 | 3de05e6e4f101135b83283e07c58130b350fa29022bee831970300423e534a6d |
| 0LD | 17/17 | 08d4a8bdd0493cc9f5da166ad84621639aa9be595ee2f9d184b70df15029c0dc |
| 0LE | 16/16 | eb10f612e7d080a5fb6f159cf9cb8236d11ea763f27aa9c51c79cdb6d99fb019 |
| 0LF | 16/16 | 3c2ce194859d7578810ea1e32e835b616738a1ff908d789a22ddcce2b80cf23a |

Reproduce after preparation: `python emit_rfla.py --move 0LC --out proof_0LC --chunk 2000` then `python build_rfla.py proof_0LC 1`. For grouped children use the same command with the corresponding move/directory and run `python group_trees.py proof_MOVE` before building. The full preparation script builds all twelve child roots plus the checked join in 515 grouped modules rather than 1814 separate modules.

The exact conditional parent theorem `BB6.Agent47RFLAPartial.join` was checked locally (Git blob 0f49686d929d6e4fcf87cc369ede13bf7312091b). It closes all twelve immediate-cycle branches and the halt branch and explicitly requires the twelve remaining child Covers. This is a conditional parent result, not an unconditional Raw132 or Canonical38 reduction. The 7,598 candidate bank is complete but must be consumed by successful kernel checks.

At 11:02 UTC the composition `RFLARemaining.joinRemaining` was also kernel accepted (blob a0586a64fd9c136f6469476de6c6abb41af0d6c5, commit def14edbf6bdafece2df16b85b954a2370e3392f), consuming all four accepted child Covers and leaving eight exact hypotheses: B1=0LA,1LA,1LB,1LC,1LD,1LE,1LF,1RF. Full source gate remained queued. The local 0LA build had not yet reached its root theorem at this checkpoint.
