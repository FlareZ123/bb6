# S-window seed/phase product diagnostic

**Status:** finite product experiment on the existing source-faithful root trace; not an all-time invariant or a proof of nonhalting.

## Construction

For the 9,968 S-indexed edges (D_{33}\to D_{10001}), I replayed the root using the same S-window convention as
[Agent 48's edge records](../agent48-623-tight-window/SWindowEdgeRecords.json).
For each complete S-window, I ran its ternary digit-pair word through the unminimized full-rectangle subset-pair automaton reconstructed from
[build_full_rectangle_sync_dfa.js](../agent1-623-sync-only/build_full_rectangle_sync_dfa.js).
The automaton has 355 reachable subset-pair states and 66 accepting singleton/singleton states. The final singleton pair is retained as the exact full-window carry seed; all 9,969 state windows from \(D_{33}\) through \(D_{10001}\) were accepted and yielded one of the 66 seeds.

The edge component is Agent 48's 1,318-valued source-to-target phase ID. I tested both source-window and target-window seed alignment.

## Observed product sizes

For the source-window seed alignment, the edge-to-edge determinism test uses the 9,967 transitions \(D_{33}\to D_{10000}\), since the final edge has no following edge in the supplied record:

| Product key | Distinct keys | Repeated keys | Branching keys | Max outdegree |
|---|---:|---:|---:|---:|
| edge phase + exact seed | 8,707 | 1,085 | 1,063 | 5 |
| plus (D\bmod 9,R\bmod 9) | 9,943 | 23 | 23 | 2 |
| plus (D\bmod 27,R\bmod 27) | 9,966 | 0 | 0 | 0 |

Here (D,R) are the exact source drain statistics stored in the edge records. The last row has no repeated product state at all, so it is not a finite cycle certificate. The target-window alignment also did not produce a useful closed product at these precisions.

## Consequence

The exact full-window synchronization seed plus the 1,318 edge phase is not a deterministic Markov state on this trace. Adding a small 3-adic summary of the drain statistics reduces the observed branching sharply, but modulus 27 separates every edge instead of revealing a recurrent finite state.

This rules out this particular low-modulus product as a closure proof on the 9,967 tested edge-to-edge transitions. It does not rule out a different finite abstraction, nor does it weaken the independent reset-acceptance result for the S-indexed next-window interval. The next useful step is a source-derived weighted-drain/root-language restriction that preserves the information needed for the next own-start phase without simply storing increasingly many drain digits.

**Window-convention warning:** this experiment uses the S-indexed mass window. Do not combine its phase IDs with the q-indexed 262-phase list or q-indexed centered-Y middle-block diagnostic; those are different moving windows.
