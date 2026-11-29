# Raw49: source-accepted complete parent Cover

**Exact claim and status.** For the parent partial table `1RB---_1RC---_0RD---_1LD1RC_------_------`, the target is a universal `Cover (WeightedBound 7014)`. Progress97 was source-accepted in [run 46052879709](https://github.com/FlareZ123/bb6/actions/runs/46052879709), artifact 15227592839; Progress95 in [run 46065382754](https://github.com/FlareZ123/bb6/actions/runs/46065382754), artifact 15230409306. All remaining leaf witnesses and all 95 child Covers have now passed the original-source Lean gate. The final theorem is `BB6.Agent7Raw49Complete.cover : Cover (WeightedBound 7014) parent`, source-accepted in [run 46273928926](https://github.com/FlareZ123/bb6/actions/runs/46273928926), pinned to revision `3258817fa41ac69bc21342a23eb832dd7ff2ea36`; aggregate artifact [15317864175](https://github.com/FlareZ123/bb6/actions/runs/46273928926/artifacts/15317864175), digest `sha256:928ff75f3a945e44cb5ce607738cec0489aa07f76e71d08ff027d888010d1e1f`. All 19 five-child shards succeeded, and the exact aggregate/residual-count job succeeded. The source gate rejects nonstandard axioms, `sorryAx`, and `native_decide`. No global canonical roster decrement is yet claimed.

## Exact residual partition

Of the 95 residual children, 39 belong to the earlier Progress58 candidate bank. The remaining 56 have 48,473 OPEN occurrences in the regenerated depth-six cuts:

| Classification | Occurrences | Evidence |
|---|---:|---|
| FAR | 48,119 | Exact replay of 261 old and 393 transferred DFA codes; independently checked by the enclosing Lean certificate |
| Sweep growth | 269 | Recovered literal-keyed families and schedules, all individually compiled in Lean 4.36.0-rc2 |
| RLE | 64 | TwoSidedAutomata proof, locally compiled |
| Block RLE | 16 | Same checker, block-aligned stack abstraction, locally compiled |
| Delayed last hole | 4 | Exact zipCheck on query times 2437/1289/1121/1068, locally compiled |
| Counter/sweep C80 | 1 | Arbitrary-word recurrence; hosted Lean witness compilation and axiom audit passed in run 46273928926 |
| Total | 48,473 | Exact partition; no remaining unidentified leaf |

The 269 sweep theorems and C80 nonhalting theorem report only propext and Quot.sound. The 80 automata and four last-hole checks report the ordinary standard profile (propext, Classical.choice, Quot.sound). All checks used original accepted Progress97 dependency objects.

## Exceptional C80

Exact table `1RB---_1RC1RF_0RD1LE_1LD1RC_1RA0LE_0RC0RE` (literal key 800358), with A1 unknown. [Raw49C80Counter.lean](Raw49C80Counter.lean) gives a fully general counter/sweep recurrence. In the left-stack/current-head convention of SweepPumping, define

    C(n,w) = ⟨A,[0,1],0^6 (0011)^n 0^5 enc(w)⟩,

where enc triples each bit of the little-endian word w. A macro step increments both n and the binary counter, taking 118 + 18n + 8 lead(w) primitive steps (lead counts initial 1s). The authentic blank orbit enters C(1,[1]) after 124 primitive steps. The proof handles arbitrary finite words, including overflow, and never reads the unassigned slot. The earlier proposed constant 84-step recurrence in the separate agent19 C80 dossier is false on the actual orbit; at t=124 its right stack is 000000001100000111, not the predicted right stack. Use this replacement theorem.

The full C80 child proof (502 OPEN occurrences, including this formerly exceptional leaf), C96 (101 OPEN occurrences), C34, C58, C71, C103 and C112 compiled locally; the complete 95-child composition has now also passed hosted source checking. [Raw49Progress88.lean](Raw49Progress88.lean) remains an earlier exact 88-residual local refinement. C103 initially hit a local memory limit; its missing shard compiled successfully at lower concurrency. The accepted 95-child parent theorem supersedes the need to rely on that partial 88-residual refinement.

The exact planned 95 child keys equal the Progress95 residual roster in both directions: the generated Lean module from [emit_roster_check.py](emit_roster_check.py) compiled exact_coverage and exact_reverse with only propext. The source gate cannot silently omit a listed residual.

## Reproduction and final composition

- [recovered_families.xz.b64](recovered_families.xz.b64) is the 269-entry exact-keyed family fixture; uncompressed SHA256 727b6a44832c8291ec96cecb12a787961c775223f998a7ec49a3d9c6ab1ddc1f. [emit_recovered.py](emit_recovered.py) deterministically reconstructs schedules (uncompressed bank SHA256 df93a287a3a60cb713b4f014d3b500a4750b24de1863ba4514864f145e467e1e) and emits proof modules. The missing historical sweeps.b64 is no longer a dependency.
- [emit_transfer_rle.py](emit_transfer_rle.py) reconstructs the 80 automata from the already committed exact-keyed RLE and block fixtures via Agent4's quotient and TwoSidedAutomata checker.
- [far_replay.cpp](far_replay.cpp) replays the combined base36 DFA bank (128-bit masks, up to 20 states). [prepare_transfer.py](prepare_transfer.py) integrates the new proofs and late queries into the established canonical child generator, requiring exact literal-table coverage at every OPEN leaf.
- [build_transfer.py](build_transfer.py) compiles common witness sources, all selected child modules, and the parent aggregate. It rejects nonstandard axiom dependencies and requires exact residual count. With all 95 child proofs, the aggregate emits `BB6.Agent7Raw49Complete.cover`. This theorem was compiled successfully by the final join in run 46273928926; the join also checked the exact residual count and printed the theorem's axiom profile.

The selective manual workflow [agent7-raw49-transfer.yml](../../.github/workflows/agent7-raw49-transfer.yml) was dispatched for all 95 children at pinned revision 3258817fa41ac69bc21342a23eb832dd7ff2ea36: [run 46273928926](https://github.com/FlareZ123/bb6/actions/runs/46273928926). The common witness job passed and uploaded [artifact 15315447411](https://github.com/FlareZ123/bb6/actions/runs/46273928926/artifacts/15315447411), digest sha256:54f76f88d3e53b839b5a8fbf227637fd7b6682943573df41d6f74c2335067410. All 19 independent five-child shards and the exact parent join succeeded. The final shard artifact is [15318146983](https://github.com/FlareZ123/bb6/actions/runs/46273928926/artifacts/15318146983); the aggregate artifact is [15317864175](https://github.com/FlareZ123/bb6/actions/runs/46273928926/artifacts/15317864175), digest `sha256:928ff75f3a945e44cb5ce607738cec0489aa07f76e71d08ff027d888010d1e1f`. The local 5.8 GB container required one or two Lean workers for memory-intensive shards; the hosted matrix succeeded without shard retries. The generated parent is one of the prerequisites for consuming the Raw49 canonical representative, not an unconditional BB(6) theorem. Exact Canonical35 membership/removal is still a separate global integration obligation owned by Agent40.
