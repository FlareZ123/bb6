# Raw0 F0 exact conditional parent bound

**Locally kernel-checked against source-accepted Raw133 closure.** The independent F0 and E1 proofs combine at the selected F344 continuation. This is a genuine conditional bound, not an accepted global canonical elimination.

## Theorem

`BB6.Agent34F344F0.Join.p5_of_p7 (h : BB6.Agent34F344E1.Join.P7Bound) : ∀ m, compatible p5 m → WeightedBound 7014 m`

Here p5 is `1RB0RC_0LA---_1LD---_1LE---_1RF---_---0RF`, before the first F0 query at step 8; P7Bound is the weighted bound at the selected E1=0LB continuation. The F0 selected move 1RA is handled by the E1 parent theorem, all other 23 ordinary moves and the halt case by this F0 construction. The checked root cut has no residuals. Exact root source SHA256 `7ff9b66dae2ee1979330d8f429dfc3fc82960537d50ef9ad49586fd17467cf37`. Lean 4.36.0-rc2 reports only `[propext, Classical.choice, Quot.sound]` for both p5_bound and p5_of_p7; no native_decide or sorry.

## New classifications

Fourteen immediately closed F0 siblings have exact side-cycle witnesses. Nine larger four-hole siblings are completely closed, accounting for 3,515,625 literal completions.

| F0 move | Invariant / hard leaves | Last-query leaves | Side-cycle leaves | Splits |
|---|---:|---:|---:|---:|
| 1LA | 168 | 1437 | 3571 | 225 |
| 0LB | 227 | 394 | 1795 | 105 |
| 1LB | 8 | 533 | 2450 | 130 |
| 0LC | 244 | 575 | 2126 | 128 |
| 1LC | 15 | 671 | 2742 | 149 |
| 1RC | 241 | 1704 | 3484 | 236 |
| 0LD | 458 | 735 | 2419 | 157 |
| 1RD | 128 | 651 | 2304 | 134 |
| 0LE | 195 | 372 | 1320 | 82 |

Of 1684 hard leaves, 1358 have n-gram invariants, 319 standard block-stack invariants, 2 extended block-stack invariants, 3 novel phase-residue stack invariants, and 2 direct parametric base-four-counter proofs. All 1682 finite certificate theorems have been individually compiled and axiom-audited, as have both direct counter proofs. The two counters share the Digits grammar and a total carry/erase return lemma in F0Base4.lean. The phase abstraction tracks occurrence residues of nonzero finite words and the exact head-near prefix; discovery is untrusted and only the emitted finite graph is checked.

All 198 generated modules compiled locally (113 certificate modules, 75 lower cuts, 9 sibling roots, 1 join). Two concurrent root compilations hit the container's memory ceiling; sequential retries succeeded without proof edits.

## Reproduction

Use the accepted dependency artifact 15297282276 from run 46228796517 and the exact n-gram / FastBiDFA sources and RFLE tool artifact documented in ../agent34-f344-e1/README.md. Reproduce the E1 modules first. Tools directory must contain discover, ngram, run42.py, minimize132.py, emit_packed132.py. The executable discover comes from RFLE artifact 15307130898, SHA256 453f931a83f626d26757c219f626f838e6ed02cd2423009adc6e1983b2d21ac6. Run `python discover.py data tools`, then `python emit.py generated data tools` (paths relative to this directory; phase_dfa.py resides next to emit.py). Copy F0Base4.lean and F0CutBase.lean into generated and compile them before generated modules. Set LEAN_PATH to generated, E1 dependencies, and the Raw133 source-accepted closure. Compile F0order.txt in order or parallelize within F0levels.json; the 9 large level-2 roots require sequential checking on a 5.8GB machine. Build F0Join.lean last. Its exact source hash is above.

Source and inputs:
- F0Base4.lean SHA256 b588a07b3c3a973598c964073036bb0b1c57302b4985e3f719f4248603dcb0f7
- F0CutBase.lean SHA256 87c9b4575ccbefa08cea54afad654091b978f7f16daa62b941ae28869483b6a8
- emit.py SHA256 b7164af095c48f5a24d2342eb3b12d431fd9c0eeda00c88208601a09c98707ad
- discover.py checks pinned deterministic search manifests; no further search is necessary.

## Integration

Once Agent50's selected F344 p7 bound is accepted, transport the table equality and apply p5_of_p7, closing all continuations of this F0 parent. No claim of global Raw0 closure or BB(6) exactness is made.
