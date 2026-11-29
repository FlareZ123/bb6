# Raw54 E1=0LB residual replay

Parent: `1RB---_1RC---_0RD---_1LD0LE_---0LB_------`.
The frozen first-hole census, from workflow run 46239503671, has 2,576 open keys of total completion mass 171,200. Reuse artifact 15301812969 (census) and artifact 15303036034 (FAR CEGIS results), rather than rerunning the time-bounded CEGIS search.

* The 833 FAR witnesses (mass 62,225) from the existing CEGIS artifact were locally checked in all 53 generated source modules and their aggregate, after correcting the duplicated import keyword in the failed workflow's generated aggregate (the current generator already contains the correction).
* The 1,575 new symbolic sweep witnesses (mass 101,175) are disjoint from those FAR keys. All 132 generated Lean modules passed Lean 4.36.0-rc2, and every `covered` theorem uses only propext, Classical.choice, Quot.sound. This is a family of proofs of nonhalting for **every compatible completion**, not merely simulation of a single completion.
* The compact column-major delta-index XZ archive stores exact census indices and entry/base/slope anchors. All 1,575 anchors replayed to the identical original certificate (initial shape and phases). The independent Lean source checker tests the blank entry, each symbolic phase, parameter increment and positive cost. Thus `covered (B : Nat)` is available for arbitrary B. No growth inference from finite trace alone is accepted.

Reproduce with the exact census open.txt (SHA256 9e03bbe0d1faa536f2f5dd0897b351ff82e430d440d8bd67bf74cb08698ba11d):

```sh
python im-results/agent8-raw54/next/replay_zero_lb_sweep.py open.txt > sweeps.jsonl
```

Use the `emit_sweep.py` source from the frozen first-bank archive, as in `prepare_lc_ledger.py`, with arguments `sweeps.jsonl GENERATED 12 Raw54ZeroLBSweep`, then compile the generated sources against the original dependency closure. The local accepted dependency objects were from source-accepted 1LC ledger artifact 15298016818 (SHA256 cd1a0d6072a0895223e155382c3725e09b17c9cc00fecff9c0fccc3d596c607f). The generated source namespace is BB6.Agent8Raw54.Raw54ZeroLBSweepNNNN.

## Second pass: 166 additional certified keys

The 168 remaining keys were reduced to two by 146 finite-stack nonhalting invariants (mass 7,250) and 20 finite-run certificates (mass 500). All of these individual theorems passed local Lean 4.36.0-rc2 with standard axioms only. Total: 2,574 of 2,576 exact open keys, mass 171,150 of 171,200.

- `replay_zero_lb_stack.py open.txt GENERATED` replays the frozen 146 recipes using `zero_lb_stack.cpp`, minimizes by congruence refinement, validates closure independently, and emits Lean. For ID 125 use `split_large_stack.py` to shard the large checker source (see its usage); IDs 137 and 147 use the packed checker via `emit_zero_lb_packed.py`. The compact adapter is a refactoring of the locally accepted packed emitter; full remote-script end-to-end replay remains to be run.
- `replay_zero_lb_finite.py open.txt GENERATED` emits the finite-run proofs. `Raw54FastStack.lean` proves integer-stack simulation of original semantics, and `Raw54FastSweep.lean` proves repeatable transfers independent of the surrounding tails. The deepest first-hole run is exactly 1,434,280 steps; its 4,350 compressed segments contain 2,285 sweeps accounting for 1,424,175 steps. The other deep run reaches its hole at 95,996 steps. Use the common weighted bound 2,000,000.
- `compose_lb_ledger.py open.txt GENERATED` emits the aggregate of 299 certified banks plus two explicit Cover hypotheses. The locally generated `Raw54NextLBResidualLedger.coveredWith` compiled with only propext, Classical.choice, Quot.sound. The subsequent monolithic `Raw54LBExactRoster` equality exceeded the 4 GiB local memory budget; its formal check remains open. The exact roster reconciliation from the frozen disjoint indices and FAR tables independently matches the census. For a future lower-memory proof, split encodeKey-map equalities into small bank groups, then sort the resulting numeric lists separately.

## Two remaining explicit hypotheses

Census index 2273: `1RB---_1RC0LE_0RD1RF_1LD0LE_1RB0LB_0RA0RB`

Census index 2415: `1RB0LA_1RC0LB_0RD0RE_1LD0LE_1RF0LB_0RA---`

Each has mass 25. Both were simulated exactly for one billion primitive steps without reaching the hole. This is **not** proof of nonhalting. FAR CEGIS dimensions 9 through 21, both directions, bounded 15 seconds per configuration, found no witness. Symmetric/asymmetric block-run abstractions and backward prefix saturation did not close. The first machine exhibits long left drift with variable inter-run gaps; the second exhibits growing oscillations and repeated 0011 patterns. New invariant/macro induction is preferable to merely extending the step limit.

The 13 heavy-prefix jobs for the 0LB tree were dispatched in run [46253384506](https://github.com/FlareZ123/bb6/actions/runs/46253384506); their results must be accepted before whole-child closure. The root generator now uses B=2,000,000. Neither the 0LB whole child nor the Raw54 parent is closed. The global Canonical37 roster remains unchanged.


Final local reconciliation: the multiset of all 833 FAR, 1575 sweep, 146 stack and 20 finite keys plus exactly the two listed holes equals the original 2576-key census, with masses 62225, 101175, 7250, 500, and 50 respectively. The alternative compact decoded-census source generated by commit 87137a45 also exceeded the 4 GiB memory ceiling in kernel equality reduction. The next formal join should check small bank code maps individually, then merge the literal codes or use a larger CI runner; no exact-roster kernel acceptance yet.
