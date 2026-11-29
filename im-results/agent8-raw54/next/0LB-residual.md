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

There remain 168 keys after these disjoint banks (153 requiring further invariants, 15 observed finite first-hole candidates). No full 0LB child or Raw54 parent Cover is asserted here.
