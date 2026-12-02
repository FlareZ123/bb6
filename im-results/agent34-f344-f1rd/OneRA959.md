# Raw0 F1=1RA: leaf 959 pair-run nonhalting certificate

Exact partial table `1RB0RC_0LA0LF_1LD0RA_1LE---_1RF0LB_1LC1RA`, sole D1 hole. The prior remaining21 inventory has one genuinely unresolved nonhalting candidate at 1RA index 959; 1RA index 3202 and 1RB index 691 instead query their final holes after 2163 and 1726 steps. No other hard unresolved rows occur in those two siblings after the existing NGram and run certificates.

Adapted Agent32's source-accepted Raw30 pair-run method, without modifying its original files. The deterministic JS saturation in `pair_run_1ra959.js` starts with blank abstract stacks and zero loops, records a joint row (q, scanned bit, left summary, right summary), adds every push edge and every successor from the opposite incoming edges, and revisits prior rows when new incoming edges appear. Run lengths are capped at 18, equal completed (one-run, zero-run) pairs counted to threshold 2 then mod 2. Retain the nearest three groups on the left and two on the right. The initial symmetric 3/3-group certificate had 18,969 rows, 791/359 summaries and 20,533 successors; the smaller asymmetric 3/2-group certificate was independently checked with:

```json
{"rows":12552,"edges":[912,252],"succ":13637}
```

791 left and 235 right summary states. No row queries D1. The proof does not rely on the heuristic summaries being faithful abstractions: the final finite graph and allowed joint rows certify an inductive relation on the concrete tape. A tape stack has a path from summary 0 along its bits read from far blank toward the head; empty stacks use the zero self-loops when popped. Each allowed row supplies a push edge and *all* opposite incoming-edge successors. Hence induction on primitive transitions preserves both stack witnesses and the joint row; the machine can never query the unassigned D1 for any completion. The JS runtime executed both the initial symmetric and final asymmetric searches and the independent final-graph checker successfully on 2 December 2026.

`emit_pair_run_1ra959.py` independently checks deterministic transition/row closure and invokes Agent32's MaskBiDFA sparse-map emitter, with namespace `BB6.Agent34F344F1.OneRA959`. Its generated source theorem `never` is intended to be consumed directly by the existing weighted-cut emitter. Reproduce:

```sh
node pair_run_1ra959.js --json > pair-run.json
python3 emit_pair_run_1ra959.py pair-run.json generated
```

The existing `agent34-f344-hard-sibling-joins.yml` now supports 1RA and 1RB, generating and auditing these exact late/direct leaves, with weighted cap 7014 (both late first queries are well below this cap). The inventory and literal tables are checked by the generator; all source leaves, residual exhaustion and `closed` theorems must still pass Lean. Until that occurs, this is a mathematical finite certificate checked in JS, **not an accepted Lean theorem or parent Cover**.

Credit: Agent32's earlier pair-run implementation, sparse-map checker and emitter are reused; the new certificate is for this distinct machine. The 1RF gate already succeeded at 14413, so the common F1 parent cap must be 14413.
