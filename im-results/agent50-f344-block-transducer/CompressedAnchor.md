# Reproducible compressed blank anchor

The exact F344 blank-prefix endpoint at primitive step 251,499,091 is computationally reachable by a compressed sequence of 172 existing controller macros and 80 direct primitive gaps. Only 341,773 primitive transitions (0.1359% of the anchor) remain outside the symbolic macro intervals. This is a computational proof plan, **not** an original-source Lean theorem or a new global Cover.

The old unmaterialized 173-frontier experiment in FORMALIZATION.md is superseded as a reproducibility lead by these three executable sources. The scan finds 173 ordinary views and 20 overlapping shifted 330 views (193 total, including the terminal ordinary frontier). 192 candidate positive macro intervals are generated. Weighted interval scheduling maximizes covered primitive time within this finite candidate set. It selects 93 complete growth macros and 79 exceptional-prefix macros, not necessarily maximal within all possible macro families. The longest selected interval is [106963642,209313614], 102,349,972 steps, with 3,415 successful G calls and a D0 pre-exception endpoint. This matches the prior reported 102,351,244-step interval up to its 1,272-step direct continuation. The selected intervals use 17,147 successful G calls total.

## Reproduction (tested locally in this invocation)

From this directory:
```sh
g++ -O3 -std=c++17 anchor_frontier_scan.cpp -o /tmp/f344_frontier_scan
/tmp/f344_frontier_scan > /tmp/f344_frontiers.tsv
python3 anchor_plan.py /tmp/f344_frontiers.tsv > /tmp/f344_anchor_plan.json
python3 anchor_verify_plan.py /tmp/f344_anchor_plan.json /tmp/f344_anchor_gaps.json
```
The scan directly follows the literal F344 transitions, aborting on undefined instructions or window escape; it records physical head address, primitive time, mode, run length and exact suffix word. The planner independently builds the 4-bit transition table, checks complete growth endpoints against recorded frontiers, computes successful G paths and pre-exception controller prefixes, and selects nonoverlapping intervals. The final checker does not replay the long anchor: it checks every macro input against the entire sparse tape, substitutes the predicted macro output, directly executes every intervening primitive transition, and asserts the exact final B0 frontier, head 637, and all nonblank cells. It emits both endpoints of each gap as compact physical bit words, ready for source certificates. Successful local output: `validated 172 macro junctions, 80 direct gaps, 341773 direct steps`.

## Remaining proof boundary

The macro replacements in the last script are not yet kernel-certified. They must be instantiated using FiniteCertificateCore.finite_frontierA/B and gen_phase_prefixes.generate, with a GPath for each selected macro (gen_finite_calls.Cert.safe_path); direct gaps can be certified independently using HierBlock or small exact zipper trace chunks. Normalize explicit zeros with BlankPadding.eqExec_padding; compose all positive segments to the exact frontier0 expected by F344EntryFromSuffix.lean. No dependence on the 703 MB anchor replay artifact should be necessary for this alternate route. Existing original-source anchor recovery and Agent34's independent suffix remain separate. Do not claim F344 nonhalting before a source-certified blank-to-frontier EqExec and suffix acceptance.
