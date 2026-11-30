# Raw36 D1=0LE (D104): corrected canonical census and residual certificates

## Proven results and limits
The earlier zero-open / 86-step candidate report was incorrect. The exact
machine `1RB0LF_1RC0RB_0RD1LE_0LD0LE_1LA1LF_1LC---` makes 1136 ordinary
moves before its halt, with weighted score 1137 for zero blank delay.
`Raw36D104Witness1136.lean` proves that a Cover at 1136 is impossible;
`Raw36D104Witness.lean` independently supplies a 743-score counterexample.
The weighted target for the new tree is 2100. This is **not yet a proved
upper bound**. `Raw36D104Cut.lean` establishes the parent Cover conditional
on 15 children; nine direct children are proved by translated cycles.

## Corrected candidate census
Parent: `1RB---_1RC---_0RD---_0LD0LE_------_------`; cut 5; first unknown
query E1 at ordinary step 6. All 24 E1 branches were run with the corrected
search, short=80, period=60, long=2000, longPeriod=256, maxNodes=1200000.
3,730,560 child tree nodes, 155,439 splits, 2,711,256 cycle leaves, 61,866
internal FAR leaves, 741,895 last leaves, 897,334 possible first-hole halts
at splits, 60,104 distinct OPEN tables. Max observed candidate weighted
score 1142. Sorted OPEN roster SHA256:
`584ea84f4f6594949996c04c132eead34de829d56a8e7ddba234385d10502630`.

Exact disjoint partition of the 60,104 OPEN roster:
- 58,657 FAR candidates via 441 D110 seed DFAs;
- 1,368 structured candidates via 27 D110 parameter families;
- 75 newly discovered/replayed structured certificates, all locally
  independently kernel-checked under Lean 4.36.0-rc2; standard axioms only;
- 3 late translated cycles, locally kernel-checked in Raw36D104Late.lean;
- The sole literal without a census-derived candidate certificate was `1RB1LD_1RC0RB_0RD1RF_0LD0LE_1RA1LE_---0LD`. It now has a source-accepted universal nonhalting proof in `Raw36D104BinaryCounter.lean`: a six-phase runway coupled to a width-(k+3) binary counter, with F0 left genuinely unassigned (outer `none`). Lean 4.36.0-rc2 source closure and the printed-axiom audit passed in [CI 46310633317](https://github.com/FlareZ123/bb6/actions/runs/46310633317), compiled artifact 15330146385.

The 75 new structured rows reside in new-structured42.tsv (42), 
new-structured25.tsv (25), compressed-hard16.tsv (2), compressed-hard6.tsv
(6). The latter eight use explicit replayable finite DFA pairs, not oracle
claims. The 25 were checked after incidence quotient compression; the 42
were checked directly. The 58,657/1,368 inherited candidates and the
full canonical audit tree still need source compilation. No D104 root
acceptance or global frontier decrement is claimed.

## Reproduction
1. Run `node discover.cjs 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23`.
2. Download `found.tsv` from D110 artifact 15266667082 (SHA256
   ed56aa2f9f27a140ad580d3b6f88a8bcfc70a5479eb32fdb29489663b0bdad67)
   and `structured.json` from D110 artifact 15266524122 (SHA256
   a56b0a2558ee5576ce2de4f40069a39349d06e10764ea4aec70a29ed2c9c5560).
3. Run `python prepare_banks.py . /path/to/found.tsv /path/to/structured.json out`.
   This script packages the previously locally reproduced partition; the
   complete end-to-end script itself has not been rerun since packaging.
4. `python compress.py new-structured25.tsv compact25.tsv`; then use
   `python emit.py compact25.tsv /path/to/generated/D104Extra` and similarly
   for the other banks (unique output prefixes give unique namespaces).
   Compile each generated module against the exact existing
   TwoSidedAutomata/FARCheck closure and audit its axioms. The newly
   namespaced emitter is a packaging improvement over the locally tested
   identical proof bodies. Original source-checks used existing D112
   dependency objects. FAR candidates must go through the FAR checker,
   not the Python discovery implementation.

## Source-closure execution

The complete generated tree was packaged in CI run [46319102770](https://github.com/FlareZ123/bb6/actions/runs/46319102770), artifact 15333199710 (`raw36-d104-generated-source`, SHA256 `e4a9c61b8edcb033ee0e859d426397cc0d3ffbc4450969fdced02c81558ecd92`). The subsequent Kid01 compiler was interrupted by runner shutdown (exit 143), not by a reported Lean rejection. Reuse this exact generated source; no new census is needed.

The shared manual workflow profile `raw36-d104` accepts `d104_prepare_run_id=46319102770`. The first focused acceptance target is `Raw36D104Kid10.lean` (76,921 nodes / 22 regions), run [46330979737](https://github.com/FlareZ123/bb6/actions/runs/46330979737), queued at dispatch. This is not an acceptance claim.

For later child runs pass successful prior child run IDs, comma-separated, in `d104_child_run_ids`. The new `merge_child_closures.py` authenticates source inventory, exact child roots, accepted run metadata and dependency object digests, and merges reusable compiled closures. The final `Raw36D104Cover.lean` run requires all 15 child IDs if using the merged-cache route: 01,04,05,07,10,11,12,13,14,16,17,20,21,22,23. It still recompiles the requested root against the validated dependency graph and checks its axioms. No candidate or cached object alone proves the parent Cover.

## Remaining research
The former million-step/suffix-language investigation is superseded by the
source-accepted binary-counter proof in `Raw36D104BinaryCounter.lean`. It
defines the exact D104 partial table with only F0 unassigned, proves blank-root
entry into epoch 0 at step 542, and proves a strictly positive transition from
every epoch k to epoch k+1. The invariant is the existential family of epoch
configurations; the six-phase runway and binary counter establish the
induction without a finite simulation cutoff. The transitive Lean 4.36.0-rc2
source compile and printed-axiom audit passed in CI 46310633317.

The last discovery holdout therefore has a source-accepted universal
nonhalting proof. That still does not complete the D104 child or root: the
other 60,103 census candidates and the full canonical audit tree need source
compilation, then all 15 nontrivial E1 children must be assembled through the
existing D112 semantic join architecture and `Raw36D104Cut.cut2100`. No D104
root acceptance or global frontier decrement is claimed.
