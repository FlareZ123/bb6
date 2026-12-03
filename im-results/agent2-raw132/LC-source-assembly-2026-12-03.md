# Raw132 E0=1LC source-assembly handoff (Agent46, 2026-12-03)

Five previously paper-only exact literal hard leaves now have successful original-source Lean audits, not merely projected local proofs. All export Cover of WeightedBound B on their exact partial table for arbitrary B.

| residual | source | accepted audit |
|---:|---|---:|
|6272|Raw132LC6272Pump.lean|47066526137|
|2485,2552|Raw132LCTernaryCounter.lean|47067780823|
|1106|Raw132LCDualCounter.lean|47068935233|
|923|Raw132LCOctalCounter.lean|47069583839|

The existing Raw132LCPairCounter.lean was repaired (explicit positive return-clock witnesses), audit 47070779082 success, giving two more usable exact leaves 2551 and 7170. New exact hard-map TSVs for D1=0LE,1LE,1RF contain theorem names for all remaining listed residuals. The paired 0LE/1LE audit attempts 47069740859 and 47069746675 failed at the older pair-counter elaboration only; retries below use fixed source.

The conditional ten-child parent Raw132LCParent.lean passed source closure 47070642098. **It is conditional, not a completed LC Cover.** The final Raw132LCComplete.lean and raw132-lc-complete.yml consume all ten accepted D1 exact_cover theorems. Use the exact source run IDs in the following table. Status at 09:05:53Z:

| child D1 | source audit | status |
|---|---:|---|
|1LA|46813467549|accepted previously|
|1LB|46706246834|accepted previously|
|1LD|46604820651|accepted previously|
|0LE|47070761817|in progress|
|1LE|47070770042|in progress|
|1RE|47070404035|accepted newly|
|0LF|46604850156|accepted previously|
|0RF|46604796727|accepted previously|
|1LF|47070395774|in progress|
|1RF|47069864684|in progress|

The resumed 1RE and 1LF builds consume exact source-identical dependency-closed prefixes from authenticated prior cancelled artifacts (commit db95f7b1); final root must still compile and pass axioms. 1RE now accepted; no claim that 1LF is accepted yet. This avoids repeating 600/610 and 1050/1090 module builds. 

Next: once **every** listed child run succeeds, dispatch raw132-lc-complete.yml with parent_run=47070642098 and child_runs='1LA=46813467549 1LB=46706246834 1LD=46604820651 0LE=47070761817 1LE=47070770042 1RE=47070404035 0LF=46604850156 0RF=46604796727 1LF=47070395774 1RF=47069864684'. If a child fails, inspect the actual tail and repair the source or resume from verified prefix, not a fresh unconstrained run. The assembly script requires success/title and exact root axioms. Only after its successful audit claim the E0=1LC parent accepted, then connect to the Raw132 first-cut parent. No universal BB(6) upper bound or global canonical decrement is established here.
