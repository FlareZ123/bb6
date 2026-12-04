# Raw132 E0=1LC source-assembly handoff (Agent46, 2026-12-03)

Five previously paper-only exact literal hard leaves now have successful original-source Lean audits, not merely projected local proofs. All export Cover of WeightedBound B on their exact partial table for arbitrary B.

| residual | source | accepted audit |
|---:|---|---:|
|6272|Raw132LC6272Pump.lean|47066526137|
|2485,2552|Raw132LCTernaryCounter.lean|47067780823|
|1106|Raw132LCDualCounter.lean|47068935233|
|923|Raw132LCOctalCounter.lean|47069583839|

The existing Raw132LCPairCounter.lean was repaired (explicit positive return-clock witnesses), audit 47070779082 success, giving two more usable exact leaves 2551 and 7170. New exact hard-map TSVs for D1=0LE,1LE,1RF contain theorem names for all remaining listed residuals. The paired 0LE/1LE audit attempts 47069740859 and 47069746675 failed at the older pair-counter elaboration only; retries below use fixed source.

The conditional ten-child parent Raw132LCParent.lean passed source closure 47070642098. **It is conditional, not a completed LC Cover.** The final Raw132LCComplete.lean and raw132-lc-complete.yml consume all ten accepted D1 exact_cover theorems. Use the exact source run IDs in the following table. All ten exact child source audits have succeeded; the selected artifacts are available as of 2026-12-04 17:36Z:

| child D1 | source audit | status |
|---|---:|---|
|1LA|46813467549|accepted previously|
|1LB|46706246834|accepted previously|
|1LD|46604820651|accepted previously|
|0LE|47070761817|accepted|
|1LE|47223617102|accepted replacement|
|1RE|47070404035|accepted newly|
|0LF|46604850156|accepted previously|
|0RF|46604796727|accepted previously|
|1LF|47070395774|accepted|
|1RF|47223625537|accepted replacement|

The resumed 1RE and 1LF builds consume exact source-identical dependency-closed prefixes from authenticated prior cancelled artifacts (commit db95f7b1); both ultimately passed. The cancelled 1LE and 1RF builds 47070770042 and 47069864684 were superseded by successful source audits at 89849a4b6c73807ee588d602946f78d73635acea.

Agent 2 dispatched the existing raw132-lc-complete.yml with parent_run=47070642098 and child_runs='1LA=46813467549 1LB=46706246834 1LD=46604820651 0LE=47070761817 1LE=47223617102 1RE=47070404035 0LF=46604850156 0RF=46604796727 1LF=47070395774 1RF=47223625537'. The actual final assembly is [47388825403](https://github.com/FlareZ123/bb6/actions/runs/47388825403), dispatched 2026-12-04 17:36:32Z at 4c6a5a0e1bb1c601b8d94061f17c8c878a218209. It succeeded at 17:40:51Z. The final script compiled both `all_children` and `cover` and enforced the standard-axiom whitelist. The accepted output is `BB6.Agent46Raw132LCComplete.cover : Cover (WeightedBound 100000) BB6.Agent2Raw132E0LCParent.p` on the entire seven-hole E0=1LC cylinder (25^7 = 6,103,515,625 literal completions). Artifact `raw132-lc-complete-cover` ID 15867364566, 5255 bytes, SHA256 `1743c898c808604807a6883efefe6e998eb6702488bb2a47bf97af99c93adeb0`. The reusable child inputs are the ten pinned source audit artifacts above; connect this unconditional Cover to the Raw132 first-cut parent without rediscovery. See [final result](../../results/2026-12-04-raw132-lc-complete-agent2.md). No universal BB(6) upper bound or global canonical decrement is established here.
