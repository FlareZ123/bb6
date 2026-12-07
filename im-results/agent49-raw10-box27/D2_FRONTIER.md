# D0=2 exact first-query frontier (2026-12-07)

This is untrusted computational discovery for nine complete candidate children of Box27's accepted canonical113 residual roster. It is not a new accepted source theorem or a global BB(6) decrement. For D0=2 the queried next slot is B1 (index 3); each representative child fixes six of twelve table entries and represents 25^6 physical completions prior to E/F transport.

## Reproducible census

Build `first_query_census.cpp` with g++ -O3 -std=c++17. Run `./census 2 3 1 3 4 6 8 12 13 15 17 18 19 20`. The untrusted 128-bit relative-stack simulation exactly covers its 120-step horizon. A translated-cycle test and the same E/F canonical branching rule prune the search; emitted timeout rows are retained for further proof-generating discovery. Counts below are before FAR pruning, so a later FAR closure of an ancestor may remove some of these rows.

| B1 | Nodes | Halt | Cycle | Timeout | Status after extended search |
|---|---:|---:|---:|---:|---|
| 1 | 49551 | 9627 | 36745 | 1197 | Complete candidate |
| 3 | 64226 | 12843 | 47204 | 1610 | Complete candidate |
| 4 | 132701 | 34006 | 86466 | 6921 | Complete candidate |
| 6 | 54376 | 10521 | 39387 | 2293 | Seven difficult rows left |
| 8 | 62101 | 13936 | 42299 | 3382 | Complete candidate |
| 12 | 46226 | 7582 | 36562 | 233 | Complete candidate |
| 13 | 29426 | 5587 | 22403 | 259 | Complete candidate |
| 15 | 67026 | 13924 | 49641 | 780 | Complete candidate |
| 17 | 79001 | 15085 | 58748 | 2008 | Complete candidate |
| 18 | 167176 | 33962 | 118107 | 8420 | One difficult row left |
| 19 | 99326 | 21143 | 71179 | 3031 | Complete candidate |
| 20 | 167301 | 46146 | 106075 | 8388 | One difficult row left |

All 38,522 initial timeout rows were tested with the baseline two-stack FAR pool, then the remaining rows with extended simulation. Phase-aligned factor automata close hundreds of the remaining rows, often with small automata; the descriptor records a bitset of (depth residue, suffix factor) pairs. The exact exceptional hints are saved in refined_far.py; d2_aligned tries the cheap aligned pool only for D0=2. The two late query branches B1=6 and 18 were expanded (25 children each), with all descendants classified. Four B1=6 rows halt at 6537, 5591, 6537, 5758 live steps; the generator's LATE_HALTS table demands exact replay, not an assumed upper bound.

## Residual rows

These nine rows are still open under the current *diagnostic* search. They have not been proved to run forever, and a long simulation is not such a proof.

```
8,3,11,18,13,13,2,23,4,18,1,0
8,6,11,20,13,13,2,17,15,22,4,0
8,24,11,6,13,13,2,17,15,2,4,0
8,24,11,6,13,13,2,17,15,10,4,0
8,21,11,6,13,13,2,19,3,7,17,0
8,23,11,6,13,13,2,19,3,5,17,0
8,21,11,6,13,13,2,20,3,8,19,0
8,3,11,6,13,13,2,23,3,12,19,0
8,3,11,6,13,13,2,23,4,12,19,0
```

All nine survive one million live transitions; several exhibit growing tape and long sweep-like behavior; no asymptotic growth law is claimed. For B1=20 the return configurations A, blank left stack, right word show a counter-like sequence: empty, 1, 101, 1101, 10101, 11011, 101101, 1101001, 1010101, 1101101. The first return times are 0,4,20,38,60,78,102,126,148,166. A promising exact proof is a grammar-preserving prefix transducer for returns to the blank-left A configuration, proving F1 cannot be queried. This remains a hypothesis, not a proof. In 100,000 live steps the exact simulator found 4,172 blank-left A returns: one empty word, one single 1, and 2,085 each beginning 101 and 110. Every nonempty word begins and ends in 1. No observed word contains 000, 1100, or 1111. The strict alternating front-prefix phase is a useful candidate macro-invariant; it must be proved under arbitrary tails, not merely sampled. Standard suffix, modular factor-set, run-factor and occurrence-count pools, plus longer alignment through period 16, failed on these nine; do not simply repeat them.

## Source gate

Use workflow agent49-box27-sharded-child.yml with target 02vXX and an appropriate shard count. D0=2 prefix is Box27Orbit02VXX; parent literal is [8,-1,11,B1,13,13,2,-1,-1,-1,-1,-1]. D2/12 and D2/15 sharded gates dispatched in runs 47768417896 and 47768425167; source theorem acceptance is required before claiming a decrement. The other seven complete candidates are ready for targeted hosted gates. Do not start nine fresh full-tree searches simply to duplicate the census.

Important: the compiler shards all originate from one generated source snapshot and verify exact part source hashes; the final join imports all dependency-closed part objects and checks the full original-source bound and transitive axiom audit. Only a successful final join accepts the child.
