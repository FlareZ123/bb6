# Raw132 E0=0RF / F0=1LB

**Candidate-complete six-hole cylinder; no original-source Lean acceptance yet.** Exact partial table `1RB---1RC---0RD---0RE---0RF---1LB---`. First C1 query at primitive step 7. It has 244,140,625 literal completions. This branch is disjoint from F0=1LA,1LC,1LD,1LE,0LF,1LF.

## Discovery and candidate closure

The exact-cons-word scanner at horizon 10000 yielded 366313 nodes: 281144 side-cycle, 63402 last-hole, 15263 split, 6504 open. Max last-hole query 4829; the proposed parent weighted bound is 10000. Twelve ordinary first-query children close immediately by side cycles. All 6504 open leaves now have candidate nonhalting certificates: 5986 NGram at k≤10, 511 ordinary run/block and seven extended block witnesses. NGram histogram k=1…10: 4028,1114,426,273,81,40,14,4,2,4.

The candidate IDs and exact literals are in [ngram-misses.tsv](ngram-misses.tsv) and [hard-leaves.tsv](hard-leaves.tsv); [run-candidates.tsv](run-candidates.tsv) preserves the independent ordinary search. For the seven hard cases the extended parameters are in [extended-run.tsv](extended-run.tsv). Five large symmetric witnesses were improved by independent left/right block-stack choices before the existing generic bitset checker. Full reached relation sizes (before existing DFA minimization):

| ID | Initial symmetric | Selected |
|---|---:|---:|
| 244 | 691 | 691 |
| 1538 | 10756 | 8047 |
| 1539 | 9366 | 3586 |
| 1555 | 10756 | 8047 |
| 1612 | 403 | 403 |
| 3108 | 11388 | 8531 |
| 6363 | 19672 | 19355 |

These are finite automaton discovery results. Their inductiveness and the last-hole/side-cycle cut are to be independently established by original-source Lean checking. No actual halt or full Raw132 parent decision is asserted.

## Source acceptance

Use the existing manual shared `raw132-branch` profile, root [Raw132RFLB.lean](Raw132RFLB.lean). The reusable [RF sibling preparation](../agent47-raw132-rf-common/prepare_branch.sh) consumes [config.json](config.json), uses the same pinned accepted Raw133/Raw13/Raw30 artifacts and exact candidate generator tools as RFLA, RF0LF and RFLD, and checks the exact source identities before generating child roots and one parent join. The proposed theorem is `BB6.Agent20Raw132RFLB.exact_cover` at WeightedBound 10000, literal code vector `[7,24,11,24,13,24,17,24,21,24,6,24]`. This is an intermediate candidate result, not a global roster decrement.
