# Raw55 exact local frontier

**Mathematical status (3 December 2026).** Raw55 is an unresolved Canonical37 representative, parent `1RB---_1RC---_0RD---_1LD0RE_------_------`. Its checked canonical cut has 274 five-hole residuals; three sweep certificates leave 271. The largest separately accepted group is the 93-child full E1 sibling refinement (271→178, weighted bound 100006). Other accepted groups below overlap neither it nor each other, except the already removed sweep in LB1A. Their simultaneous consumption is the [accepted exact join](Raw55Union169.lean), source gate [46965674055](https://github.com/FlareZ123/bb6/actions/runs/46965674055): 271→102 at weighted bound 100006.

| Exact source group | New post-sweep rows | Source gate |
|---|---:|---|
| Nine whole E1 siblings | 93 | [46848739869](https://github.com/FlareZ123/bb6/actions/runs/46848739869), accepted |
| All 1LA/1LF, plus 12 zero-LF children | 54 | [46848891232](https://github.com/FlareZ123/bb6/actions/runs/46848891232), accepted recovery |
| 1LB Batch A | 3 | [46848439269](https://github.com/FlareZ123/bb6/actions/runs/46848439269), accepted recovery |
| Zero-RC exact children | 11 | [46849819241](https://github.com/FlareZ123/bb6/actions/runs/46849819241), accepted |
| 1LB Batch B | 6 | [46846442039](https://github.com/FlareZ123/bb6/actions/runs/46846442039), Lean compiled, reporting-count gate failed |
| Zero-LF 0LB and 1LC | 2 | [46847943107](https://github.com/FlareZ123/bb6/actions/runs/46847943107), Lean compiled, reporting-count gate failed |

Both reporting-count failures printed the exact refined theorem with only propext, Classical.choice and Quot.sound. No standalone success is attributed to them. The new join reuses their exact compiled dependency closures, type-checks the combined theorem, and independently compares the selected predicate against an E1/C1/F0 roster selector. Its accepted weighted bound is 100006. The kernel checked the exact selector agreement, count of 169 removed, count of 102 surviving, and refined theorem.

### Remaining exact local obligations after Union170 (before newer joins)

| E1 | Rows |
|---|---:|
| 0LB | 8 |
| 0LE | 14 |
| 0LF | 7 |
| 0RC | 0 |
| 0RD | 6 |
| 1LB | 10 |
| 1LE | 16 |
| 1RA | 13 |
| 1RE | 10 |
| 1RF | 17 |
| **Total** | **101** |

Z1LF/168 (`1RB---1RC1LF0RD1LF1LD0RE0LF0RC1LA0LB`) is solved by [an unbounded binary counter theorem](Raw55Z1LF168Counter.lean), source gate [46966791731](https://github.com/FlareZ123/bb6/actions/runs/46966791731). Its complete frozen child partition from 46849265353 passed [46966804338](https://github.com/FlareZ123/bb6/actions/runs/46966804338). The [170-child composition](Raw55Union170.lean) passed [46970335232](https://github.com/FlareZ123/bb6/actions/runs/46970335232): 101 residuals, with kernel-checked exhaustion of E1=0RC.

Three additional source-accepted local closures are now available: [Raw55ZeroRDFull](Raw55ZeroRDFull.lean), run [46972174581](https://github.com/FlareZ123/bb6/actions/runs/46972174581), proves six E1=0RD children at weighted bound 55000; [Raw55LAOLFLFUnion](Raw55LAOLFLFUnion.lean), run [46401727508](https://github.com/FlareZ123/bb6/actions/runs/46401727508), proves 41 LA/OLF/LF children at bound 13000; and [Raw55OLFExtraD](../agent25-raw55/Raw55OLFExtraD.lean), run [46755910548](https://github.com/FlareZ123/bb6/actions/runs/46755910548), proves one additional E1=0LF/F0=1RE child at bound 7014. The six ZeroRD children intersect the 101-row Union170 remainder in exactly six entries, leaving 95 before the 41-child/ExtraD join.

The new [four-source composition](Raw55Union172.lean) consumes the compiled closures from those four accepted runs (Union170, ZeroRDFull, LAOLFLFUnion, ExtraD) and computes overlaps by exact Lean list filtering; it does not add child counts as if the groups were disjoint. Source gate [47001332803](https://github.com/FlareZ123/bb6/actions/runs/47001332803) is in progress. Its `#eval` and kernel-checked partition theorem determine the final residual count. Until that gate passes, the 95-row post-ZeroRD frontier is the latest proven intermediate count. The other almost-complete child, OLF1RA/874 (`1RB0LE1RC1LF0RD---1LD0RE1RD0LF1RA0LB`), remains open from frozen run 46846668610. Do not repeat its discovery partition.

The previous 46-child result, complete LF1LB affine/counter proofs, and all prior discovery witnesses remain unchanged; see the historical ledger below. The join uses a single manual shared dispatcher and six pinned artifacts via [merge_union169.sh](merge_union169.sh). No local Lean executable was available in this invocation (container and Python returned ClientError before execution), so source acceptance was performed in remote CI. No Raw55 Cover or universal BB(6) bound is claimed.

## Historical source and discovery ledger

### Earlier branch certificate ledger (historical snapshot)

| E1 | Current original-source status | Weighted bound | Matches among post-sweep canonical residuals |
|---|---|---:|---:|
| 0RA | Accepted [46255517359](https://github.com/FlareZ123/bb6/actions/runs/46255517359) | 100006 | 12 |
| 0RE | Accepted [46188727780](https://github.com/FlareZ123/bb6/actions/runs/46188727780) | 7014 | 6 |
| 1LC | Accepted LC job [46189223899](https://github.com/FlareZ123/bb6/actions/runs/46189223899) | 7014 | 6 |
| 1RD | Accepted [46206898206](https://github.com/FlareZ123/bb6/actions/runs/46206898206) | 13000 | 6 |
| 0RF | Accepted RF job [46190856366](https://github.com/FlareZ123/bb6/actions/runs/46190856366) | 7014 | 14 |
| 0LB | Candidate; first packed checkpoint source run [46293859440](https://github.com/FlareZ123/bb6/actions/runs/46293859440) failed on initial-zipper namespace. Corrected source; [46295079975](https://github.com/FlareZ123/bb6/actions/runs/46295079975) is a retry at an earlier revision. | 55000 | 8 |
| 0RC | Complete discovery candidate; [46294951355](https://github.com/FlareZ123/bb6/actions/runs/46294951355) source gate in progress | 13000 | 12 |
| 0RB | Complete discovery candidate; original-source gate did not finish | 100006 | 12 |
| 0LA | **Complete discovery candidate**; [source gate 46296621192](https://github.com/FlareZ123/bb6/actions/runs/46296621192) | 7014 | 13 |
| 1RB | **New complete discovery candidate**; original-source gate prepared | 13000 | 13 |

The four-branch [241-residual composition](Raw55AcceptedSubset.md) has the four independent accepted Covers, but run [46283630999](https://github.com/FlareZ123/bb6/actions/runs/46283630999) failed in its combined Lean module; the disjunction and arithmetic proof fixes are on main. Its proposed Canonical37 graft has 277 hypotheses (36 unchanged representatives and 241 Raw55 residuals). The [LB/RF extension](Raw55AcceptedSubsetPlusLBRF.md) is candidate-only until LB and the combination are accepted. Agent25 is handling the broader source composition; do not duplicate its in-flight gates or count proposed roster sizes as accepted.

## New 0LA complete discovery partition

Parent `1RB---_1RC---_0RD---_1LD0RE_---0LA_------`. Exact first-query candidate discovery uses the existing `fast_partition.cpp` at cap 1000, lookback 32.

| Split | Cycle | Last | Open | FAR | N-gram | Affine sweeps | BiDFA |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 16,107 | 288,836 | 73,296 | 8,330 | 7,525 | 599 | 171 | 35 |

The unclassified open count is zero. Open mass before certificate replay is 10,779,650; cycle mass 212,525,900; first-query bounded mass 20,835,075; total 244,140,625. Discovery maximum query 840 and cycle endpoint 979. No late last-hole leaf is needed, so the proposed weighted bound is 7,014. This is computational discovery evidence; the generated Lean `all_branch` must pass before promotion.

The exact compact certificate bank is [la_candidate.json.gz](la_candidate.json.gz). Decompress with Python `gzip.open(..., "rt")`; its uncompressed SHA-256 is `cfdbb65adadd454d920bc3e87167c88f7bf0c8465a9c8135a8cab66730962255`. It contains FAR seed codes, exact affine sweep recipes, n-gram row indices/widths/counts, and BiDFA parameters/expected sizes. The open roster and full tree hashes bind to the existing partition generator. BiDFA machine 2157 was reduced from a 26,008-state abstraction to 1,317 states with 127 predecessor edges by parameter refinement. Large n-gram certificates are checked through row-sharded proofs; sweep recipes are split into batches of 12. Reproduce with `python generate_siblings.py LA` from the repository environment and the manual coverage target `weighted-tnf-raw55-siblings-la`.

A complete accepted 0LA Cover would remove 13 additional five-hole canonical residuals, because the 0LA/0RC sweep cylinder is already removed. Literal mass and canonical residual count are different quantities.

## New 1RB complete discovery partition

Parent `1RB---_1RC---_0RD---_1LD0RE_---1RB_------`, cap 1000 and lookback 32.

| Split | Cycle | Last | Open | FAR | N-gram | Affine sweeps | BiDFA | Late last |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10,209 | 196,217 | 34,782 | 3,809 | 3,591 | 156 | 36 | 21 | 5 |

All open IDs are disjoint and covered. Completion mass 244,140,625 = 223,933,625 cycle + 18,873,375 first-query bounded + 1,333,625 open. The largest additional last-hole endpoint is 10,057 at C1 in `1RB0LA_1RC1RF_0RD---_1LD0RE_1LE1RB_0RE1LA`. This motivates conservative weighted bound 13,000; packed checkpoints avoid a single huge kernel reduction. Hard nonhalting leaf 3748 (`1RB0LC_1RC1RF_0RD1LF_1LD0RE_---1RB_1LC1RA`) admits a length-16 period-three block stack abstraction (threshold 2, modulus 2) with 2,840 abstract states and 690 predecessor edges, a finite inductive certificate candidate.

The witness bank [rb1_candidate.json.gz](rb1_candidate.json.gz) has uncompressed SHA-256 `2dad93301b6a737e63d6d344a5dc3421465cc5c5d2002992118ba5f05e989f65`. Reconstruct with `python generate_siblings.py RB1`; target `weighted-tnf-raw55-siblings-rb1`. Large n-gram leaf 565 (42,727 abstract states) uses row-sharded checks and two-worker compilation. If accepted, 1RB discharges 13 more canonical residuals. Combined 0LA and 1RB cover 26 additional post-sweep canonical leaves, subject to acceptance.

## 1LF exact subparent refinement (29 November 2026)

The E1=1LF cylinder has 22 matching canonical five-hole F0 children in the post-sweep frontier. Instead of a monolithic six-hole audit, the two smallest complete subparent sources are composed in [Raw55LFSubparents.lean](Raw55LFSubparents.lean). Original-source gate [46303370410](https://github.com/FlareZ123/bb6/actions/runs/46303370410) succeeded, including the axiom audit of `refined`. It proves the local post-sweep 271-leaf frontier may be reduced to 269 using the two exact F0 children 0RD and 0LD; weighted bound 7014. This is **not** a global Canonical37 graft or full Raw55 Cover.

| F0 | Open | FAR | N-gram | BiDFA | Source status |
|---|---:|---:|---:|---:|---|
| 0RD | 18 | 18 | 0 | 0 | Accepted |
| 0LD | 212 | 206 | 6 | 0 | Accepted |
| 0LC | 293 | 283 | 9 | 1 | Candidate |
| 1LC | 203 | 201 | 0 | 2 | Candidate |
| 0RF | 305 | 297 | 5 | 3 | Candidate |
| 1RD | 674 | 666 | 4 | 4 | Candidate |

The additional four replay banks are in [lf_more_subparents.json](lf_more_subparents.json), with independent exact source composition [Raw55LFMoreSubparents.lean](Raw55LFMoreSubparents.lean) and [gate 46304175787](https://github.com/FlareZ123/bb6/actions/runs/46304175787). All six candidate children have exact cap-1000/lookback-32 partition hashes and a complete witness assignment. Each child covers 25^5 = 9,765,625 literal completions; the two accepted ones cover 19,531,250, and all six would cover 58,593,750. The four-candidate count is not source-accepted until that gate passes. The two compositions both refer to the same post-sweep baseline, so their residual counts must be combined via an explicit union filter before claiming a joint refinement.

## E1=1LA exact B1 subparent refinement

Three previously unclassified canonical five-hole children now have complete computational candidate partitions at cap 1000, lookback 32. Each covers 25^5 = 9,765,625 literal completions using the same first-query/cycle partition and FAR/ngram certificate family.

| B1 | Splits | Cycles | Last | Open | FAR | N-gram |
|---|---:|---:|---:|---:|---:|---:|
| 0RD | 362 | 6,946 | 1,357 | 24 | 24 | 0 |
| 0LD | 805 | 15,282 | 3,041 | 193 | 189 | 4 |
| 1LC | 1,623 | 29,429 | 7,594 | 307 | 294 | 13 |

The disjoint candidate witness assignment is complete for all 524 opens. Exact partition hashes, seed banks and n-gram widths/counts are in [la1_subparents.json](la1_subparents.json); the original-source consumer is [Raw55LA1Subparents.lean](Raw55LA1Subparents.lean). The generator accepts LA10RD, LA10LD, LA11LC and refines B1 (1,true) after E1=1LA. The original-source gate [46313541702](https://github.com/FlareZ123/bb6/actions/runs/46313541702), pinned to 5363c45bb79e5278c1021586f668398911accd81, succeeded. These three exact B1 children are included in the 41-child [Raw55LAOLFLFUnion](Raw55LAOLFLFUnion.lean) source gate [46401727508](https://github.com/FlareZ123/bb6/actions/runs/46401727508). Their overlap with the larger Union170/ZeroRD selection is accounted for only by the explicit Union172 filter; do not add their counts independently. This remains a local conditional refinement, not a global Canonical37 decrement.

### Final difficult B1=1LF leaf: exact two-phase sweep

The previously sole unresolved open leaf 11 admits a constructive P/Q section recurrence with blank entry at 31,727 and full epoch cost 16K+52n+850. See [the exact map and source-proof candidate](Raw55LA11LFSweep.md). The original-source Lean gate and full B1=1LF partition integration are still required. This is not yet a source-accepted child Cover.

## Existing recurrence and finite-bound discoveries

The 0RE branch has four unrestricted little-endian binary counter families with entry 31 and return cost 16 + 2*lead(x), plus a four-bit block counter with cost 20 + 8*lead(x). The 1LC counterparts have costs 20 + 4*lead(x) and 24 + 8*lead(x). The accepted sources derive arbitrary-list induction, rather than extrapolating finite traces.

The 1RD leaf `1RB1LF_1RC1RB_0RD---_1LD0RE_1LF1RD_1LA0LE` reaches undefined C1 after 12,989 live steps; choosing halt gives 12,990, refuting a uniform Raw55 bound of 7,014. The accepted 1RD sibling uses 13,000.

The 0LB leaf `1RB0LA_1RC---_0RD0RA_1LD0RE_0RF0LB_1LF0LA` reaches undefined B1 after 54,988 moves. `Raw55LongQuery.lean` and `emit_long_last.py` decompose this exact packed zipper run into 108 blocks of at most 512 steps; concatenation proves the same original last-hole query, with all four final check conditions independently kernel-checked. Original-source LB acceptance remains pending.

## Next decisive test

Accept the 0LA and 1RB branches from original source, consume its exact canonical matches together with the other accepted branches, and continue to the remaining Raw55 representatives. Do not remove a global roster entry until the complete parent Cover and its global consumer pass source acceptance. The champion lower bound alone does not establish BB(6).
