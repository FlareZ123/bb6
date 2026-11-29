# Complete weighted Cover for Raw34, D1=1RD, C1=0RB

**Source-accepted 2026-11-29.** The six-hole partial table

```
1RB---_1RC---_0RD0RB_1LC1RD_------_------
```

has a hypothesis-free `Cover (WeightedBound 431)` over every compatible completion. Under the repository's normalized 1RB convention and halt-query accounting, every compatible machine either never halts or its ordinary halt score plus any admissible initial blank delay is at most 431.

## Exhaustive proof

The first unknown query is B1. Split into the 25 physical alternatives (24 moves and HALT). Sixteen children are immediately covered by finite halting, side-cycle or closed-control certificates. Five harder representatives are classified using complete first-unknown-query trees, and four further children are covered by E/F renaming (fixing the initial state and preserving the weighted bound).

| B1 action (physical code) | Plan nodes | Initial capped leaves | FAR | Additional proofs |
| --- | ---: | ---: | ---: | --- |
| 0LE (6) | 16,751 | 165 | 165 | 0 |
| 0RE (12) | 9,726 | 39 | 38 | 1 explicit inductive growth |
| 1LA (14) | 22,026 | 434 | 430 | 4 symbolic pumps |
| 1LE (18) | 32,051 | 424 | 417 | 6 symbolic pumps, 1 long side cycle |
| 1RE (24) | 14,526 | 112 | 110 | 2 symbolic pumps |
| Total | 95,080 | 1,174 | 1,160 | 14 |

Every terminal leaf is discharged. Last-hole compression checks the halting completion and proves that all other completions have no HALT instruction; the checker validates each split over the exact source transition alternatives. For growth leaves the finite starting trace and repeated-block actions establish an unbounded family. In particular the exceptional 0RE completion with F0 unconstrained has the direct recurrence `run0 p (12*n+25) (family n) = some (family (n+1))`, starting at step 14 and adding three marked cells. Another exceptional row has a 16-bit alternating growth family with entry step 57 and cost 192n+264.

The five representative trees were subdivided into <=250-node individual kernel checks and smaller groups to control elaboration memory. The final theorem composes these representatives, four transported siblings, and 16 direct Covers.

## Accepted artifact and reproducibility

- Theorem: `BB6.Agent23Raw34D1RD_C1RB.cover`.
- Source: [Raw34D1RD_C1RB.lean](../im-results/agent23-raw34-frontier/Raw34D1RD_C1RB.lean), [generator](../im-results/agent23-raw34-frontier/generate-c1rb-representative.mjs), [symbolic witnesses](../im-results/agent23-raw34-frontier/c1rb-growth-witnesses.json), [explicit growth](../im-results/agent23-raw34-frontier/Raw34TripleFLeftGrowth.lean).
- Original-source Lean 4.36.0-rc2 [CI 46232732657](https://github.com/FlareZ123/bb6/actions/runs/46232732657), head `a5585fdc66e499e4f640d2ad3ad2e6b5446de724`: all five representative jobs, shared checker preparation, and final composition succeeded. Each job passes the repository standard-axiom audit.
- Complete artifact `a23-c1rb-complete`, ID **15298713297**, ZIP SHA-256 `5178dd3a312a4058b59904ab53eb68b7f6910994d2589ccc199c521e20a3ba7f`, source imports, compiled objects, manifest, closure log. [Artifact link](https://github.com/FlareZ123/bb6/actions/runs/46232732657/artifacts/15298713297). Reconstruct by dispatching [agent23-raw34-c1rb.yml](../.github/workflows/agent23-raw34-c1rb.yml).
- The initial explicit recurrence and NeverHalts proof were accepted in source CI 46231638442 before a runner shutdown during the larger aggregate job; the complete five-hole child subsequently passed CI 46232349687. The six-hole run above supersedes both.

The cylinder comprises 25^6 = **244,140,625** literal physical tables (gross, not new marginal over earlier overlapping banks). The upper bound 431 uses maximum ordinary score 426 plus the safe five initial blank-delay steps; it is not claimed tight.

## Global relevance and limitation

The complete C1=0RB branch is available for a D1=1RD source split consumer. Raw34 itself remains open, as does the full D1=1RD parent. The accepted global Canonical38 interface retains Raw34 as one hypothesis; this result does not itself decrement that frontier. The next mathematical step is an exact split-tree consumer for other C1 branches, then remaining D1 branches. Do not add gross cylinder mass to earlier overlapping mask unions.
