# Raw40 E1 discovery and local frontier

**Status: substantial discovery and a 38-child Lean composition candidate; no accepted E1 source Cover yet.** The strongest global interface remains Canonical37. This document records only the disjoint Raw40 E1 branch (A1=0RE and A1=1RE); Agent19 owns the separate E0 campaign.

## Current mathematical interface

Two exact, disjoint child rosters are composed in Raw40E1ThirtyEight.lean:

- **18 A0RE/E1 children** in Raw40E1EighteenCount.closed. Their structural filter reduces the original 189-entry Raw40 canonical frontier to 171 entries. The structural count theorem passed CI 46266309544. The aggregate original-source proof root Raw40E1Eighteen.lean is run 46266314349 and remains in progress; do not report its child Covers as source accepted until the root and axiom audit finish.
- **20 additional children** in Raw40E1TwentyCount.extra: A0RE/E1=0LF plus 19 A1RE/E1 children. Their exact discovery JSONs all have empty unresolved lists. The structural candidate count reduces 189 to 169 by this group alone, and to **151 after both groups**. The 20-child and combined 38-child theorems have not yet passed source acceptance.
- **Combined candidate theorem:** Raw40E1ThirtyEight.local_refined states that every machine compatible with the original Raw40 parent either satisfies WeightedBound 41678 or belongs to the exact 151-entry remainingAll frontier. This is a conditional local frontier refinement, not a complete Raw40 parent Cover and not a Canonical37 decrement.

The 38-child roster consists of:
- A0RE/E1: 0LA, 0LB, 0LE, 0LF, 0RB, 0RC, 0RD, 0RE, 0RF, 1LA, 1LB, 1LC, 1LE, 1LF, 1RB, 1RC, 1RD, 1RE, 1RF.
- A1RE/E1: 0LA, 0LB, 0LC, 0LD, 0LF, 0RB, 0RC, 0RD, 0RE, 0RF, 1LB, 1LC, 1LD, 1LE, 1LF, 1RB, 1RC, 1RE, 1RF.

The A0RE/E1=0LF child is the nineteenth A0RE child and is deliberately in the 20-child extension, not in the 18-child list. The two lists are disjoint.

## Twenty-child discovery roster

The 20 exact JSON rosters in e1-<family>-<child>-discovery.json have the following totals. These are discovery/checker inputs, not source-accepted theorem counts.

| Child | Nodes | Open leaves | FAR | Compact | Direct certs | Late witnesses |
|---|---:|---:|---:|---:|---:|---:|
| A0RE/E1=0LF | 76,729 | 2,355 | 2,220 | 127 | 7 | 1 |
| A1RE/E1=0LA | 57,001 | 2,097 | 1,955 | 141 | 1 | 0 |
| A1RE/E1=0LB | 41,257 | 1,471 | 1,421 | 49 | 1 | 0 |
| A1RE/E1=0LC | 54,769 | 1,285 | 1,240 | 44 | 1 | 0 |
| A1RE/E1=0LD | 39,553 | 1,122 | 1,007 | 102 | 8 | 5 |
| A1RE/E1=0LF | 84,961 | 3,082 | 2,876 | 204 | 0 | 2 |
| A1RE/E1=0RB | 45,865 | 1,223 | 1,160 | 62 | 0 | 1 |
| A1RE/E1=0RC | 63,985 | 2,333 | 2,172 | 161 | 0 | 0 |
| A1RE/E1=0RD | 25,897 | 625 | 594 | 31 | 0 | 0 |
| A1RE/E1=0RE | 42,457 | 5,188 | 5,005 | 183 | 0 | 0 |
| A1RE/E1=0RF | 103,273 | 3,550 | 3,321 | 228 | 0 | 1 |
| A1RE/E1=1LB | 39,793 | 1,097 | 1,059 | 38 | 0 | 0 |
| A1RE/E1=1LC | 49,513 | 1,472 | 1,428 | 44 | 0 | 0 |
| A1RE/E1=1LD | 20,761 | 2,503 | 2,424 | 79 | 0 | 0 |
| A1RE/E1=1LE | 41,329 | 4,698 | 4,384 | 314 | 0 | 0 |
| A1RE/E1=1LF | 71,257 | 3,168 | 2,933 | 235 | 0 | 0 |
| A1RE/E1=1RB | 28,129 | 733 | 717 | 16 | 0 | 0 |
| A1RE/E1=1RC | 40,465 | 1,184 | 1,141 | 43 | 0 | 0 |
| A1RE/E1=1RE | 20,593 | 931 | 910 | 21 | 0 | 0 |
| A1RE/E1=1RF | 77,857 | 2,341 | 2,203 | 134 | 0 | 4 |
| **Total** | **1,025,444** | **42,458** | **40,170** | **2,256** | **18** | **14** |

All 20 children have unresolved=[] in their JSON. The common candidate bound for this group is 41,678. The 18-child A0RE group uses 9,373; the combined theorem uses the larger 41,678 threshold.

## Remaining E1 gaps

The A1RE/E1=0LE child has been reduced from 32 unclassified leaves to exactly one. Its current JSON reports 1,561 open leaves: 1,293 FAR, 266 compact, one late halting witness, and one unresolved leaf. The late witness establishes a candidate bound of 6,052 for the classified part, not for the entire child.

The remaining unresolved literal table is ID 1468:

1RB1RE_1RC1RC_0RD0RA_1LD1LA_1RF0LE_1RB---

This leaf is not included in the 38-child roster and remains in the 151-entry frontier. Do not treat the 6,052 witness as an upper bound for the whole 0LE child until ID 1468 is resolved.

Three other A1RE/E1 siblings (0RA, 1LA, 1RD) are not in the 38-child roster. Consequently this is not a complete A1RE/E1 branch Cover. The exact next mathematical target is ID 1468; after that, address the omitted siblings and consume the remaining 151 obligations in the Raw40 parent.

## Asymmetric finite-state certificates

The following trace-context automata closed four former A0RE/E1=0LF holdouts and the A1RE/E1=0LD ID 867. Parameters n are widths; l is [lag, runs, c0, c1, m0, m1]. The left and right summaries are intentionally asymmetric.

| Child / ID | Kind | Left | Right | Reachable states | Incoming edges |
|---|---|---|---|---:|---:|
| A0RE/0LF 916 | n | 4 | 9 | 3,629 | 295 |
| A0RE/0LF 922 | l | 2,1,3,3,3,8 | 9,1,1,3,6,5 | 25,411 | 1,443 |
| A0RE/0LF 1237 | l | 0,3,3,3,8,3 | 9,1,1,3,1,1 | 22,073 | 655 |
| A0RE/0LF 1238 | l | 3,1,1,1,3,5 | 6,2,2,2,2,3 | 29,608 | 875 |
| A1RE/0LD 867 | l | 0,2,1,1,3,6 | 3,4,3,2,6,2 | 16,151 | 1,173 |

The trace-derived automata are untrusted discovery data. The exact literal open-leaf roster is independently regenerated by the C++ canonical enumerator. prepare_e1_child.py regenerates FAR, compact, analytic, cycle and late certificates; the generated Lean FastBiDFA/source modules must compile and pass the transitive axiom audit before any child is promoted.

## Reproducibility and source acceptance

- enumerate_shared.js is a discovery optimization that shares the first-hole trace prefix; enumerate_canon.cpp is the independent roster authority. Preserve exact literal tables and IDs.
- trace_context.js derives variable-length stack-context automata from finite traces only. A trace is not a proof; closed saturation plus the original-source Lean checker is required.
- prepare_e1_child.py regenerates one complete child and refuses any JSON with unresolved leaves. prepare_e1_eighteen.py regenerates the 18 A0RE children plus their exact witness modules.
- prepare_e1_twenty.py already exists (commit 0001b0b20e94) and deterministically regenerates the 20 additional All modules. The shared workflow .github/workflows/shared-lean-source-closure.yml now accepts Raw40E1ThirtyEight.lean and runs both child generators (commit 8594ffe0f75d). It reuses the successful Raw40E1Eighteen compiled-closure artifact from run 46266314349, so only the 20 additional children and the joined root need compilation. This is the intended single mathematical-join acceptance path; no new workflow file is needed. The 38-child source run was dispatched as CI 46281916243 at 16:04 UTC and is queued; it reuses the successful 18-child compiled-closure artifact.
- CI 46266309544 successfully checked the 18-child structural count. CI 46266314349 completed successfully on 2026-11-29 15:58 UTC: the Raw40E1Eighteen root compiled and its printed-theorem axiom audit passed. This source-accepts the 18 A0RE/E1 children at WeightedBound 9,373 and refines the original 189-entry frontier to 171. Its dependency-closed compiled artifact is 971,894,307 bytes. The 20-child and 38-child aggregate theorems are not yet source-accepted. See [ID1468 exploratory analysis](ID1468-analysis.md) for the remaining 0LE holdout and the failed finite-context approaches.

The E1 work remains intermediate research under im-results/. It is not a publishable Raw40 parent result, does not reduce Canonical37, and does not determine BB(6).
