# Raw54 E1=1RD: complete source-accepted child Cover

Target: `1RB---_1RC---_0RD---_1LD0LE_---1RD_------`, six unassigned transition slots. The weighted bound used for the complete child is 100,000. This is one of the retained Raw54 parent cylinders, not a global roster removal.

## Strongest source evidence

All eleven heavy E0 children now have **unconditional original-source local Lean 4.36.0-rc2 Covers at weighted bound 100,000**. The local theorem names are `BB6.Agent8Raw54.ChoiceRootClosed.cover00`, `cover05`, `cover06`, `cover07`, `cover11`, `cover12`, `cover13`, `cover17`, `cover18`, `cover19`, `cover23`. Each proof uses the exact table-identity transport, kernel-checked sorted residual-key subset inclusion and the source-accepted residual-bank theorem. Each reported exactly `[propext, Classical.choice, Quot.sound]`. No native oracle or additional axiom was used.

The thirteen non-heavy E0 children and the immediate halt are discharged by `BB6.Agent8Raw54.ChoiceRoot.root`, also compiled locally with standard axioms. That theorem takes precisely the eleven heavy Covers. Consequently the mathematical child partition is closed by the checked components. The aggregate theorem `BB6.Agent8Raw54.ChoiceRootClosed.cover` passed original-source Lean 4.36.0-rc2 and the standard-axiom gate in [run 46228050992](https://github.com/FlareZ123/bb6/actions/runs/46228050992), yielding [artifact 15297620000](https://github.com/FlareZ123/bb6/actions/runs/46228050992/artifacts/15297620000), SHA-256 `6f85d2bf2934f2ec402558edd55774c710bee9b39b18154a34a2d3cc8721873a`. The whole child is now source-accepted at weighted bound 100,000.

The accepted eleven branch-receipt source jobs are:

| E0 move code | Run | Artifact |
|---:|---:|---:|
| 0 | 46204349328 | 15287128452 |
| 12 | 46204349328 | 15288305989 |
| 5 | 46209709601 | 15289303040 |
| 6 | 46209709601 | 15288969360 |
| 7 | 46209709601 | 15289406636 |
| 11 | 46209709601 | 15289847537 |
| 13 | 46209709601 | 15290645104 |
| 17 | 46209709601 | 15291272622 |
| 18 | 46209709601 | 15289239357 |
| 19 | 46209709601 | 15290890591 |
| 23 | 46209709601 | 15290298612 |

Residual bank `Raw54ResidualLedger.covered`: run **46203978826**, artifact **15286763097**, all 671 historical residual keys. The original tree/bank input is artifact 15257790728 from run 46130918355. Local merge authenticated the 12 artifact ZIP hashes against GitHub metadata, all per-module source/object hashes and shared identities, recursively checked manifest dependency identities, and confirmed the pinned Lean executable hash. It produced **4518** unique source/object modules. This is a reuse of accepted CI-produced objects, not an independent recompilation of the thousands of original modules.

## Reproduce the aggregate

Use the existing manual workflow `.github/workflows/agent8-raw54-onerd-choice.yml`, mode `assemble`, with
```json
{"0":46204349328,"5":46209709601,"6":46209709601,"7":46209709601,"11":46209709601,"12":46204349328,"13":46209709601,"17":46209709601,"18":46209709601,"19":46209709601,"23":46209709601}
```
The revised [root generator](Raw54ChoiceRootGen.py) emits independent `Raw54ChoiceRootJoinNN.lean` modules before the final aggregate; [the receipt consumer](compose_onerd_choice.py) compiles each separately. Locally, all eleven joins took 5.52–23.43 seconds individually (maximum RSS 2,741,096 KiB). The all-import final process incurred extensive paging in a 4 GiB cgroup; the larger runner successfully completed the last aggregate and exported its audited manifest in the run above. No new branch discovery or residual-bank replay is needed. The final theorem is a single application of the already checked `ChoiceRoot.root` to the eleven separately checked Covers.

## Historical research and mathematics

The initial 169-DFA ancestor-pruned tree has physical completion mass 25^6 = 244,140,625. Its 671 open partial machines had mass 24,575. Those are no longer open in the checked residual ledger. The previous 128 sample nonhalting proofs were source-accepted in run 46122224331; the untrusted search, source-certified two-hole growth, long first-hole witnesses and FAR-choice envelopes are preserved in the repository and the previous revision of this dossier. See [two-hole return theorem](../../results/2026-11-28-raw54-onerd-twohole-growth-agent8.md), [long first-hole families](../../results/2026-11-28-raw54-onerd-long-first-hole-chunked-agent8.md), and [factored envelope method](ChoiceCutReceipt.md). The initial search upper observation of 992 was only a cutoff-limited estimate; the checked upper bound is 100,000.

The actual BB(6) maximality theorem still requires complete Raw54 and every other retained parent Cover, followed by authenticated global consumption.
