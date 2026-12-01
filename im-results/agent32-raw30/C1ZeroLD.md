# Raw30 / C1=0LD: exact six-hole child Covers

**Current mathematical boundary (1 December 2026).** The first D1 query is at ordinary step 6. The kernel-checked first-query join (`Raw30ZeroLDJoin.lean`, run [46413993396](https://github.com/FlareZ123/bb6/actions/runs/46413993396)) closes eleven canonical ordinary choices by side cycle and retains exactly nine canonical children. Each fresh-state E choice has literal multiplicity two. Eight whole-child Covers are source accepted: six at weighted bound 2000 and 1LA,1RE at 20000. All nine children are now discovery-complete, including the final hard F1-hole leaf of 1RE, which has an original-source nonhalting certificate. Whole-parent closure is still open.

| D1 | Canonical cut status | Source evidence / exact candidate census |
| --- | --- | --- |
| 0LA | accepted Cover | [46411706927](https://github.com/FlareZ123/bb6/actions/runs/46411706927) |
| 0LB | accepted Cover | [46411714111](https://github.com/FlareZ123/bb6/actions/runs/46411714111) |
| 1LB | accepted Cover | [46411720966](https://github.com/FlareZ123/bb6/actions/runs/46411720966) |
| 1RD | accepted Cover | [46417942256](https://github.com/FlareZ123/bb6/actions/runs/46417942256), artifact 15379553113, SHA-256 `fe7a619138746f3dcd1bac7498d614bcbf2ec34a49b823ce39c22b6a2a23750d` |
| 0RE | accepted Cover | [46413009355](https://github.com/FlareZ123/bb6/actions/runs/46413009355) |
| 1LA | accepted Cover | [46590732222](https://github.com/FlareZ123/bb6/actions/runs/46590732222), artifact 15460178882, bound 20000. |
| 0LE | accepted Cover | [46659491302](https://github.com/FlareZ123/bb6/actions/runs/46659491302), artifact 15493654102, bound 2000. |
| 1LE | candidate complete | 958561 nodes, 15913 open, 14605 ngram, 1274 run, 25 block, 9 late; run 46418342517 lost runner after 473/3694 modules (exit 143) |
| 1RE | accepted full Cover | [46589714374](https://github.com/FlareZ123/bb6/actions/runs/46589714374), artifact 15458642637, bound 20000. 394273 nodes, 8658 open. |

The preceding five-child conditional composition [46585575627](https://github.com/FlareZ123/bb6/actions/runs/46585575627) passed the exact original-source parent gate. It imports the five accepted child Covers and proves `BB6.Agent32Raw30ZeroLDJoin.cover_of_remaining` at bound B ≥ 20000, with exactly **four** residual moves: **1LA, 0LE, 1LE, 1RE** (codes 2,16,18,19). The checked multiplicity-weighted mass is 7 × 25^6 = 1,708,984,375, 28% of this branch. Artifact 15457127242, ZIP SHA-256 `fe8414fa9a75e9e59035843e4f1270b4c55e972df3dee93c00b7a7beb2b9fbbd`. The preceding four-child composition [46485845531](https://github.com/FlareZ123/bb6/actions/runs/46485845531) had five residuals (32%); the earlier three-child composition had six (40%).

## Mathematical nonhalting certificates

- For `1RB1RE1RC1LE0RD0LD1LB1RD1LC1RF---0RA`, the all-time source recurrence is (u,v) → (v+1,u), entry step 52, positive cost (8(2v+1)+22)(3u)+(8(2v+1)+22+3(2u+1)+18). [Raw30ZeroLDOneRDGrowth.lean](Raw30ZeroLDOneRDGrowth.lean), run [46413615408](https://github.com/FlareZ123/bb6/actions/runs/46413615408), theorem `BB6.Agent32Raw30ZeroLDOneRDGrowth.never`, axioms propext and Quot.sound. The other hard leaf has a width-12 complement-run certificate (2781 rows); both are consumed in the accepted 1RD child.
- For `1RB0LE1RC0RF0RD0LD1LB1RE1LA0LC0RA---`, the exact two-stack pair-run invariant closes at 8185 joint states. The focused Lean run [46485651944](https://github.com/FlareZ123/bb6/actions/runs/46485651944) accepts the original-source `BB6.Agent32Raw30ZeroLDOneREPairRun.never`. Agent50 independently obtained a 1683-state macro safety certificate ([dossier](../agent50-raw30-run-macro/README.md)); it is not a second decision. The 1RE child manifest already consumes the accepted exact literal theorem, and the complete cut is now accepted in 46589714374.

## Next missing proof edge

The eight-child composition passed [46662226886](https://github.com/FlareZ123/bb6/actions/runs/46662226886), artifact 15494378433, SHA-256 `e08a4c6e0474618cbb16fc994eedbcaa1a2439e55c86fd4a3289b2ba3b23213e`. The only residual D1=1LE (code 18) has mass 2 × 25^6 = 488,281,250 (8%). The prepared-once parallel gate is running as 46663998761. Do not rediscover their already complete candidates. The large 1LE gate failed because of runner shutdown, not a Lean theorem diagnostic. Use resumable, short dependency-closed shards rather than re-running the same monolithic build. No top-level Raw30 or Canonical37 decrement is claimed.

## Detailed candidate rosters and historical counterevidence

### 1RE hard leaves (candidate evidence only)

```
1RB1LF1RC0RB0RD0LD1LB1RE0LA---1LA0LC late555
1RB0LB1RC0LC0RD0LD1LB1RE1LA1RF1RB--- 3 2 4
1RB0LE1RC0RF0RD0LD1LB1RE1LA0LC0RA--- pair-run: source accepted 46485651944
1RB0LF1RC---0RD0LD1LB1RE1LA1RB0LA0RC 4 3 4
1RB---1RC0LF0RD0LD1LB1RE1RD0RA0RA0LB 4 3 4
1RB0LB1RC1LF0RD0LD1LB1RE1RD---0RF1RA 2 3 3
1RB---1RC0RB0RD0LD1LB1RE0LE1LF1LA1LD late973
1RB1RA1RC0LC0RD0LD1LB1RE0RF---1LD0RA 3 0:4:2:4 0:3:2:4
1RB1RC1RC0LC0RD0LD1LB1RE0RF---1LD1RA late952
1RB0LC1RC---0RD0LD1LB1RE0RF0RE1LF0LA late612
1RB---1RC0LC0RD0LD1LB1RE1LF1RA---0LB 3 2 4
1RB0RC1RC0RA0RD0LD1LB1RE1LF---1LA0LF late6003
```

The formerly unresolved F1-hole machine has observed seed F0 configuration left 001, right 10001 at t=20; later right 1(0001)^k for k=4 at t=121, 9 at t=596, 173 at t=251371. No hole query in 20M simulated steps. This is not a proof. Symmetric aligned ngrams through width 9 and equal/complement run-block variants through width 8 did not resolve it; broad asymmetric search timed out. Prefer deriving its exact macro dynamics to repeating that search.


### 1LE discovery roster (candidate evidence)

Counts: 958561 nodes (15913 open, 196543 last-hole, 685785 cycles, 20380 state closures, 39940 splits), 14605 ngram, 1274 run, 34 hard. All 34 now have discovery-level candidates (after the later aligned block certificate): nine late single-hole halts, 24 aligned certificates. The formerly remaining hard table was `1RB---1RC0LC0RD0LD1LB1LE1RF0LB0RA1RF`. Its A1 query was not reached in 10M raw steps. Tape is a variable-gap sweep pattern, with right runs of zeros separated by 1, left runs of ones separated by 0. This is not a proof.

```
1RB1LD1RC1LA0RD0LD1LB1LE1RF0RA---0RE late5039
1RB---1RC0LC0RD0LD1LB1LE1RF0LB0RA1RF 3 0:6:3:3 0:8:2:3
1RB0LE1RC0LF0RD0LD1LB1LE0RA0LB1LC--- late561
1RB1LE1RC0RF0RD0LD1LB1LE1LA0LC---0RB 3 4 4
1RB1RE1RC0LF0RD0LD1LB1LE1RA0LC---0RA 5 4 4
1RB1RE1RC1LF0RD0LD1LB1LE1RA0LC---0RA late919
1RB1RB1RC0RF0RD0LD1LB1LE1RA1LD---0RC late852
1RB1LB1RC0LF0RD0LD1LB1LE1RF1LD---0RA late1568
1RB0LC1RC0LF0RD0LD1LB1LE1RF1LD---0RA late1654
1RB0LE1RC1LA0RD0LD1LB1LE1RF1LD---0RB 8 0:4:2:1 0:4:2:1
1RB1LF1RC1RA0RD0LD1LB1LE0RA0LE1LE--- 2 1 1
1RB---1RC1LF0RD0LD1LB1LE0RA0LE1RA1RF 3 1 1
1RB---1RC1RF0RD0LD1LB1LE0RA0LE1RA--- 3 1 1
1RB---1RC1RF0RD0LD1LB1LE0RA0LE1LB1RA 3 1 1
1RB---1RC1RF0RD0LD1LB1LE0RA0LE1LD1RA 3 1 1
1RB---1RC1RF0RD0LD1LB1LE0RA0LE1RD1RA 4 1 1
1RB---1RC1RF0RD0LD1LB1LE0RA0LE1RD1RB 3 1 1
1RB---1RC1RF0RD0LD1LB1LE0RB0LE1RA--- 3 2 1
1RB---1RC1RF0RD0LD1LB1LE0RB0LE1LB1RA 3 2 1
1RB---1RC1RF0RD0LD1LB1LE0RB0LE1LD1RA 3 2 1
1RB---1RC1RF0RD0LD1LB1LE0RB0LE1RD1RA 4 1 1
1RB---1RC0RF0RD0LD1LB1LE1RB0LE1RD1RA late613
1RB---1RC1RF0RD0LD1LB1LE0LF0LE1RA0RA 3 2 2
1RB---1RC1LF0RD0LD1LB1LE0RF0LE1RA1RF 3 1 1
1RB---1RC1RF0RD0LD1LB1LE0RF0LE1RA--- 3 1 1
1RB0RB1RC---0RD0LD1LB1LE1LF0LE1RA1RF 2 1:4:2:1 1:4:2:1
1RB---1RC0LD0RD0LD1LB1LE1RF0LE1LB0RA 4 3 4
1RB---1RC0LD0RD0LD1LB1LE1RF0LE1LC0RA 4 3 4
1RB0RD1RC1RB0RD0LD1LB1LE1LA0LF---0LA late15111
1RB1RE1RC1RA0RD0LD1LB1LE0RA0LF---1LA late1007
1RB---1RC1RA0RD0LD1LB1LE1LE0LF0RA0LF 2 1 1
1RB---1RC1RA0RD0LD1LB1LE1LF0LF0RA0LF 2 1 1
1RB---1RC1RE0RD0LD1LB1LE1RA0LF0RA0LF 3 1 1
1RB---1RC1RE0RD0LD1LB1LE1RA0LF0RE0LF 3 1 1
```


The formerly unresolved 1LE table `1RB---1RC0LC0RD0LD1LB1LE1RF0LB0RA1RF` has a discovery-level width-3 asymmetric equal-run block certificate with left parameters 0:6:3:3 and right 0:8:2:3 (2250 joint states). The previous bounded run did not itself prove nonhalting.

For the 1RE pair-run leaf, the naive product of left/right regular constraints is not inductive: e.g. L=0100110011111111100111111, R=000101000101 gives adjacent right ones after 22 steps. This explains the need for the accepted joint invariant rather than a product language. The width-12 1RD block checker uses rowsCheck ranges of 16 rows; the successful whole-child run supersedes the earlier interrupted monolithic block check.

## Full 1RE child accepted (2026-12-01 06:24 UTC)

[46589714374](https://github.com/FlareZ123/bb6/actions/runs/46589714374) completed the exact entire six-hole `ZeroLDOneRE` root Cover at weighted bound 20000. Artifact 15458642637, ZIP SHA-256 `d52aba9bfe11930f362cf9f44fd4e93cbc033ad882091ed0bb20f44b46992380`. Source pinned to 4c8e0ee408d08503d8d0c68b7da944840eb4c969. The first 24-shard run 46585984054 completed 12 shards and saved the other 12 partial checkpoints; resume 46588650754 finished all remaining shards, verified the merge of 1521 modules (13 deferred), and failed only because the old build driver used a missing local Lean path. After exporting the runner's installed Lean path (13f2b240), final assembly consumed both prior runs without recompiling shards and passed the original-source root standard-axiom gate. This is a whole-child proof; the six-child parent composition passed [46590226536](https://github.com/FlareZ123/bb6/actions/runs/46590226536), artifact 15459610300, ZIP SHA-256 `00d5da313a97ceef615e4b350149b15c6fedaeefe0e148143884b200b4059f91`. The checked exact remaining D1 children 1LA,0LE,1LE, literal mass 5 × 25^6 = 1,220,703,125 (20%).
