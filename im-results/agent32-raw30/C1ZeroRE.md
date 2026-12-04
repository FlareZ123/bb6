# Raw30 C1=0RE: new frontier (2026-12-02)

Parent `1RB---_1RC---_0RD0RE_1LB---_------_------` reaches E0 after 6 transitions. Five states are introduced; the 24 ordinary E0 choices are already literal (no state multiplicity at this second split). The immediate scan closes 13 by translated cycles. Retained codes are 2,10,12,14,15,16,18,20,21,22,23 (11 children); the first-query halt is bounded. The exact parent join is kernel accepted in [46859932290](https://github.com/FlareZ123/bb6/actions/runs/46859932290); the residual children are still obligations.

## E0=0LD

Exact candidate enumeration at horizon 500: 762889 tree nodes, 34539 open, 32337 NGram, 2176 symmetric run, 26 hard. The exact hard table list and finite first-query lengths are in `zerore-zerold-hard.tsv`. Fifteen first queries are at most 5694, giving short bounded-close candidates. Nine other tables admit aligned-block pair certificates:

| Index in hard list | Width | Left | Right | Joint states |
|--:|--:|---|---|--:|
| 7 | 2 | 0:4:2:3 | 0:4:2:3 | 4039 |
| 8 | 2 | 0:3:2:1 | 0:3:2:1 | 1333 |
| 9 | 3 | 0:4:1:2 | 0:4:1:2 | 655 |
| 10 | 2 | 0:3:2:1 | 0:3:2:1 | 4406 |
| 16 | 4 | 4 | 4 | 409 |
| 17 | 4 | 4 | 4 | 380 |
| 18 | 4 | 4 | 4 | 1617 |
| 22 | 3 | 1 | 1 | 46 |
| 23 | 3 | 1 | 1 | 46 |

Indices 11 and 12 are now kernel-accepted nonhalters, together with the redirected 0LF variant (index 8). See [binary-counter proof](ZeroREZeroLDCounter.md) and [Lean source](Raw30ZeroREZeroLDCounter.lean). All 26 hard candidates have witnesses. The initial assembly 46859913762 was interrupted; the replacement [46863383301](https://github.com/FlareZ123/bb6/actions/runs/46863383301) is pending.

## E0=0LF

Initial cut: 731785 nodes, 33389 open, 32228 NGram, 1137 symmetric run, 24 hard. The initial assembly 46859922698 identified a late two-hole split at step 603 in literal 1RB0LA1RC---0RD0RE1LB1RB0LF1RA1LA---. Its 25-node replacement contains 3 one-hole query leaves, 2 cycles, 19 NGram candidates and 1 split. Spliced cut: 731809 nodes, 33407 open, 32247 NGram, 1137 symmetric, 23 hard (11 late, 11 aligned-block candidates, 1 kernel theorem V2). Corrected build [46863391738](https://github.com/FlareZ123/bb6/actions/runs/46863391738) pending.

## E0=1LA

New candidate enumeration: 576961 nodes (150186 bounded first-hole leaves, 369209 translated cycles, 10840 closed-state leaves, 24040 internal, 22686 open), 21156 NGram, 1472 symmetric, 58 hard. Of the 58, 24 reach a first query within 20000 raw steps, 30 have aligned-block candidate witnesses, four remain (indices 21,22,24,46). See `zerore-onela-hard.tsv` and `zerore-onela-candidates.json`. All four are now source-kernel accepted, see [four new exact theorems](../../results/2026-12-02-raw30-onela-sweep-and-period-three-agent32.md). First three accepted run 46863694469, fourth 46865558465. Full child build [46865566967](https://github.com/FlareZ123/bb6/actions/runs/46865566967) pending.

## Remaining eight branches

Compiled frontier discovery, [run 46865799811](https://github.com/FlareZ123/bb6/actions/runs/46865799811), for E0=1LC,1LD,1RD,0LE,1LE,0RF,1LF,1RF. Source commit 3ed63415ce9fa9d70a6c590b7760bb946319f0c6. No classification claimed until outputs are retrieved; aligned-block search is candidate-only.

## 1LF: final hard nonhalting proof accepted (2026-12-04)

LF124's exact nine counter rules, arbitrary-duration invariant, and blank-seed proof now pass the original-source kernel gate, with no sorry or native_decide, in [47274565158](https://github.com/FlareZ123/bb6/actions/runs/47274565158). The two formerly timing-out groups were closed by factoring long open-term reductions into 8-step blocks; all six accepted groups were consumed by a join-only run. Artifact 15813345142 (SHA-256 `7008e0f618c6516436811d483db5f38fb35bde5339cd448d529cd695fca2b22f`), theorem `BB6.Agent32Raw30ZeroRELF124.never`. Both LF34 and LF124 are now pinned in `lf-growth-accepted.tsv`. The entire 167-hard-row frontier has proof inputs or bounded late-query candidates, and the full 1LF parent may be built. No full 1LF or 0RE Cover is asserted yet.
