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

Indices 11 and 12 are now kernel-accepted nonhalters, together with the redirected 0LF variant (index 8). See [binary-counter proof](ZeroREZeroLDCounter.md) and [Lean source](Raw30ZeroREZeroLDCounter.lean). All 26 hard candidates have witnesses; full child assembly run 46859913762 is pending.

## E0=0LF

731785 nodes, 33389 open, 32228 NGram, 1137 symmetric run, 24 hard. Twelve finite first-query witnesses, eleven block certificates in `zerore-zerolf-candidates.json`, one new exact nonhalting theorem V2. Full child assembly run 46859922698 is pending.

## E0=1LA

New candidate enumeration: 576961 nodes (150186 bounded first-hole leaves, 369209 translated cycles, 10840 closed-state leaves, 24040 internal, 22686 open), 21156 NGram, 1472 symmetric, 58 hard. Of the 58, 24 reach a first query within 20000 raw steps, 30 have aligned-block candidate witnesses, four remain (indices 21,22,24,46). See `zerore-onela-hard.tsv` and `zerore-onela-candidates.json`. The first three share a rightward expanding alternating-run sweep and must avoid F0; the fourth grows a period-three leftward run. These are currently research observations, not proofs.
