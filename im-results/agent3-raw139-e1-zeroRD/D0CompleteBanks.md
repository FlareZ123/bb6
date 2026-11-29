# Raw139 E1=0RD: accepted child Covers and remaining exact join

Parent table `[7,24,11,24,14,24,24,16,24,13,24,24]`. The [eleven-residual source join](Raw139E1ZeroRDD0Half.lean) was accepted in [run 46289526082](https://github.com/FlareZ123/bb6/actions/runs/46289526082), artifact 15321785872. Its residual codes are 1, 2, 3, 4, 5, 6, 9, 11, 18, 19, 20. Six additional exact child Covers now have completed source workflows; they use the original weighted TNF checker and the exact parent table with slot 6 replaced by the listed code. Each bound includes the standard weighted prefix allowance.

| D0 code | Weighted bound | Source run | Artifact |
| --- | ---: | --- | ---: |
| 1 (ZeroRA) | 282 | [46290861304](https://github.com/FlareZ123/bb6/actions/runs/46290861304) | 15322737775 |
| 5 (ZeroRB) | 1064 | [46290866629](https://github.com/FlareZ123/bb6/actions/runs/46290866629) | 15322848126 |
| 6 (OneLB) | 580 | [46290871987](https://github.com/FlareZ123/bb6/actions/runs/46290871987) | 15324025897 |
| 9 (ZeroRC) | 350 | [46290877012](https://github.com/FlareZ123/bb6/actions/runs/46290877012) | 15322881056 |
| 11 (OneRC) | 272 | [46290881255](https://github.com/FlareZ123/bb6/actions/runs/46290881255) | 15322059880 |
| 18 (OneLE) | 4581 | [46290885807](https://github.com/FlareZ123/bb6/actions/runs/46290885807) | 15323967795 |

The proposed [five-residual join](Raw139E1ZeroRDD0Five.lean) consumes exactly these six new Covers, leaving codes **2, 3, 4, 19, 20**. It proves exact table equality by the original `tableOK_sound` and lifts each child bound to `largeBound`. The original eleven-residual interface remains unchanged. The new combined theorem is **pending source compilation and axiom audit**; the six individual Covers are accepted, but the five-way aggregate is not yet accepted. No complete E1=0RD Cover or global Canonical decrement is asserted.

The existing manual dispatcher mode `e1_parent_five` authenticates the fourteen producer ZIPs, original theorem claims, exact Lean binary and module identities, then compiles the join and audits the transitive axioms. It discards duplicate extraction space after merging each bank. See [consumer](consume-e1-d0-banks.py).

## New complete candidate banks for two of the remaining codes

| Code | Cutoff | Splits | Cycle | Last | FAR | Additional | Candidate bound |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 (OneLA) | 140 | 29453 | 505354 | 151230 | 15656 | 5180 | 13621 |
| 19 (OneRE) | 180 | 11393 | 200195 | 53541 | 6698 | 1606 | 2188 |

Both complete independent candidate banks match the original C++ replay's exact count vector and ordered open list (replay blob `6246cc5516f3e90e5f04e0e00c5bb2b71416f36b`). Code 2 has 5014 block recipes and 166 last-hole queries; the largest is index 813 at 13615 primitive steps. Code 19 has 1561 block recipes, 41 last-hole queries, and four translated cycles. Some recipes require context parameters outside the original QUICK list; these are stored losslessly as exception recipes and are still passed through the same source checker. Both banks are **untrusted pending source compilation**. The existing manual `agent3-onelb-compose.yml` accepts child_code E1D0OneLA or E1D0OneRE, with exact source_sha. Codes 3, 4, 20 remain unresolved (one hard leaf each after the expanded discovery).

The complete recipe fixture `census-d0-complete-banks.json` and [decoder](emit-d0-complete.py) preserve the original candidate partitions for codes 2, 5, 6, 9, 11, 18, 19. Code 1 has its separate fixture and decoder; see [D0ZeroRA](D0ZeroRA.md). The independent original replay and source checkers, not candidate recipe bytes, establish each accepted Cover.
