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

The [five-residual join](Raw139E1ZeroRDD0Five.lean) consumes exactly these six new Covers, leaving codes **2, 3, 4, 19, 20**. It proves exact table equality by the original `tableOK_sound` and lifts each child bound to `largeBound`. The original eleven-residual interface remains unchanged. The combined conditional theorem is **source accepted** in [run 46299979788](https://github.com/FlareZ123/bb6/actions/runs/46299979788), artifact 15325951669, with standard-axiom audit. The complete E1=0RD parent is now accepted in run 46310206166 (see below); no global Canonical decrement is asserted.

The existing manual dispatcher mode `e1_parent_five` authenticates the fourteen producer ZIPs, original theorem claims, exact Lean binary and module identities, then compiles the join and audits the transitive axioms. It discards duplicate extraction space after merging each bank. See [consumer](consume-e1-d0-banks.py).

## Complete candidate banks for all five remaining codes

| Code | Cutoff | Splits | Cycle | Last | FAR | Additional | Candidate bound |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 (OneLA) | 140 | 29453 | 505354 | 151230 | 15656 | 5180 | 13621 |
| 3 (OneRA) | 140 | 18039 | 308243 | 98912 | 4716 | 3027 | 3971 |
| 4 (ZeroLB) | 180 | 14614 | 227086 | 75280 | 28811 | 4946 | 16788 |
| 19 (OneRE) | 180 | 11393 | 200195 | 53541 | 6698 | 1606 | 2188 |
| 20 (ZeroLF) | 180 | 22791 | 405113 | 98572 | 17247 | 3262 | 4011 |

All five complete independent candidate banks match the original C++ replay's exact count vector and ordered open list (replay blob `6246cc5516f3e90e5f04e0e00c5bb2b71416f36b`). Code 2 has 5014 block recipes and 166 last-hole queries; the largest is index 813 at 13615 primitive steps. Code 19 has 1561 block recipes, 41 last-hole queries, and four translated cycles. Some recipes require context parameters outside the original QUICK list; these are stored losslessly as exception recipes and are still passed through the same source checker. All five banks have now passed original-source Lean compilation and standard-axiom audits; their exact run IDs, artifact IDs and ZIP digests are recorded below. The full consumer now authenticates these five artifacts together with the preceding fourteen, composes the complete parent, and compiles the full dependency closure. Codes 3, 4, 20 each use exactly one width-four sparse FAR recipe, respectively at open index 1089, 4745, 2712. The emitter reuses the existing source proof construction with disjoint module prefixes; every leaf still passes the original packed checker. Discovery leaves no residual open leaf, and the full original-source parent join has since passed.

The complete recipe fixture `census-d0-complete-banks.json` and [decoder](emit-d0-complete.py) preserve the original candidate partitions for codes 2, 3, 4, 5, 6, 9, 11, 18, 19, 20. Code 1 has its separate fixture and decoder; see [D0ZeroRA](D0ZeroRA.md). The independent original replay and source checkers, not candidate recipe bytes, establish each accepted Cover.

## Exact normalized-parent handoff

The exact table above is `leaf (1, ⟨false,true,3⟩)` in Agent14's actual normalized Raw139 interface. [Raw139E1ZeroRDNormalized.lean](Raw139E1ZeroRDNormalized.lean) was checked locally with Lean 4.36.0-rc2 (binary SHA256 db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00) against the authenticated OneRE original-source artifact 15312089888 (run 46265194917, ZIP SHA256 8b7e6e32172fee039dcdb582254824080419d30880761b77b3d6b78feaeb2344). It proves exact unique membership in the 47-row complement and that removing this row leaves 46; its conditional `raw139_from_46` preserves all other spine and 19-parent hypotheses. All printed axioms are standard. This is the older conditional reduction. The E1 parent premise now has a source-accepted Cover; integration into the newer 45-row interface is separate.

The [full parent join source](Raw139E1ZeroRDD0Full.lean) consumes the five now source-accepted exact child Covers at their candidate native bounds. The authenticated 19-artifact source-closure consumer is implemented in [consume-e1-d0-banks.py](consume-e1-d0-banks.py) and the existing dispatcher mode `e1_parent_full`; [run 46310206166](https://github.com/FlareZ123/bb6/actions/runs/46310206166) **succeeded**, including both exact parent and champion-score transitive axiom audits. Artifact 15330990498, SHA-256 `b474ee6c0677e39dfd27d272322ff533958d821de61f581d988fa486f6553864`, source revision `cc47b4ccc3a8d724effc9c2acb06b9509250c182`. No global Canonical decrement follows.

All five original-source child Covers are source-accepted:

| D0 code | Child | Weighted bound | Source run | Certified artifact | ZIP SHA-256 |
| --- | --- | ---: | --- | ---: | --- |
| 2 | OneLA | 13621 | [46300531348](https://github.com/FlareZ123/bb6/actions/runs/46300531348) | 15328704605 | `cef42b40c49a2a549624e4c573beaf8aeae5c61811da41e9e203e05b2d3fb4c3` |
| 3 | OneRA | 3971 | [46301467429](https://github.com/FlareZ123/bb6/actions/runs/46301467429) | 15328082453 | `7ec83a0b9cf521880200378f6d76931f4514591575d9a2fafc6e39a6c8d9d1a9` |
| 4 | ZeroLB | 16788 | [46301472259](https://github.com/FlareZ123/bb6/actions/runs/46301472259) | 15328871557 | `dc9f7cd54af7d47b36f594782a8d5df9448d48eaa182d5d0120b980dfeb701bc` |
| 19 | OneRE | 2188 | [46300536270](https://github.com/FlareZ123/bb6/actions/runs/46300536270) | 15326812204 | `f93cb0f68cb229b75553386c5e9d9631c797d824c4e60339e60b2bb1d200cb86` |
| 20 | ZeroLF | 4011 | [46301476989](https://github.com/FlareZ123/bb6/actions/runs/46301476989) | 15327908510 | `073ed4dac475b367da88022d1293515c4eb63ae6e5850ec93070c47d539dcc0c` |
