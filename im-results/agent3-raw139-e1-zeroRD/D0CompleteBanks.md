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

The [five-residual join](Raw139E1ZeroRDD0Five.lean) consumes exactly these six new Covers, leaving codes **2, 3, 4, 19, 20**. It proves exact table equality by the original `tableOK_sound` and lifts each child bound to `largeBound`. The original eleven-residual interface remains unchanged. The combined conditional theorem is **source accepted** in [run 46299979788](https://github.com/FlareZ123/bb6/actions/runs/46299979788), artifact 15325951669, with standard-axiom audit. No complete E1=0RD Cover or global Canonical decrement is asserted.

The existing manual dispatcher mode `e1_parent_five` authenticates the fourteen producer ZIPs, original theorem claims, exact Lean binary and module identities, then compiles the join and audits the transitive axioms. It discards duplicate extraction space after merging each bank. See [consumer](consume-e1-d0-banks.py).

## Complete candidate banks for all five remaining codes

| Code | Cutoff | Splits | Cycle | Last | FAR | Additional | Candidate bound |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 (OneLA) | 140 | 29453 | 505354 | 151230 | 15656 | 5180 | 13621 |
| 3 (OneRA) | 140 | 18039 | 308243 | 98912 | 4716 | 3027 | 3971 |
| 4 (ZeroLB) | 180 | 14614 | 227086 | 75280 | 28811 | 4946 | 16788 |
| 19 (OneRE) | 180 | 11393 | 200195 | 53541 | 6698 | 1606 | 2188 |
| 20 (ZeroLF) | 180 | 22791 | 405113 | 98572 | 17247 | 3262 | 4011 |

All five complete independent candidate banks match the original C++ replay's exact count vector and ordered open list (replay blob `6246cc5516f3e90e5f04e0e00c5bb2b71416f36b`). Code 2 has 5014 block recipes and 166 last-hole queries; the largest is index 813 at 13615 primitive steps. Code 19 has 1561 block recipes, 41 last-hole queries, and four translated cycles. Some recipes require context parameters outside the original QUICK list; these are stored losslessly as exception recipes and are still passed through the same source checker. All five banks are **untrusted pending source compilation**. The existing manual `agent3-onelb-compose.yml` accepts each corresponding E1D0 child_code, with exact source_sha. Codes 3, 4, 20 each use exactly one width-four sparse FAR recipe, respectively at open index 1089, 4745, 2712. The emitter reuses the existing source proof construction with disjoint module prefixes; every leaf still passes the original packed checker. Discovery leaves no residual open leaf, but the five source certificates and unconditional parent join remain necessary.

The complete recipe fixture `census-d0-complete-banks.json` and [decoder](emit-d0-complete.py) preserve the original candidate partitions for codes 2, 3, 4, 5, 6, 9, 11, 18, 19, 20. Code 1 has its separate fixture and decoder; see [D0ZeroRA](D0ZeroRA.md). The independent original replay and source checkers, not candidate recipe bytes, establish each accepted Cover.

## Exact normalized-parent handoff

The exact table above is `leaf (1, ⟨false,true,3⟩)` in Agent14's actual normalized Raw139 interface. [Raw139E1ZeroRDNormalized.lean](Raw139E1ZeroRDNormalized.lean) was checked locally with Lean 4.36.0-rc2 (binary SHA256 db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00) against the authenticated OneRE original-source artifact 15312089888 (run 46265194917, ZIP SHA256 8b7e6e32172fee039dcdb582254824080419d30880761b77b3d6b78feaeb2344). It proves exact unique membership in the 47-row complement and that removing this row leaves 46; its conditional `raw139_from_46` preserves all other spine and 19-parent hypotheses. All printed axioms are standard. This is a conditional reduction only; the full E1 parent premise has not been discharged.

The [full parent join source](Raw139E1ZeroRDD0Full.lean) is prepared to consume the five final exact child Covers at their candidate native bounds. It is pending their source acceptance and the full source compile/audit. No theorem acceptance is asserted from the prepared file alone.

Active original-source child runs (19:32Z): E1D0OneLA 46300531348, E1D0OneRE 46300536270, E1D0OneRA 46301467429, E1D0ZeroLB 46301472259, E1D0ZeroLF 46301476989.
