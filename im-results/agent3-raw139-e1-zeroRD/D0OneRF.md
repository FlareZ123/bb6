# Raw139 E1=0RD, D0=1RF: complete computational candidate

The literal parent is `[7,24,11,24,14,24,23,16,24,13,24,24]`. An independent head-relative two-BigInt census at 140 ordinary transitions reports 29236 split nodes, 527600 translated cycles, 129371 last-hole leaves, 12846 small FAR leaves and 2612 additional tables. All additional tables now have candidate certificates: 2545 block-FAR recipes, 66 extended last queries and 1 translated cycle. Candidate weighted bound **8543**, with longest extended query at table index 944, primitive time 8537, slot 1. No exact source-accepted parent yet.

The initial width-two/three candidate pass left six tables. The decisive extra recipes, with parameters (width, cap, modulus, runs, reflection, phase), are:

| Index | Recipe |
| --- | --- |
| 25 | `[2,2,2,4,true,false]` |
| 326 | `[2,2,2,4,true,false]` |
| 570 | `[4,1,1,3,false,true]` |
| 571 | `[4,1,1,3,false,true]` |
| 1729 | `[2,2,2,4,false,false]` |
| 2190 | `[3,2,2,4,false,false]` |

The two width-four phase contexts (indices 570 and 571) close without any bounded-time assumption in the proposed finite-automata invariant. The untrusted graph saturation produced (33 left states, 130 right nodes, 248 events) and (86, 360, 769) respectively before minimization. This is a candidate nonhalting proof, not an accepted Lean theorem.

Reproduce using `discover-d0.js` and the original C++ replay at cutoff 140; reconcile ordered open array and exact counts against `census-d0rf1.json`. Reuse the existing original-source width-four specialization and bridge for the two width-four leaves, and the common width-two/three emitter for the others. No new search is needed. No global roster reduction or BB(6) value is claimed.

## Source-acceptance progress (2026-11-29)

- Workflow run [46274424207](https://github.com/FlareZ123/bb6/actions/runs/46274424207) passed all 16 original-source region shards on source revision `0199cbe6e6d15c2685dabb428a7125b9250457c8`. Each shard's `shardN_checked` theorem was audited against the standard axiom profile at `WeightedBound 8543`.
- The deterministic plan has no exception indexes. Its ordinary-region Covers and expanded split spine account for the complete D0=1RF census; the remaining step is to compose the spine into one unconditional Cover of this exact parent.
- `emit-d0rf1-aggregate.py` emits that composition using `Cover.branch`, the exact replay query slots, and the 16 accepted shard theorem banks. The `rf1_aggregate` mode in `.github/workflows/agent3-d0lf1-conditional-spine-source.yml` performs the source-level join.
- Do not substitute the superficially similar Agent14 D0=1RF source parent. Its table is `[7,24,11,24,14,24,23,16,12,11,24,24]`, whereas this parent is `[7,24,11,24,14,24,23,16,24,13,24,24]`; the two later transition slots differ, so its Cover does not establish this cylinder.

The aggregate theorem is now source-accepted: workflow run [46283298504](https://github.com/FlareZ123/bb6/actions/runs/46283298504) compiled `BB6.Agent3D0RF1Aggregate.parent_cover` for this exact table at `WeightedBound 8543`, with only `[propext, Classical.choice, Quot.sound]`. Its source and full compiled closure are pinned in artifact `15318953019` (SHA-256 `cbf68eb8310e69c8f3c72385314a268fcd3dd5e614daa2f0a8f2ae0171842ccb`); the generated Lean source is committed at [`D0RF1Aggregate.lean`](D0RF1Aggregate.lean) (commit `fbd1df2d1e13872b84e83bf3057da573c42b6b2e`) after retrying the concurrent-main push. The exact Cover has also been integrated as child 23 in `Raw139E1ZeroRDD0Half.lean`, reducing that parent join's residual set from 12 to 11; the integrated parent has passed its source-acceptance run [46289526082](https://github.com/FlareZ123/bb6/actions/runs/46289526082), on source `21df34825c45accb9a4d83b7d9073d1f71302297`. Artifact `15321785872`, SHA-256 `3379b1174649eb57f247dda0dc02af12ccb2298bd97bb3d13c656364e20195b9`, contains the source-level join with the 11 explicit residual children. This establishes a conditional Cover for E1=0RD, not a complete global reduction.
