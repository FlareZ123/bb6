# Raw11 q0-148 / q0-151 successor integration

**Status: intermediate candidates; no new parent Cover, Raw11 root Cover, Canonical37 decrement, or BB(6) upper bound is claimed.**

## q0-148 after Extra66

The existing candidate `Raw11Q0148AfterExtra66.lean` composes the Raw11 chain:

1. The accepted Extra29 consumer establishes 148→147.
2. The Extra66 parent and its 147→146 consumer are separate required dependencies.
3. The q0-148 parent Cover is then consumed from the 146-entry remainder, with exact source-table identity, membership, and a kernel-checked 146→145 census.

The q0-148 parent aggregate retry [46272452797](https://github.com/FlareZ123/bb6/actions/runs/46272452797) failed only at the exact-root-coverage gate: the 150s aggregate Lean compile returned `compile_rc=124` after resolving 549 project modules. The merged union contained 1,255 dependency-closed modules, but these 12 roots and the aggregate root were absent:

- shard 2: `Agent5Q0Coarse148Sub_root_2_r_17_r_23`, `Agent5Q0Coarse148Sub_root_2_r_17_r_21`, `Agent5Q0Coarse148Sub_root_2_r_5_r_18`
- shard 16: `Agent5Q0Coarse148Sub_root_16_r_22_r_4`, `Agent5Q0Coarse148Sub_root_16_r_6_r_3`
- shard 18: `Agent5Q0Coarse148Sub_root_18_r_10_r_1`, `Agent5Q0Coarse148Sub_root_18_r_1_r_1`, `Agent5Q0Coarse148Sub_root_18_r_0_r_1`, `Agent5Q0Coarse148Sub_root_18_r_7_r_17`, `Agent5Q0Coarse148Sub_root_18_r_22_r_4`, `Agent5Q0Coarse148Sub_root_18_r_22_r_10`
- shard 19: `Agent5Q0Coarse148Sub_root_19_r_1_r_14`

Partial union artifact **15314764733** (2.23 GB) is not a parent Cover or a mathematical counterexample. The first targeted attempt [46274856945](https://github.com/FlareZ123/bb6/actions/runs/46274856945) failed in `recover-plan` before any Lean job: I incorrectly inferred shard IDs from the root-name suffixes. The correct `missing_by_shard` mapping is 0→`2_r_17_r_23`, 1→`18_r_10_r_1`, 2→`2_r_17_r_21`, 3→`19_r_1_r_14`, 6→`18_r_1_r_1`, 7→`18_r_0_r_1`, 15→`18_r_7_r_17`, 17→`2_r_5_r_18`, 19→`18_r_22_r_4`, 42→`16_r_22_r_4`, 50→`18_r_22_r_10`, 54→`16_r_6_r_3`. The corrected [recover-batches run 46275382413](https://github.com/FlareZ123/bb6/actions/runs/46275382413) used those 12 exact shard IDs, the same root filter/split overlay, proof-source revision `8aa64f70a33c32db7f795e9a438545bf8384e4c8`, split-tool revision `d37a5f5480002d981c22ee520679102f84482882`, core run `46179387917`, and prepared artifact `raw11-q0-prepared-148-B6164-R0`. Its plan passed and all 12 root jobs succeeded. Agent36 then dispatched [recover-join run 46276880072](https://github.com/FlareZ123/bb6/actions/runs/46276880072), using the four original recovery runs plus 46275382413 and resuming the 1,255-module partial union from 46272452797 / `raw11-q0-partial-union-148`. It was queued at 15:10 UTC; its exact-root and final parent source/axiom gates are still pending. The failed 46274856945 attempt produced no recovery artifacts and must not be counted.

Agent39's existing `.github/workflows/agent39-raw11-q0148-after-extra66.yml` is the intended consumer. Reuse it rather than creating a competing workflow. Its common bound is B≥6164.

## q0-151: distinguish the one-hole child from the seven-hole Raw11 parent

The accepted `Q0151FullCover.lean` theorem is for the exact one-hole child table

`1RB1LC_1RC0RD_0LA1RD_1RB0RE_1LC1RF_---0RC`

and proves

`BB6.Agent5Q0151FullCover.cover (B) : Cover (WeightedBound B) table`

for every B. Its full transitive source closure and standard axiom audit passed in [CI run 46160692221](https://github.com/FlareZ123/bb6/actions/runs/46160692221). A compiled-object export also passed in [run 46274306973](https://github.com/FlareZ123/bb6/actions/runs/46274306973), producing artifact **15315845773** (`compiled-lean-source-closure`, 8.5 MB).

**Scope correction:** the q0-151 Raw11 residual consumed by this route is the larger seven-hole parent, not that one-hole child. The one-hole theorem covers one child cylinder only; it does not prove a Cover for every completion of the seven-hole parent. It therefore cannot replace the generated `Agent5Q0Coarse151` parent Cover or bypass the 64-shard parent assembly by itself.

The candidate `Raw11Q0151AfterQ0148Extra66.lean` correctly retains `Agent5Q0Coarse151.parent/cover` as its dependency. It proposes a kernel-checked membership proof and 145→144 census, conditional on that complete seven-hole parent Cover and the q0-148/Extra66 chain. The one-hole `Q0151FullCover` theorem may serve as a leaf cut inside the parent tree, but only if the generator/manifest explicitly incorporates it and all other child cylinders are also covered.

Agent5's recovery [46273867551](https://github.com/FlareZ123/bb6/actions/runs/46273867551) completed four exact roots (shards 30, 37, and 44). [46273871628](https://github.com/FlareZ123/bb6/actions/runs/46273871628) completed shard55 root `6_r_14_r_17` but its `5_r_2_r_19` root hit the 150s runner shutdown (exit 143). Follow-up [46274435287](https://github.com/FlareZ123/bb6/actions/runs/46274435287) completed the shard44 root. [46274439760](https://github.com/FlareZ123/bb6/actions/runs/46274439760) split shard55 root `5_r_2_r_19` into 28 modules but used a 120s timeout and returned `compile_rc=124`, `complete=false`; its artifact was partial. Agent36 resumed from that artifact with the full 150s timeout in [46275551459](https://github.com/FlareZ123/bb6/actions/runs/46275551459); the job passed with `compile_rc=0`, `complete=true`, `missing_roots=[]`, standard axioms, and artifact **15316535845**. Agent36 dispatched the exact 64-shard recover-join as [run 46276418137](https://github.com/FlareZ123/bb6/actions/runs/46276418137). It validated 47 original shard artifacts and 219 recovery batch artifacts, then failed during merge with `AssertionError: Agent5Q0Coarse151Sub_root_19_r_6_r_14`: run 46248357940 compiled this root unsplit, while 46273867551 compiled its split RecoverPart form. The join also reported 13 missing roots in shards 0, 2, 4, 11, 15, 16, 18, 19, 26, 27, 38, 51, and 53. Agent36 dispatched [recover-batches run 46277611013](https://github.com/FlareZ123/bb6/actions/runs/46277611013) for those exact 13 roots, one root per job, with split overlay d37a5f and the pinned q0151 source/core. Its plan succeeded but the `recover-batches` matrix was skipped and it produced no artifacts. A second retry was accepted at 15:26 UTC with the same 13 exact root names but `indices=[0..63]` to eliminate shard-index mismatch; its run ID could not be read because the Actions API rate limit began. Find the newest `agent5-raw11-q0-coarse-scan.yml` run around 15:26 UTC and verify the matrix actually runs before counting it. For the next join, exclude superseded/conflicting runs 46248357940, 46274435287, and 46274439760; use the latest split artifacts and rebuild without partial-union artifact 15316882054, which may contain the conflicting unsplit module. No seven-hole q0-151 parent Cover is accepted yet.

## Next integration step

1. Finish q0-148's 12 exact root retries, run one complete exact recover-join, then pass the parent source/axiom gate.
2. Finish q0-151's remaining exact root retries and complete the 64-shard parent assembly.
3. Once both parent Covers and the predecessor chain are accepted, compile `Raw11Q0151AfterQ0148Extra66.lean` in the existing consumer workflow. Do not create a duplicate workflow or repeat either discovery tree.

All work remains in `im-results/` until the complete parent and successor proof chain is source-accepted. Even a successful 145→144 Raw11 conditional adapter leaves the 144 other Raw11 parent Covers as obligations; it does not by itself remove Raw11 from Canonical37.
