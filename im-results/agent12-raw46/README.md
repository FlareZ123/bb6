# Raw46 — Canonical37 residual Cover programme

**Status (4 December 2026, 15:53 UTC): Raw46 is unconditionally closed at weighted bound 120,000.** The seven-hole parent is

```
1RB---_1RC---_0RD---_1LD0LC_------_------
```

The exact first undefined transition is C1, after six live transitions. The root first-hole theorem closes the halt branch and ten canonical ordinary branches by translated-cycle witnesses. The other ten ordinary branches were Cover premises. All ten now have full source-accepted Covers, consumed into the unconditional `BB6.Agent12Raw46.cover : Cover (WeightedBound 120000) parent` in [successful run 47368274713](https://github.com/FlareZ123/bb6/actions/runs/47368274713). The exact result is [recorded here](../../results/2026-12-04-raw46-seven-hole-parent-cover-agent12.md). No global Canonical37 decrement is claimed.

## Unconditional parent theorem

[Raw46PackedRootComplete.lean](Raw46PackedRootComplete.lean) consumes all four final residual children and proves `BB6.Agent12Raw46.cover : Cover (WeightedBound 120000) parent`. CI [47368274713](https://github.com/FlareZ123/bb6/actions/runs/47368274713) completed successfully; the compiled/source-paired closure is [artifact 15859157581](https://github.com/FlareZ123/bb6/actions/runs/47368274713/artifacts/15859157581), SHA-256 `79fce69f51a4a5c177aabfe069b30b75274f3e577abb31f7e5aab5dcb5ab9071`, 2,802,048,450 bytes, expires 2027-01-03T15:48:24Z. All ten ordinary child Covers, all translated-cycle children and the halt child have now been discharged. The weighted bound is below 6,766,859; this is not a sharp maximum claim. No further Raw46 child search is necessary.

## Historical conditional parent interface

[Raw46PackedRootSix.lean](Raw46PackedRootSix.lean) proves

```lean
BB6.Agent12Raw46.cover_of_packed_four
  (h : ∀ mv ∈ packedResidual, Cover (WeightedBound 120000) (child mv)) :
  Cover (WeightedBound 120000) parent
```

where `packedResidual = [0LE,1LA,1LE,1RE]` as the literal ordered list of moves (proved by `packedResidual_exact`). [CI 47333515537](https://github.com/FlareZ123/bb6/actions/runs/47333515537), source revision `277e3bd7fa3d23a62f7741d63665b33f2e4a1510`, accepted the exact root, with standard Lean axioms only. The compiled and source-paired artifact `15841751560` (`raw46-packed-six-root`, ZIP SHA-256 `85b93c13584bd978198d23b189894119c5f06564718e7e1cc6eeabe386d26875`) includes the exact import graph and producer receipts. The two 0RE/1RA residual-frontier premises of the older 7014-bound interface (22,348 tables) are no longer premises at the larger bound.

The parent bound is weighted, accounting for the normalized first-one delay; it is comfortably below the global floor 6,766,859. This historical conditional interface has been superseded by the unconditional complete-root theorem above.

## Exact child obligations

| C1 child | Status | Evidence / next obligation |
|---|---|---|
| 0LE | **Full Cover, 120000** | [47338476553](https://github.com/FlareZ123/bb6/actions/runs/47338476553), joined artifact 15843740182, SHA-256 `e2cb9c9b758bae8f18053803bd776ec851f1a61ec3efe37d7c25e6cc56d95de5`. Branch producers [47332516848](https://github.com/FlareZ123/bb6/actions/runs/47332516848), [47336225898](https://github.com/FlareZ123/bb6/actions/runs/47336225898), [47336235453](https://github.com/FlareZ123/bb6/actions/runs/47336235453), [47335895303](https://github.com/FlareZ123/bb6/actions/runs/47335895303), [47336762554](https://github.com/FlareZ123/bb6/actions/runs/47336762554). |
| 0RA | **Full Cover, 7014** | [46285861665](https://github.com/FlareZ123/bb6/actions/runs/46285861665), artifact 15320786139, SHA-256 `bc46571a0b25dfdff36b05e8c26e7d9b7f8f44918dc5f1d2e3b78fdcbf659bf6`. |
| 0RB | **Full Cover, 179** | [46249603122](https://github.com/FlareZ123/bb6/actions/runs/46249603122); Agent10's generator in `../agent10-raw46-c1rb/`. |
| 0RE | **Full Cover, 120000** | [46931303822](https://github.com/FlareZ123/bb6/actions/runs/46931303822), 15 checked branch Covers, empty frontier, join artifact 15636480630 (SHA-256 `22daee8a455f5f16022cf57fe5ae88fc84531d8d65ba9235edc3a1f4be4744f8`). The [restricted-digit counter](ZeroREHexCounter.md) closes the last diagnostic horizon leaf. |
| 1LA | **Full Cover, 120000** | [47337949490](https://github.com/FlareZ123/bb6/actions/runs/47337949490), joined artifact 15842213949, SHA-256 `baaedc041c25f7d930dbe62f329ee497cefb8a281af8ac3e81a7d731ea2920bd`. Branch producers [47332525911](https://github.com/FlareZ123/bb6/actions/runs/47332525911), [47336840304](https://github.com/FlareZ123/bb6/actions/runs/47336840304). |
| 1LB | **Full Cover, 2135** | [46241012064](https://github.com/FlareZ123/bb6/actions/runs/46241012064), compiled closure 15302543141; standalone closure 15302607535. Generator/census: `../agent12-raw46-oneLB/`. |
| 1LE | **Full Cover, 120000** | [47365805430](https://github.com/FlareZ123/bb6/actions/runs/47365805430), joined artifact 15858715718, SHA-256 `0f87ad681b20145294f08c1c0cb1d656ae8658d6e703c47fa5d86922e2704f79`. Branch producers [46572192820](https://github.com/FlareZ123/bb6/actions/runs/46572192820), [47332346003](https://github.com/FlareZ123/bb6/actions/runs/47332346003), [47337708689](https://github.com/FlareZ123/bb6/actions/runs/47337708689). |
| 1RA | **Full Cover, 120000** | [46931307729](https://github.com/FlareZ123/bb6/actions/runs/46931307729), 11 checked branch Covers, empty frontier, join artifact 15633884449 (SHA-256 `db5e0b0568f44eaae89a6fdc4c2ae275b158a1aa274f34aeb515a04eee29919c`). |
| 1RB | **Full Cover, 7014** | [46260921847](https://github.com/FlareZ123/bb6/actions/runs/46260921847), artifact 15312993700, SHA-256 `26a2308b838a2c080016901565a5c20a20d59641fc7fcdcd077653428ffe35d6`. |
| 1RE | **Full Cover, 120000** | [47339292205](https://github.com/FlareZ123/bb6/actions/runs/47339292205), joined artifact 15842797003, SHA-256 `92601f2001304f77424b9d8356dc74f542fa9b2843013b042f1e2e9036f25536`. Branch producers [46572158957](https://github.com/FlareZ123/bb6/actions/runs/46572158957), [47128181770](https://github.com/FlareZ123/bb6/actions/runs/47128181770), [47332369324](https://github.com/FlareZ123/bb6/actions/runs/47332369324), [47337716465](https://github.com/FlareZ123/bb6/actions/runs/47337716465). |

The accepted 0RE and 1RA full joins have source pin `45e2d8abbf9fbb9c224aef14c77d1765e1e3302e`. Their earlier 7014-bound residual refinements (10,638 and 11,710 tables respectively) are superseded for the purpose of completing Raw46 at 120000; the earlier refinements remain valid.

## Completion route — do not repeat already checked branches

The existing manual workflow `.github/workflows/agent46-raw13-cut.yml` supports:
- `raw46Packed`: source-checked branches and a join for the selected branch roster.
- `raw46PackedShard`: partition one exact branch into twelve import-closed proof shards, then assemble it.
- `raw46PackedShardRecover`: use the exact source artifact of an interrupted sharded run, retain every accepted shard, split only the missing shard(s) into eight smaller import-closed batches, and reassemble the original source-bound proof. Inputs: parent, single branch, original source_ref, original producer in packed_run_ids. Recovery is not a new proof until the root axiom check succeeds.
- `raw46PackedJoin`: use all original and recovered branch producers at the same exact source pin, or at reviewed different pins with identical relevant common proof inputs; no scan/compilation of already checked branches. The mixed-pin gate records every producer's immutable ID, digest and source revision and verifies the common source files. Require a zero frontier and standard-axiom `cover` report for a full child.
- `raw46PackedRootComplete`: after all four remaining child joins are accepted, consume the existing six-child root artifact and their exact imported source/objects, requiring byte-identical shared modules. Source [Raw46PackedRootComplete.lean](Raw46PackedRootComplete.lean) discharges all four premises of `cover_of_packed_four`; its intended exported theorem is `BB6.Agent12Raw46.cover`. The complete-root run [47368274713](https://github.com/FlareZ123/bb6/actions/runs/47368274713) uses source pin `536d4bc727c2dca0e5ba4450a38735d2e51dd203` and all 18 accepted join/branch producer runs. It is now a source-accepted unconditional parent. Input packed_run_ids includes the complete joins **and** all their branch producers.

The unconditional root has passed. Literal Canonical37 (or later authenticated roster) membership and exact removal are still required before counting a global decrement. See the [research board](../../research/BOARD.md) for the current global integration path.

## Earlier accepted parent interfaces

The following are useful historical proof interfaces at bound 7014:
| Interface | CI | Remaining premises |
|---|---|---|
| `cover_of_nine` | 46249595463 | Nine children |
| `cover_of_eight` | 46249603122 | Eight children |
| `cover_of_seven` | 46289033140 | Seven children |
| `cover_of_four` | 46305893637 | Four children, plus 22,348 exact 0RE/1RA frontier tables |

The earlier four-child module `Raw46RootAfter1LB0RB0RE1RA0RA1RB.lean` was accepted with the 51-declaration standard-axiom audit, artifact 15329281117 (SHA-256 `3dab968b5d9f69976e2252bda4a9f58cd1374075226332aef6d50e9c07282f3e`). This compiled source closure supplied the original four completed Covers to the now-accepted 120000-bound successor.

## Proof mechanisms and reproducibility

- Exact first-hole tables, cuts, depths, query slots and generator configuration are in `../agent1-multiparent-cut/parents.json`; the shared source generator and emitter are in `../agent1-multiparent-cut/`.
- The 0RA full Cover uses cut 4, depth 6, native late-state handling, static targets, auto FAR and compositional closed-cut checking. Its diagnostic census found 4,743 splits, 78,199 translated-cycle leaves, 11,268 late-state leaves, 18,478 last-query leaves, one growing-block leaf and 1,116 horizon leaves. The seven final horizon cases were handled by five finite automata and two inductive oscillatory returns. The source-accepted proof is the guarded run above; diagnostic classification alone is not the proof.
- `Raw46Oscillatory.lean` and [OscillatoryReturns.md](OscillatoryReturns.md) preserve exact sweep candidates, including return lengths (6k+7), (10k+14), and (10k+20). The standalone oscillatory proofs are not themselves kernel accepted.
- `Raw46ExtendedFAR.lean` preserves five exact source-table automata candidates (87, 100, 110, 132 and 126 reachable abstract states). Their independent graph checks are diagnostic evidence; rely on the accepted 0RA source closure, not on the diagnostic checks alone.
- `census_0ra.cjs` and `far_learner.cjs` reproduce the 0RA diagnostic census and finite-abstraction learner.
- [Support-congruent certificate quotient and asymmetric discovery](compact-certificates.md) reduced formerly oversized proof modules and produced the accepted 0LE k5/k17/k23 branches without changing the trusted Lean checker. The interrupted monolithic runs nevertheless retain all successful individual branch artifacts.

## Diagnostic and source-generation details for 0LE and 1LA

The existing manual `raw46Packed` target now accepts `raw46_0le` and `raw46_1la`, avoiding the previously interrupted monolithic root compilation. Both use `MixedListCut` with a uniform weighted bound 120000, the existing independent finite-automata checker, and exact original parent adapters. The first-hole partition is computed by the exact source-transcribed scanner and is checked again by Lean; scanner results alone are not certificates.

- **0LE:** initial cut 5, query E0 after 7 moves. Fourteen immediate translated-cycle candidates and ten remaining canonical branch IDs `5,6,10,11,12,13,17,18,22,23`. At the exact one-hole table `1RB1RA1RC0LF0RD0LE1LD0LC1RA1LE---1LB`, the scanner reaches F0 after 3044 executed primitive moves (the first undefined transition would be the 3045th). The packed scanner extends only this literal's horizon to 3050, checks its slot and hole count, and emits the existing `.last` certificate instead of an automata search. This preserves the 1000-move baseline for all other tables. The late witness was independently reported by Agent 1; the source checker still must accept it.
- **1LA:** initial cut 4, query B1 after 8 moves. Nine immediate translated-cycle candidates and eleven canonical branch IDs `0,4,6,7,10,12,13,16,18,19,22`. The cut-4 reduction uses `Raw46_1LaBase.parent_support`, not an ad hoc E/F equivalence; the quotient includes the fresh E option and excludes redundant initial F labels. Both the branch emitter and join use B1, not E0.

The packed learner's `missing` file is a hard failure, not a proof. Use the exact branch completion/recovery runs in the current table rather than repeating the diagnostic scan. The local Python runtime reconstructed Lean 4.36.0-rc2 from the supplied split archives during the afternoon continuation. The full packed artifact closure is not available locally; source acceptance uses the pinned Lean CI route.
