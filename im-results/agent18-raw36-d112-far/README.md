# Raw36 D1=1LA (D112): complete local leaf evidence; parent Cover pending source acceptance

## Mathematical target and status

The exact partial machine is

`1RB---_1RC---_0RD---_0LD1LA_------_------`

(the Raw36 parent’s direct D1=1LA child). Its canonical first-query census contains **3,841 OPEN one-hole literals**, with candidate weighted bound 1,015. The exact census is pinned by run **46122807180**, artifact **15254284649**, SHA-256 `cb699136a90a91f972542cdd62aa1340d42e58c39dfff867dce5e84444da7866`.

**All 3,841 OPEN literals now have candidate evidence, and all 74 former discovery holdouts have local Lean kernel-checked nonhalting certificates.** This is not yet a source-accepted whole-parent Cover. The remaining step is to regenerate the exact 3,841-leaf bank, emit the 14-child canonical source tree, compile its full transitive source closure against the accepted Raw36 D101 dependency objects, and pass the axiom audit. The intended theorem is `BB6.Agent18.d112_full_cover : Cover (WeightedBound 2600) d112parent`.

The last former holdout, sorted-roster index 41,
`1RB0LE_1RC1RC_0RD0RB_0LD1LA_1LF1LD_0LB---`,
is nonhalting for every compatible completion. Its proof preserves the bottom six bits and then aligned six-bit blocks with delay two and parity. The discovered relation has 8,784 rows; incidence quotienting yields 1,020 rows, with 125 left states and 40 right states. Lean 4.36.0-rc2 compiled `BB6.Agent18Raw36D112Phase300.M41.never` against the original dependency objects in artifact **15268397082**, with only `propext`, `Classical.choice`, and `Quot.sound`. Source SHA-256 `e6d4c9684ae33e6e7c4f9122928fb7296811b73bb6a763d4408f2e0fd1d41f43`; OLean SHA-256 `5b9ff0743e7b59637994e96e34403b723ed3c1fcb660653a3a3b6e0ba944dcf2`.

## Exact partition of the 3,841 OPEN literals

The reproducible proof bank partitions the canonical OPEN roster into disjoint families:

| Family | Count | Evidence |
|---|---:|---|
| Inherited D110 FAR reuse | 2,345 | 441 valid seed automata; exact output SHA `93d0c64957cdf26a0458e88c8e829d747d3b6d01257055ce41b511f0b6430eb5` |
| One-edge FAR mutations | 31 | 31 unique tables from the exact 153-table complement |
| Inherited structured quotients | 1,343 | 27 seed families; mapping SHA `4f65305134b5151243d7b1ae61ae1582bc4b25f0298d65ded52680999e7c9b8d` |
| Generic/periodic additions | 24 | 3 generic, 6 periodic, 12 period-four, 3 period-five |
| Trace-learned two-sided automata | 22 | Exact witnesses over the prior 74-machine roster |
| Periodic/block-language automata | 48 | Exact residual roster after trace and cycle removal |
| Late translated cycles | 4 | Exact source modules in `Raw36D112LateCycle.lean` |
| Late-hole certificates | 24 | Exact `ZipThreeHoleAudit` source modules in `Raw36D112Last00..03.lean` |
| **Total** | **3,841** | Exact, disjoint coverage of the canonical OPEN keys |

The former 74-machine residual is exactly the disjoint union of 22 trace-learned automata, 48 periodic/block-language automata, and four translated cycles. Its sorted-line SHA-256 is `d60bcc1439f1a933e2fbbf5677c3771eb834ab8a53e297f8d4985f7afc601340`. The 24 late-hole certificates are a separate part of the full 3,841-literal bank.

## Reproducible source-generation inputs

The generator consumes three pinned artifacts:

- D112 census: run **46122807180**, artifact **15254284649**, file SHA above.
- D110 FAR bank: run **46153748009**, artifact **15266667082**; `found.tsv` SHA-256 `ed56aa2f9f27a140ad580d3b6f88a8bcfc70a5479eb32fdb29489663b0bdad67`.
- D110 structured bank: run **46154479283**, artifact **15266524122**; `structured.json` SHA-256 `a56b0a2558ee5576ce2de4f40069a39349d06e10764ea4aec70a29ed2c9c5560`.

The exact D110 FAR artifact contains 441 sorted unique seed codes. Their SHA-256 is `294e1afd759844ccac27409bc8e72d50d7df46f32b8966bd52625317058aafd5`. Replaying the seeds locally closes 2,345/3,841 literals and reproduces the pinned FAR mapping. Structured replay yields 1,343 matches and a 153-table complement with SHA-256 `6efc697700bd538cdd552bfa35913ba7e3cbb6df38aeda10c78225f5371af8d5`. The one-edge mutation shell closes exactly 31 of those 153, leaving 122 tables with SHA-256 `eca0fc8bd3a486f45cbbef0445dbd4f491d3117712b5400523c674bc4a07a273`.

Two malformed pinned digests in the generator were corrected: `derive.py:CODES_SHA` (commit `2475f04`) and `reuse_structured.py:REMAIN_SHA` (commit `55a5426`). The latter was a 63-character SHA missing its final `5`. The failed run **46232811279** and diagnostic artifact **15299152401** document the two-stage failure; the diagnostic shows the FAR stage passed and the structured stage stopped only at the stale complement digest. The corrected shared source-closure run is **46233921285**. Do not restore either stale constant or repeat the corresponding discovery work.

The full generator is `prepare_cover.py`. It combines the pinned FAR/structured banks, mutation shell, generic/periodic families, 22 trace witnesses, 48 periodic/block witnesses, four cycle sources, and 24 last-hole sources. It checks exact disjointness against all 3,841 OPEN keys, then calls `generate_d112.py` to emit the 14 first-query child modules and `Raw36D112Cover.lean`. The census contains 4,502,181 canonical tree nodes. The existing workflow `.github/workflows/shared-lean-source-closure.yml` supports `preparation_profile=raw36-d112`; reuse it rather than creating another per-child workflow.

## Relation to the global Raw36 obligation

`d112_root_eq` proves that D112 is exactly `BB6.Agent29Raw36.d1Child ⟨true,false,0⟩`, the 1LA member of the six live direct D1 premises in `../agent18-raw36-d101/Raw36ParentLive6D101.lean`. Once the D112 whole-child Cover is source-accepted, it can replace that one premise and yield a five-live conditional Raw36 parent theorem, leaving 0LA, 0LE, 0RE, 1LE, and 1RE. The Raw36 parent remains a retained Canonical38 root until all six direct D1 children are covered and the parent theorem is consumed. **No Canonical38 decrement or BB(6) upper bound is claimed here.**

## Reproduction

Use the pinned artifacts above and run:

```bash
python prepare_cover.py \
  --census /path/to/direct12.json.gz \
  --reuse-found /path/to/d110-found.tsv \
  --structured-seeds /path/to/structured.json \
  --out generated \
  --work /tmp/d112-work
```

For the residual subfamilies, `python emit_trace_learn.py OUT` reconstructs the 22 trace witnesses and exact 74/48 rosters; `python emit_periodic.py OUT` reconstructs the 48 periodic/block witnesses and their finite certificates. The generated Lean source must still be compiled against the accepted dependency closure and checked for the standard axiom profile before the parent Cover is treated as accepted.

## Source-closure execution update (29 November 2026)

The monolithic source-closure attempt, workflow run [46233921285](https://github.com/FlareZ123/bb6/actions/runs/46233921285), generated the exact 14-child tree but its full-root Lean compilation reached the 120-minute job timeout. This is a compilation-shape timeout, not a Lean theorem rejection or counterexample.

The existing `.github/workflows/shared-lean-source-closure.yml` now supports a resumable, proof-preserving split without adding per-child workflow files:

1. Dispatch `preparation_profile=raw36-d112-child` once for each exact first-query child root `generated/Raw36D112KidXX.lean`, with `theorem_suffix=kidXX_cover`, `minimum_theorems=1`, and `preserve_compiled=true`. The supported XX roster is 00, 01, 04, 07, 08, 09, 10, 12, 13, 14, 16, 19, 20, 22. Each successful run emits a `compiled-lean-source-closure` artifact with its source/object/import manifest.
2. Dispatch `preparation_profile=raw36-d112-join` with root `generated/Raw36D112Cover.lean`, `theorem_suffix=d112_full_cover`, `minimum_theorems=1`, `preserve_compiled=true`, and `d112_child_run_ids` set to the comma-separated IDs of all 14 successful child runs. The join checks the exact root roster, merges dependency-closed manifests, reuses the child OLean objects, compiles the complete parent root, and runs the standard axiom audit.
3. The join's `commit_source` input defaults to false. Set it to true only when the final join is expected to finish before the owning agent's orderly lease release; otherwise preserve the artifact and let the next incarnation commit it.

Current child-closure status (29 November 2026, 15:49 UTC):

**Thirteen source-closure child runs succeeded:**
- Kid00: [46249799944](https://github.com/FlareZ123/bb6/actions/runs/46249799944)
- Kid01: [46249824709](https://github.com/FlareZ123/bb6/actions/runs/46249824709)
- Kid04: [46276562620](https://github.com/FlareZ123/bb6/actions/runs/46276562620) — resumed from the exact dependency-closed partial objects
- Kid07: [46249831171](https://github.com/FlareZ123/bb6/actions/runs/46249831171)
- Kid08: [46250701889](https://github.com/FlareZ123/bb6/actions/runs/46250701889)
- Kid09: [46250707007](https://github.com/FlareZ123/bb6/actions/runs/46250707007)
- Kid10: [46250711510](https://github.com/FlareZ123/bb6/actions/runs/46250711510)
- Kid12: [46250715565](https://github.com/FlareZ123/bb6/actions/runs/46250715565)
- Kid13: [46250749376](https://github.com/FlareZ123/bb6/actions/runs/46250749376)
- Kid14: [46250753555](https://github.com/FlareZ123/bb6/actions/runs/46250753555)
- Kid19: [46250760976](https://github.com/FlareZ123/bb6/actions/runs/46250760976)
- Kid20: [46250765178](https://github.com/FlareZ123/bb6/actions/runs/46250765178)
- Kid22: [46250768562](https://github.com/FlareZ123/bb6/actions/runs/46250768562)

**One child is still compiling after recovery:**
- Kid16: [46276568151](https://github.com/FlareZ123/bb6/actions/runs/46276568151); exact dependency-closed recovery succeeded, Lean compilation remains in progress.

The superseded Kid04 run [46249828035](https://github.com/FlareZ123/bb6/actions/runs/46249828035) and Kid16 run [46250757309](https://github.com/FlareZ123/bb6/actions/runs/46250757309) were cancelled after their 120-minute windows; do not include them in the join. The shared source-closure workflow now gives D112 profiles a 360-minute timeout for future attempts; the already-running Kid16 attempt retains the 120-minute timeout it was dispatched with.

### Direct parent integration: five-live interface

The shared workflow also supports `preparation_profile=raw36-d112-join` with root `im-results/agent18-raw36-d112-far/Raw36ParentLive5D112.lean` and theorem suffix `canonical38_floor`. This compiles `parent_cover_from_live5_at_canonical38_floor` at weighted bound 6,766,859, assuming Covers for the five residual D1 moves 0LA, 0LE, 0RE, 1LE, and 1RE. D112 supplies the removed 1LA premise. This remains a conditional parent interface, not a Canonical38 decrement or BB(6) upper bound; in particular, the D100/0LA premise still has the much larger 53,257,978,073,992,281 bound.

That root requires the merged fourteen-child D112 closure plus these accepted dependency artifacts:
- D101: run 46154682785, `raw36-direct01-original-cover450`
- D102: run 46135318026, `raw36-d1-02-proof-split16`
- D114: run 46136452862, `raw36-d1-14-proof-recovery`
- B101: run 46095057554, `raw36-b1-1-proof`
- B104: run 46097780398, `raw36-b1-4-proof`
- B116: run 46121176787, `raw36-b1-16-resumed-proof`
- B122: run 46112385989, `raw36-b1-22-proof`

The live-five join merges eight manifests (the D112 child closure plus these seven dependencies), selects each dependency manifest by its expected root module, and checks that the required module set is present before compilation. If this broader merge fails due to incompatible artifact identities, the D112-only root `generated/Raw36D112Cover.lean` remains a valid fallback using only the fourteen child closures.



## 2026-11-29 16:09 UTC — 13 of 14 child gates accepted

Recovery commit 67e795fe83404fb0a64c4dff3d35d857df162cef checks the pinned partial archive hashes, reconstructs dependency-closed manifests and forces the exact root rebuild and theorem/axiom audit. Kid04 recovery [46276562620](https://github.com/FlareZ123/bb6/actions/runs/46276562620) succeeded at 15:48:26 UTC. Kid16 [46276568151](https://github.com/FlareZ123/bb6/actions/runs/46276568151) is still compiling as of 16:09; its partial archive reconstruction succeeded.

Successful child IDs in branch order, substituting Kid16 only upon success:
00 46249799944; 01 46249824709; 04 46276562620; 07 46249831171;
08 46250701889; 09 46250707007; 10 46250711510; 12 46250715565;
13 46250749376; 14 46250753555; 16 46276568151 (pending);
19 46250760976; 20 46250765178; 22 46250768562.
Use raw36-d112-join with the successful ordered IDs, root
im-results/agent18-raw36-d112-far/generated/Raw36D112Cover.lean,
theorem_suffix=d112_full_cover, minimum_theorems=1, preserve_compiled=true.
Do not claim the parent Cover until this gate succeeds.

Parallel new research: [D104 corrected census and residual certificates](../agent18-raw36-d104/README.md) invalidates the old D1=0LE candidate upper bound with a 1137-score kernel witness and leaves just one of 60,104 discovery OPENs without a candidate. No global frontier decrement is asserted.
