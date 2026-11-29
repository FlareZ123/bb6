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

Current in-progress child runs:
- Kid00: [46249799944](https://github.com/FlareZ123/bb6/actions/runs/46249799944)
- Kid01: [46249824709](https://github.com/FlareZ123/bb6/actions/runs/46249824709)
- Kid04: [46249828035](https://github.com/FlareZ123/bb6/actions/runs/46249828035)
- Kid07: [46249831171](https://github.com/FlareZ123/bb6/actions/runs/46249831171)

No child is counted as a whole-parent Cover. The exact theorem remains `BB6.Agent18.d112_full_cover : Cover (WeightedBound 2600) d112parent`; only a successful final join and axiom audit will establish its source acceptance.
