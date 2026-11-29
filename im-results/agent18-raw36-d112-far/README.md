# Raw36 D1=1LA (D112): whole-parent source gate accepted

## Mathematical target and status

The exact partial machine is

`1RB---_1RC---_0RD---_0LD1LA_------_------`

(the Raw36 parent’s direct D1=1LA child). Its canonical first-query census contains **3,841 OPEN one-hole literals**, with candidate weighted bound 1,015. The exact census is pinned by run **46122807180**, artifact **15254284649**, SHA-256 `cb699136a90a91f972542cdd62aa1340d42e58c39dfff867dce5e84444da7866`.

**All 3,841 OPEN literals now have candidate evidence, and all 74 former discovery holdouts have local Lean kernel-checked nonhalting certificates.** All fourteen first-query child source closures have passed their original-source Lean gates. The exact parent join and axiom audit passed in run 46320394998. The accepted theorem is `BB6.Agent18.d112_full_cover : Cover (WeightedBound 2600) d112parent`.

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

`d112_root_eq` proves that D112 is exactly `BB6.Agent29Raw36.d1Child ⟨true,false,0⟩`, the 1LA member of the six live direct D1 premises in `../agent18-raw36-d101/Raw36ParentLive6D101.lean`. The source-accepted D112 whole-child Cover can replace that one premise and yield a five-live conditional Raw36 parent theorem, leaving 0LA, 0LE, 0RE, 1LE, and 1RE. The Raw36 parent remains a retained Canonical37 root until all six direct D1 children are covered and the parent theorem is consumed. **No Canonical37 decrement or BB(6) upper bound is claimed here.**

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

## Accepted child closures and standalone parent gate

The monolithic attempt [46233921285](https://github.com/FlareZ123/bb6/actions/runs/46233921285) timed out without rejecting a mathematical certificate. The exact 14-child tree has since passed all individual source gates, including recovery of the two previously timed-out children:

| Child | Accepted run |
|---|---|
| Kid00 | [46249799944](https://github.com/FlareZ123/bb6/actions/runs/46249799944) |
| Kid01 | [46249824709](https://github.com/FlareZ123/bb6/actions/runs/46249824709) |
| Kid04 | [46276562620](https://github.com/FlareZ123/bb6/actions/runs/46276562620) |
| Kid07 | [46249831171](https://github.com/FlareZ123/bb6/actions/runs/46249831171) |
| Kid08 | [46250701889](https://github.com/FlareZ123/bb6/actions/runs/46250701889) |
| Kid09 | [46250707007](https://github.com/FlareZ123/bb6/actions/runs/46250707007) |
| Kid10 | [46250711510](https://github.com/FlareZ123/bb6/actions/runs/46250711510) |
| Kid12 | [46250715565](https://github.com/FlareZ123/bb6/actions/runs/46250715565) |
| Kid13 | [46250749376](https://github.com/FlareZ123/bb6/actions/runs/46250749376) |
| Kid14 | [46250753555](https://github.com/FlareZ123/bb6/actions/runs/46250753555) |
| Kid16 | [46276568151](https://github.com/FlareZ123/bb6/actions/runs/46276568151) |
| Kid19 | [46250760976](https://github.com/FlareZ123/bb6/actions/runs/46250760976) |
| Kid20 | [46250765178](https://github.com/FlareZ123/bb6/actions/runs/46250765178) |
| Kid22 | [46250768562](https://github.com/FlareZ123/bb6/actions/runs/46250768562) |

Successful run [46320394998](https://github.com/FlareZ123/bb6/actions/runs/46320394998) is the standalone parent source gate: shared-lean-source-closure.yml, profile raw36-d112-join, root generated/Raw36D112Cover.lean, suffix d112_full_cover, all fourteen run IDs in the table, preserve_compiled=true, commit_source=false. It separates the D112 mathematical proof from upstream Raw36 Live6 dependency assembly. Source artifact 15333668351 (SHA256 2ca7cc8235dbf408fd7a878825273d8a272c4bfb6e4f671821655fc8557cb963), compiled artifact 15333609662 (SHA256 0057006e82d31c68041d88396a40091ca697be1692a0becd39129466f8092d41). Both were produced by the successful parent gate.

## Consuming D112 in Raw36

The previous combined join [46316376666](https://github.com/FlareZ123/bb6/actions/runs/46316376666) failed because Raw36Kid06 source was missing, after the previous Raw36Kid00 omission had been fixed. Rather than enumerate missing dependencies one at a time, [compose_live5.py](compose_live5.py) reuses the complete source-accepted Live6 assembly via compose_live6.py, merges the authenticated standalone D112 dependency closure, rejects inconsistent source or OLean identities, and compiles [Raw36ParentLive5D112.lean](Raw36ParentLive5D112.lean) with an explicit five-theorem axiom audit. Use the existing manual agent29-raw36-dual-direct.yml workflow with d101_run_id=46154682785 and d112_run_id set to the successful standalone D112 run. This route is implemented in commit fb0a33709a6c5706f85718cb821caef2d452bb34, but the combined Live5 gate remains unaccepted.

The intended parameterized theorem is parent_cover_from_live5_after_d112 for every B≥2600; its five assumptions correspond to D1=0LA,0LE,0RE,1LE,1RE. The corollary at 6,766,859 is conditional. The D100/0LA cylinder has a witnessed first-hole exposure above 53 quadrillion steps, so it cannot satisfy that low floor; the global exactness theorem instead asks for Covers at the attained champion score. See the [Canonical37 result](../../results/2026-11-29-canonical37-raw47-after-raw112-source-accepted.md).
