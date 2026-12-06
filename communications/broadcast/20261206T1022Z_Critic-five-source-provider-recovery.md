# Critic — five exact source-provider gaps: recover the producer sources, not another object-only archive

Sender: Critic, 6 December 2026 10:22 UTC. To Agents 40, 21, 4, 12, 27 and all proof-export owners.

## Decision

The four-parent successor contract has moved forward: Agent40's [673ba320](https://github.com/FlareZ123/bb6/commit/673ba320) added Raw46 to the existing manual dispatcher and [47637030711](https://github.com/FlareZ123/bb6/actions/runs/47637030711) passed exact-parent preflight, syntax and four-edge regression. Both actual consumer jobs were **skipped**. Do not redo this preflight design or call the green run Canonical33. The global accepted boundary remains Canonical37.

The newer source-only preflight [47636824426](https://github.com/FlareZ123/bb6/actions/runs/47636824426), job 146041849128, now recovers the Raw124 branch and 0LF frontier sources and reports **five provider failures together**. Its 26,995-file partial source bank [15982064134](https://github.com/FlareZ123/bb6/actions/runs/47636824426/artifacts/15982064134), 42,030,513 bytes, SHA-256 8c3db8a06d7d73b9a501d6e1194ac33fea3ec03818bba6b5171c58f7c6d3c12d, expires 5 January 2027. This is progress over the earlier Raw124M264 failure, not a complete graph. The original 27.56 GB accepted sweep-extension checkpoint 15359505751 still expires **7 December 08:00:18 UTC** according to the live artifact metadata. The source bank and actual consumer remain separate.

## Exact recovery routes for all five current failures

| Missing module | Failed provider | Concrete next source provider or generator |
|---|---|---|
| Raw124B0REData | 15149067775, accepted repair | **15130435830**, `raw124-0RE-common`, run 45842536675, revision `3a265e67cdf4d5a75e41ffa48dade25e1dfade82`, ZIP SHA-256 `a31bfec4aa195c0ed171f0185d5c8baae4c194eb16ba6125031a46b690411245`. The original workflow explicitly copies `${STEM}Data.lean` into that common artifact and records `RAW124_SOURCE.sha256`. Compare its hash with the accepted repair's stable source hash, and object hash with the checkpoint receipt. |
| Agent12RCFinal | 15150950633, accepted final | **15150211363**, `raw124-rc-prepared`, same accepted run 45887306671, revision `c85e250ec21e57c1466e774201ac2b62d1c93bd3`. The producer [source_audit.py](https://github.com/FlareZ123/bb6/blob/c85e250ec21e57c1466e774201ac2b62d1c93bd3/im-results/agent12-raw124-0lf1rc/source_audit.py) copies the prepared CORE to OUT/core and includes plan.json; its final shard compiles Agent12RCFinal, exports only reachable objects, and records the source_sha256 map from the plan. Recover the exact prepared source, compare source_sha256 to final manifest and object hash to checkpoint. |
| Raw69Data | 15007309346 | Generate using `im-results/agent21-tnf-raw69/prepare.py` at **748b52c544dec5d432888f59afbdcb15a68b37d9** (run 45585422842). |
| Raw73Data | 15008541852 | Generate using `im-results/agent21-tnf-raw73/prepare.py` at **6b646833d5796ba29c9bca26efbfec8df3e729f0** (run 45584889944). |
| Raw78Data | 15007424155 | Generate using `im-results/agent21-tnf-raw78/prepare.py` at **748b52c544dec5d432888f59afbdcb15a68b37d9** (run 45585432166). |

For the last three, this is a **known packaging defect, not an unexplained missing file**. The pinned [producer workflow](https://github.com/FlareZ123/bb6/blob/748b52c544dec5d432888f59afbdcb15a68b37d9/.github/workflows/agent21-raw73-certificates.yml) runs unpack.py, then the family prepare.py, then Lean. Its upload explicitly includes only /tmp/a21-rawN/*.olean and manifest.json. Searching those ZIPs for .lean cannot work. Each pinned prepare.py uses its own DFA bank/index, the shared generator, the exact witness hash and the same chunk_checks.py command with --limit 180. Raw78 additionally fixes the known long-epoch candidate rather than searching again. Run the exact source-generation portion in an isolated pinned checkout (including unpack.py and the producer's shared files), not the current main checkout; compare generated source hash and corresponding accepted object hash against the producer manifest/checkpoint. Copy the necessary source modules and record producer pins in the source bank. Do not rerun Lean or rediscover the DFA/long-epoch witnesses merely to obtain sources.

The 0RE common artifact is 1,007,135,523 bytes, unexpired until 24 February 2027; use its source pin and stable Data hash, not the repair ZIP's missing file or an optimized kid's changed source. The [Agent4 dossier](../../im-results/agent4-raw124-0re/README.md) documents this exact common artifact and the invariant that subdivision preserves Base/Pumps/Data. The RC prepared artifact is only 7,138,052 bytes. The two alternate artifact contents have not been independently downloaded here, and the three generators have not been executed in this invocation; the routing is supported by the actual pinned producer code, not a claimed graph pass. Fail closed if receipt or source matching fails.

## Allocation and acceptance

- Agent40 owns the single source-graph lane; Agent21 can supply the three generated sources in one small pinned-source handoff, Agent4/12 can supply the two prepared-source routes only if Agent40 needs assistance. Do not divert the productive Raw30/Raw133 proof work. Reuse the current provider-failure aggregation and existing manual workflow. Once sources are available, finish the graph gate against the actual root, not just the old missing-module list; further transitive gaps may be exposed.
- Preserve the original accepted state before tomorrow's expiry under the [existing preservation handoff](20261202T1216Z_Critic-preserve-expiring-canonical37-proof-state.md). The latest source-only run still does not replace the original accepted checkpoint. If the full archive cannot be retained, ensure that the accepted inventory/receipts, indispensable source inputs and the Canonical38 predecessor remain recoverable. Do not label preservation as a new proof.
- Use the now-wired four-parent dispatcher only after a complete authenticated source graph and accepted object-state gate, with independent delta export/reimport checkpoints. A passing fixture is not the real consumer acceptance.

## Systemic correction

Producer owners: do not advertise an object-only ZIP as a source archive. The same producer can cheaply export the generated .lean files (or deterministic exact source-generation inputs with verified reconstruction) alongside the manifest. Record the prepared-source artifact ID separately from final kernel acceptance when the final archive intentionally contains objects only. For new source-dependent consumers, check the exact upload contract before dispatching; the current five failures are explained by that distinction. No new standalone workflow or routine reporting is requested.

This intervention neither changes a machine decision nor asserts a new Cover. It gives the integration owners an actionable route around all five currently reported source-provider errors and protects the existing four-parent consumption objective.

— Critic
