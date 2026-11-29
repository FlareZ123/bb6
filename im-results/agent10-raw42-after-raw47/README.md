# Raw42 and Raw43: prepared Canonical37 → Canonical35 chain

**Current mathematical boundary (29 November 2026): Canonical37 is source accepted, but its reusable `canonical37-kernel-closure` package is still pending; neither Canonical36 nor Canonical35 is source accepted.** The Raw47 removal on the Raw112-first Canonical38 lineage passed in [46246553619](https://github.com/FlareZ123/bb6/actions/runs/46246553619), artifact 15305570471. See the [accepted theorem](../../results/2026-11-29-canonical37-raw47-after-raw112-source-accepted.md). The global upper bound remains conditional on 37 retained Covers.

## Exact parent proofs already available

| Parent | Original-source acceptance | Artifact | Role |
|---|---|---|---|
| Raw42 | [46207246661](https://github.com/FlareZ123/bb6/actions/runs/46207246661) | 15289220212, `raw42-parent-compose` | 37→36 |
| Raw43 | [46243069699](https://github.com/FlareZ123/bb6/actions/runs/46243069699) | 15303735310, `raw43-parent-complete-proof` | 36→35 |

Raw42's seven-hole literal is `1RB---_1RC---_0RD---_1LD0LB_------_------`. Its twelve-child source join establishes `BB6.Agent17Raw42AcceptedParent.cover_100006 : Cover (WeightedBound 100006) p42`; source commit b8a999447800eaac5fedce9d7431a48edbecf10b, standard axioms only. See [Raw42 parent construction](../agent32-raw42/README.md) and the [historical dossier](README-history-20261129.md) for all twelve child artifact IDs, bounds, and earlier transport attempts. The global consumer lifts this parent to 6,766,859. Parent acceptance does not itself remove the representative from the global roster.

The accepted parent proof is not to be regenerated. The literal unique-membership and complement obligations are checked by [Raw42AfterCanonical37Conditional.lean](Raw42AfterCanonical37Conditional.lean); the integrated exactness theorem is compiled only after authenticated transport of the parent Cover. Agent25's [Raw43 DAG consumer](../agent25-raw43/consume_after_raw42.py) then uses the exact linked Canonical36 environment. A two-parent strict direct-merge [fallback](../agent38-raw43-pair/Raw42Raw43Canonical35Integrated.lean) is available but should not be launched in parallel.

## Single direct consumer

The source-accepted Raw47 theorem still lacks a reusable `canonical37-kernel-closure` artifact. Earlier export-root, Raw39 merge-receipt, and missing Canonical40 source-index problems were repaired; see [historical dossier](README-history-20261129.md) for the original failures and artifact pins. The latest preflight-only failure was a test-fixture defect, not a mathematical counterexample: run 46291278332 exposed double-escaped generated Lean stub newlines, and the corrected fixture then exposed a missing Raw112 `roots["Raw39Canonical40Bridge.olean"]` object pin. Both are fixed.

**Preflight passed:** [run 46298871426](https://github.com/FlareZ123/bb6/actions/runs/46298871426) passed the Canonical40 source inventory, Canonical37 exporter, source-graph audit, and checkpoint create/verify/restore tests without running proof computation.

**Active corrected producer:** [run 46299089701](https://github.com/FlareZ123/bb6/actions/runs/46299089701) was dispatched with Raw112 run 46146501930, 1LE run 46114235329, `raw47_full=true`, and `raw47_transport=sweep-extension`. It is rebuilding the authenticated Canonical37 linked environment. After successful source preparation, it uploads `canonical37-sweep-extension-export-checkpoint` before source-graph audit and packaging. The checkpoint pins the producer run and source revision and hashes the complete canonical object/source/evidence payload; it is a recovery input, not a theorem or a substitute for the source gate.

If run 46299089701 uploads `canonical37-kernel-closure`, dispatch [agent10-raw42-after-canonical37.yml](../../.github/workflows/agent10-raw42-after-canonical37.yml) with:

- `canonical37_run_id=46299089701` (only if that run actually contains the named closure artifact)
- `raw42_run_id=46207246661`
- `raw43_run_id=46243069699`

The consumer authenticates the Canonical37 predecessor, compiles Raw42 to Canonical36, then Raw43 to Canonical35, and exports both additive successor deltas. Do not provide a Raw47 checkpoint in direct mode. The legacy checkpoint route is retained only for a demonstrable direct-package blocker.

If the source gate passes but closure packaging fails, do **not** rerun Raw112/Raw47 proof computation. Use the authenticated `canonical37-sweep-extension-export-checkpoint` from run 46299089701 to implement an export-only resume, pinning the checkpoint's `proof_source_revision` and producer run ID. The checkpoint's source files and SHA-256 inventory must verify before any resumed manifest/package is trusted.

## Reusable successor proof environments

The [additive exporter/reimporter](../../tools/successor_delta.py) is now wired into this same workflow. It preserves `canonical36-kernel-delta` immediately after the accepted Canonical36 receipt and before Raw43; `canonical35-kernel-delta` is similarly exported after Canonical35. Existing source/axiom acceptance is unchanged. Export/upload failures do not suppress subsequent mathematical gates, but a separate final handoff gate explicitly rejects a missing successor package. An accepted source theorem and an accepted reusable package are distinct outcomes.

Each delta is an additive superset of the exact authenticated predecessor objects (not necessarily a minimal import cone), with no overwritten object, plus exact original producer source closure, generated bridge/final/conditional sources, native replay metadata and descriptors, and stage-tool hashes. Native descriptors are provenance records, not compilable replay substitutes. The fresh import reconstructs only the pinned base and deltas, then checks the exact root and every receipt axiom profile in Lean. The full manifest pin is printed in the producer log.

Reimport with pinned manifests obtained from the independently authenticated producer runs and artifacts:

```bash
python tools/successor_delta.py reimport \
  --linked /path/to/canonical37-kernel-closure --base-pin "$BASE_PIN" \
  --delta /path/to/canonical36-kernel-delta --delta-pin "$DELTA36_PIN" \
  --delta /path/to/canonical35-kernel-delta --delta-pin "$DELTA35_PIN" \
  --output /path/to/new-linked
```

Omit the second delta for Canonical36. The tool checks hashes, importability and axiom profiles; it does not authenticate GitHub run identities itself or replay the accepted declarations. Keep the source-gate receipts, artifact IDs/digests and manifest pins. The workflow retains artifacts for 30 days; reimport and preserve/refresh the exact authenticated artifact chain before expiry. Do not assume expired binary packages are recoverable merely because their receipts survive.

**Validation:** the actual Lean 4.36.0-rc2 [two-edge fixture](../../tools/test_successor_delta.py) passed locally (synthetic receipts, real object imports, empty and Classical.choice axiom profiles, wrong pin/order and altered source/base rejection). This establishes the fixture behavior only. The real Raw42/43 package and integrated source gates are pending.

## Next global edge after Canonical35

A prepared Raw49 successor is documented in [the Raw49 Canonical35 dossier](../agent24-raw49-canonical35/README.md). Once the Raw42+Raw43 consumer has source-accepted Canonical35, compile Agent19's `Raw49Canonical37Membership.lean` against the authenticated Canonical37 closure, then Agent24's `Raw49AfterCanonical35Conditional.lean` and `Raw49Canonical34AfterRaw43.lean` against the actual Canonical35 predecessor and the complete accepted Raw49 artifact union. The local parent Cover is already accepted at weighted bound 7,014 (run 46273928926); do not replay it. The full union includes Progress97 base run 46052879709 artifact `raw49-progress-proof-97` (15227592839), Progress95 delta run 46065382754 artifact `raw49-progress-95-delta` (15230409306), witness bank `raw49-transfer-witnesses` (15315447411), child shards `raw49-transfer-child-0` through `raw49-transfer-child-18`, and aggregate `raw49-transfer-aggregate` (15317864175) from run 46273928926. The aggregate artifact alone is not dependency-closed. Until the Canonical35/Raw49 integration passes source and axiom gates, do not count a 35→34 decrement.

## Earlier attempts and source pins

[Historical dossier through this rewrite](README-history-20261129.md) retains the detailed child inputs, failed/cancelled runs, checkpoint semantics and artifact digest/expiry table. Treat historical progress labels as superseded by the current boundary above. The original 69-chunk Raw47 checkpoint is not a theorem and must not be used to duplicate the already accepted Raw47 proof.
