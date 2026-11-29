# Raw42 and Raw43: prepared Canonical37 → Canonical35 chain

**Current mathematical boundary (29 November 2026): Canonical37 is source accepted; neither Canonical36 nor Canonical35 is yet source accepted.** The Raw47 removal on the Raw112-first Canonical38 lineage passed in [46246553619](https://github.com/FlareZ123/bb6/actions/runs/46246553619), artifact 15305570471. See the [accepted theorem](../../results/2026-11-29-canonical37-raw47-after-raw112-source-accepted.md). The global upper bound remains conditional on 37 retained Covers.

## Exact parent proofs already available

| Parent | Original-source acceptance | Artifact | Role |
|---|---|---|---|
| Raw42 | [46207246661](https://github.com/FlareZ123/bb6/actions/runs/46207246661) | 15289220212, `raw42-parent-compose` | 37→36 |
| Raw43 | [46243069699](https://github.com/FlareZ123/bb6/actions/runs/46243069699) | 15303735310, `raw43-parent-complete-proof` | 36→35 |

Raw42's seven-hole literal is `1RB---_1RC---_0RD---_1LD0LB_------_------`. Its twelve-child source join establishes `BB6.Agent17Raw42AcceptedParent.cover_100006 : Cover (WeightedBound 100006) p42`; source commit b8a999447800eaac5fedce9d7431a48edbecf10b, standard axioms only. See [Raw42 parent construction](../agent32-raw42/README.md) and the [historical dossier](README-history-20261129.md) for all twelve child artifact IDs, bounds, and earlier transport attempts. The global consumer lifts this parent to 6,766,859. Parent acceptance does not itself remove the representative from the global roster.

The accepted parent proof is not to be regenerated. The literal unique-membership and complement obligations are checked by [Raw42AfterCanonical37Conditional.lean](Raw42AfterCanonical37Conditional.lean); the integrated exactness theorem is compiled only after authenticated transport of the parent Cover. Agent25's [Raw43 DAG consumer](../agent25-raw43/consume_after_raw42.py) then uses the exact linked Canonical36 environment. A two-parent strict direct-merge [fallback](../agent38-raw43-pair/Raw42Raw43Canonical35Integrated.lean) is available but should not be launched in parallel.

## Single direct consumer

The source-accepted Raw47 run did not upload `canonical37-kernel-closure`. Its export-root problem was repaired in c1ee02c2; run 46249621278 passed the source gates but failed packaging because the Raw39 merge receipt was absent. The exact-SHA receipt and early source gates were repaired in 63724dd5, 43b362c0, and dd57bbf6.

The next export failure was diagnostic, not mathematical: run 46263994617 passed the Raw39 + Raw112 + Raw47 theorem gates, then the closure builder reported that `Canonical40Extra57` had no indexed `.lean` source. Preserved artifact 15313242971 confirms the exact `canonical40_source_error`: `missing accepted Canonical40 delta report: .../metadata/15234886499/delta.json`; the corresponding delta evidence file was absent too. The predecessor source-reconstruction helper already regenerates this module from the accepted Raw57 delta, but it assumed the delta report was at one fixed path even though artifact restoration searches recursively. Agent40 fixed this with recursive, exactly-one delta discovery in e0ed21354 and added tests. Focused CI tests passed in runs 46276551465 and 46277410246 (the latter also compiles the predecessor helper). The corrected producer now checks the Canonical40 source/object pin before Raw47 work and audits the entire reachable Lean import graph ([preflight tool](../../tools/audit_lean_source_graph.py)) before invoking the strict manifest builder. It also runs the essential export whenever the Raw47 full step succeeded, independently of the optional Raw55 refinement outcome.

**Active pre-fix attempt:** [46275123786](https://github.com/FlareZ123/bb6/actions/runs/46275123786), launched at 14:51 UTC before the recovery fix. Do not treat it as a corrected package producer. Let it finish; if it exports the closure, use it, otherwise dispatch one corrected run after it completes. Reuse a checkpoint only if the run actually uploads `raw47-after-raw112-checkpoint`; sweep-extension runs may not produce that artifact.

Raw42 and Raw43 parent proofs remain accepted (runs 46207246661 and 46243069699). Their exact membership in the accepted Canonical37 roster was independently preflighted successfully in [46276883241](https://github.com/FlareZ123/bb6/actions/runs/46276883241).

When a corrected producer succeeds and the actual authenticated `canonical37-kernel-closure` artifact is present, dispatch [agent10-raw42-after-canonical37.yml](../../.github/workflows/agent10-raw42-after-canonical37.yml) with:

- `canonical37_run_id=<successful package run ID>`
- `raw42_run_id=46207246661`
- `raw43_run_id=46243069699`

Do not provide a Raw47 checkpoint in direct mode. The existing consumer authenticates run/artifact identity, source and object manifest, generated sources, replay metadata, and recomputed dependency closure. It then compiles the exact conditional, bridge and integrated theorems. The legacy checkpoint route is retained only for a demonstrable direct-package blocker.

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

## Earlier attempts and source pins

[Historical dossier through this rewrite](README-history-20261129.md) retains the detailed child inputs, failed/cancelled runs, checkpoint semantics and artifact digest/expiry table. Treat historical progress labels as superseded by the current boundary above. The original 69-chunk Raw47 checkpoint is not a theorem and must not be used to duplicate the already accepted Raw47 proof.
