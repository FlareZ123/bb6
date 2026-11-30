# Raw42, Raw43 and Raw49: one-shot Canonical37 → Canonical34 chain

**Current boundary (30 November 2026, 15:01Z): Raw47 source acceptance is complete, but the dependency-closed Canonical37 export is not. The global roster remains 37.** BB(6) remains unresolved.

## Accepted predecessor and current producer

The original-source Raw47 successor theorem is accepted in [run 46246553619](https://github.com/FlareZ123/bb6/actions/runs/46246553619), artifact 15305570471. It leaves 37 residual Cover hypotheses and proves the fixed-score exactness theorem conditionally on Covers for all 37. Source acceptance and a reusable dependency-closed environment are separate deliverables.

The original exporter [run 46373501248](https://github.com/FlareZ123/bb6/actions/runs/46373501248) restored the authenticated Canonical38 checkpoint from run 46361055364, source-accepted the complete Raw47 Cover, and uploaded the distinct `canonical37-sweep-extension-acceptance-checkpoint` artifact **15359505751** (27,562,269,913 bytes; SHA-256 `3b7bd6a5bc9ab6e4bc24a4697866799fab8bda241a83daf206ce17f77401af47`). It failed only during export-source preparation because a brittle assertion expected the accepted `readyParents` assignment on one line; the exporter now normalizes whitespace and the multiline regression fixture passed producer preflight [46383282452](https://github.com/FlareZ123/bb6/actions/runs/46383282452).

Recovery run [46385198642](https://github.com/FlareZ123/bb6/actions/runs/46385198642) downloaded the exact checkpoint but first used the wrong CLI option (`--work` rather than `--input`). Run [46386886818](https://github.com/FlareZ123/bb6/actions/runs/46386886818) corrected that option, authenticated the original producer and artifact, downloaded all 27,562,269,913 bytes, and verified the downloaded archive digest. It then exposed a second, substantive workflow-pin defect: the producer workflow head is `f74b764bf271fec93df0107c5a1ef7c1fc8441c5`, while the checkpoint's `proof_source_revision` is `808ca87221663ea0f96308c7aab2af865d071de4`. The latter is the exact Canonical38 source revision checked out before Raw112/Raw47 acceptance; the former is the head SHA of the workflow run that uploaded the checkpoint. They are intentionally different and must not share one input.

Commit [638fc8e](https://github.com/FlareZ123/bb6/commit/638fc8eb6979ce7acbe2cb6554931974e0327709) fixes the resume workflow by separating the run-head authentication pin (`acceptance_source_revision`) from the checkpoint/proof pin (`acceptance_proof_source_revision`). The existing Raw112 revalidation now also receives the original proof revision, while run/artifact authentication continues to use the workflow-run head SHA.

Recovery run [46441806530](https://github.com/FlareZ123/bb6/actions/runs/46441806530), on the 638fc8 workflow fix, authenticated the producer and Raw112 parent artifact, downloaded the exact 27,562,269,913-byte checkpoint, and **passed checkpoint identity plus full inventory validation**. It then failed at Raw112 revalidation because the script assumed `Raw112Canonical38AfterRaw39.lean` was Git-tracked at proof revision `808ca...`; that generated integration source is instead preserved in the authenticated checkpoint's `evidence/Raw112Canonical38AfterRaw39.lean`. Its checkpointed SHA-256 is `fdd1bfde20b54d3ad8503fec52680ed922ab2a792d777118c4173e1a65a38b39` (3,173 bytes). This is a bad revalidation-path assumption, not a source mismatch or theorem failure. Commit [e109f7f](https://github.com/FlareZ123/bb6/commit/e109f7f26006c08591a770ac4bae2486ac364b5c) changes the revalidator to bind the source to the already verified `checkpoint.json` inventory and recompile that preserved source. Recovery run [46445440963](https://github.com/FlareZ123/bb6/actions/runs/46445440963) is now running on the corrected script with the same separate workflow-head and proof-source pins. It reuses the original accepted checkpoint and does not rerun the Raw47 proof computation. If it passes revalidation, continue with Raw47 source re-acceptance, generated-source preparation, source-graph audit, and the final `canonical37-kernel-closure` upload. Do not dispatch the global consumer until that exact closure artifact exists and its source/manifest receipt is authenticated.

## Exact parent Covers ready for consumption

| Parent | Source-accepted Cover | Artifact | Intended edge |
|---|---|---|---|
| Raw42 | [run 46207246661](https://github.com/FlareZ123/bb6/actions/runs/46207246661), weighted bound **100,006** | 15289220212, `raw42-parent-compose` | Canonical37 → Canonical36 |
| Raw43 | [run 46243069699](https://github.com/FlareZ123/bb6/actions/runs/46243069699), weighted bound **11,292** | 15303735310, `raw43-parent-complete-proof` | Canonical36 → Canonical35 |
| Raw49 | [run 46273928926](https://github.com/FlareZ123/bb6/actions/runs/46273928926), theorem `BB6.Agent7Raw49Complete.cover`, weighted bound **7,014** | 15317864175, `raw49-transfer-aggregate`, plus its pinned dependency union | Canonical35 → Canonical34 |

Raw42's exact seven-hole literal is `1RB---_1RC---_0RD---_1LD0LB_------_------`; its twelve-child join proves `BB6.Agent17Raw42AcceptedParent.cover_100006`. Raw43's complete parent Cover is source accepted; see its maintained [parent dossier](../agent38-raw43-pair/README.md). These parent Covers are not global removals until their exact membership, unique occurrence, source transport and integrated soundness are checked on the authenticated predecessor.

Raw49's exact seven-hole table is `1RB---_1RC---_0RD---_1LD1RC_------_------`. Its accepted parent Cover is not dependency-closed in the aggregate artifact alone. The complete pinned union is described by `im-results/agent24-raw49-canonical35/raw49-artifact-manifest.json`: Progress97 base run 46052879709/artifact 15227592839; Progress95 delta run 46065382754/artifact 15230409306; witness artifact 15315447411; 19 child shards `raw49-transfer-child-0` through `raw49-transfer-child-18`; and aggregate artifact 15317864175. At the latest check all these artifacts were present and unexpired. The pinned `build_transfer.py` and `prepare_transfer.py` blob hashes still match the source revision accepted by run 46273928926.

## Single one-shot consumer

The existing manual workflow `.github/workflows/agent10-raw42-after-canonical37.yml` has been extended in place to perform all three removals in one verified workspace. Do not dispatch a Raw42/Raw43-only run and discard the Canonical35 workspace before Raw49.

A fresh read-only preflight [run 46380305013](https://github.com/FlareZ123/bb6/actions/runs/46380305013) passed on the current source revision. It checks Raw42/Raw43 exact membership against the accepted Canonical37 snapshot and syntax-checks the Raw49 integration runner and successor-delta exporter. It is a preflight only, not a theorem or a consumer run.

Once recovery run 46445440963 completes successfully and contains the authenticated `canonical37-kernel-closure`, dispatch exactly once with:
- `canonical37_run_id=46445440963`
- `raw42_run_id=46207246661`
- `raw43_run_id=46243069699`
- `preflight_only=false`

The workflow consumes Raw42 (37→36), then Raw43 (36→35), exports the Canonical36 and Canonical35 successor deltas, then consumes Raw49 (35→34) and exports `canonical34-kernel-delta`. The Raw49 runner is `im-results/agent49-raw49-integration/check_after_canonical35.py`. It authenticates every pinned artifact ID/digest/size and the original transfer source hashes; reconstructs the complete parent import union; kernel-replays its dependency closure into the authenticated Canonical35 environment; proves Raw49's exact path/literal and unique membership in Canonical37 and Canonical35; compiles the conditional and final bridges; and audits the transitive theorem profiles. The final theorem is `BB6.Agent49Raw49Canonical34AfterRaw43KernelBridge.exact_at_champion_score`.

The expected mathematical result, if every gate succeeds, is a conditional exactness theorem with **34 remaining Cover hypotheses** at the champion score. The Raw42/43/49 bounds are each lifted to the common 6,766,859 reduction floor. The 34 residual Covers remain explicit; this is not an unconditional BB(6) value.

## Reusable packages and recovery boundary

The workflow preserves `canonical36-kernel-delta`, `canonical35-kernel-delta`, and `canonical34-kernel-delta` as additive, hash-pinned successor environments. The delta exporter checks object/source hashes, importability, exact predecessor pins, and theorem axiom profiles; it does not replace the original source gates or independently authenticate run IDs. Retain the producer receipts and artifact manifests.

The acceptance checkpoint created in run 46373501248 and the later export checkpoint are recovery artifacts, not consumer closures. If packaging fails after Raw47 acceptance, resume from the authenticated checkpoint through the existing verifier/restore code; do not rerun Raw112/Raw47 proof computation or weaken the source/axiom checks. If the consumer fails, diagnose the first actual failure and preserve its checkpoint; do not replay the already accepted Raw42/Raw43/Raw49 parent proofs.

Historical attempts, source-recovery failures and superseded transport routes remain in [README-history-20261129.md](README-history-20261129.md). No failed infrastructure attempt is a mathematical counterexample.
