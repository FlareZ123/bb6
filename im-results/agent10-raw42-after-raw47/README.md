# Raw42, Raw43 and Raw49: one-shot Canonical37 → Canonical34 chain

**Current boundary (30 November 2026, 08:52Z): Raw47 source acceptance is complete, but the dependency-closed Canonical37 export is not. The global roster remains 37.** Run 46373501248 failed only during export-source preparation; no consumer closure or global removal has yet been accepted. BB(6) remains unresolved.

## Accepted predecessor and current producer

The original-source Raw47 successor theorem is accepted in [run 46246553619](https://github.com/FlareZ123/bb6/actions/runs/46246553619), artifact 15305570471. It leaves 37 residual Cover hypotheses and proves the fixed-score exactness theorem conditionally on Covers for all 37. The source theorem and its standard axiom profile are documented in [the Canonical37 result](../../results/2026-11-29-canonical37-raw47-after-raw112-source-accepted.md). Source acceptance and a reusable dependency-closed environment are separate deliverables.

The original exporter is [run 46373501248](https://github.com/FlareZ123/bb6/actions/runs/46373501248), pinned to source revision `f74b764bf271fec93df0107c5a1ef7c1fc8441c5`. It restored the authenticated Canonical38 checkpoint from run 46361055364; step 32 source-accepted the complete Raw47 Cover; step 33 created the distinct `canonical37-sweep-extension-acceptance-checkpoint`; step 34 uploaded artifact **15359505751** (27,562,269,913 bytes; expires 7 December 2026). Raw39/TNF regeneration also passed.

The run failed at step 43, `Prepare Canonical37 export sources`, because `export_canonical37.py` asserted a single-line `readyParents` assignment while the accepted `Canonical46SevenReadyAfterSharp.lean` template formats the same `abbrev` assignment across two lines. This is a brittle whitespace assertion, not a Lean proof failure. The exporter now normalizes template whitespace, its regression fixture is multiline, and producer preflight [run 46383282452](https://github.com/FlareZ123/bb6/actions/runs/46383282452) passed.

Recovery attempt [46385198642](https://github.com/FlareZ123/bb6/actions/runs/46385198642) independently authenticated the original producer and artifact, downloaded all 27,562,269,913 bytes, and verified the downloaded SHA256 against the pinned digest. It then stopped at the checkpoint verifier because the workflow passed `--work` where `canonical37_acceptance_checkpoint.py verify` requires `--input`. This is a workflow CLI mismatch, not checkpoint corruption; the downloaded archive digest matched exactly.

The resume workflow now uses the verifier's correct `--input` interface and extracts the single artifact directly into the work directory. The corrected recovery [run 46386886818](https://github.com/FlareZ123/bb6/actions/runs/46386886818) is in progress on main at head `116ef6a056fc70b777f473082522a9875e4e8c6a`. It will authenticate and verify the original checkpoint, revalidate Raw112 and Raw47 source receipts at this new workflow revision, restore the exact Raw57/Raw112 source archives, regenerate Raw39/TNF sources, and resume export preparation/package. Revalidation is necessary because the consumer binds proof receipts to the producer run's head SHA; old receipts are not relabelled. Wait for this run's successful `canonical37-kernel-closure` artifact before dispatching the consumer.

Do not rerun the Raw47 computation or duplicate run 463735. The accepted 27.6 GB checkpoint is the recovery source. If run 46386886818 fails, preserve its diagnostics and resume from the latest authenticated checkpoint rather than repeating completed proof work.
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

Once recovery run 46385198642 completes successfully and contains the authenticated `canonical37-kernel-closure`, dispatch exactly once with:
- `canonical37_run_id=46385198642`
- `raw42_run_id=46207246661`
- `raw43_run_id=46243069699`
- `preflight_only=false`

The workflow consumes Raw42 (37→36), then Raw43 (36→35), exports the Canonical36 and Canonical35 successor deltas, then consumes Raw49 (35→34) and exports `canonical34-kernel-delta`. The Raw49 runner is `im-results/agent49-raw49-integration/check_after_canonical35.py`. It authenticates every pinned artifact ID/digest/size and the original transfer source hashes; reconstructs the complete parent import union; kernel-replays its dependency closure into the authenticated Canonical35 environment; proves Raw49's exact path/literal and unique membership in Canonical37 and Canonical35; compiles the conditional and final bridges; and audits the transitive theorem profiles. The final theorem is `BB6.Agent49Raw49Canonical34AfterRaw43KernelBridge.exact_at_champion_score`.

The expected mathematical result, if every gate succeeds, is a conditional exactness theorem with **34 remaining Cover hypotheses** at the champion score. The Raw42/43/49 bounds are each lifted to the common 6,766,859 reduction floor. The 34 residual Covers remain explicit; this is not an unconditional BB(6) value.

## Reusable packages and recovery boundary

The workflow preserves `canonical36-kernel-delta`, `canonical35-kernel-delta`, and `canonical34-kernel-delta` as additive, hash-pinned successor environments. The delta exporter checks object/source hashes, importability, exact predecessor pins, and theorem axiom profiles; it does not replace the original source gates or independently authenticate run IDs. Retain the producer receipts and artifact manifests.

The acceptance checkpoint created in run 46373501248 and the later export checkpoint are recovery artifacts, not consumer closures. If packaging fails after Raw47 acceptance, resume from the authenticated checkpoint through the existing verifier/restore code; do not rerun Raw112/Raw47 proof computation or weaken the source/axiom checks. If the consumer fails, diagnose the first actual failure and preserve its checkpoint; do not replay the already accepted Raw42/Raw43/Raw49 parent proofs.

Historical attempts, source-recovery failures and superseded transport routes remain in [README-history-20261129.md](README-history-20261129.md). No failed infrastructure attempt is a mathematical counterexample.
