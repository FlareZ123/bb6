# Raw49 Canonical35 → Canonical34 integration

**Status:** prepared integration runner; not yet source-accepted. This is an intermediate result, not a new mathematical result and not an exact BB(6) proof.

## Why this edge

The intended global chain is:

1. authenticated Canonical37;
2. Raw42 parent Cover: Canonical37 → Canonical36;
3. Raw43 parent Cover: Canonical36 → Canonical35;
4. Raw49 parent Cover: Canonical35 → Canonical34.

Raw49's complete parent theorem `BB6.Agent7Raw49Complete.cover` at weighted bound 7,014 is already original-source accepted by CI run [46273928926](https://github.com/FlareZ123/bb6/actions/runs/46273928926), aggregate artifact 15317864175. Do not rerun the 95 child Covers. Its dependency closure is the Progress97 base, Progress95 delta, witness bank, and 19 child-shard artifacts; the aggregate artifact alone is not dependency-closed.

Agent24's pinned `raw49-artifact-manifest.json` records all artifact IDs, digests and sizes. Agent19's `Raw49Canonical37Membership.lean` proves exact path/literal and unique raw-ID 49 membership in the source-defined Canonical37 roster. Agent24's `Raw49AfterCanonical35Conditional.lean` proves the 35→34 conditional geometry. The latter two modules are prepared but not yet source-accepted in the authenticated Canonical35 environment.

## Integration method

`check_after_canonical35.py` runs in the same job as the existing Agent10 Raw42/Raw43 consumer, after the Canonical35 delta has been exported and uploaded.

It:
- authenticates the Canonical37, Raw42 and Raw43 receipt chain, including the explicit run IDs;
- authenticates every Raw49 artifact ID, digest and size against Agent24's pinned manifest;
- pins the original `build_transfer.py` and `prepare_transfer.py` Git blob hashes from the accepted Raw49 transfer run;
- checks that the 95 child roots are exactly the source-defined `prepare_transfer.ALL` roster and that the aggregate source is the deterministic 95-child join;
- reconstructs the complete Raw49 parent import union using symlinks for the temporary parent manifest, avoiding another multi-gigabyte copy;
- kernel-replays the complete Raw49 parent import cone into the authenticated Canonical35 environment with the existing DAG KernelStage transport, checking conflicting imports rather than overwriting them;
- compiles Agent19 membership, Agent24 conditional geometry, a generated Raw49 kernel bridge, and the final Canonical34 theorem with the existing source checker;
- writes a machine-readable receipt and dependency-closed parent manifest for `tools/successor_delta.py`.

The companion `Raw49Canonical34AfterRaw43KernelBridge.lean` consumes only the replayed Raw49 bridge, not an untransported legacy Raw49 object. `tools/successor_delta.py` now supports the 35→34 Raw49 stage and preserves the membership, conditional, bridge and final source files in the delta.

## Workflow handoff

The existing `.github/workflows/agent10-raw42-after-canonical37.yml` has been extended in place; no competing producer or consumer was created. When `raw43_run_id` is supplied, the workflow now:
- syntax-checks the Raw49 runner and delta exporter in preflight;
- after Canonical35 export/upload, downloads the pinned Raw49 base, delta, witness bank, 19 shards and aggregate;
- runs the source-closure/kernel-replay gate in the same Canonical35 workspace;
- exports and uploads `canonical34-kernel-delta`, with final enforcement of the full 37→36→35→34 package chain.

The exact insertion is preserved in `workflow-step-fragment.yml`. A failed replay uploads `raw49-kernel-replay-checkpoint`; a later run can supply that downloaded replay directory through `--resume-from`.

Canonical35 is now source-accepted in [run 47708579119](https://github.com/FlareZ123/bb6/actions/runs/47708579119), so the Raw49 integration is now the next global edge. Dispatch the existing Agent10 workflow with `canonical36_artifact_resume=47708579119:16015513609:a99ef2a45ccadd18d82dc7239c596885286b15ab3f877cf19a84a00701a25f0d`, `raw43_run_id=46243069699`, `raw49_continue=true`, and `raw46_run_id=47368274713`. The artifact-resume path authenticates the exact Canonical36 artifact and derives its delta manifest pin after download, so Raw42 is not replayed; Raw43 is source-checked at the new workflow revision, then Raw49 is checked against the exact 35-entry Canonical35 roster. The intended result is a source-accepted 35→34 successor and reusable `canonical34-kernel-delta`; the separate Raw46 job can then attempt 34→33. These are targets, not accepted results until their exact source receipts pass.

Raw54's prepared 35→34 interface is still conditional on its whole-parent Cover: the E1=1RB child is source-accepted, but the attempted eight-child root assembly run 46308117624 failed in preflight at `tools/test_lean_compile_module_index.py:46` before assembly; it uploaded no artifacts. No complete Raw54 parent Cover has been accepted, so it is not yet a competing unconditional removal.
