# Raw49 Canonical35 → Canonical34 integration

**Status:** Canonical35 remains the accepted global frontier. Raw49's complete parent Cover is already accepted, and its DAG replay has finished. The last source gate [47791082985](https://github.com/FlareZ123/bb6/actions/runs/47791082985) failed at the underconstrained constructor in `raw49Path`; the ensuing two `decide` failures were downstream of that type error. Commit `e301682d16db88168492610636c14365dd74b6c6` supplies the fully typed four-move literal `[1RC,0RD,1LD,1RC]`. [47801234368](https://github.com/FlareZ123/bb6/actions/runs/47801234368) resumes from the completed replay. Canonical34 and Canonical33 remain conditional until their own gates pass.

## Why this edge

The intended global chain is:

1. authenticated Canonical37;
2. Raw42 parent Cover: Canonical37 → Canonical36;
3. Raw43 parent Cover: Canonical36 → Canonical35;
4. Raw49 parent Cover: Canonical35 → Canonical34.

Raw49's complete parent theorem `BB6.Agent7Raw49Complete.cover` at weighted bound 7,014 is already original-source accepted by CI run [46273928926](https://github.com/FlareZ123/bb6/actions/runs/46273928926), aggregate artifact 15317864175. Do not rerun the 95 child Covers. Its dependency closure is the Progress97 base, Progress95 delta, witness bank, and 19 child-shard artifacts; the aggregate artifact alone is not dependency-closed.

Agent24's pinned `raw49-artifact-manifest.json` records all artifact IDs, digests and sizes. Agent19's `Raw49Canonical37Membership.lean` proves exact path/literal and unique raw-ID 49 membership in the source-defined Canonical37 roster. Agent24's `Raw49AfterCanonical35Conditional.lean` proves the 35→34 conditional geometry. The latter two modules are prepared but not yet source-accepted in the authenticated Canonical35 environment.

## Integration method

`check_after_canonical35.py` runs in the existing Agent10 consumer, either after Canonical35 export or by directly authenticating and importing the accepted Canonical36/35 delta chain.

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

Canonical35 was accepted in [47708579119](https://github.com/FlareZ123/bb6/actions/runs/47708579119). The first Raw49 continuation [47729840047](https://github.com/FlareZ123/bb6/actions/runs/47729840047) failed **before replay**: all 19 shard wrappers were present but their actual import roots were nested under `raw49children`. Commit a033ead6 fixes wrapper discovery, preserves exact child roster checking, and sorts roots deterministically. Commit 62f9128b adds direct authenticated Canonical35 resume, 66bc311d adds regression tests, and 5feb02ac wires the route into the existing workflow.

The completed replay run [47761504940](https://github.com/FlareZ123/bb6/actions/runs/47761504940) uses:
```
raw42_run_id=46207246661
canonical37_run_id=47650270651
canonical37_object_base=true
canonical36_artifact_resume=47708579119:16015513609:a99ef2a45ccadd18d82dc7239c596885286b15ab3f877cf19a84a00701a25f0d
canonical35_artifact_resume=47708579119:16018914051:5c36b415563658b69cc2e035ddd2d0a2ef4b44a2111f159f6532ce20a3dbc418
raw43_run_id=46243069699
raw49_continue=true
raw46_run_id=47368274713
```
To reuse the latest completed Raw49 replay, additionally pass `raw49_resume_checkpoint=47791082985:16049608830:fc8c0ffcbd8906e53d695db159ed6c3a16275a9b37debef3866e195cf13876a1`. The existing DAG resume logic checks the plan and compatible dependencies before adopting the checkpoint. This skips both accepted Raw42 and Raw43 source replays; the full base, delta inventories, exact receipts, and final axiom audit are checked before Raw49 consumption. The target is a source-accepted 35→34 successor and reusable `canonical34-kernel-delta`, followed by the separate Raw46 34→33 job. Neither edge is claimed accepted until its gate passes.

Raw54's prepared 35→34 interface is still conditional on its whole-parent Cover: the E1=1RB child is source-accepted, but the attempted eight-child root assembly run 46308117624 failed in preflight at `tools/test_lean_compile_module_index.py:46` before assembly; it uploaded no artifacts. No complete Raw54 parent Cover has been accepted, so it is not yet a competing unconditional removal.
