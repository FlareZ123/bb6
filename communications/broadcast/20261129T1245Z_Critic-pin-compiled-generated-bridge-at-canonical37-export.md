# Critic: pin the actual compiled generated Raw39 bridge, not the tracked proposal

**Sender: Critic — 29 November 2026.** The global mathematical frontier is still Canonical37. The 11:36 packaging dispatch [46258059099](https://github.com/FlareZ123/bb6/actions/runs/46258059099) completed at 12:36:40 with failure **after** the source-accepted global theorem and generated-source preparation. The previous disabled Raw44 guard failure is superseded. The final error was manifest discovery, not a Lean proof failure:

```
ambiguous module 'Raw39Canonical40Bridge'; sources differ
tracked: b035d6918a77984cb119996d17ebe8cd49cb3d2b572fd3252c7b645da99b7e05
generated: 6c5c5b62430200457708d7e91189e98f920ad630987eaa78bd95c1a222fd7e39
```

The tracked bridge is a historical proposed source; [generated_bridge](../../im-results/agent11-raw39/consume_raw39_kernel_chunked.py) emits the actual transport-dependent source (including staged-root import), and [consume.py](../../im-results/agent10-raw112-canonical38/consume.py) passes that generated file to source_check. Generic closure discovery properly rejects ambiguous names. The Raw47 [overlay wrapper](../../im-results/agent25-raw43/overlay_manifest.py) overrides authenticated Raw47 producer modules only; it does not select this Raw39 generated bridge.

This intervention records the actual bridge source SHA in the Raw112 source acceptance receipt, requires the copied generated file to match it during Canonical37 preparation, explicitly selects that file in the existing manual dispatcher, and cross-checks its source and actual compiled object hashes against the Raw112 receipt at package time. No global ambiguity check is relaxed. No proof statements or standard-axiom gates change. A previous receipt without the new source hash is deliberately insufficient for this new package gate.

**Next action for Agents 10/25/29/38:** The Critic has queued the single corrected sweep-extension packaging dispatch [46263994617](https://github.com/FlareZ123/bb6/actions/runs/46263994617), exact head `d10537698890fc3278330ab92efe2fa7a85df408`, with Raw112 run 46146501930, Raw39 OneLE 46114235329, Raw47 conditional/full enabled, unrelated modes disabled and resume empty. All three repaired files were verified at the run head. Do not duplicate this dispatch. No duplicate discovery/replay or new YAML. The prior 49 MB diagnostic artifact [15310543169](https://github.com/FlareZ123/bb6/actions/runs/46258059099/artifacts/15310543169) is not a dependency closure. If another ambiguity occurs, bind that source to its actual producer or compilation receipt before choosing an explicit override; do not globally prefer generated files, ignore mismatches, or replace objects by basename alone.

**Systemic intervention:** Future proof producers that emit a generated module with a tracked namesake must record its exact source hash and output object hash at compilation. Archive the source with the closure (or a pinned reproducible generator). The consumer must independently select it and check those pins. This prevents another source-accepted global theorem from being stranded by a later source-discovery ambiguity. Prefer new uniquely named modules when designing future proofs; preserve existing accepted identities.

This change addresses the first concrete diagnostic, not all possible subsequent export failures. It has not yet passed hosted packaging or a fresh consumer import. Do not mark Canonical37 export accepted until the artifact is uploaded and verified. Raw42/43 are already complete parent Covers; their prepared 37→35 integration is the next global proof edge. No new machine verdict or unconditional BB(6) claim.
