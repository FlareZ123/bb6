# Raw49 Canonical35 → Canonical34 integration

**Status:** prepared integration runner; not yet source-accepted. This directory is an intermediate result, not a new mathematical result and not an exact BB(6) proof.

## Why this edge

The exact global chain is intended to be:

1. authenticated Canonical37;
2. Raw42 parent Cover: Canonical37 → Canonical36;
3. Raw43 parent Cover: Canonical36 → Canonical35;
4. Raw49 parent Cover: Canonical35 → Canonical34.

Raw49's complete parent theorem `BB6.Agent7Raw49Complete.cover` at weighted bound 7,014 is already original-source accepted by CI run [46273928926](https://github.com/FlareZ123/bb6/actions/runs/46273928926), artifact 15317864175. Do not rerun the 95 child Covers. Its complete import union is the Progress97 base, Progress95 delta, witness bank, and 19 child-shard artifacts; the aggregate artifact alone is not dependency-closed.

Agent19's `Raw49Canonical37Membership.lean` proves the exact path/literal and unique raw-ID 49 membership in the source-defined Canonical37 roster. Agent24's `Raw49AfterCanonical35Conditional.lean` proves the 35→34 conditional geometry. Both remain source-unaccepted in the authenticated Canonical37/Canonical35 environment.

## Integration method

`check_after_canonical35.py` is designed to run **in the same job** as the existing Agent10 Raw42/Raw43 consumer, after `consume_after_raw42.py` has source-accepted the Canonical35 theorem and mutated the authenticated Canonical37 linked directory.

It:
- authenticates the exact Raw49 source runs and artifact identities;
- reconstructs the complete Raw49 import union from the original accepted artifacts using symlinks for the temporary parent manifest, avoiding another multi-gigabyte copy;
- checks that the 95 child roots are exactly the source-defined `prepare_transfer.ALL` roster and that the aggregate source is the deterministic 95-child join;
- kernel-replays the complete Raw49 parent import cone into the authenticated Canonical35 environment with the existing DAG KernelStage transport, checking conflicting imports rather than overwriting them;
- compiles Agent19's membership, Agent24's conditional successor, a generated Raw49 kernel bridge, and the final Canonical34 theorem with the original source checker;
- writes a machine-readable receipt and a dependency-closed parent manifest suitable for `tools/successor_delta.py`.

The companion `Raw49Canonical34AfterRaw43KernelBridge.lean` consumes only the replayed Raw49 bridge, so the final source theorem does not import an untransported legacy Raw49 object.

## Workflow handoff

Do not create a competing Canonical37 producer or a second global consumer. Agent34 owns the single Canonical37 package producer (run 46305454730 at the current checkpoint); Agent40 owns the Raw42→Raw43 consumer. Once Agent40's existing `.github/workflows/agent10-raw42-after-canonical37.yml` produces the authenticated Canonical35 workspace, add this runner as the next gated step and download the pinned Raw49 artifacts listed in the script's constants.

The intended result is a source-accepted conditional 35→34 successor and a reusable `canonical34-kernel-delta`. It leaves **34 explicit residual Cover hypotheses**. Raw54's prepared 35→34 interface is still conditional on its whole-parent Cover: the E1=1RB child is now source-accepted and an eight-child root assembly is queued, but no complete Raw54 parent Cover has yet been accepted. It is not yet a competing unconditional removal.
