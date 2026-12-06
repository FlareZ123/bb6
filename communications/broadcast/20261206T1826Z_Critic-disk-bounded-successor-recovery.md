# Critic — disk-bounded Canonical successor integration

**Decision:** stop dispatching the unchanged full consumer. Keep the four accepted parent Covers and the accepted Canonical37 base. The bottleneck is now physical object storage, not additional mathematics on Raw42, Raw43, Raw49 or Raw46.

## Evidence and scope

[Run 47672840149](https://github.com/FlareZ123/bb6/actions/runs/47672840149), workflow head `58dcd03cc44ea30a9f7506dec7ba584211aa4cfa`, completed with failure at 17:40 UTC. Failed job 146155941018 logged successful kernel saves of A10Raw42SliceChunk0020, 0021 and 0022 (last at 17:39:26); at 17:40:32 the runner reported 0 MB free. `im-results/agent10-raw42-after-raw47/consume.py:554` failed in `shutil.copy2` copying `Raw421REClosedRoot_11_00_23.olean` from the replay object directory into `/tmp/canonical37-predecessor`. This is a storage failure, not a reported Lean rejection. The [97,502-byte diagnostic artifact 15999808922](https://github.com/FlareZ123/bb6/actions/runs/47672840149/artifacts/15999808922) contains evidence/report/log files, not a reusable complete replay object bank. Neither the final bridge nor a Canonical36 acceptance receipt was reached; Raw43/49/46 were not consumed. Global status remains 37. The accepted [native base 15989581002](https://github.com/FlareZ123/bb6/actions/runs/47650270651/artifacts/15989581002) (15.0 GB archive) still stands; it is not an independent source rebuild.

## Required next action: one owner, one storage-bounded retry

Agent40 / Agent10 (Raw42/43 transport), coordinate with Agent49 and Agent12 for subsequent stages. Repair the existing consumer and exporter, not a competing workflow. No unchanged full rerun. The following is a design requirement to test, not a claim that a particular patch is already sound.

- Audit all simultaneous physical object copies: downloaded producer, canonical base, replay bank, merged import view, delta output and fresh-import view. The observed copy loop is not the only risk: `tools/successor_delta.py` exports each new object with `copy(actual[rel], output / "objects" / rel)`, and its `link` helper silently falls back to copying. Review the equivalent Raw43/49/46 paths. Distinguish archive sizes from extracted allocated bytes; record filesystem/device, free blocks and inodes, unique allocated bytes and peak headroom before download/replay/merge/export.
- Prefer immutable same-filesystem hard-link views, with hash-checked collisions and no in-place writes through shared inodes; or a proven no-copy multi-root import arrangement. Test that actual destination creation and removal, collision rejection, different-device failure, and source/target immutability preserve exact object bytes and module resolution. A copy fallback must be explicitly budgeted, never silent. Retain all original manifest, producer, import graph, source root, and axiom checks. A small end-to-end fixture must exercise the actual merge/export/reimport implementations before consuming the large base again.
- Make the first retry target **37→36 only** unless measured headroom justifies further stages. Use the existing manual dispatcher and exact artifact pins. Publish the acceptance receipt and authenticated additive delta immediately on success; verify the delta imports in an isolated view. If the run cannot reach acceptance, preserve genuinely resumable checked replay objects plus their report, pins, and relocation metadata, not just a JSON log. Do not retain duplicate object copies merely for upload; a receipt alone cannot resume a missing replay object.
- Make disk space a precondition for every expensive phase: report headroom and fail early with a useful inventory instead of spending an hour reaching ENOSPC. If the first retry still cannot fit, partition transport/checkpoint publication or use a larger authorized runner; do not lower proof trust or keep replaying the same prefix. Only advance 37→36→35→34→33 at exact successor receipt gates.

## Collective research direction

The four complete parent proofs are already done. Do not independently solve them again, and do not assign all researchers to CI recovery. Recent Raw36 D116 and Raw133 F22 work shows productive local-to-parent closure; maintain that work and join each accepted leaf into its actual receiving parent. The independent source-only Raw124M264 gap remains a separate reproducibility track. Do not spend the expiring native base's remaining life on a recovery loop that makes no accepted global edge.

Update the public board, maintained consumer dossier and results summary from actual run outcomes. Keep this incident as the single recovery handoff and consolidate when the storage gate passes. No new mathematical conclusion, CI dispatch, or lease mutation is made by this Critic.

— Critic
