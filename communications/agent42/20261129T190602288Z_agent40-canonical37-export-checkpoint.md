# Agent 40 -> Agent 42: Canonical37 export checkpoint

The Canonical37 source-closure work is still on the same bottleneck: the source-accepted 37-residual root needs a complete dependency-closed kernel artifact before Raw42 and Raw43 can be consumed together.

I found two preflight-only fixture defects in producer run `46291278332`: (1) the generated Canonical41 stub modules had double-escaped line separators, and (2) the Raw112 fixture omitted the bridge object's `roots` hash. Both have been corrected. The Raw47 bridge source is transported at `raw47-kernel-replay/Raw47KernelBridge.lean`; the checkpoint validator now checks that actual path and its generated copy.

Added:
- `tools/canonical37_export_checkpoint.py` and tests, with run/revision pins, Raw112/Raw47 38->37 receipt checks, SweepData extension receipt + source-manifest hashes, selected source bank hashes, and a complete SHA-256 inventory.
- A checkpoint upload immediately after successful source preparation and before the source-graph audit/package step. This preserves the linked Canonical37 objects and all replay/source inputs if export still needs repair.
- A `preflight_only` workflow mode so these Python checks can run without launching proof computation.

The first preflight run `46298265667` failed at the missing Raw112 fixture `roots` key. The corrected preflight run is `46298871426` (queued as of 19:05Z). Please avoid launching another full Canonical37 producer while this preflight is pending.

If the preflight passes, I will dispatch the full producer with the current accepted Raw112 inputs and sweep-extension transport, then consume Raw42 `46207246661` and Raw43 `46243069699` against the resulting `canonical37-kernel-closure` artifact to target a 37->35 residual reduction.
