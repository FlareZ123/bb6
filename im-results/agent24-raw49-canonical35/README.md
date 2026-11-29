# Raw49 after Canonical35: prepared conditional removal

This directory prepares the next global edge after the existing Raw42 then Raw43 consumer. It is an intermediate source module, not yet source-accepted and not a global result.

## Exact intended edge

The accepted local parent theorem is **BB6.Agent7Raw49Complete.cover**:
\[
\operatorname{Cover}(\operatorname{WeightedBound}(7014),P_{49}),
\]
for parent table \(\texttt{1RB---\_1RC---\_0RD---\_1LD1RC\_------\_------}\). Its accepted aggregate is run 46273928926, artifact 15317864175. The full dependency union is described in the [parent result](../../results/2026-11-29-raw49-seven-hole-parent-cover-agent7.md).

The existing planned global path is:

1. Canonical37 --Raw42--> Canonical36;
2. Canonical36 --Raw43--> Canonical35;
3. Canonical35 --Raw49--> Canonical34.

The Raw42/Raw43 consumer is prepared but must wait for the corrected authenticated Canonical37 closure package. Do not assume Canonical35 exists until the Raw43 integrated theorem and authenticated successor package have actually passed. This module specifically assumes Raw49 is the next removal from that exact Canonical35 roster; if another parent (for example Raw54) is consumed first, recompute the membership and counts against the new predecessor roster rather than reusing these proofs.

Before compiling the prepared modules, compile `im-results/agent19-raw49-c80/Raw49Canonical37Membership.lean` against the authenticated Canonical37 closure; that source module is not itself part of the precompiled Canonical37 package. Then compile `Raw49AfterCanonical35Conditional.lean` against the authenticated Raw43/Canonical35 module and finally `Raw49Canonical34AfterRaw43.lean` against the full Raw49 artifact union.

## Prepared theorem

[Raw49AfterCanonical35Conditional.lean](Raw49AfterCanonical35Conditional.lean) imports the existing Raw43 integrated module and Agent19's path-based Raw49 membership module. It recomputes, by Lean decide, that Raw49 occurs exactly once in the actual Canonical35 roster and retains raw identifier 49. It then defines the 34-entry roster and proves the conditional complement theorem using the already accepted Raw42/Raw43 soundness theorem.

The conditional theorem assumes only:
\[
\operatorname{Cover}(\operatorname{WeightedBound}(6766859),p_{49}).
\]
[Raw49Canonical34AfterRaw43.lean](Raw49Canonical34AfterRaw43.lean) is the prepared final bridge. It imports the accepted Raw49 aggregate theorem and Raw49Cut, proves the exact path-parent equality by decide, lifts the 7,014 Cover to 6,766,859 with a kernel-checked Cover.leaf construction, and exports the integrated soundness and exact-at-champion interfaces. This source is prepared but has not yet been compiled against the actual authenticated Canonical35 and Raw49 artifact union.

The next consumer must authenticate the Canonical35 predecessor closure and import the full Raw49 dependency union. The exact artifact IDs, SHA-256 digests, sizes, source revision, and import order are pinned in [raw49-artifact-manifest.json](raw49-artifact-manifest.json). The 19 child shards are indices 0–18 from run 46273928926; all 23 required artifacts (Progress97 base, Progress95 delta, witness, 19 children, aggregate) were still unexpired when this manifest was captured.

The existing [agent7-raw49-transfer.yml](../../../.github/workflows/agent7-raw49-transfer.yml) join job and [build_transfer.py](../../agent7-raw49-transfer/build_transfer.py) are the authoritative reconstruction route; do not create a competing workflow or treat the aggregate artifact as dependency-closed. Preserve the artifact directory layout, derive each child directory from its `Raw49C{i}All.olean`, and pass all 19 child directories together with witness, delta, and base to the existing `join` mode. The script recompiles `Raw49Complete` with the full `LEAN_PATH`, checks the expected axiom profile, and rejects `sorryAx`/`native_decide`.

Compile in this order: (1) Agent19's `Raw49Canonical37Membership.lean` against the authenticated Canonical37 closure; (2) `Raw49AfterCanonical35Conditional.lean` against the authenticated Raw43/Canonical35 module and membership module; (3) `Raw49Canonical34AfterRaw43.lean` against `Raw49Complete`, `Raw49Cut`, and the complete Raw49 artifact union. These modules remain prepared, not source-accepted, until this exact consumer gate passes.

## Trust boundary

The membership module is prepared in source but has not yet been compiled against an authenticated Canonical37/Canonical35 package. This directory contains no accepted global theorem, no Canonical37/35/34 count change, and no BB(6) upper bound. Compile this module only after the actual Raw43 integrated source gate succeeds; do not create a competing workflow or replay the Raw49 parent.
