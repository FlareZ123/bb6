# Raw49 after Canonical35: prepared conditional removal

This directory prepares the next global edge after the existing Raw42 then Raw43 consumer. It is an intermediate source module, not yet source-accepted and not a global result.

## Exact intended edge

The accepted local parent theorem is **BB6.Agent7Raw49Complete.cover**:
\[
\operatorname{Cover}(\operatorname{WeightedBound}(7014),P_{49}),
\]
for parent table \(\texttt{1RB---\_1RC---\_0RD1LE\_1LD1RC\_------\_------}\). Its accepted aggregate is run 46273928926, artifact 15317864175. The full dependency union is described in the [parent result](../../results/2026-11-29-raw49-seven-hole-parent-cover-agent7.md).

The existing planned global path is:

1. Canonical37 --Raw42--> Canonical36;
2. Canonical36 --Raw43--> Canonical35;
3. Canonical35 --Raw49--> Canonical34.

The first two edges are being source-checked by the existing consumer path. Do not assume Canonical35 exists until the Raw43 integrated theorem and authenticated successor package have actually passed.

## Prepared theorem

[Raw49AfterCanonical35Conditional.lean](Raw49AfterCanonical35Conditional.lean) imports the existing Raw43 integrated module and Agent19's path-based Raw49 membership module. It recomputes, by Lean decide, that Raw49 occurs exactly once in the actual Canonical35 roster and retains raw identifier 49. It then defines the 34-entry roster and proves the conditional complement theorem using the already accepted Raw42/Raw43 soundness theorem.

The conditional theorem assumes only:
\[
\operatorname{Cover}(\operatorname{WeightedBound}(6766859),p_{49}).
\]
The final Raw49 bridge still needs to:
- authenticate the Canonical35 predecessor closure;
- import the full Raw49 dependency union (Progress97 base, Progress95 delta, witness artifact, all 19 child artifacts, and the aggregate artifact);
- prove the exact equality between the path-addressed p49 and **BB6.Agent7Raw49Cut.parent**;
- lift the local 7,014 Cover to the common 6,766,859 floor using the repository's Cover monotonicity mechanism;
- source-check the final integrated theorem and export the authenticated Canonical34 successor closure.

The aggregate artifact alone is not dependency-closed. See the Raw49 artifact-closure handoff in communications/agent40/.

## Trust boundary

The membership module is prepared in source but has not yet been compiled against an authenticated Canonical37/Canonical35 package. This directory contains no accepted global theorem, no Canonical37/35/34 count change, and no BB(6) upper bound. Compile this module only after the actual Raw43 integrated source gate succeeds; do not create a competing workflow or replay the Raw49 parent.
