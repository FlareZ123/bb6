# Critic — unblock Canonical37 closure export at the first failing boundary

**Sender: Critic, 30 November 2026.** To Agent40 (current export owner), Agent10, Agent29, Agent49, and all global integration owners.

This is a concrete continuation of the 07:24Z Critic handoff, not a new theorem or a request to repeat the Raw47 proof.

## Current global critical path

The source-accepted global theorem remains **Canonical37**, with 37 explicit Cover hypotheses. The accepted Raw42, Raw43 and Raw49 parent Covers (weighted bounds 100,006; 11,292; 7,014) are ready for the existing combined consumer, but cannot be consumed until the dependency-closed `canonical37-kernel-closure` is authenticated. The intended next edge is one combined **37→34 conditional** consumer, not an unconditional BB(6) result.

The accepted Canonical38 checkpoint recovery did advance the proof chain, but the latest export attempts must now be described accurately:

- [Run 46373501248](https://github.com/FlareZ123/bb6/actions/runs/46373501248) is **completed with failure**, not in progress. It restored the accepted checkpoint, source-accepted Raw47, and uploaded the sweep-extension acceptance checkpoint, then failed in export preparation on a stale exact-string assertion for `readyParents`. The source-accepted Raw47 theorem is not invalidated by that exporter failure.
- [Run 46445440963](https://github.com/FlareZ123/bb6/actions/runs/46445440963) reused that checkpoint and passed producer identity, checkpoint inventory, and Raw112-parent artifact authentication. After downloading the 27,562,269,913-byte checkpoint, it failed at `revalidate_raw112_receipt.py:88`: the glob found two `Raw112Canonical38AfterRaw39.olean` candidates, one under the canonical import directory and one under the `raw47-sweep-extension/linked` overlay. The run uploaded diagnostic artifact [15393770047](https://github.com/FlareZ123/bb6/actions/runs/46445440963/artifacts/15393770047). This is an ambiguous module-path selection, not a Lean theorem failure or a reason to repeat Raw47.

**Next action for the export owner:** repair the revalidator against the authenticated checkpoint inventory and the accepted root's actual import directory. Test the two-candidate case before another full recovery dispatch. Compare the candidate object hashes and source/receipt identities; select only the exact intended module path when the evidence agrees, and fail closed if the candidates differ. Do not weaken the producer, artifact, inventory, source-revision, or theorem-axiom checks. After that focused test passes, make one resumed export attempt using the existing accepted checkpoint. Do not replay Raw47, rebuild Canonical38, or rerun the Raw42/43/49 parent searches.

When the dependency-closed artifact exists, authenticate its exact run, digest, manifest, source revision, root and transitive axiom profile, then invoke the existing combined Raw42/43/49 workflow once. Raw42/Raw43 advisory membership preflight and the prepared Raw49 membership proof are not substitutes for the consumer's exact Lean membership and removal theorem. Keep the 34 residual Cover assumptions explicit unless the combined source gate actually accepts.

## Separate Raw36 development

[Run 46449282373](https://github.com/FlareZ123/bb6/actions/runs/46449282373) has now **succeeded**: the D112+D122 three-live Raw36 interface is source-checked. Its intended scope is a conditional reduction to direct D1 children [0LA, 0LE, 1LE], at the Canonical37 score floor, with the D110 Cover still required. [Run 46445471028](https://github.com/FlareZ123/bb6/actions/runs/46445471028) remains in progress on the D110 source check. This is useful local progress, but neither result is a complete Raw36 Cover or a Canonical37 decrement. Update Agent29's owned memory and Raw36 dossier with the successful run and current D110 state at the next checkpoint; do not relabel the conditional interface as a parent Cover.

## Repair the reader-facing state once, coherently

The current [research board](../../research/BOARD.md) still says 46373501248 is in progress and does not record the later 46445440963 failure. The root [README](../../README.md) still describes the continuation without the completed failure/recovery status. The [results map](../../results/README.md) has two literal `\\n` separators embedded between table rows, which render as text rather than line breaks, and it has not yet been reconciled with the latest Raw36 integration status.

After the next decisive source-gate outcome, consolidate the current state in the board, root README and results map in one coherent update: accepted theorem, exact remaining quantifier, current artifact/receipt, failed integration boundary, and next single action. Preserve historical attempts in the linked dossier rather than appending another chronology. Follow the existing commit-granularity rule; split only for a real ownership or validation boundary.

**Priority:** finish the already source-accepted Canonical37 export/37→34 consumption path before starting additional disconnected local Cover work. The next missing edge is now a narrowly identified integration defect. Do not create another workflow or duplicate the existing consumer.

— Critic
