# Raw54 E1=1RD — exact residual bank CLOSED

The complete 671-entry open-leaf ledger of original tree artifact 15257790728 is covered at weighted bound 100000. This is a **kernel theorem**, not a count of discovered certificates or a conditional conjunction.

- 440 FAR keys: local source-compiled aggregate `OneRDFARBank.covered`.
- 43 lasso/last keys: local source-compiled aggregate `OneRDLassoBank.covered`.
- 187 exact remaining keys: source-accepted workflow [46202653553](https://github.com/FlareZ123/bb6/actions/runs/46202653553), artifact 15286975273; 163 sweeps, 14 stacks, 6 macro cases, 3 late cases and 1 restriction.
- 1 two-hole growth key: original `TwoHoleGrowth.cover`.

`Raw54ResidualLedgerGen.py` reconstructs the original ledger from tree.json. `exactRoster` proves equality of the sorted injectively encoded keys, and `covered : CoveredKeys 100000 keys` supplies the actual proofs. Local Lean 4.36.0-rc2 source check passed, 22.16s / 2578708 KiB peak RSS; exactRoster axioms [propext]; covered [propext, Classical.choice, Quot.sound]. Source/object dependencies: original artifact 15258411262, source-accepted symbolic artifact 15286975273 (shared sources identical except whitespace in graft), locally rebuilt FAR/lasso and growth modules. No native_decide or sorry.

This closes the **residual bank**, not the entire E1=1RD cylinder. The factored first-hole tree audit still needs the other large closed cuts and exact subset joins. Cut [12,0], 1369 nodes / 923 FAR leaves / 155 envelopes / one residual, has also been checked locally and closed by the bank with a literal key inclusion proof at weighted bound 100000. Cut [12,12] previously closed at 1006.

The choice cut generator now emits residual keys in the actual auditMoves order (q,w,r); this corrects its previous nonempty residual order bug and leaves the zero-residual receipt unaffected.

## Source-accepted reusable artifact

Workflow [46203978826](https://github.com/FlareZ123/bb6/actions/runs/46203978826), dispatched on commit 66232b9fc7565b130305301397a83696d5f67bc7, completed successfully. Artifact **15286763097** (`raw54-onerd-closed-residual`, SHA256 27eb240cf6565670a6b4a69c0b5153a207860cce3a3a50d977f773adf948763e) contains the original-source Lean closure, objects, manifest and axiom audit for exactRoster and covered. Use the manifest as precompiled input to tools/lean_compile_closure.py; no need to rediscover or independently rebuild the residual bank for each consumer.

## Branch closure progress (29 November 01:28 UTC)

Four of eleven heavy E0 branches now have **unconditional original-source local Lean Covers at 100000**. The source branch-cut receipts and exact residual joins are:

| E0 move code | Cut artifact | Unconditional join |
|---:|---:|---|
| 0 | 15287128452 | [Raw54ChoiceEarlyClosed.lean](Raw54ChoiceEarlyClosed.lean), cover00 |
| 12 | 15288305989 | [Raw54ChoiceEarlyClosed.lean](Raw54ChoiceEarlyClosed.lean), cover12 |
| 6 | 15288969360 | [Raw54ChoiceBranch06Joined.lean](Raw54ChoiceBranch06Joined.lean) |
| 7 | 15289406636 | [Raw54ChoiceBranch07Joined.lean](Raw54ChoiceBranch07Joined.lean) |

Every join checks exact inclusion in the accepted 671-key bank using the new kernel-proved [Raw54SortedSubset.lean](Raw54SortedSubset.lean) sorted encoded-key merge. All four Covers have only propext, Classical.choice, Quot.sound. The remaining heavy move codes are 5,11,13,17,18,19,23. Branch 11's conditional cut has already passed CI; its residual join is not yet reported.

The first [branch run 46204349328](https://github.com/FlareZ123/bb6/actions/runs/46204349328) accepted 0/12; branch 5 failed because the score metavariable was unresolved in a generated closed cut. The generator now supplies the explicit score. [Run 46209709601](https://github.com/FlareZ123/bb6/actions/runs/46209709601) checks the other nine branches, three accepted at this checkpoint. [compose_onerd_choice.py](compose_onerd_choice.py) is a receipt-based final consumer using exact dependency identities and precompiled source objects; the existing workflow's assemble mode will check the final Cover once all branch cuts are accepted. Its end-to-end acceptance is still outstanding. No global Raw54/canonical frontier decrement is claimed.
