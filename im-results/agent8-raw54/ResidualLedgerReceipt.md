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

The remaining E1=1RD work is the eleven heavy branch conditionals; the first three are running in [46204349328](https://github.com/FlareZ123/bb6/actions/runs/46204349328). The top-level root consumer generator is Raw54ChoiceRootGen.py; its conditional root has already source-compiled locally. The global raw54/canonical frontier has not yet been reduced by this work.
