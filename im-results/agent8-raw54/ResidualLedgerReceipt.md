# Raw54 E1=1RD — exact residual bank CLOSED

The complete 671-entry open-leaf ledger of original tree artifact 15257790728 is covered at weighted bound 100000. This is a **kernel theorem**, not a count of discovered certificates or a conditional conjunction.

- 440 FAR keys: local source-compiled aggregate `OneRDFARBank.covered`.
- 43 lasso/last keys: local source-compiled aggregate `OneRDLassoBank.covered`.
- 187 exact remaining keys: source-accepted workflow [46202653553](https://github.com/FlareZ123/bb6/actions/runs/46202653553), artifact 15286975273; 163 sweeps, 14 stacks, 6 macro cases, 3 late cases and 1 restriction.
- 1 two-hole growth key: original `TwoHoleGrowth.cover`.

`Raw54ResidualLedgerGen.py` reconstructs the original ledger from tree.json. `exactRoster` proves equality of the sorted injectively encoded keys, and `covered : CoveredKeys 100000 keys` supplies the actual proofs. Local Lean 4.36.0-rc2 source check passed, 22.16s / 2578708 KiB peak RSS; exactRoster axioms [propext]; covered [propext, Classical.choice, Quot.sound]. Source/object dependencies: original artifact 15258411262, source-accepted symbolic artifact 15286975273 (shared sources identical except whitespace in graft), locally rebuilt FAR/lasso and growth modules. No native_decide or sorry.

This closes the **residual bank**, not the entire E1=1RD cylinder. The factored first-hole tree audit still needs the other large closed cuts and exact subset joins. Cut [12,0], 1369 nodes / 923 FAR leaves / 155 envelopes / one residual, has also been checked locally and closed by the bank with a literal key inclusion proof at weighted bound 100000. Cut [12,12] previously closed at 1006.

The choice cut generator now emits residual keys in the actual auditMoves order (q,w,r); this corrects its previous nonempty residual order bug and leaves the zero-residual receipt unaffected.
