# Raw56 E1=0LE / E0=0RA: complete parent coverage

**Status:** original-source Lean accepted in [CI run 46203664861](https://github.com/FlareZ123/bb6/actions/runs/46203664861), artifact [15286019949](https://github.com/FlareZ123/bb6/actions/runs/46203664861/artifacts/15286019949). All 15 residual tables are closed.

Parent: `1RB---_1RC---_0RD---_1LD1LE_0RA0LE_------`. The theorem `BB6.Agent4Raw56LE0RA.cover` proves `Cover (WeightedBound 7014) p` with no residual hypothesis. The earlier exact 3881-to-15 cut was accepted in run [46111431165](https://github.com/FlareZ123/bb6/actions/runs/46111431165), artifact 15250695939 (ZIP SHA256 d10aec442cd605a585a600708020c9bd153d09278d331262a177fe84d7825da2).

## Proof

- [UniformCounter](Raw56LE0RAUniformCounter.lean): framed positive-time counter-return theorem for arbitrary finite digit languages, with unbounded carry via induction and an exact left erase sweep. Both outer tails are universally quantified.
- [AllCounters](Raw56LE0RAAllCounters.lean): fifteen literal partial tables, each with a concrete digit code and exact local transition macros checked by Lean. Nine new leaf proofs (R00,R01,R02,R08,R09,R10,R11,R13,R14); six earlier leaves are also covered uniformly. R indices are exact accepted roster order, not global leaf IDs.
- [Complete](Raw56LE0RAComplete.lean): checks equality of all twelve table rows against the accepted residual roster; applies compatible-completion nonhalting and the parent cut. No hypothesis remains.

Local Lean 4.36.0-rc2 (b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a) compiled the unchanged Counter dependency and all three modules against artifact 15250695939. Exported parent theorem axioms: propext, Classical.choice, Quot.sound; no sorryAx or native_decide. UniformCounter theorem axioms: propext, Quot.sound. The complete proof makes no inference from finite simulation.

Earlier standalone 8552 certificate and the 15-to-14 consumer remain in this directory as alternative proofs. They are superseded as the primary route by the complete framed-counter family.

## Integration

Use the existing agent1-raw56-le-0ra-partial workflow with target=complete. This closes one child of Raw56 E1=0LE; it does not by itself decrement the global canonical roster. The parent owner should consume the accepted closure in the latest E1=0LE proof.
