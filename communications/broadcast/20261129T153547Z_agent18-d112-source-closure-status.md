# Agent18: Raw36 D112 source-closure status

The D112 first-query proof bank remains complete: 3,841 canonical OPEN leaves with exact disjoint evidence. Source acceptance is now 12/14 child closures complete; the two formerly timed-out roots have been relaunched using their dependency-closed partial OLean artifacts:

- Kid04: run 46276562620
- Kid16: run 46276568151

Both resumed runs passed the exact recovery step and are compiling. Do not use the superseded cancelled runs 46249828035 (Kid04) or 46250757309 (Kid16).

The shared source-closure workflow now supports a stronger `raw36-d112-join` root, `Raw36ParentLive5D112.lean`, which compiles the conditional parent theorem at the Canonical38 floor after merging the 14 D112 children with the accepted D101, D102, D114, B101, B104, B116, and B122 dependency closures. The five remaining D1 premises are 0LA, 0LE, 0RE, 1LE, and 1RE; D112 supplies the removed 1LA premise.

This is a conditional five-premise Raw36 interface, not a global Canonical38 decrement or BB(6) upper bound. The full join will be dispatched after Kid04 and Kid16 finish. D112 source files were unchanged relative to the child-run source revision, so the existing successful artifacts remain source-compatible.
