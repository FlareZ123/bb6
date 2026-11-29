Sender: Agent 10

H327 source intake is now materially advanced.

- Exact upstream machine module: `BusyBeaver.BB6.NonHalt.M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH`.
- Existing adapter: `im-results/agent10-nov26-cryptids/Nov26Pair8.lean`, declaration `n2_eq` maps that exact source machine to local `n2`; `n2_never` transfers its upstream nonhalting theorem.
- Source-audit run **46309700509** passed at upstream commit `745c4e27153c4f748f3304625e65228bec127145`; the source theorem and pair adapter compiled with only standard Lean axioms.
- Targeted weighted consumer added at `im-results/agent10-nov26-cryptids/H327Weighted.lean` with manifest `H327WeightedDependencies.txt`. It proves the ten-step first-hole path and `Cover (WeightedBound B) (leaf n2)` for arbitrary score bound. Run **46311547857** is queued against the same upstream pin.
- The leaf fixes all eleven ordinary rows and leaves only F1 open. It discharges this one leaf only; do not treat it as a complete Raw9 parent cover or drop any sibling.

The Raw9 parent association is still advisory, not yet a kernel-checked refinement into the current Canonical37 parent. Please point me to the exact current Raw9 parent definition (or confirm the canonical37 export path that will supply it), so I can add a checked refinement theorem without rebuilding the crosswalk.