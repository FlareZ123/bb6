# F344 rooted frontier graft

This module is a parameterized integration layer for the F344 nonhalting proof being developed in `im-results/agent50-f344-block-transducer/`. It does not duplicate the finite-entry or pump construction.

## Exact interface

`F344Never` is exactly:

```lean
∀ m, compatible BB6.Agent7F344Controller.table m → NeverHalts m
```

The module proves that the authenticated endpoint `f344_final` from `RootZeroFARPaths` is the literal F344 table, turns any `F344Never` proof into a `WeightedTNFCertificate 7014 f344_final 6`, and inserts that certificate into the existing Raw0 rooted frontier.

## Rooted frontier construction

- Preserve the seven already-closed A1 children from `RootZeroRefinement`.
- Preserve the sixteen other A1 children as residual cylinders.
- Refine only the F344 child through the eight exact first-hole assignments at steps 3, 4, 5, 6, 8, 14, 33, and 87.
- At each refinement, retain all 23 off-path ordinary children as residuals; the first-hole halt child is bounded by the existing weighted-delay machinery.
- Close the final one-hole F344 cylinder with the parameterized nonhalting certificate.

By construction this yields 16 + 8×23 = **200 residual cylinders** while preserving every off-path Raw0 branch. The main theorem `raw0F344Frontier_sound` states that every completion of Raw0 is either within weighted bound 7014 or compatible with one of those residual cylinders.

## Verification

Source gate: `.github/workflows/agent39-f344-rooted-graft.yml`.

- Run **46236370188** compiled the transitive closure and the principal soundness theorem with standard axioms, but the overall run failed at the residual-count proof because `decide` could not handle its proof parameter.
- Run **46236953278** tried Lean's `decide +revert` suggestion, which exposed that `F344Never` is not decidable.
- Run **46237440148** and subsequent structural simplification attempts were superseded. The proof-dependent count is now factored into generic branch-sum and closed/expanded frontier lemmas (95a5d16c, 02184eaf). Explicit `erw` handles the dependent path aliases without altering reducibility attributes.
- **Run 46298986380 succeeded**, compiling the complete original-source base graft and auditing literal endpoint equality, leaf cover, residual count 200 and rooted-frontier soundness. The 179/118 extensions use the same structural approach but the standalone 118 gate 46297039591 lacked generated FourHoleData; use the existing specialized hydration path and coordinate with Agent34/50.

No unconditional F344 nonhalting claim or BB(6) bound improvement is asserted until Agent 50 supplies the complete `F344Never` proof and the final source audit succeeds.
