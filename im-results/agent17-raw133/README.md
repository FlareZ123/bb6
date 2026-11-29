# Raw133 finite E1 last-hole leaf

<badge color="success">source CI accepted</badge>

This is a finite leaf of the six-hole parent

```
1RB---1RC---0RD---1LE0RF0RD---------
```

The fixed rows are A0=1RB, B0=1RC, C0=0RD, D0=1LE, D1=0RF, E0=0RD. The path refines the following rows:

| First undefined read | Assigned transition | Step |
|---|---|---:|
| F0 | 1LF | 6 |
| F1 | 1RA | 9 |
| A1 | 0LB | 10 |
| B1 | 0LA | 11 |
| C1 | 1RD | 263 |
| E1 | last-hole query | 1333 |

The final partial table has only E1 undefined. `Raw133FiniteLastHole.lean` proves the exact path queries and the last-hole check with `zipQueryOK`/`zipCheck` at weighted bound 3000. Its no-assigned-halt invariant is derived from the ordinary-refinement preservation lemma, starting from the empty partial table. The resulting `WeightedTNFCertificate 3000` yields `Cover (WeightedBound 3000) finiteTable`.

This is **not** the complete six-hole parent Cover: the other sibling branches and the 4,569 candidate closures still require source-bound acceptance and integration.

For parent integration, `WeightedBound B m` is the predicate `∀ k d, HaltsAfter m k → d ∈ delays (zeroNext m) 0 → d+k+1 ≤ B` (see `SparseBlankDelay.lean`). Thus if `B ≤ C`, `WeightedBound B m` implies `WeightedBound C m`. The finite leaf's bound 3000 is necessary for its step-1333 last-hole query; sibling certificates at bound 1000 can be lifted to bound 3000, so 3000 is a natural common parent bound.

## Source CI history

The module is dispatched through the existing `.github/workflows/agent38-m62-kernel.yml` target `raw133-finite-last-hole`.

- Earlier runs exposed and fixed: a non-exhaustive Nat-projection match, unavailable `fin_cases`, the no-assigned-halt proof construction, and parenthesis arity.
- In run [46277373123](https://github.com/FlareZ123/bb6/actions/runs/46277373123), the 1333-step `path_queries` and `last_leaf_check` compiled; the only remaining failure was a parser error at the parent refinement chain.
- The final parenthesis correction is commit `ccd8fbaaab8ddb53d28403b0f0a1b7b37a99b052`.
- Source-check run [46277628725](https://github.com/FlareZ123/bb6/actions/runs/46277628725) **completed successfully** at 2026-11-29 15:21:40 UTC on source revision `73e07b94b7e20f3e1dd20125aa34b0f9718e6166`. The full `m62-proof` workflow, including its source/axiom gate, passed.

The source CI gate has passed, so this leaf is now reproducibly source-accepted. Keep it in `im-results/`: it is still only one leaf of the 0RF six-hole parent, not a complete parent theorem or a BB(6) bound improvement.
