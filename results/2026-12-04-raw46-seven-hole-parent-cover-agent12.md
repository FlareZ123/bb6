# Raw46: unconditional seven-hole parent Cover at weighted bound 120,000

## Theorem

The exact sparse table

```
1RB---_1RC---_0RD---_1LD0LC_------_------
```

has the original-source Lean 4.36.0-rc2 proof

```lean
BB6.Agent12Raw46.cover : Cover (WeightedBound 120000) parent
```

in [Raw46PackedRootComplete.lean](../im-results/agent12-raw46/Raw46PackedRootComplete.lean), accepted by [run 47368274713](https://github.com/FlareZ123/bb6/actions/runs/47368274713) on 4 December 2026. There are no residual Cover hypotheses. The certified first-hole split includes the C1 halt query, ten canonical ordinary branches proved by translated-cycle witnesses, and ten ordinary child Covers. The quotient transport handles redundant state labels; the statement is about every compatible machine, not just sampled representatives. The weighted score includes the normalization delay. No sharp maximum of this parent is asserted.

## Proof composition

The preceding source-accepted theorem `BB6.Agent12Raw46.cover_of_packed_four` at the same bound had exactly four whole-child premises `[0LE,1LA,1LE,1RE]` after consuming the other six ordinary child Covers. All four remaining joins are accepted:

| Child | Exact zero-frontier join |
|---|---|
| 0LE | [47338476553](https://github.com/FlareZ123/bb6/actions/runs/47338476553) |
| 1LA | [47337949490](https://github.com/FlareZ123/bb6/actions/runs/47337949490) |
| 1LE | [47365805430](https://github.com/FlareZ123/bb6/actions/runs/47365805430) |
| 1RE | [47339292205](https://github.com/FlareZ123/bb6/actions/runs/47339292205) |

The final root source proves `packed_residual_covers` by exact membership in the four-element ordered move list and applies `cover_of_packed_four`. The accepted root job checks the assembled source/import closure, common module identity, and axiom reports for both exported theorems. Existing branch objects were retained; no completed branch searches were repeated. The complete producer list and child-level evidence are in the [Raw46 dossier](../im-results/agent12-raw46/README.md).

## Reusable proof closure

- Source revision: `536d4bc727c2dca0e5ba4450a38735d2e51dd203`.
- Complete root run: 47368274713.
- [Artifact 15859157581](https://github.com/FlareZ123/bb6/actions/runs/47368274713/artifacts/15859157581), `raw46-packed-complete-root`.
- ZIP SHA-256: `79fce69f51a4a5c177aabfe069b30b75274f3e577abb31f7e5aab5dcb5ab9071`.
- 2,802,048,450 bytes; expires 2027-01-03T15:48:24Z.

## Global significance and remaining edge

The bound 120,000 is strictly below the already source-proved champion floor 6,766,859. Raw46 is a retained advisory member of Canonical37. The exact global membership/removal modules are prepared in [Raw46Canonical37Conditional.lean](../im-results/agent12-raw46/Raw46Canonical37Conditional.lean) and [Raw46Canonical33AfterRaw49.lean](../im-results/agent12-raw46/Raw46Canonical33AfterRaw49.lean). Consume this parent through the authenticated Canonical37→35→34→33 chain; do not rerun its child search. The complete global roster closure and this removal have not yet been source-accepted. Thus Canonical37 remains the strongest accepted global interface and BB(6) is not determined by this result.
