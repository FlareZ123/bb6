# Raw36 D122 (D1=1RE): complete seven-hole parent Cover at 42,175

## Theorem

Let (P) be the seven-hole partial two-symbol machine

```text
1RB---_1RC---_0RD---_0LD1RE_------_------
```

in the repository's original blank-tape machine semantics. The source-accepted Lean theorem

```lean
BB6.Agent7Raw36D122.cover
```

establishes

```lean
Cover (WeightedBound 42175) P
```

unconditionally.

Thus every completion represented by this D122 cylinder is covered at weighted bound 42,175. This is a complete parent Cover for D122, not a conditional theorem about its unresolved leaves.

## Proof certificate and reproducibility

The proof is a source-closed compilation of the exact exhaustive D122 leaf partition. The authenticated scout census has 5,085,721 tree nodes and 4,868 OPEN literal leaves. The final residual bank contains 57 distinct exact tables, each registered with an original-source nonhalting theorem. The other branches are discharged by the accepted candidate and child-cover certificates.

The final acceptance sequence was:

1. Source preparation [run 46329561306](https://github.com/FlareZ123/bb6/actions/runs/46329561306), pinned to source revision `818a9c4913d075a62db116c810b8e826cc5af740).
2. All 13 nontrivial child-acceptance jobs passed in [run 46329852008](https://github.com/FlareZ123/bb6/actions/runs/46329852008).
3. The full parent join, exact-union check, source compilation and 57-theorem axiom audit passed in [run 46363982710](https://github.com/FlareZ123/bb6/actions/runs/46363982710).

The resulting original-source Lean 4.36.0-rc2 closure is artifact **15351962133**, named `raw36-recent-22-checked-all`, size 3,387,452,604 bytes, ZIP SHA-256:

```text
c13c0bb1d0e27e4adaac8f1457b3636e7e81353660a0bae4d8a079b645cf8dc2
```

The full research dossier, including the exact residual families and counter invariants, is [here](../im-results/agent29-raw36-d122-counter/README.md). The D122-to-Raw36 integration source is maintained separately in [the Raw36 working dossier](../im-results/agent29-raw36/README.md).

## Scope and remaining work

D122 is the Raw36 direct child D1=1RE. This theorem closes that one seven-hole subcylinder at a bound below the current Canonical37 threshold, but it does **not** close the enclosing eight-hole Raw36 parent. The other five direct D1 children remain separate obligations, and the current global frontier remains Canonical37 with 37 Cover hypotheses. No Canonical37-to-36 decrement or exact BB(6) value follows from this result alone.

The source-checked Raw36 interface consuming D122 is being compiled separately; it must pass its own source-closure and import-identity audit before it is counted as an accepted parent integration.
