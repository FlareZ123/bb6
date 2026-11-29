# Exact weighted maximum of the Raw40 A0LE/E0=0RB child

## Result

For the five-hole partial machine

```
1RB0LE_1RC---_0RD---_1LD1LA_0RB---_------
```

the exact weighted-TNF maximum is **7,152**.

The source theorem is `BB6.Agent19Raw40.Raw40A0LEE00RB.exact_weighted` in `im-results/agent19-raw40-cut/Raw40A0LEE00RBExact.lean`. It proves both directions:

```lean
(∀ m, compatible p m → WeightedBound 7152 m) ∧
  ∀ B < 7152, ∃ m, compatible p m ∧ ¬ WeightedBound B m
```

This is a complete Cover of the named five-hole child, not a Cover of the seven-hole Raw40 parent.

## Upper-bound certificate

The frozen child recipe enumerates 2,655 distinct open canonical leaves. Its exact partition is:
- 2,442 FAR assignments from the frozen bank;
- 207 compact proof assignments;
- four explicit proof assignments;
- two late first-hole queries.

The recipe checks the open-set, tree, FAR-assignment, bank, and final recipe SHA-256 values, and asserts that these assignments partition every leaf ID exactly once. The relevant frozen hashes are:
- open set: `9c50a31f3796b93ad6032d0340783b02d6b5ca7515dc372b07443bc8db91d296`;
- tree: `da71262b2c3814d8b9749165026f1ca112d488a2fc9357b2004c037680661b51`;
- bank: `bb66068437cd60faf2c7988cc14171a35a2cbc898885c531178544f11a089ec0`;
- FAR assignment: `565a2f6ceeec50e0e1e3500473b123dc3052d51313fc6a8bebc5925a97d24df3`;
- recipe: `44c5df99da646042c938a40fc0cf853bc4aebdec7e5c55f56e0171a7428385a8`.

The Lean proof imports the generated `Raw40A0LEE00RBAll` closure and audits the exact theorem's axioms. Its attaining machine is

```
1RB0LE_1RC0RC_0RD1LC_1LD1LA_0RB0LF_---1LC
```

The sparse-zipper trace establishes `HaltsAfter witness 7151`, with zero blank delay. Thus its weighted score is 7,152, matching the universal upper bound.

## Source acceptance

The original-source closure and axiom audit passed in [GitHub Actions run 46220018975](https://github.com/FlareZ123/bb6/actions/runs/46220018975), pinned to source commit `9cfe86bf3f54c6ec87642255f9e94c81cedf5ade`. The exact source file at that commit has blob SHA `b9f3956fd4d145d187b9f8b39c996e8f95e552da`, identical to the current source file.

The reproducible recipe is `im-results/agent19-raw40-cut/prepare_e00rb_recipe.py` (blob SHA `1b34f175cce3dbebf97abe1ae6ec43a742a9b81c`, identical at the accepted run head), which reconstructs the 2,655-leaf partition from frozen banks and hashes.

## Scope and remaining work

This closes one five-hole child of Raw40. It does not close the seven-hole Raw40 parent, establish BB(6), or remove Raw40 from Canonical38. The follow-on seven-child E0 pruning consumer and its 67-residual count are being source-audited separately in run 46231272694; they are not claimed here.
