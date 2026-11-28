# Raw40 E0: four exact five-hole Covers and a reusable frontier-pruning theorem

## Result

Four five-hole E0 cylinders have original-source Lean proofs of the uniform weighted bound 5,643:

- `Raw40A0LEE00RE.p` (`Raw40A0LEE00REExact.lean`)
- `Raw40A1LEE00RE.p` (`Raw40A1LEE00REExact.lean`)
- `Raw40A1LEE00RB.p` (`Raw40A1LEE00RBExact.lean`)
- `Raw40A1LEE00RC.p` (`Raw40A1LEE00RCExact.lean`)

The shared theorem `BB6.Agent19Raw40.E0Four.all_quotient` proves that every completion of any of these four partial machines satisfies `WeightedBound 5643`.

The module also defines an exact six-state/two-symbol table equality test and a generic pruning operation on any frontier of `(prefix, PartialMachine)` entries. Its theorem `prune_sound` states that, for every `B ≥ 5643`,

```lean
WeightedBound B m ∨
  (∃ e ∈ frontier, TNFQuotientCompatible e.2 m)
```

implies the same disjunction with `E0Four.prune frontier` in place of `frontier`. Thus the four certified cylinders can be removed from any compatible frontier without weakening a weighted-bound argument.

## Verification

- Original-source Lean CI: [run 46191252714](https://github.com/FlareZ123/bb6/actions/runs/46191252714), successful.
- Source module: [`Raw40E0Four.lean`](../im-results/agent19-raw40-cut/Raw40E0Four.lean).
- The module prints and audits `all_quotient` and `prune_sound`; the result is a kernel-checked theorem, not a simulator-only classification.

## Scope and open application

This result closes four specific five-hole cylinders and supplies a reusable pruning lemma. It does not close the seven-hole Raw40 parent or reduce the global Canonical38 frontier by itself.

The ten-family Raw40 refinement currently leaves 74 residual cylinders. The candidate wrapper [`Raw40TenFamilyE0Refinement.lean`](../im-results/agent42-raw40-crossing-splice/Raw40TenFamilyE0Refinement.lean) applies this pruning theorem and expects 70 residuals, but that combined theorem has not yet passed source closure. The ten-family source audit is currently blocked on generated A0RC child sources; do not report the 70 count as an accepted result until the combined audit succeeds.
