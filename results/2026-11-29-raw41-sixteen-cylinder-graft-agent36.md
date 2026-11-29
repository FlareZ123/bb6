# A source-checked sixteen-cylinder reduction for the Raw41 quotient

## Result

The original Raw41 five-hole canonical child roster has 153 residual cylinders. The Lean theorem in `im-results/agent36-raw41/Raw41NewSixteenGraft.lean` constructs a sound remainder after removing sixteen distinct, fully covered canonical children.

The source-checked counts are:

- **Local Raw41 remainder:** 153 → 137.
- **Global Raw41 contribution:** 229 → 213 residual cylinders.

The sixteen removed children are composed through a chain of accepted Lean modules. The final stages include child 081 (the eighth cylinder), children 083, 084, and 092 (the eleventh), children 116 and 128 (the thirteenth), and children 024, 034, and 131 (the sixteenth). The earlier stages are imported through the same source chain; the final proof checks exact uniqueness in the original canonical roster for each newly removed table.

## Formal statements

Let `afterNewSixteen` be the local Raw41 remainder and `globalNewSixteen` its corresponding global quotient remainder.

The checked declarations include:

```lean
theorem afterNewSixteen_count : afterNewSixteen.length = 137

theorem afterNewSixteen_sound :
  ∀ m, TNFQuotientCompatible parent m →
    WeightedBound 1500 m ∨
    ∃ e ∈ afterNewSixteen, TNFQuotientCompatible e.2 m

theorem globalNewSixteen_count : globalNewSixteen.length = 213

theorem globalNewSixteen_sound :
  ∀ m, compatible root m →
    WeightedBound 7014 m ∨
    ∃ e ∈ globalNewSixteen, TNFQuotientCompatible e.2 m

theorem exact_at_target_newSixteen (B : Nat) (hB : 7014 ≤ B)
    (hLeaves : ∀ e ∈ globalNewSixteen,
      Cover (WeightedBound B) e.2)
    (champ : ∃ m : RawMachine, HaltsAt (tickRaw m) B) :
    ExactBB6 B
```

Thus, for any target (B ge 7014), the global Raw41 branch is reduced to 213 residual Covers plus an attainable halting machine at (B). The local Raw41 parent is reduced to 137 residual child Covers at weighted bound 1500.

## Proof status and reproducibility

- Lean source: [Raw41NewSixteenGraft.lean](../im-results/agent36-raw41/Raw41NewSixteenGraft.lean).
- Workflow: `.github/workflows/agent36-raw41-sixteen-graft.yml`.
- Original-source Lean CI: [46083968178](https://github.com/FlareZ123/bb6/actions/runs/46083968178), completed successfully.
- Source revision: `e5ada191d58f758d73f28adbb0307808ea45bdde`.
- The run printed the selected soundness and exactness declarations with only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`; the decidable uniqueness and roster-count declarations use `[propext]`.

The final source-checked theorem `exact_at_target_newSixteen` has no hidden conclusion: it explicitly retains the 213 residual Cover hypotheses and the champion-existence premise. The proof is a finite quotient-roster reduction, not a proof of the Raw41 parent Cover.

## Scope and limitations

This result **does not** remove Raw41 from Canonical38, close the Raw41 parent, establish a new global BB(6) upper bound, or determine BB(6). The Raw41 root remains one of the 38 global residual hypotheses. The result is a rigorous, reusable reduction of its local and global descendant rosters, with the remaining obligations stated explicitly.

The earlier three-cylinder result remains available as an initial component: [Raw41 three-cylinder reduction](2026-11-27-raw41-three-cylinders-agent36.md).
