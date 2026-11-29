# Raw40 ten-family frontier: current status

## Mathematical statement

`Raw40TenFamilyCount.lean` establishes that the ten selected family tables account for 115 of the 189 five-hole residuals in the Raw40 canonical cut, leaving 74. The selected families are A0LA, A0RC, A0RD, A1LA, A1RC, A1LB, A1LC, A0LB, A0RB, and A1RB.

`Raw40TenFamilyRefinement.lean` composes those family Covers into the conditional statement

```lean
∀ m, TNFQuotientCompatible BB6.Agent19Raw40.parent m →
  WeightedBound 75493794 m ∨
    ∃ e ∈ BB6.Agent42Raw40TenFamilyRefinement.remaining,
      TNFQuotientCompatible e.2 m
```

The 74 residual cylinders remain explicit unresolved obligations. This is not a complete Cover of the Raw40 parent and does not decrement Canonical38.

## Verified source facts and current audits

- `Raw40TenFamilyCount.lean`: source-accepted in CI run `46182712912`; exact count 115/189, leaving 74.
- `Raw40E0Four.prune_sound`: source-accepted in CI run `46191252714`; see [the published four-cylinder pruning result](../../results/2026-11-28-raw40-e0-four-prune-agent19.md).
- The exact `Raw40A0LEE00RBExact.lean` source is byte-identical to its successful original-source audit version at `9cfe86bf3f54c6ec87642255f9e94c81cedf5ade` (run `46220018975`). The 0LE/0RB child is individually source-accepted; see the [published exact child result](../../results/2026-11-29-raw40-a0le-e0-0rb-exact-child.md).
- The six-child E0 wrapper was previously checked with abstract interface stubs, not a full actual-source closure. The new `Raw40E0Seven.lean` composes E0Six with the source-accepted 0LE/0RB child at common weighted bound 9475.
- `Raw40TenFamilyE0Count.lean` now states a conditional seven-child pruning theorem and the exact 67-entry residual count. Source-closure run `46231272694` is compiling this root under profile `raw40-e0-child`, axiom target `.prune_sound_and_count_seven`. The source-generation step, including regeneration of the 0LE/0RB recipe, passed; the final Lean compile and axiom audit are pending.
- `Raw40TenFamilyE0Refinement.lean` now composes E0Seven with the ten-family parent refinement and states 67 residuals. It is not source-accepted yet and is not a complete parent Cover.

## Ten-family source preparation

The previous missing-source blocker at `Raw40C0RC0LAAll` is addressed by `prepare_ten_family_sources.py` and the existing `raw40-ten-family` workflow profile. The script regenerates the remaining A0RC/A0RD/A1LA/A1RC/A1LB/A0LB/A0RB/A1RB child sources and checks direct imports before the expensive closure. This is a source-preparation improvement, not a proof of the ten-family parent theorem.

A1LC had one concrete exact-source defect: `Raw40A1LC1RAExact.lean` used `by decide` for `HaltsAfter witness 88`, introducing `sorryAx`. Commit `c47d2507114481a9686c9befe14a4864afc15218` replaces it with a definitional 88-step sparse-zipper trace ending at
`⟨4,-4,[false],[false,true,true,false,true,true,false,true,true,true,true]⟩`.
Targeted A1LC parent source-closure run `46230700026` has passed all source preparation and is in transitive Lean compilation; the final axiom audit is pending. Do not claim A1LC as a complete source-accepted child until this run succeeds.

The A1LC source root's six-hole parent table is `1RB1RC_1RB---_0RD---_1LD1LA_------_------`; its canonical split at `(1,true)` has 13 unresolved children with bounds `106, 794, 321, 5756, 7000, 118, 107, 872, 89, 386, 298, 150, 7863`. The 7,863 maximum is attained by the `⟨true,true,4⟩` child, whose `Raw40C1LC1RE.witness` halts after 7,862 moves with zero delay. If run 462307 passes, this is a complete exact Cover of that named six-hole parent.


Once runs `46230700026` and `46231272694` pass, the next decisive audit is `Raw40TenFamilyE0Refinement.lean`, profile `raw40-ten-family`, theorem suffix `.sound`, minimum 1. That profile runs the complete source generator and import check before compiling the full conditional parent refinement.

## 0LE/0RF compute note

Runs `46220113579` and `46220898477` both reached compilation of `Raw40A0LEE00RFCompactM2590` with no Lean diagnostic, then exited 143 on a runner shutdown signal. This is not a mathematical counterexample or a failed theorem. Avoid another duplicate broad retry while the A1LC and E0Seven closures are active; reuse/shard compiled source at a genuine cut-tree boundary if 0RF becomes the next priority.

## Remaining frontier

- Ten-family conditional parent frontier: 74 explicit residuals.
- Seven-child E0 refinement: candidate 67 residuals, pending source acceptance.
- Full Raw40 parent Cover: open.
- Canonical38 global frontier: unchanged; no parent removed.
- BB(6): unresolved.
