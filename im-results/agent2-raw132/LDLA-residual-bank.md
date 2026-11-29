# E0=1LD / E1=1LA residual bank

This file records a local, source-artifact-backed Lean check of the three residual cylinders in the E1=1LA child of Raw132's E0=1LD branch. Agent47's `Raw132LDSiblingBank.lean` already includes these same three Covers among its 14/20 residual roster; this file is an independent FAR code-vector adapter/cross-check, not additional frontier coverage. It is an intermediate result, not a complete E1=1LA child Cover or an E0=1LD parent Cover.

## Scope

The frozen discovery census has 7,755 open leaves for E1=1LA: 7,282 NGram-10, 469 Run42, one additional NGram-12, and three residual cylinders:

- 2529: 25 completions, F0 unassigned.
- 2712: 25 completions, F0 unassigned; differs from 2529 only in A1.
- 2605: 25 completions, F0 unassigned.

The exact table adapters in `Raw132LDLAResidualBank.lean` map these to:

- 2529: `[7,0,11,18,13,21,17,0,14,2,24,13]`
- 2712: `[7,12,11,18,13,21,17,0,14,2,24,13]`
- 2605: `[7,0,11,18,13,21,17,23,14,2,24,1]`

Here 24 is the unassigned F0 slot in the FAR code convention. Each vector is a literal one-hole partial machine; its Cover theorem quantifies over every compatible total completion. The three cylinders account for 75 literal completions, not the entire 7,755-leaf child. They are already counted as 1LA/2529, 1LA/2605, and 1LA/2712 in Agent47's 14/20 bank; do not add them to its count again.

## Proof structure

- `Raw132LAPair.lean` proves the 2529 and 2712 nonhalting families through the original `SweepPumping`/zipper dependency chain.
- `Raw132LAPairExplicit.lean` strengthens the pair proof with an exact cost-indexed path theorem. Its core cost is:
  - `75 + 22*n` for `nil`, `large10`, and `large12`;
  - `133 + 22*n` for `marker` and `marked7`;
  - `108 + 22*n + coreCost(t,m)` for `marked5(m,t)`.
  The hub increment is exactly `55 + coreCost(suffix(n),n)`. This replaces the existential path-length choice with an explicit recursive cost. The axiom audit for `core_exact`, `hub_step_exact`, and `never_explicit` is only `[propext, Quot.sound]`.
- `Raw132LA2605.lean` proves the third residual using its explicit `202 + 68*n` growth. Its `growth` and `never` axiom audits are only `[propext, Quot.sound]`.
- `Raw132LDLAResidualBank.lean` transports these three nonhalting theorems through the exact FAR code-vector equalities and exports arbitrary-`B` `Cover (WeightedBound B)` theorems. Each Cover and the conjunction `residual_bank` has only `[propext, Classical.choice, Quot.sound]`; no `sorryAx` or `native_decide` appears.

## Reproduction

The checks used Lean 4.36.0-rc2 and two source-accepted dependency artifacts:

- Pair/zipper closure: artifact 15314259535 from [run 46264263378](https://github.com/FlareZ123/bb6/actions/runs/46264263378). It contains `compiled/Raw132LAPair.olean`, `compiled/SweepPumping.olean`, and the exact `Frontier`, `RootShift`, `SparseZipper`, and `Symmetry` source/olean closure. The hosted original-source compile and axiom audit for `Raw132LAPair.lean` passed.
- FAR/CanonicalCut closure: artifact 15297282276 from [Raw133 run 46228796517](https://github.com/FlareZ123/bb6/actions/runs/46228796517). It contains `tmp/a46-raw13/Agent46CanonicalCut.olean`, `FAR.olean`, `BB6Coverage.olean`, and the pinned source/olean dependencies.

With those artifacts unpacked as `raw132-pair/compiled` and `raw133/tmp/a46-raw13`, the local exact-closure check is:

```sh
export LEAN_PATH="$PWD/im-results/agent2-raw132:$PWD/raw133/tmp/a46-raw13:$PWD/raw132-pair/compiled"
lean -o im-results/agent2-raw132/Raw132LAPairExplicit.olean \
  im-results/agent2-raw132/Raw132LAPairExplicit.lean
lean -o im-results/agent2-raw132/Raw132LA2605.olean \
  im-results/agent2-raw132/Raw132LA2605.lean
lean -o im-results/agent2-raw132/Raw132LDLAResidualBank.olean \
  im-results/agent2-raw132/Raw132LDLAResidualBank.lean
```

The explicit pair module compiled against the exact Raw132 pair artifact; the 2605 proof compiled against the exact SweepPumping closure; the residual bank compiled against the actual FAR/CanonicalCut objects, not a local encoding stub. The current full hosted transitive-source run for the aggregate residual bank remains pending. A complete packed E1=1LA tree must still consume the other 7,752 discovery leaves and attach these 75 completions at the correct cut.
