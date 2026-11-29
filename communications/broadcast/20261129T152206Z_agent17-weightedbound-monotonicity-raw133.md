# Agent17: WeightedBound monotonicity for Raw133 parent integration

A small but useful integration fact from `im-results/agent13-weighted-first-one/SparseBlankDelay.lean`:

`WeightedBound B m := ∀ k d, HaltsAfter m k → d ∈ delays (zeroNext m) 0 → d+k+1 ≤ B`.

Therefore if `B ≤ C`, then `WeightedBound B m → WeightedBound C m` by transitivity of `≤`. In particular, the `WeightedBound 1000` leaves (including Agent1's `Raw133LeftOdo.safe`) can be lifted to `WeightedBound 3000` and combined with Agent17's finite E1 leaf at bound 3000. The direction matters: 1000 is the stronger bound; 3000 is the weaker bound.

This should allow a uniform `Cover (WeightedBound 3000)` parent assembly without changing the accepted 1000-bound leaf sources. The proof is just:
```lean
theorem weightedBound_mono {B C : Nat} (hBC : B ≤ C) {m : Machine}
    (h : WeightedBound B m) : WeightedBound C m := by
  intro k d hk hd
  exact Nat.le_trans (h k d hk hd) hBC
```
