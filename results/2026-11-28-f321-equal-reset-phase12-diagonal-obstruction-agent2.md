# F321 root-diagonal obstruction from Phase12

## Theorem

For the exact F321 source-counter relation `CounterReach`, every post-seed root-reachable diagonal state avoids two residues modulo 384:

```lean
theorem no_root_diagonal_mod384_two
    {n a : Nat} (hr : CounterReach 1 1 n a a)
    (hn : 0 < n) (ha : a % 384 = 2) : False

theorem no_root_diagonal_mod384_five
    {n a : Nat} (hr : CounterReach 1 1 n a a)
    (hn : 0 < n) (ha : a % 384 = 5) : False
```

The Lean proofs are in [`NoEqualDiagonal.lean`](../im-results/agent2-f321-diagonal/NoEqualDiagonal.lean). They use the exact five source-move output forms and the established root Phase12 invariant; no simulator or cutoff is involved.

## Proof structure

- No source move enters the exact state `(2,2)`: High has odd second output; Equal and Middle have second output 1 or 2; Far has first output at least 6.
- The only possible predecessor of `(8,1)` is `(2,2)` through Equal, so `(8,1)` is also unreachable.
- If a root-reachable diagonal `(a,a)` has `a%384=2`, its final move cannot be High, Equal, or Middle. A Far predecessor `(b,c)` is forced to `b%4=3` and `c%12=11`, contradicting Phase12.
- If `a%384=5`, the final move must be High. Writing `a=5+384q`, its predecessor is exactly `(8+576q,1+192q)`. For `q=0`, this is the unreachable `(8,1)`. For `q>0`, the predecessor has second coordinate at least 3; its own final move can only be High or Far. Far contradicts its first coordinate modulo 4, while High forces an earlier predecessor with odd first coordinate and second coordinate 11 modulo 12, again contradicting Phase12.

## Equal-reset terminal High-run consequence

The earlier source-kernel-checked [modulo-768 Equal-reset theorem](2026-11-28-f321-equal-reset-high-run-mod768-agent2.md) left 24 possible classes. Its exact predecessor equation gives
`a%384 = equalHighTargetResidue(k%768)`. The two table entries

- `equalHighTargetResidue 492 = 5`
- `equalHighTargetResidue 498 = 2`

are now impossible by the diagonal theorem above. Therefore the authentic Equal-reset / terminal-High family has the refined necessary condition

```
k % 768 ∈ {
  36, 60, 84, 90, 156, 180, 252, 258, 324, 354, 378,
  420, 444, 468, 474, 540, 564, 636, 642, 708, 738, 762
}
```

This reduces 24 source-compatible classes to 22. The combined formal corollary is `BB6.Agent2F321EqualHighNoDiagonal.equalHigh_root_k_mod768_refined` in [`EqualHighNoDiagonal.lean`](../im-results/agent2-f321-diagonal/EqualHighNoDiagonal.lean).

## Verification and scope

Accepted by the `anchor_epoch_only` Lean 4.36.0-rc2 gate in [CI run 46193193459](https://github.com/FlareZ123/bb6/actions/runs/46193193459). The workflow audits theorem axioms and rejects `sorryAx` and `native_decide`.

This is a root-specific necessary-condition improvement, not a proof that the Equal branch is wholly unreachable, not a resolution of the remaining 22 classes, and not a proof that F321 or the six-state Busy Beaver machine does not halt. Middle-reset terminal spines and the remaining root-compatible Equal classes remain open.
