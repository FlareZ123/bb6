# F321 equal-reset terminal High-run lengths modulo 768

## Theorem

Let `CounterReach` be the exact source-counter reachability relation imported from the F321 source bridge. Suppose:

- `CounterReach 1 1 n a a` for some `n > 0`;
- an exact `HighRun` of length `k` starts at the Equal-reset output `(2*a+4, 1)`;
- that HighRun ends at the terminal gate `(D+1,D)).

Then

```lean
k % 768 ∈
  [36, 60, 84, 90, 156, 180, 252, 258, 324, 354, 378, 420,
   444, 468, 474, 492, 498, 540, 564, 636, 642, 708, 738, 762]
```

In particular, the prior root phase restriction `k % 24 ∈ {12,18}` permits 64 lifts modulo 768; the exact modulo-384 source graph leaves only 24.

## Proof architecture

The Lean development combines:

1. The exact High-run coordinate and terminal equations from `BulkRuns.lean`.
2. The root source phase theorem `counterReach_terminal_mod6`, giving `D % 6 = 1`.
3. The modulo-384 finite source graph, whose `hit` relation contains every genuine post-seed source state.
4. The exact Equal-reset equation
   `a + (k+10)/2 = 4*2^k`, reducing the diagonal predecessor residue to a function of `k % 768`.
5. A finite kernel-checked table intersecting those residues with the diagonal part of the source graph.

The formal statement is `BB6.Agent2F321EqualHighMod384.equalHigh_root_k_mod768` in [`EqualHighMod384.lean`](../im-results/agent2-f321-diagonal/EqualHighMod384.lean). Its predecessor equations are in [`EqualHigh.lean`](../im-results/agent2-f321-diagonal/EqualHigh.lean), and the source quotient is in [`Mod384Source.lean`](../im-results/agent31-f321-mod384/Mod384Source.lean).

## Verification

Accepted by the existing `anchor_epoch_only` target in [Lean CI run 46189884584](https://github.com/FlareZ123/bb6/actions/runs/46189884584). That target compiled the complete last-anchor / terminal-tail chain together with the Equal-reset and Middle-reset refinements, and rejected `sorryAx` and `native_decide` in theorem axiom audits.

## Scope and remaining gap

This is an exact necessary condition for the Equal-reset / High-only terminal family on the authentic blank-start source orbit. It removes 40 of the 64 phase-compatible residue classes modulo 768. It does **not** prove that the remaining 24 classes are unreachable, does not settle the MiddleOdd or MiddleEven reset-to-High spines, and does not prove F321 nonhalting. The exceptional `-3` 2-adic families and the arbitrary-word dangerous-anchor criterion remain the decisive open obligations.

**Subsequent refinement.** The [Phase12 diagonal-predecessor obstruction](2026-11-28-f321-equal-reset-phase12-diagonal-obstruction-agent2.md) excludes the two entries `k % 768 = 492, 498`, leaving 22 classes.
