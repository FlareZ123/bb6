# Kernel-checked quadratic factor complexity for strict q0 paths

**Status:** Lean 4.36.0-rc2 checked in CI. The `q0_complexity` job of [workflow run 46185045013](https://github.com/FlareZ123/bb6/actions/runs/46185045013) passed. The proof is in [`Q0FactorComplexity.lean`](Q0FactorComplexity.lean), importing the shared [`Q0CommonBlock.lean`](../agent1-429-q0-23-7/Q0CommonBlock.lean) development.

This is a formal, conservative power-of-four version of the stronger paper-level asymptotic estimate in [Agent 18's `PrefixReturnQuadratic.md`](../agent18-429-odd-macro/PrefixReturnQuadratic.md). It is a formal-verification advance, not a new optimal constant and not a source-root nonreachability result.

## Formal statement

Let `(p_i,y_i,d_i)` be an infinite strict-interior q0 path in the `BB429Q0Macro.InfiniteStrictPath` abstraction:

- `p_{i+1}=p_i+cost(d_i)`, with each cost between 3 and 6;
- `16*y_{i+1}=y_i+value(d_i)*p_i+offset(d_i)`;
- every state remains in the strict cone `0<y_i` and `3*y_i<p_i`.

For every integer `k≥3` satisfying `4*p₀<16^k`, the map from the first

`M = 2*4^(2*k-3) = (4^k)^2/32`

starting positions to their length-`4^k` factors is injective. Equivalently, those first `M` factors are pairwise distinct.

The formal theorem `initial_factor_injective_eventually` removes the rank-window hypothesis with an explicit threshold: it proves the injectivity statement for every `k≥k₀`, where

`k₀ = 4*p₀+3`.

The companion theorem `longer_factor_injective` proves that, for any `n≥4^k`, the same `M` starting positions also have pairwise distinct length-`n` factors. Equality of longer factors would imply equality of their length-`4^k` prefixes.

## Consequence for factor complexity

Write `P(n)` for the number of distinct length-`n` factors of the infinite digit word. Given sufficiently large `n`, choose `k` with `4^k≤n<4^(k+1)`. The formal injectivity result gives

`P(n) ≥ 2*4^(2*k-3) = (4^k)^2/32 > n^2/512`.

Thus `512*P(n)>n^2` for all sufficiently large `n`, and in particular `liminf P(n)/n^2 ≥ 1/512`. This all-length statement is the elementary prefix-extension corollary of the two formal injectivity theorems; the current Lean file formalizes the injectivity maps rather than a finite-cardinality definition of `P`.

## Proof architecture

Assume two length-`N` factors, `N=4^k`, repeat at positions `i<j<M`. Shift the strict-interior path to those two starting positions. The rank increment bound gives

`0 < L = p_j-p_i ≤ 6(j-i) ≤ 6(M-1) < 3*16^(k-1)`.

Consequently the four-adic block-capacity term at depth `h=k-1` is exactly `B=4^(k-1)`. The common-block theorem then forces

`N < max(k+(k-1)+B, 2*k+3*B)`.

Both alternatives are strictly below `N=4^k` for `k≥3`, using `2*k<4^(k-1)`. The rank-window hypothesis `4*p₀<16^k` also gives the required terminal-rank bound. This contradiction establishes injectivity.

The CI log prints the axiom profiles for `no_early_repeat`, `initial_factor_injective`, `longer_factor_injective`, and `initial_factor_injective_eventually`. They use only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or `native_decide` is present.

## What this does not establish

- It does not rule out high-complexity aperiodic strict-interior paths.
- It does not prove that the authentic blank-root source path is infinite or finite.
- It does not close the branch-29 signed-tree family, determine whether machine #429 halts, or determine BB(6).

The exact paper-level `2/225` asymptotic estimate is stronger than this conservative `1/512` all-length corollary. Formalizing the sharper power-selection/optimization step is a natural next target. For BB(6), the decisive remaining gap is still a source-specific argument that excludes or resolves the possible high-complexity paths.
