# ID 1468: the remaining A1RE/E1=0LE holdout

**Status: unresolved.** This is an investigation note, not a proof and not a publishable result. Do not add ID 1468 to a child Cover until an original-source Lean certificate or another rigorous argument has been accepted.

## Exact partial table

Discovery ID 1468 in `e1-1RE-0LE-discovery.json` is:

```
1RB1RE_1RC1RC_0RD0RA_1LD1LA_1RF0LE_1RB---
```

The sole missing instruction is F1. The late witness elsewhere in this child (ID 1460) gives a 6,052 candidate bound only for the classified part; it does not bound this leaf. The child remains unresolved and `prepare_e1_child.py` must continue to refuse it.

## Direct simulation observation

A direct deterministic simulator was run from blank tape in state A0, applying the eleven fixed transitions and stopping if F1 was queried. It reached (10^9) executed transitions without querying F1. The tape was represented exactly as a mutable binary array with a large blank margin; no tape-boundary condition was reached. This is empirical evidence only: it neither proves that F1 is unreachable nor supplies a bound on when it might first be reached.

The trajectory is structured rather than a short transient. At F0 visits, sampled left/right stack words show recurring run blocks: the left side repeatedly contains (1^4 0), while the right side repeatedly contains (0^3 1^2), with variable terminal runs and changing block counts. F0 positions fluctuate over an expanding interval. This suggests a two-stack/block-counter macro dynamics; it is not yet a derived recurrence.

A separate 100-million-step scan observed:
- no F0/F1 query;
- no occurrence of the dangerous immediate-E0 pattern at an A1 visit (the two cells to the right were never (01));
- whenever E0 was queried, its right neighbour was 0.

These observations are useful hypotheses for an invariant, not proofs.

## Why the current finite-context abstraction is inconclusive

The width-2 stack-context abstraction reaches the unknown F1 transition in a 16-state abstract path:

```
A0, B0, C0, D0, D0, D1, A1, E1, E1, E0, F0, B0, C1, A1, E0, F1
```

This path is spurious. The concrete blank-tape run agrees through F0, but after the following B0 the concrete machine reads C0, not C1: the abstract left/right stack summaries have combined contexts that do not occur together in the actual trajectory. Thus abstract reachability of F1 is not evidence that the concrete machine reaches F1.

Other attempted abstractions were also inconclusive:
- the neighbouring ID 1467 `kind d` DFA (its table differs only at B1) fails on ID 1468;
- fixed-width n-gram summaries of widths 1 through 12 reach spurious F1 states;
- products of the ID 1467 DFA with short n-gram summaries do not close;
- a lag/run summary search around the common seed `[5,4,1,2,3,4]` tried 1,260 symmetric refinements without finding a closed certificate (some candidates hit the state cap).

Do not repeat these same parameter searches without a new invariant or abstraction.

## Highest-value next direction

1. Derive the exact macro transition from one F0 visit to the next, including the effect on both tape stacks. The observed (1^4 0) and (0^3 1^2) blocks are candidate symbolic units, not yet proven invariants.
2. Preserve the *joint* relation between left and right contexts. The 16-step counterexample shows that independently summarizing each side loses a correlation essential to excluding F1.
3. Determine whether the macro system is an unbounded nonhalting counter or whether F1 is eventually reached. If F1 is reached, the completion F1=HHH is a concrete halting machine and its exact step count must be computed; if it is not, prove that with a checkable invariant.
4. Until one of those outcomes is established, leave ID 1468 in the unresolved roster. The 0LE child is not closed, and the 38-child refinement does not include it.
