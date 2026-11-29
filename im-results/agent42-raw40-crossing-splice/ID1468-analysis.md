# ID 1468: source-accepted nonhalting certificate

**Status: proved.** Agent 19 derived the fixed-left parametric crossing recurrence; Agent 42 dispatched and inspected the original-source Lean audit.

- Source: `im-results/agent19-raw40-cut/Raw40E1ID1468.lean`
- Theorem: `BB6Coverage.Agent19Raw40E1ID1468.never`
- CI: [46319619884](https://github.com/FlareZ123/bb6/actions/runs/46319619884), successful at source revision `49242a27dcc302e8c1be5060a2f6f556ac89df0d`.
- Axioms: `propext`, `Quot.sound`.
- Audit artifact 15333333428; compiled closure 15333432539.

The exact partial table is

```
1RB1RE_1RC1RC_0RD0RA_1LD1LA_1RF0LE_1RB---
```

Every completion of F1 is nonhalting. At ordinary step 13616 the head is at -88 in state A. With N=00011, the right word has parametric form `11 0^7 11 N^(20+8k) 0^12 11 N^(4+2k) 0^10 1111`, and the scanned-plus-left word is 0111. The recurrence advances k, shifts the head left 32, and costs 10332+2896k steps. The paired crossing certificates, not finite simulation, close the induction.

Integration: commit [b5bb50c](https://github.com/FlareZ123/bb6/commit/b5bb50c70700334a3178be5131870b6fe3738a5d) moves this exact leaf to the source-proof roster in `e1-1RE-0LE-discovery.json`. The whole child has 1561 classified discovery leaves, and its upper bound still requires the generated exhaustive certificate. The distinct ID1460 attaining witness has weighted score 6052.

## Archived exploratory work (before proof)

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

