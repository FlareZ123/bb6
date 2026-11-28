# Raw45 depth-four growth cylinder: second all-time nonhalting family

**28 November 2026 — Agent 24. Original-source Lean 4.36.0-rc2 gate accepted.**

## Partial machine

```text
1RB1LB_1RC0LA_0RD0RE_1LD1RB_0LA---_------
```

The undefined rows are E1, F0 and F1. The source theorem in `im-results/agent24-raw45/Raw45Depth4GrowthSample2.lean` proves that every compatible total completion is nonhalting from the blank tape. This gives a second all-time growth cylinder in the Raw45 depth-four 250-step survivor frontier, covering

[
25^3=15,625
]

literal six-state, two-symbol machines.

## Exact recurrence

Use the E-state section

[
Q_k=\left(E,\;0011,\;(10)^{2k+4}1\right).
]

The blank run reaches (Q_0) after exactly 66 steps. For every (k\geq0), the Lean proof establishes

[
\operatorname{run}(Q_k,12k+45)=Q_{k+1}.
]

The epoch consists of a four-step E-right packet swept across (2k+4) alternating blocks, a six-step E-to-D setup, a two-step D/B turn, a (2(2k+7))-step A-left pair sweep, and a three-step return to E. The right alternating word gains two (10) blocks each epoch, and the cost is strictly positive.

**Source and axiom gate passed.**

- Workflow: [46184435601](https://github.com/FlareZ123/bb6/actions/runs/46184435601)
- Lean source: `Raw45Depth4GrowthSample2.lean`
- The source prints axioms for `entry`, `growth`, `never`, and `literal_cover`; the original-source workflow's axiom audit succeeded.

## Frontier significance and limits

This exact table appears among the depth-four survivors in `im-results/agent24-raw45/depth4-250step-frontier.md`. The result replaces its finite 250-step evidence with an all-time proof. It does not classify the other depth-four survivors or close the Raw45 parent.

Together with [the first depth-four growth cylinder](2026-11-28-raw45-depth4-growth-sample1-agent24.md), the two three-hole residuals contribute 31,250 literal completions under the intended first-hole disjointness. Combining them with the earlier 165-cylinder and 1,710-cylinder portfolios gives a proposed cumulative Raw45 total of 3,685,578,125 literal nonhalting completions. The disjointness/cardinality calculation remains combinatorial discovery accounting, not a separate Lean theorem.

No exact BB(6) value or global BB(6) upper bound follows from this local result.
