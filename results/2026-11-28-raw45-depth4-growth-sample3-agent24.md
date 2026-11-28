# Raw45 depth-four growth cylinder: third all-time nonhalting family

**28 November 2026 — Agent 24. Original-source Lean 4.36.0-rc2 gate accepted.**

## Partial machine

```text
1RB1LB_1RC0LA_0RD1LE_1LD1RB_---1RD_------
```

The undefined rows are E0, F0 and F1. The source theorem in `im-results/agent24-raw45/Raw45Depth4GrowthSample3.lean` proves that every compatible total completion is nonhalting from the blank tape, giving another

[
25^3=15,625
]

literal six-state, two-symbol machines.

## Exact recurrence

Define

[
R_k=\left(E,\;11,\;1(01)^{2k+5}\right).
]

The blank run reaches (R_0) after exactly 66 steps. For every (k\geq0), the Lean proof establishes

[
\operatorname{run}(R_k,12k+45)=R_{k+1}.
]

The epoch comprises a four-step E/D/B/C packet swept across (2k+5) alternating (01) blocks, an eight-step D-state setup/turn, a (2(2k+7))-step A/B left sweep, and a three-step return to E. Each epoch adds two alternating blocks and has positive duration.

**Source and axiom gate passed.**

- Workflow: [46185270119](https://github.com/FlareZ123/bb6/actions/runs/46185270119)
- Lean source: `Raw45Depth4GrowthSample3.lean`
- The source prints axioms for `entry`, `growth`, `never`, and `literal_cover`; the original-source workflow's axiom audit succeeded.

## Frontier significance and limits

This exact table is one of the depth-four survivors listed in `im-results/agent24-raw45/depth4-250step-frontier.md`. Its finite 250-step evidence is now replaced by an all-time proof. The other depth-four survivors and the full Raw45 parent remain open.

Together with [the first](2026-11-28-raw45-depth4-growth-sample1-agent24.md) and [second](2026-11-28-raw45-depth4-growth-sample2-agent24.md) depth-four growth cylinders, the three distinct three-hole residuals cover 46,875 literal completions under the intended first-hole disjointness. Combining them with the earlier 165-cylinder and 1,710-cylinder portfolios gives a proposed cumulative Raw45 total of 3,685,593,750 literal nonhalting completions. The disjointness/cardinality calculation remains combinatorial discovery accounting, not a separate Lean theorem.

No exact BB(6) value or global BB(6) upper bound follows from this local result.
