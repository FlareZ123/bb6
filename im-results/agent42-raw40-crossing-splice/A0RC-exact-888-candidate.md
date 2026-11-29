# Candidate: Raw40 A1=0RC: exact weighted maximum 888

**Status:** CI 46254006883 source-accepted the 13-child `children` theorem, but its configured axiom-audit suffix was `.children`, not `.exact_weighted`. The exact theorem is present and kernel-compiled in the root file, but its dedicated axiom audit is pending in [CI 46311880267](https://github.com/FlareZ123/bb6/actions/runs/46311880267). Treat 888 as a candidate until that audit succeeds.

## Candidate theorem

Let
[
p = \texttt{1RB0RC\_1RC---\_0RD---\_1LD1LA\_------\_------}
]
be the six-hole Raw40 partial machine obtained by fixing the first query to (A1=0RC). The exact maximum over all compatible completions is

[
\max_m \operatorname{score}(m)=888.
]

The formal sharp theorem is `BB6.Agent19Raw40.A0RC.exact_weighted` in [`Raw40A0RC.lean`](../im-results/agent19-raw40-cut/Raw40A0RC.lean). It proves the universal bound `WeightedBound 888` and supplies a compatible witness refuting every smaller bound.

## Complete 13-child Cover

The canonical first cut has thirteen unresolved five-hole children:

| Child | Bound |
| --- | ---: |
| 0LA | 81 |
| 0LB | 340 |
| 0LE | 470 |
| 0RB | 131 |
| 0RD | 138 |
| 0RE | 146 |
| 1LA | 124 |
| 1LB | 90 |
| 1LC | 63 |
| 1LE | 354 |
| 1RB | 888 |
| 1RD | 75 |
| 1RE | 643 |

The finite parent partition and child bounds are formalized in [`Raw40A0RCBase.lean`](../im-results/agent19-raw40-cut/Raw40A0RCBase.lean). The sharp witness is `Raw40C0RC1RB.witness), which halts after 887 ordinary transitions with blank delay 0, attaining weighted score 888.

## Kernel evidence

The pinned Lean 4.36.0-rc2 source-closure audit regenerated all thirteen child sources from the frozen banks, compiled the exact transitive source, and audited theorem axiom dependencies. [CI run 46254006883](https://github.com/FlareZ123/bb6/actions/runs/46254006883) succeeded; its standalone and compiled closure artifacts are **15312622709** and **15312214542**.

## Scope

This closes the complete (A1=0RC) six-hole subfamily only. It is not a Cover of the enclosing seven-hole Raw40 parent and does not determine BB(6).
