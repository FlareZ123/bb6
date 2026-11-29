# Candidate: Raw40 A1=1LC: exact weighted maximum 7,863

**Status:** CI 46253756220 source-accepted the 13-child `children` theorem, but its configured axiom-audit suffix was `.children`, not `.exact_weighted`. The exact theorem is present and kernel-compiled in the root file, but its dedicated axiom audit is pending in [CI 46311884951](https://github.com/FlareZ123/bb6/actions/runs/46311884951). Treat 7,863 as a candidate until that audit succeeds.

## Candidate theorem

Let
[
p = \texttt{1RB1LC\_1RC---\_0RD---\_1LD1LA\_------\_------}
]
be the six-hole Raw40 partial machine obtained by fixing the first query to (A1=1LC). The exact maximum over all compatible completions is

[
\max_m \operatorname{score}(m)=7863.
]

The formal sharp theorem is `BB6.Agent19Raw40.A1LC.exact_weighted` in [`Raw40A1LC.lean`](../im-results/agent19-raw40-cut/Raw40A1LC.lean). It proves the universal bound `WeightedBound 7863` and supplies a compatible witness refuting every smaller bound.

## Complete 13-child Cover

The canonical first cut has thirteen unresolved five-hole children:

| Child | Bound |
| --- | ---: |
| 0LC | 106 |
| 0LE | 794 |
| 0RC | 321 |
| 0RD | 5,756 |
| 0RE | 7,000 |
| 1LB | 118 |
| 1LC | 107 |
| 1LE | 872 |
| 1RA | 89 |
| 1RB | 386 |
| 1RC | 298 |
| 1RD | 150 |
| 1RE | 7,863 |

The finite parent partition and child bounds are formalized in [`Raw40A1LCBase.lean`](../im-results/agent19-raw40-cut/Raw40A1LCBase.lean). The sharp witness is `Raw40C1LC1RE.witness), which halts after 7,862 ordinary transitions with blank delay 0, attaining weighted score 7,863.

## Kernel evidence

The pinned Lean 4.36.0-rc2 source-closure audit regenerated the A1LC child proof sources from the frozen certificates, compiled the exact transitive source, and audited theorem axiom dependencies. [CI run 46253756220](https://github.com/FlareZ123/bb6/actions/runs/46253756220) succeeded; its standalone and compiled closure artifacts are **15312682199** and **15312602689**.

## Scope

This closes the complete (A1=1LC) six-hole subfamily only. It is not a Cover of the enclosing seven-hole Raw40 parent and does not determine BB(6).
