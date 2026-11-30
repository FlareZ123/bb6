# D2 / I15 root: regular excursions and width control

Status (2026-11-29): arithmetic certificates checked locally with Lean 4.36.0-rc2, against the exact archived DRegular model (archive SHA256 33380f7460ac295ee259d6e81182cd57afdcbbabdf73b0d8a729e49c077cd18b). The source-level composition is still in progress; this is not a D2 decision.

`D2Arithmetic.lean` uses explicit terminal literals and kernel reduction, with no axioms in the six audited equality/run theorems. The root starts at L(15,0,0) after 92 original steps (FourRootAnchorSource).

| Excursion | Regular returns | Terminal | Proposed next source return |
|---|---:|---|---|
| 1 | 9458 | L(9t+4,9,1), a mod 243=121 | E,B → L(64t+35,1,5) |
| 2 | 3229 | L(27m+7,4,1), a mod 243=7 | E,E,A → L(512m+103,3,2) |
| 3 | 7946 | L(9u+4,3,1), a mod 59049=55714 | E,B → L(64u+23,1,5) |

The first and third closures specialize ExceptionalBGeneral. The second is a new cylinder: first E creates packet (72m+13,0,8), second E creates (192m+33,2,5), and A uses k=64m+10, q=2, r=1 in AP2PacketBoundarySource. The pending source composition must connect these exact arithmetic equalities to the original machine.

Reproduce the arithmetic certificate by restoring DRegular.lean using agent35-d-regular-certificate's archive, compiling it, then compiling D2Arithmetic.lean with LEAN_PATH containing the resulting olean. Local check: 8.18 seconds, no axioms for the six printed theorems. The earlier BlankD2FirstExceptionRejoin.lean attempt (CI 46311598455) was interrupted by runner shutdown before the target theorem was audited; it is not accepted proof evidence.

## General regular-return width control

[Logarithmic excess width](LogarithmicRegularWidth.md) proves by exact rational inequalities that every successful regular edge increases the potential \(\max(1,(4/3)^W/(1+W+b/3)^6)\) by a factor at most 4/3. From an empty suffix this gives \(W\le n+O(\log n)\), strengthening the prior parametric square-root excess, including arbitrary independently justified reentries of width at most 14. For purely regular paths the binary suffix capacity divided by unary length is bounded by a polynomial times \((3/4)^n\). Paper-level proof and 49,411 exact BigInt branch checks; no new Lean acceptance or root decision. The essential unresolved extension is large exceptional packet chains.
