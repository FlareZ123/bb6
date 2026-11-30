# D2 / I15: source-certified reentries and regular width control

**Accepted boundary:** original-source Lean 4.36.0-rc2 [CI 46324750292](https://github.com/FlareZ123/bb6/actions/runs/46324750292) checked the fourth reentry and all-time halting equivalence with standard axioms only. Thus the original D2 blank-root question is reduced exactly to the fourth regular endpoint. The root starts at L(15,0,0) after 92 original steps (FourRootAnchorSource). The fifth and sixth reentry modules below are **new, pending source acceptance**, not a D2 decision.

| Excursion | Regular returns | Terminal | Exact reentry shape |
|---|---:|---|---|
| 1 | 9458 | L(9t+4,9,1), a mod 243=121 | E,B → L(64t+35,1,5) |
| 2 | 3229 | L(27m+7,4,1), a mod 243=7 | E,E,A → L(512m+103,3,2) |
| 3 | 7946 | L(9u+4,3,1), a mod 59049=55714 | E,B → L(64u+23,1,5) |
| 4 | 215 | L(243m+16,4,1) | E,E,E,B,A → L(32768m+1849,3,2) |
| 5 (pending) | 1916 | L(9t+10,4,1), a mod 243=109 | E,A → L(64t+75,3,2) |
| 6 (pending) | 833 | L(9t+10,8,1), a mod 243=73 | E,A → L(64t+117,0,0) |

The two new model endpoints have 9,704 and 10,059 decimal digits, respectively. Their explicit literals and exact archived-model kernel-check targets are in [D2FifthSixthArithmetic.lean](D2FifthSixthArithmetic.lean). An independent exact BigInt recurrence generated these endpoints and matched the established fourth stop before continuing. The fifth uses existing Agent2 EFirstAPacket and AP2 boundary (q_packet=0,r=2); the sixth uses existing EFirstAPacket and AOne boundary (q_packet=0,r=5). [D2EARejoin.lean](D2EARejoin.lean) specializes those source lemmas to exact time and endpoint; [BlankD2SixRejoins.lean](BlankD2SixRejoins.lean) proposes the original-root transport and all-time equivalence. The new source chain is not certified until the existing manual D2 dispatcher succeeds.

Earlier three-excursion arithmetic certificates use explicit literals and kernel reduction; their six equality/run declarations are axiom-free. The fourth arithmetic and original-root proof are accepted in the same cited run. Restore the exact archived DRegular model via agent35-d-regular-certificate (archive SHA256 33380f7460ac295ee259d6e81182cd57afdcbbabdf73b0d8a729e49c077cd18b). Reuse the existing agent32-cryptid-padding.yml manual target d2_first_exception_rejoin. No new automatic workflow.

## General regular-return width control

[Logarithmic excess width](LogarithmicRegularWidth.md) proves by exact rational inequalities that every successful regular edge increases the potential `max(1,(4/3)^W/(1+W+b/3)^6)` by a factor at most 4/3. From an empty suffix this gives W ≤ n+O(log n), strengthening the prior parametric square-root excess, including arbitrary independently justified reentries of width at most 14. For purely regular paths the binary suffix capacity divided by unary length is bounded by a polynomial times (3/4)^n. Paper-level proof and 49,411 exact BigInt branch checks; no new Lean acceptance or root decision for that bound. The essential unresolved extension is large exceptional packet chains.
