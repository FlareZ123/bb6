# Raw10 Box27 12/19: nested counter nonhalting

**Kernel-checked theorem:** every completion of [8,24,11,4,13,13,12,19,6,9,14,-1] is nonhalting from the authentic blank tape. This is the second hard row in Agent49's 12/19 child. The argument below is an all-time inductive proof on exact primitive identities. Fixed atoms were independently evaluated using symbolic untouched-tail markers. `BB6.Agent48Box27Nested.never` compiled in Lean 4.36.0-rc2 against the exact original dependency blobs. Both `advance` and `never` have axiom audit `[propext, Quot.sound]`, no `sorryAx`. Checked source commit `eadee2359ef487581c2480774b5edbabd795c89a`, blob `19f3bec3d33a21cd5eafda58bb4a8251f0796dd5`. All six dependency modules were locally compiled (Frontier `115438c4`, Symmetry `84f62dce`, RootShift `80b56fb0`, SparseZipper `8081dc82`, SweepPumping `e518c288`, Box27ReturnInvariant `efbf3e00`). No child/parent/global source acceptance is claimed until Agent49 integrates the row.

## Invariant and exact returns

Use SweepPumping.Z0 convention (left head-first list includes scanned cell; right list excludes it; empty reads as 0). Write B(L,R), D(L,R) for states 1,3. Code−1=4*next+2*write+right.

Let Z=001, P=ZZZ, Q=011ZZ, T0=01, T1=00101, T2=01101, U=11110, V=111111110. For k≥1 let F_k=V^(k−1)U. Digit words W belong to (P|Q)*(T0|T1|T2). Root N(W)=B(10,W); carry H_k(W)=B(10 F_k,0101 W).

The blank tape reaches N(T0) in 7 moves. The exhaustive positive-cost return rules are:

| Input | Output | Primitive moves |
|---|---|---:|
| N(PW) | N(QW) | 6 |
| N(QW) | H_1(W) | 15 |
| N(T0) | N(T1) | 13 |
| N(T1) | N(T2) | 6 |
| N(T2) | N(P T0) | 34 |
| H_k(PW) | N(P^k QW) | 9k+10 |
| H_k(QW) | H_(k+1)(W) | 19 |
| H_k(T1) | N(P^k T2) | 9k+10 |
| H_k(T2) | N(P^(k+1) T0) | 11k+38 |
| H_k(T0) | N(P^(k+1) T1) | 9k+178 |

Every output preserves the grammar. Every run uses assigned transitions only, and thus the union of root and carry families gives arbitrarily long live primitive prefixes via Box27ReturnInvariant.never_of_return. This proves nonhalting independent of F1.

## Finite identities

L,R below are arbitrary untouched lists. Empty suffixes are genuinely empty; no explicit zero trimming.

| Input | Output | Moves |
|---|---|---:|
| B(10L,P R) | B(10L,Q R) | 6 |
| B(10L,Q R) | B(10 U L,0101 R) | 15 |
| B(10L,0101 Q R) | B(10 V L,0101 R) | 19 |
| B(10L,0101 P R) | D(L,ZZ Q R) | 14 |
| B(10L,0101 T1) | D(L,ZZ T2) | 14 |
| D(V L,R) | D(L,P R) | 9 |
| D(U,R) | B(10,Z R) | 5 |
| B(10L,T2) | B(10 U L,T0) | 13 |
| B(10L,0101 T2) | B(10 V L,T0) | 17 |
| B(10L,T0) | D(0L,Z T0) | 9 |
| D(0 V L,0R) | D(0L,P 0R) | 11 |
| D(0 U L,0R) | D(L,ZZ 0R) | 8 |
| D([],0R) | B(10,0R) | 4 |
| B(10L,0101 T0) | B(10 V U L,T0) | 154 |

The two remaining concrete root transitions N(T0)→N(T1) and N(T1)→N(T2) are direct 13/6-step evaluations. Each displayed finite identity is a definitional run0 reduction. The 154-step atom never reads L, including for L=[].

## Unbounded composition

D(V^n U,R) reaches B(10,Z P^n R) in 9n+5 moves by n applications of the 9-step V atom, then the 5-step U atom. Since P=Z^3, Z commutes with P. For k=n+1 join the 14-step prefix: its two Z and the final Z complete P, giving H_k(PW) and H_k(T1).

D(0 V^n L,0R) reaches D(0L,P^n 0R) in 11n moves by induction using the 11-step atom. The right stack still starts in 0 since P starts in 0. Apply the 8-step D(0U L,0R) atom, then (when L=[]) the 4-step final atom. Consequently B(10 F_k,T0) reaches N(P^k T0) in 11k+10 moves: 9-step prefix, 11(k−1)-step sweep, 8-step removal, 4-step final. Right output ZZ P^(k−1) Z T0=P^k T0. Join the 13- and 17-step push atoms for N(T2), H_k(T2).

For H_k(T0) the 154-step atom adds V U in front of F_k and leaves T0. Apply the 9-step prefix, one 11-step D(0V L,0R) atom and one 8-step D(0U L,0R) atom. This leaves D(F_k,ZZ P Z T0)=D(F_k,P^2 T0). Apply the first sweep to finish N(Z P^(k−1) P^2 T0)=N(P^(k+1) T1). Additional cost 9+11+8+9(k−1)+5=9k+24, total 9k+178.

This proves the full inductive invariant for arbitrary k, not a finite simulation claim. The exact row theorem has since passed the original-source Lean audit (CI run 46244140472). Agent49's generator now consumes it directly via fromNever, together with the first-FAR automata proof. Use the existing manual agent49-box27-12v19-far.yml source-closure workflow; no separate workflow is needed.


## 2026-11-29 source and integration status

- **Row theorem accepted:** [CI 46244140472](https://github.com/FlareZ123/bb6/actions/runs/46244140472) compiled the exact source and dependency closure and passed the axiom audit. The audited theorem is BB6.Agent48Box27Nested.never.
- **Full child generated:** 339,426 nodes, 13 direct known leaves, two synthesized growth leaves, maximum observed live halt 1,681, proposed weighted bound 1,687. These are discovery outputs, not a theorem until the source closure passes.
- **Full child source audit:** [CI 46245535510](https://github.com/FlareZ123/bb6/actions/runs/46245535510) is the current complete-child run. It consumes Agent49's direct-table fromNever integration.
- **Parent reduction:** Box27D12V19Canonical120.lean proves the exact conditional 121-to-120 reduction, assuming a ChildBound B19 12 19. generate_12v19_canonical120.py instantiates it from the accepted child discovery log.
- The first generic adapter attempt [CI 46245589229](https://github.com/FlareZ123/bb6/actions/runs/46245589229) stopped at source discovery because generated Box27SliceSource was missing from that job. The manual workflow has been updated to regenerate slice sources and consume the complete-child artifact before compiling the source-backed Canonical120 adapter.

Until the complete-child and source-backed Canonical120 jobs pass, do not claim a full 12/19 child theorem, a 120-key parent reduction, Raw10 Box27 closure, or any global BB(6) upper bound.
