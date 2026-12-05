# D116 eight-literal ternary carry theorem

**Status: original-source Lean accepted.** All eight exact F1-hole keys below have a universal nonhalting theorem for every compatible completion. [Source](D116TernaryCounter.lean), revision [ad8ad796](https://github.com/FlareZ123/bb6/commit/ad8ad796ce73a13bf042653dff6bb6cadd5c6cf8), [successful source-closure run 47527436940](https://github.com/FlareZ123/bb6/actions/runs/47527436940), compiled closure artifact 15936205871 (SHA-256 `32eee7c95871cdc584dec6a2b1ad6575e4007f59ca54773b5c9e1b59341bd764`); source/audit receipt 15935742740. The eight `.never` theorems pass the shared standard-axiom gate. These are exact leaf proofs, not a D116 parent Cover.

## Exact family

The common cells are A0=1RB, B0=1RC, C0=0RD, C1=1RF, D0=0LD, D1=1LE, E0=0RF, E1=0LE, F0=1RA, F1 unassigned. The eight variants differ only in A1/B1:

| A1 | B1 | Blank-entry steps | 1→2 entry cost before E sweep | Namespace |
|---|---|---:|---:|---|
| 0LC | 0LA | 27 | 11 | LC_LA |
| 0LC | 1RB | 27 | 7 | LC_RB |
| 0LE | 1RB | 39 | 7 | LE_RB |
| 1LA | 1RB | 28 | 7 | LA_RB |
| 1LB | 1RB | 37 | 7 | LB_RB |
| 1RA | 0LA | 25 | 9 | RA_LA |
| 1RA | 1RB | 25 | 7 | RA_RB |
| 1RB | 1RB | 35 | 7 | RB_RB |

All eight are members of the authenticated 30-key `remaining.txt` from residual artifact 15338120809. Their exact key-to-theorem mapping is recorded in [manual-extra-d116.json](manual-extra-d116.json). The last two additional variants RA_LA and RB_RB were identified by reading the actual artifact rather than assuming the earlier six-key experimental grouping was exhaustive.

## Induction, with primitive transition counts

Use the original `SweepPumping.Z0` zipper, where the left-list head is the scanned symbol. Set

- (P_n(L)=01(1111)^n0L), (Z_n=(0000)^n);
- (d_0=0000), (d_1=1000), (d_2=0100);
- (A(P,R)) denotes the exact zipper with control state A.

The lower delimiter zero in (P_n) is retained, including in the real blank-entry configuration. The earlier finite gap-vector experiment did not encode it in the Lean draft.

For arbitrary finite left and right tails (L,R), the actual machine proves three macros:

```text
A(P_n(L), d0 R) -> A(P_0(L), Z_n d1 R)  cost i0(n) = 10+4n
A(P_n(L), d1 R) -> A(P_0(L), Z_n d2 R)  cost i1(v,n) = pre1(v)+5+4n
A(P_n(L), d2 R) -> A(P_(n+1)(L), R)    cost 4
```

The first two use exact fixed-step prefixes entering E, a four-ones-at-a-time E sweep, and fixed exit steps. No undefined F1 query is taken; untouched tails are universally quantified. The drain theorem is

```text
A(P_0(L), Z_n R) -> A(P_n(L), R)       cost D_v(n)
D_v(0)=0
D_v(n+1)=3D_v(n)+i0(n)+i1(v,n)+4.
```

To drain n+1 digits, drain the n lower digits, apply the first macro, drain the n reset digits, apply the second macro, drain again, then pop digit 2. This is a genuine induction on n, not a bound on the sampled ternary itinerary.

The root has exact right list [], not a padded four-zero block. Its first update produces (Z_n100); the second produces (Z_nd_2). Two drains and a pop therefore give

```text
A(P_n(L), []) -> A(P_(n+1)(L), [])
c_v(n) = i0(n)+D_v(n)+i1(v,n)+D_v(n)+4
c_v(n+1) = 3*c_v(n)+8.
```

The literal blank entry reaches (A(P_1([]),[])) at the tabulated primitive times. The source `never_of_growth` lemma transports the unbounded positive-cost live prefixes to the original raw semantics for *every* compatible total machine. This proves the eight individual NeverHalts statements; no assumption on the unknown F1 cell is needed.

## Evidence boundary

The old simulator remains historical reproduction for the six original variants. Its finite trace is not the reason for the accepted proof. The first compilation 47527141534 failed due to list associativity and rewrite instantiation; corrected six-variant source run 47527303185 passed, followed by the accepted eight-variant run above. The exact residual union now has 11 accepted manual keys (3 binary + 8 ternary), leaving 19 of the original 30 residual keys. Parent generation and source Cover acceptance remain separate obligations.
