# LD280 and LD284: shared odd-packet invariant (kernel-accepted)

The literal partial machines are `1RB---1RC0LF0RD0RE1LB0LA1LD0RB1LD0RE` and `1RB---1RC0LF0RD0RE1LB0LA1LD0RB1LD0RF`. They differ only at F1; both have A1 unset. Both have the following exact symbolic witness paths, constructed by `LD280Packet.js` using the already kernel-checked sweep theorem mechanism. **Both exact original-source nonhalting theorems are Lean accepted.**

Write words nearest-first. Let P=011, Q=001, U=011101, V=010111. F(m,R) is state F with empty left/current list and right list P^m R. A(n,R) is state A with empty left/current list and right list 0101101 U^n R. All m≥1; n≥0. Blank reaches A(2,empty) in 146 steps.

## Exact framed packet rules

The first five steps from F(m,R) reach B(0001,(110)^(m−1) 11 R), by rotating 11 P^(m−1) across the periodic word. A three-step right sweep in B transfers one 110 to 001 immediately after fixed left prefix 0001. Hence after 3(m−1) more steps we have B(0001 Q^(m−1),11 R).

For each row in the table below the middle kernel is a literal finite computation from B(0001 L,11 p R) to F(Q^d L,P^e y R) for *arbitrary* untouched L,R. The checker uses opaque sentinels and fails on any attempt to read one. The final three-step left sweep transfers each Q to P in state F. Thus F(m,pR) → F(m+d+e−1,yR) in 5+3(m−1)+i+3(d+m−1) primitive moves.

| Rule | p | y | i | d | e |
|---|---|---|---:|---:|---:|
| r101 | 101 | 001 | 4 | 2 | 0 |
| rpair0 | 001 U U | 111101111101 | 30 | 2 | 1 |
| rpair1 | 111101111101 | 101111101 | 4 | 2 | 1 |
| rpair2 | 101111101 | 001111101 | 4 | 2 | 0 |
| rpair3 | 001111101 | 110101 | 18 | 2 | 1 |
| rpair4 | 110101 | 010101 | 4 | 2 | 0 |
| rpair5 | 010101 | 101 | 8 | 2 | 1 |
| rV0 | 010111 | 111 | 8 | 2 | 1 |
| rV1 | 111 | empty | 4 | 2 | 1 |

The seven rules rpair0–rpair5 then r101 yield F(m,001 U² R) → F(m+11,001 R). Induction gives F(m,001 U^(2n) R) → F(m+11n,001 R). The two rules rV0,rV1 yield F(m,V R) → F(m+4,R), hence F(m,V^n R) → F(m+4n,R). These inductions do not extrapolate observed clocks. A sixteen-step framed entrance A(n,R)→F(2,101 U^n R), followed by r101, gives A(n,R)→F(3,001 U^n R).

## Closed symbolic returns

The exact affine path search generates the following original-word endpoints and clocks for arbitrary k≥0. Each path is decomposed into literal steps, length-preserving opaque-tail sweeps, and repetition rotations; the output JSON preserves every individual symbolic edge for Lean emission.

| Input | Output | clock |
|---|---|---:|
| F(2k+1,empty) | F(1,V^(k+1) 01) | 34k+54 |
| F(2k+1,0) | F(1,V^(k+1) 01) | 34k+54 |
| F(2k+1,001) | F(1,V^(k+1) 0111) | 34k+62 |
| F(2k+2,empty) | A(k+1,empty) | 34k+59 |
| F(2k+2,001) | A(k+1,11) | 34k+67 |
| F(k+1,001 U) | F(k+11,empty) | 36k+288 |
| F(k+1,001 U 11) | F(k+11,empty) | 36k+290 |
| F(k+1,01) | F(k+3,empty) | 6k+19 |
| F(k+1,0111) | F(k+3,0) | 6k+21 |

## Finite entry and infinite invariant

Composition of the above exact rules gives
`A(2,empty) → F(14,001) → A(7,11) → F(36,001 U 11) → F(46,empty) → A(23,empty) → F(124,001 U) → F(134,empty) → A(67,empty) → F(366,001 U) → F(376,empty) → A(188,empty) → F(1037,001) → F(1,V^519 0111) → F(2077,0111) → F(2079,0) → F(1,V^1040 01) → F(4161,01) → F(4163,empty)`.
For any k≥0 the odd reset, k+1 packet transfers, and finish01 then give
F(2k+1,empty) → F(1,V^(k+1) 01) → F(4k+5,01) → F(4k+7,empty).
The output exponent is odd and strictly larger; each path is positive-cost and avoids A1. This is the certified nonhalting argument for all completions of both tables. The exact Lean emitter `LD280Lean.js` proves the nine closed symbolic paths, framed kernels, inductions and entry. No raw replay of the huge tape trajectory is necessary.

Run `node im-results/agent32-raw30/LD280Packet.js 280 /tmp/ld280-witness.json` (or 284).

Acceptance: [run 47177584443](https://github.com/FlareZ123/bb6/actions/runs/47177584443), source `f1d8680b69beb59c10073c5acd0b7b2637ab9115`. Artifacts: row 280, 15760023733, ZIP SHA256 `b9a1c83b2fc68de3006ed95ccd4ad6f726e99063162410439596c47689b828ab`; row 284, 15761347142, ZIP SHA256 `e49257c606d9d0b0bb893a84808fe0179dde0c12aa217f230ab8c90550f51749`. Theorems `BB6.Agent32Raw30ZeroRELD280.never` and `BB6.Agent32Raw30ZeroRELD284.never`; source gate enforces standard axioms only.
