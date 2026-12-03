# LD50: nested return-map proof of nonhalting

**Original-source Lean accepted 2026-12-03.** The exact frozen Raw30/0RE/1LD discovery row 50 is `1RB0LA1RC1LA0RD0RE1LB1RF1LD0LD---0RA`, sole F0 hole. All 25 compatible completions are nonhalting. Unlike a finite trajectory scan, the proof uses arbitrary untouched tape suffixes and a closed positive-cost epoch. No full 1LD or Raw30 Cover or global Canonical37 decrement is claimed.

## Exact return calculus

Words are nearest-first, with the current cell at the start of the input word and the rest of the right tape following it. Let (R(w)=v) denote a finite segment from state A, input word (w), arbitrary untouched left tape, to state A one cell to the left, right word (v), with left tape unchanged. This is a partial relation, not an assumed total function. Concatenation is implicit; all displayed rules retain an arbitrary suffix (X).

| Input | Output | Primitive cost |
|---|---|---:|
| 1X | 0X | 1 |
| 01X | 01X | 3 |
| 001bX | 011(1-b)X | 7 |
| 0000bX | 0011(1-b)X | 11 |
| 00011X | 00 R(00 R(0 R(X))) | 8 plus the three return costs |

The first four cases follow from the literal transition table. In the last, five steps reach A five cells right, leaving the reversed left frame 01011; use (R(X)), then (R(0R(X))), erase the next 1, use (R(00R(0R(X)))), and erase the last two 1s. These segments never query F0. The forbidden input 00010 is **not** given a return rule. Every use below is a finite composition or an induction of these source rules, never an assumption that all words return. At the left blank boundary, (R(0w)) is a positive-cost advance to the next left blank cell with right word (v).

Define (H_k(X)=R(00 R(0 R(0^kX)))), again only when all three returns are witnessed. The following identities are identities of successful partial returns; the right hand side explicitly names any required subreturn. A constant clock is the overhead in addition to the stated subreturn clock.

| Token | Word |
|---|---|
| P | 1101100 |
| Q | 111000 |
| A | 110111110000000 |
| B | 000011011000 |
| C | 1110110101011000 |
| D | 00000011101110 |
| E | 1110110110011101110 |
| F | 00110110000000 |
| G | 1110111000111011011 |
| Z | 0000000000001 |
| J | 01110110110000001 |
| W | 11011010 |

| Input | Witnessed output | Clock or overhead |
|---|---|---:|
| H3(PX), given H3(X)=00Y | 00PY | 48 |
| H3(AX) | 00PBX | 107 |
| H3(BX) | 00CX | 53 |
| H3(CX), given H4(X)=00Y | 00AY | 100 |
| H4(QX), given H4(X)=00Y | 00QY | 48 |
| H4(DX) | 00EX | 53 |
| H4(EX), given H2(X)=0Y | 00QFY | 180 |
| H4(FX) | 00GX | 121 |
| H4(GX), given H1(X)=Y | 00QDY | 168 |
| H2(ZX) | 0JX | 53 |
| H1(JX) | ZWX | 149 |

The identities were derived by symbolic prefix rewriting using the five exact return rules. For conditional rows the three component return calls of the supplied H witness are substituted at their exact arguments. No unknown suffix is inspected. The generator `LD50RecursiveReturn.js` produces the exact source proof.

## Closed epoch and authentic entry

Four consecutive left-blank returns starting from right word (0^8X) have intermediate words
`001110000X`, `0000110110X`, `00111110110X`, then (0^6H_3(X)).
Their overhead is 11+31+11+46=99. Thus whenever (H_3(X)=00Y), a four-return block maps (0^8X) to (0^8Y) in 99 plus its clock.

Iterating the P rule by induction gives (H_3(P^nX)=00P^nY) whenever (H_3(X)=00Y), adding 48n steps. Similarly the Q rule gives the corresponding H4 lifting for Q^m, adding 48m. Define
[
S(n,m,T)=A_{m state}(L=[],R=0^8P^n A Q^m D Z T).
]
Three four-return blocks change the outer phase A→B→C→A and increase n by one, consuming one H4 witness on the inner word. Their combined clock is 653+144n plus that H4 clock. Apply four such twelve-return cycles. The inner route is exactly
[
Q^mDZT;\to\;Q^mEZT;\to\;Q^{m+1}FJT;\to\;Q^{m+1}GJT;\to\;Q^{m+2}DZWT.
]
The two deep identities certify the otherwise unproved E and G calls. All exponents are arbitrary nonnegative integers. Hence
[
S(n,m,T)\longrightarrow S(n+4,m+2,WT)
]
in precisely 48 left-blank returns and (4296+576n+192m) primitive transitions. The right suffix (T) is arbitrary, so the recurrence can be iterated indefinitely without scanning an ever larger tape.

Independent primitive zipper replay from the blank machine reaches
(S(13,6,T_0)) at step **24056**, head −164, with
`T0=101100111011010110000011011111011011`.
At the j-th epoch the cost is (12936+2688j), positive for every j≥0. This gives arbitrarily long assigned-transition runs from the authentic blank start, so no compatible completion can halt. This proof does not depend on the F0 choice. The exact primitive seed, symbolic kernels, epoch and nonhalting transport have passed Lean.

## Scope

This addresses the last difficult 1LD discovery literal identified in ZeroRERemainingEight.md; 280/284 have a separate accepted packet proof. The result is a local nonhalting cylinder, not a decision for a community-listed total machine or a global maximality certificate. The broader 1LD proof must still integrate every exact exhaustive-cut occurrence, including late-query descendants and all other source-accepted certificates.

Acceptance: [run 47176379191](https://github.com/FlareZ123/bb6/actions/runs/47176379191), source `26c8fdba484c63676493dd4803200fd9db3858af`, artifact 15761461081, ZIP SHA256 `dd27052a31bbf5dc35b04b2cfb6924b465a0531249fce3f36b90115f7a2a3ba8`. Theorems `BB6.Agent32Raw30ZeroRELD50.epoch` and `.never` depend only on `propext, Quot.sound`.
