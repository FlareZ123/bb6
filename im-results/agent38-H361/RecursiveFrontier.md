# Recursive right-frontier arithmetic

This extends [the ordinary sweep proof](README.md) to a counted recursive
one-cell right-exit model and two bulk packet rules. It is not a halt/nonhalt
decision, not a weighted Cover, and not a Lean acceptance result.

Let a right-exit input be (q,b,L,R) with L=0^z W(v) and with arbitrary
unread right tail R. A right exit stops the first time the head enters the
next cell to the right of the initial head; that cell is not read. The
output is (q',L') and the exact number of primitive transitions. The
right tail frame is unchanged. For the blank origin, iterating exits with
input bit zero advances the right frontier one cell at a time; each
completed exit certifies a finite nonhalting prefix.

## Core modes

All ordinary formulas below require v=(a,a_1,...,a_m), interior
exponents >=2; mode C also requires a>=2. Write S=sum(v).

The deep left scan in each mode consumes the first block and reaches E
on the following symbol, with right word P as follows (right word
nearest-first, the original right tail omitted):

| Mode | Input | P | Initial left count |
|---|---|---|---|
| A | A1, z=1 | (01)^(a+1) 0 | 2a+3 |
| C | C0, z=3 | (01)^(a-2) 001100101 | 2a+9 |
| D | C0, z=4 | (01)^(a+3) | 2a+10 |

The finite bases for these rules are respectively a=0,2,0. They can
be checked directly from the canonical transition table with an opaque
tail. Once E reaches a further 01 pair, the two-step E0/A1 pump from
README.md prepends 01 and consumes the pair, proving all larger a.
Each following block with exponent >=2 prepends Q(x)=(01)^(x-2)00110
at cost 2x+1, the last exponent 1 prepends 110 and enters F0 at cost 3,
and last exponent 0 prepends 0 and enters C0 at cost 1.

When m=0, or the final exponent t is positive, the right boundary
returns are given by the following table. Here U=(a_1,...,a_{m-1}).
For t>=2 the last column is retained as t-2; for t=1 it is removed.
The clock is **base+4S+18m** in both cases (terminal-one surcharge 22
exactly equals the removed last block's ordinary contribution 4+18).
For m=0 the same formula holds with m=0.

| Mode | m=0 output | m>=1 output vector (t>=2) | state/z | base |
|---|---|---|---|---:|
| A | (a+2) | (a+4,U,t-2) | B/0 | 9 |
| C | (4,a-2) | (4,a,U,t-2) | A/1 | 33 |
| D | (a+3) | (a+5,U,t-2) | A/1 | 19 |

Proof: use the framed E0/F0 initialization and Q-packet macro in
README.md. Before P, the left word is 0 W(0) if m=0,
0 W(2,U,t-2) for t>=2, or 0 W(2,U) for t=1. Each alternating pair
read in state A prepends 01 at cost 2. Mode A ends with one A0
right step; mode D has only alternating pairs. Mode C uses the
00110 packet (cost 21), then two further pairs. Substituting these
updates gives the table. The finite short rules B0 on 1, C0 on
00000 or 000000, A1 on 00 or 000, and immediate right instructions
are encoded in the evaluator. For C0,z=3 with a<2 and m=0, and for
empty L, the evaluator uses a framed primitive base simulation.

When m>=1 and t=0, the exact left scan reaches C0 with blank left,
and the finite input word (including the current scanned bit)
is 00 Q(a_{m-1}) ... Q(a_1) P(a). Its left count is
2S+m+initial constant (3,9,10). Consume this input by recursively
applying right exits, stopping at its end, without reading the
original right frame. This supplies an exact *finite derivation*
whenever the recursive evaluator returns. It does not assert
that every possible input is in the supported grammar or terminates.

## Two bulk laws within the exceptional word

1. **Double-pair law.** Starting C,z=4, vector v with m>=1,
interior >=2 and t>=4, reading 0101 returns C,z=4 with
first exponent a+8, last t-4, same interior. Cost 44+8S+36m.
Indeed C0 mode D yields A,z=1, first a+5 and last t-2;
A1 mode A yields B,z=0, first a+9 and last t-4;
B0/C1 cost 4 and decrease first by one. For j double pairs
with t>=4j, the cost is j(44+8S+36m)+16j(j-1).

2. **Even Q law.** Starting C,z=3, a>=2, m>=1,
interior >=2, for even x>=4 and t>=2x, reading Q(x)
returns C,z=3 with vector (4x,a,U,t-2x). Exact cost:
4xS+18xm+4x^2+28x+5.
Proof: first 0101 gives C,z=4 and (7,a,U,t-4) at cost
72+8S+36m by modes C,A and B0/C1. Apply j=(x-4)/2
double-pair blocks; S increases 4j. The last 00110
uses mode D, A0/B1, mode A, B0 and yields C,z=3, first
16+8j=4x. Adding costs gives the formula. Thus for r
identical Q(x) packets and t>=2xr, the new prefix is r
copies of 4x and the total cost is r times the initial
formula plus (8x^2+18x)r(r-1)/2.

On the infinite blank right input, C,z=3 with m>=1 and
t>=2 can likewise skip k=floor(t/2) cycles of C0,A0,B0:
prepend k copies of 4, subtract 2k from t, advance 3k
cells. Exact count k(37+4S+18m)+13k(k-1).

These laws are parametric finite-trace theorems under their hypotheses.
The executable uses them only within those hypotheses and throws on an
unsupported domain. It also bounds the host vector size and macro calls;
such a cap is not a machine terminal event.

## Reproduction and outcome

Run `node counted-frontier.js [macro-call-cap] [outer-iteration-cap]`.
The code is a standalone implementation with a primitive framed reference
and concrete comparisons for the main normal, double-pair and even-Q laws.
The runtime executed the same function definitions (serialized into the
committed source) and obtained 69 passing comparisons. These
are runtime checks, not Lean kernel proof. The preceding symbolic
derivations explain why each bulk rule is exact.

- Canonical blank root A: 8842418764 completed primitive transitions, 32984 right-frontier cells; Error: macro cap.
- Canonical blank root B: 8483603774 completed primitive transitions, 8620 right-frontier cells; Error: macro cap.
- Canonical blank root D: 75155241 completed primitive transitions, 1575 right-frontier cells; Error: macro cap.

Exact counts are for the partial canonical machine only; conjugacies
preserve counts but do not identify the three initial orbits. No halt was
observed within these completed prefixes. No global bound or decision is
inferred. The main open obligation is a closed all-time grammar for the
terminal-zero branch. Coarse prefix/alternating-run abstractions and a
coarse vector first/last abstract contract admitted spurious unsafe
possibilities; increasing a generic prefix length is not the recommended
next task. The next useful work is relational packet-contract refinement
or a source-checked induction covering all recursive calls at the authentic
roots, not another disconnected finite replay.
