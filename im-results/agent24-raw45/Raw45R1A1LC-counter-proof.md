# Raw45 B1=1RA / A1=1LC — five remaining counter representatives

Parent `1RB1LC_1RC1RA_0RD---_1LD1RB_------_------`. The saved sibling discovery key 1LC has 28 affine and five hard representatives (plus E/F conjugates). This note supplies all-time recurrence arguments for the hard representatives. Status: complete original-source five-hole Cover, weighted bound 10000, accepted in [run 46329255156](https://github.com/FlareZ123/bb6/actions/runs/46329255156), pinned source [02e69560](https://github.com/FlareZ123/bb6/commit/02e6956018a5d4aed222e76c6eb2380add3fa392). The three-cell theorem independently passed [run 46328938935](https://github.com/FlareZ123/bb6/actions/runs/46328938935). Replay: [Raw45R1A1LC-counter-replay.mjs](Raw45R1A1LC-counter-replay.mjs).

All configurations are interpreted on a two-sided infinitely zero-padded tape. The left zipper includes the scanned cell. Put (P(N)=(A,1^N,\epsilon)). All five literal tables reach P(4) after 7 moves from blank.

## A. Three unary-sweep tables

```
1RB1LC_1RC1RA_0RD1RE_1LD1RB_---0LF_0RA1LF
1RB1LC_1RC1RA_0RD1RE_1LD1RB_---0LF_0RB1LF
1RB1LC_1RC1RA_0RD1RE_1LD1RB_---0LF_0RD1LF
```

These share the ordinary paired countdown of the 0LC branch. Define Q(k,W) as state A scanning W with b+2k ones immediately to its left, then blank. Set b=2 for F0=0RA/0RD; b=1 for 0RB. Here W is physically left-to-right.

- Put Q(k,01R) -> Q(k+1,R) costs 2 (A0,B1).
- On A1 with at least one left one, A1,C1,E1 clears the original scanned one and reaches F on the adjacent left one, with right word 0R.
- F1 transfers one left one to the right in one step, with arbitrary untouched tails. At F0, the finite turn consumes b ones and returns A on the next digit. For 0RA use F0,A1,C0,D1,B1 (5 moves), for 0RB F0,B1 (2), for 0RD F0,D1,B1 (3). These identities are valid on an arbitrary right tail after the b ones; outer zero padding is immaterial.
- Thus Q(k,1R) -> Q(0,(11)^k 0R) in r(k)=2k+c steps with c=10,6,8 respectively. In particular a single terminal 1 can be reset.
- A0,B0,C0,D0,D0,D1,B1 on Q(k,00...) extends to P(b+2k+4), cost 7.

As in [0LC counter proof](Raw45R1A0LC-counter-proof.md), T(0)=0, T(m+1)=2T(m)+r(m)+2. Then Q(0,(11)^m R) -> Q(m,R) in T(m). A drain of P(N) (N>=b+1) clears its rightmost one and takes N-1+c-b steps, reaching Q(0,1^(N-1-b) 0...). Put h=floor((N-1-b)/2). If N-1-b is even, count h then overflow, yielding P(N+3) at cost N-1+c-b+T(h)+7. If it is odd, count h to the terminal single one, yielding P(N-1) at cost N-1+c-b+T(h). In either case the parity flips. Combining the two consecutive phases from any even N>=4 yields P(N+2) at positive cost. Each argument uses only defined rows. This simultaneously covers all three tables by the existing padded counter and unary sweep lemmas.

## B. A defect counter with three recursive traversals

Literal table:
```
1RB1LC_1RC1RA_0RD0LE_1LD1RB_0LF1LE_0RC---
```

Here Q(k,W) uses b=2. Also define J(k,W) as the same configuration in state C. Write I=11, Z=01, X=10. With arbitrary untouched right tail R the following identities hold:

1. Q(k,01R) -> Q(k+1,R) in 2; Q(k,00R) -> J(k+1,R) in 2.
2. Q(0,1R) -> Q(0,0R) in 16. The exact state-symbol word is A1,C1,E1,E0,F0,C0,D1,B0,C1,E1,E1,E0,F0,C0,D1,B1. The turn writes/restores the two fixed left ones and never reads R.
3. For k>=1, Q(k,1R) -> Q(0,I^(k-1) X 1R) in 2k+8: A1,C1 clear the preceding one, E1 sweeps the remaining 2k+1 ones, E0,F0,C0,D1,B1 return after the fixed pair. This leaves the current 1 unchanged and clears the last bit of the preceding digit.
4. J(k,1R) -> Q(0,I^k 0R) in 2k+8: C1 clears the scanned 1, E1 sweeps 2k+2 ones, and the same five-step turn consumes two fixed ones.
5. Q(k,00...) -> P(2k+6) in 7 (same overflow as ordinary countdown).

These identities imply the **simultaneous arbitrary-tail induction**
```
Q(0,I^m R) -> Q(m,R) in T(m)
Q(0,I^(m-1) X R) -> J(m,R) in T(m), m>=1
T(0)=0, T(1)=18,
T(m+1)=3 T(m)+4m+18  (m>=1).
```
For m=1 use identity 2 and the appropriate two-step put (1).
For induction, process m full I digits using the first statement; let the last digit be either 11 or 10 (first bit 1). Apply identity 3 at k=m, obtaining Q(0,I^(m-1) X 1bR). The second inductive statement reaches J(m,1bR). Apply identity 4, reaching Q(0,I^m 0bR). Process m I digits again by the first inductive statement; the final put selects Q if b=1, J if b=0. Cost 3T(m)+(2m+8)+(2m+8)+2. No examination of R.

For even N=2n+4, the P(N) entrance is A1,C1, N-2 E1 transfers and E0,F0,C0,D1,B1, cost N+5. It leaves Q(0,I^n 01 blank). Count T(n), put2, overflow7. Hence P(N)->P(N+4) in N+14+T(n). Iteration proves nonhalting, including all completions of the F1 hole.

## C. A three-cell binary counter with fixed A boundary

Literal table:
```
1RB1LC_1RC1RA_0RD0RE_1LD1RB_---0RF_0RC0LD
```

Let A(W) be state A with exactly four left ones and right word W. Digit I=111, Z=011. The first three moves A1,C1,E1 reach F scanning the first bit of W, with left two zeros (before scanned bit) followed by two ones. For each low zero digit, F0,C1,E1 transfers its three cells to the left as 000, reaching F on the next digit. This packet is valid for arbitrary left and right tails. For the first I digit after k low zeros, F1 clears its first bit, enters D on the left, then 3k+2 D0 moves restore the zero prefix to ones; D1,B1 return to A at the fixed boundary. Thus
```
A(Z^k I R) -> A(I^k Z R) in 6k+8.
```
If all k digits are zero and the remaining tape blank, F0,C0 enter D one cell beyond the right boundary. Its left sweep restores the zeros including three new cells, then D1,B1 return to the fixed A boundary:
```
A(Z^k blank) -> A(I^(k+1) blank) in 6k+12.
```
For arbitrary suffix R, induction now yields A(I^m R)->A(Z^m R) with S(0)=0 and S(m+1)=2S(m)+6m+8: clear m digits, carry at position m, clear the restored m digits again. Blank entry is A(empty), then S(m)+6m+12 advances from A(I^m) to A(I^(m+1)). All iterations use only defined rows, never E0.

The five exact representative tables are the entire hard list in the saved 1LC discovery. Their E/F conjugates inherit nonhalting via the source permutation theorem. All five representatives are formalized in `Raw45D2R1A1LCCounter.lean`, `Raw45D2R1A1LCTernary.lean` and `Raw45D2R1A1LCThreeCell.lean`. The three-cell proof uses exact arbitrary-tail carry and overflow identities and an inductive countdown. `generate_depth2_r1a_siblings.py 1LC` binds each source theorem to its independent frozen literal by kernel equality and includes all E/F conjugates. The complete source audit closes this five-hole parent; it does not close the six-hole B1=1RA ancestor or decrement the canonical roster.