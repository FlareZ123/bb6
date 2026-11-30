# Raw55 E1=1LF, F0=1LB leaf 2266: unbounded counter and sweep

**Claim (paper proof, not yet Lean/source accepted).** All completions of the exact partial table
`1RB0LA_1RC1RA_0RD0RB_1LD0RE_1RF1LF_1LB---`
are nonhalting. The unknown F1 is never read. This is one of the two previously unclassified exact LF1LB leaves, not a complete child Cover and not a Canonical37 decrement.

## Notation and section invariant

Write `q(L,R)` with L the nearest-first strictly left word, R the nearest-first scanned-inclusive right word. At a finite word's outer end are infinitely many blanks. Concatenation is juxtaposition; all powers below are word powers. A cap with explicit L,R prefixes applies to arbitrary uninspected tails X,Y: `q(LX,RY) -> q'(L'X,R'Y)`. Every cap below stays within its specified cells until the final configuration; an endpoint may be the first cell of an untouched tail.

Define
- `S(n,T)=A((1110)^n111, 0^11 T)`;
- `O` words: nonempty strings of blocks 00000 and 00011, ending in 00011;
- `E` words: `(11000)^k1111` or `(11000)^k11110 W` with W an O word, k>=0.

The blank run reaches S(0,1111) at exactly 132 transitions with head at its initial position. The word induction below establishes:
1. `S(n,(11000)^k1111) -> S(n+1,(00000)^k00011)`.
2. `S(n,(11000)^k11110 W) -> S(n+1,(00000)^k00011 W)`.
Both take `172+36n+36k` moves.
3. `S(n,(00011)^k)` for k>=1 maps to `S(n+1,(11000)^k1111)`.
4. `S(n,(00011)^k00000 W)` with W an O word maps to `S(n+1,(11000)^k11110 W)`.
Both take `168+36n+24k` moves.

Each O word has exactly one decomposition in 3 or 4 by its maximal initial run of 00011 blocks. Thus the union E/O is forward invariant, alternating at every return. All return lengths are positive.

## Local caps

All caps have arbitrary protected tails except that the bottom cap consumes a single explicit blank. The third and fourth columns give the resulting strict-left and scanned-inclusive right prefixes. State A unless explicitly noted.

| Input L | Input R | Output L | Output R | State change | Moves |
|---|---|---|---|---|---:|
| empty | 00000000000 | empty | 10110000000 | A to A | 10 |
| 1110 | 1011 | empty | 00000011 | A to A | 4 |
| 1110 | 0000 | empty | 00000011 | A to A | 14 |
| 0 | 0000 | 10111 | empty | A to A | 20 |
| empty | 0011 | 1011 | empty | A to A | 4 |
| 10 | 00110000000 | 01 | 11001111000 | A to E | 36 |
| 011110 | 1 | empty | 0000001 | E to A | 8 |
| empty | 00 | 11 | empty | A to C | 2 |
| empty | 11001111000 | 10111111110 | empty | C to A | 37 |
| 10 | 11000 | 1011111 | empty | A to A | 31 |
| 10 | 11110 | 1111 | 111 | A to A | 22 |
| 10 | 00011 | 1011110 | empty | A to A | 9 |
| 10 | 0000 | 1 | 11111 | A to A | 21 |
| empty | 0000 | empty | 1011 | A to A | 10 |

The independent [cap checker](raw55_lf1lb_2266_caps.js) evaluates these finite identities on a sparse tape, rejecting any access outside the explicit input prefixes or to the unknown transition. It also checks the blank entry. Arbitrary tails follow because no read or write touches them during each cap. The only other primitive fact used is A1: erase 1, move left, stay A. Iterating it erases any known finite run of ones and stops at the preceding cell.

## Left sweep (all n and arbitrary T)

Start at S(n,T), extend the left finite word by one explicit blank to write it as (1110)^(n+1), followed by an infinite zero tail.

Apply the first cap, then the 4-step left entry. This yields A((1110)^n,0000 0011 0^7 T), with blank left tail. Apply the 14-step downward cap n times; each consumes a left 1110 and inserts 0011 after the leading 0000. At the bottom apply the 20-step cap, consuming one more blank. Apply the 4-step upward cap n times. The result is A((1011)^n10111,0011 0^7 T), equal to A(10(1110)^n111,0011 0^7 T) by rotation. The total to here is 10+4+14n+20+4n = 34+18n.

The 36-step middle cap produces E(01(1110)^n111,11001111000 T).
Use the 8-step second entry (with one explicit terminal blank in the left word), then the same n downward caps, bottom cap, n upward caps, and 2-step exit. The two zeros left over after the framed 0000 prefix are exactly those read by the exit. It leaves C(11(1011)^n10111,11001111000 T), which is C((1110)^(n+1)111,11001111000 T). The second sweep costs 8+14n+20+4n+2=30+18n. Thus the entire left stage costs 100+36n. Both sweeps return the head to its original position.

## Right sweep: E to O

Let L denote the unchanged left word after the left stage. The 37-step right entry gives A(10 1^8 0 L,T). More generally use a carry frame A(10 1^j 0 L,T).
The 31-step cap consumes one 11000 and increases j by 5. After k such caps, j=8+5k. The 22-step cap consumes 11110 and gives A(1^(j+4) 0 L,111 Y), where Y is the rest. In the terminal E case the fifth symbol is the implicit blank and Y is all blanks. Apply A1 j+5 times to erase the scanned 1 and the j+4 left ones, stopping at the sentinel 0. The output is A(L,0^(j+6)11 Y). Since j=8+5k, this is S(n+1,(00000)^k00011 Y). The right stage costs 37+31k+22+j+5=72+36k. This proves maps 1 and 2.

## Right sweep: O to E

The same 37-step entry gives A(10 1^8 0 L,T). Each 9-step cap consumes 00011 and inserts 11110 immediately behind the leading 10. After k copies, the frame is A(10(11110)^k1^8 0 L, T'). If T' is nonempty it begins 00000; otherwise it is implicit blank. In either case apply the 21-step cap to the first four zeros, yielding A(1(11110)^k1^8 0 L,11111 Y), where Y is the untouched remainder (a zero followed by W, or all blanks).

For k=0, apply A1 exactly 10 times (scanned 1 plus nine left ones), stopping at the sentinel; the result is A(L,0^11 1111 Y).

For k>=1, apply A1 six times, stopping at the first zero marker. The resulting frame has right prefix 0^7 followed by U=1111 Y, and left word (11110)^(k-1)1^8 0 L.
At each marker the 10-step pop cap changes the first four zeros to 1011, preserving the remaining three zeros and U. If another marker remains, apply A1 five times (scanned one plus four left ones). This gives right prefix 0^7 11000 U at the next marker. Hence induction consumes each marker and prepends one 11000 to U. At the last marker, apply A1 nine times instead (scanned one plus eight left ones), stopping at the sentinel and yielding A(L,0^11(11000)^k1111 Y).
The right cost is 37+9k+21+10 when k=0; for k>=1 it is 37+9k+21+6+10k+5(k-1)+9. Both simplify to 68+24k. This proves maps 3 and 4.

## Consequence and remaining source gate

Induction on epochs gives arbitrarily long defined runs of the partial table from the blank tape. Determinism implies F1 is never queried, so every filling of F1 is nonhalting. No finite-run extrapolation is needed. The checker additionally tested 128 complete epochs as a diagnostic only; the mathematical quantifier is supplied by the cap/word induction above.

The source-level integration still needs the exact zipper lemmas (including blank-tail representation or explicit padding), a proof that the partial table is the exact partition leaf 2266, and the original-source Cover gate. No source acceptance is asserted. The remaining LF1LB leaf 156 is not decided by this theorem. Raw55 and BB(6) remain open.
