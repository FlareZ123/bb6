# Residuals 122 and 207: common ternary-growth derivation

Two of the 13 pending one-hole representatives admit the same nested-transfer proof. This is a direct mathematical derivation in normalized infinite-blank tape semantics; a raw-stack Lean lift remains to be written and checked. Do not remove these from the source generator's miss roster yet.

Tables (E1 unspecified):
- 122: 1RB0LE_1RC0RA_0RD0LB_1LD1LB_0LF---_1RD1LA
- 207: 1RB0LE_1RC0RA_0RD0LB_1LD1LB_1LF---_1LB0LA

Use nearest-first stacks, left includes head, arbitrary trailing zeros represent the same tape. Write X=01, Y=10. Define P(n)=E(0 X^4, X^n 1), n≥1. Both blank runs reach P(1) after 60 steps. The entire section uses only the specified eleven transitions.

## Local transfer rules

Each identity below can be checked by stepping the displayed table; arbitrary untouched tails can be retained. Finite identity clock pairs are (122,207).

1. E(001 L,R) → E(0 L,01 R) in (6,4). This is a leftward X sweep with fixed left prefix 0.
2. A(00 L,10 R) → A(00 10 L,R) in (2,2).
3. A(00 L,01 R) → A(00 10 L,R) in (4,4).
4. E(0,01 R) → A(00,101 R) in (7,5); the left stack beyond the single 0 is blank.
5. A(00 L,11) → E(010 L,0) in (3,3), with literal raw output (the final right 0 is blank).
6. E(0101 L,R) → A(0011 L,R) in (4,6); the same steps with E(01,R) and blank left tail give A(001,R). Rule works for arbitrary right tails, including empty.
7. A(00 L,1) → E(0010 L,011) in (10,10).
8. A(00 L,empty) → E(00 L,011) in (8,8).

## Preparation

The observed and directly reproduced normalized section is E(0,X^m1) → E(X^(m+1),empty) in (2m+10,2m+8). To derive it without ambiguity, use the exact sequence starting from E(0,X^m1): the first (7,5) steps reach A(00,1 X^m1) (the original right word is retained, with an extra 1). This gives R=Y^m 11. Sweep m copies of Y by rule 2, then apply rule 5's **literal** output E(010 Y^m,0), normalizing to E(X^(m+1),empty). Total (7+2m+3,5+2m+3). Rule 4 retains the original right word and prepends a 1.

Then rule 6 followed by rule 8 gives Q(1,m-1) in (12,14), where Q(j,k)=E(0 X^j 1 X^k,X1).

## Triangular loop

From Q(j,k) sweep j left blocks by rule 1, reaching E(01 X^k, X^(j+1)1). Use rule 6 (ordinary for k≥1, blank-tail variant for k=0), then rule 3 j+1 times, then rule 7. The exact result is Q(j+3,k-1) for k≥1, and E(0 X^(j+3),X1) for k=0. The latter uses implicit zero on the left of the original tape; no E1 is queried. Total clock (6j+4+4(j+1)+10,4j+6+4(j+1)+10)=(10j+18,8j+20).

## Whole recurrence

Starting P(n), sweep four left blocks (24,16), set m=n+4, and perform preparation (2m+10,2m+8) and (12,14). Now Q(1,m-1). The m triangular iterations have j=1+3i, 0≤i<m. Their aggregate clocks are (15m²+13m,12m²+16m). The terminal E(0 X^(3m+1),X1) has 3m-3 surplus left blocks; sweep these right using rule 1. This reaches P(3m-2)=P(3n+10).

Total return clocks are 15n²+153n+400 and 12n²+126n+338. In both cases repeated returns avoid E1 forever. The remaining formal obligation is to express the normalized blank equivalence and lift the finite transfer rules to run0 on actual blank-reachable stacks (or an appropriate quotient).
