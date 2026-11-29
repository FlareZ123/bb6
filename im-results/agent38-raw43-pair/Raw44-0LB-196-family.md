# Raw44 B1=0LB residuals 196, 173, 199, 200: shared two-phase block sweep

**Paper proof:** each of the following exact partial tables has an infinite blank-tape run avoiding all of its holes. These are four distinct leaves in Agent16's existing 0LB partial pump miss bank. Their physical completion masses are 15,625 + 625 + 625 + 625 = 17,500, not a global roster decrement.

| ID | Literal | Missing slots | Blank entry |
|---|---|---:|---:|
| 196 | `1RB1LD_1RC0LB_0RD0RE_1LD1LB_---1RA_------` | E0, F0, F1 | 1631 |
| 173 | `1RB0LF_1RC0LB_0RD0RE_1LD1LB_---1RA_---1RD` | E0, F0 | 1839 |
| 199 | `1RB1LF_1RC0LB_0RD0RE_1LD1LB_---1RA_---1LB` | E0, F0 | 1631 |
| 200 | `1RB1LF_1RC0LB_0RD0RE_1LD1LB_---1RA_---1LC` | E0, F0 | 1839 |

Use exact zipper coordinates (q,l,r), l includes the scanned cell and extends left, r excludes the scanned cell and extends right. Words concatenate by juxtaposition. Define

```
P = 1000111000111000111000000111
U = 00111
V = 110
W = 11110
K = 11111111011111011111011111
C = 11101110
D = 000001110
T = 11111
```

Define A(k)=(E,101,P U^(k+2) C V^k T), B(k)=(E,101,P U^(k+2) D V^(k+1) T), k>=0.

The following six exact finite identities hold for all four literal tables, for arbitrary untouched finite tails L,R. Their costs depend on the table: "fast" means 196/199, "slow" means 173/200.

| Input | Output | Fast | Slow |
|---|---|---:|---:|
| E,101,P R | E,10 K,U R | 165 | 193 |
| E,10 L,U R | E,10 W L,R | 9 | 11 |
| E,10 L,U C R | B,L,111 D V R | 46 | 54 |
| E,10 L,U D R | B,L,111 U C R | 32 | 34 |
| B,W L,111 R | B,L,111 U R | 9 | 9 |
| B,K,111 R | E,101,P R | 45 | 45 |

The checker `check-raw44-0lb-196-family.cjs` executes each identity with opaque L/R, rejecting any unknown read or hole, and checks exact resulting zipper words. Hence each identity extends to arbitrary tails, not just sample configurations.

From A(k), first apply the first rule, then the second k+2 times. This gives E,l=10 W^(k+2) K,r=U C V^k T. Apply rule 3. Now B,l=W^(k+2)K,r=111 D V^(k+1)T. Apply rule 5 k+2 times, then rule 6, giving B(k).

Similarly from B(k), rules 1 and 2 give E,l=10 W^(k+2)K,r=U D V^(k+1)T. Apply rule 4, then rule 5 k+2 times and rule 6. The result is A(k+1). The ordinary costs, with n=k+2, are:

- Fast: A(k) -> B(k) costs 18n+256; B(k) -> A(k+1) costs 18n+242.
- Slow: A(k) -> B(k) costs 20n+292; B(k) -> A(k+1) costs 20n+272.

Direct exact execution from blank reaches A(0) at the entry time shown for each literal. Both phases have positive cost. Induction over k therefore proves arbitrarily long defined blank prefixes and never queries any missing slot. The result applies to *every* completion, including a completion assigning halt at one or more of the holes.

Reproduction: `node check-raw44-0lb-196-family.cjs` checks 24 exact opaque-tail rules, four authentic entries and 240 sample phase returns. The unbounded conclusion rests on the finite identities and induction. The proof is a paper-level closure of these four cylinders, pending Lean source acceptance and parent integration.
