# OneREOneLD: exact hard-leaf decisions and receiving cut

The saved 1LD discovery census (47467721478) had four unclassified original manual rows (45,46,58,60). All four now have exact query witnesses or source-accepted unbounded nonhalting proofs. The entire 1LD child is **not** closed: two original finite-query rows have a second hole, so their moving descendants also require classification.

## Row 58: source-accepted four-sweep growth

Literal partial table `1RB0RC1RC0LB0RD1RE1LB0RF1LD1RA---1LE` (F0 missing). [Raw30OneREOneLDR58.lean](Raw30OneREOneLDR58.lean) proves `never` for every compatible completion. Original-source gate [47511940774](https://github.com/FlareZ123/bb6/actions/runs/47511940774) SUCCESS, pinned source ff45b4b6230d6911587256900e77a1ca0e3770b0. The gate checks the original SweepPumping bridge and standard-axiom profile. Local Lean 4.36.0-rc2 also checked the exact growth proof against the copied zipper definitions (propext, Quot.sound).

Write words nearest-first, L includes the scanned cell, R starts at its right neighbor. Let P=0001111111, Q=1110110111, U=1^11, W=00Q, Z_A=00111000111, Z_H=0000001110111. Set S0=0^11 1^7, S1=000111111110001111111, S2=000111111100011101111111, S3=000111111100011111110111111. Let B(R) denote state B with blank left and right word R.

For every k>=2 and arbitrary suffix Y, put A(k,Y)=B(P^k S0 Z_A Y), H(k,Y)=B(P^k S0 Z_H Y). Exact returns:
- A(k,Y) -> H(k+1,Y) in 232k+526 moves.
- H(k,Y) -> A(k+1,0111Y) in 232k+504 moves.
- A(k,Y) -> A(k+2,0111Y) in 464k+1262 moves.

The Lean definition uses n=k-2. The authentic seed at step 6739 is A(5,Y0) with Y0=011111110111111111110011111110001111111000111. Induction on the positive-cost two-return gives unbounded live prefixes and therefore no F0 query on the authentic orbit.

### Uniform proof mechanism

The three reusable fixed kernels, with arbitrary untouched tails X,Y, are
1. (B,empty,P P Y) -> (D,W,U Y) in 45 moves;
2. (D,W X,U P Y) -> (D,W Q X,U Y) in 30 moves;
3. (B,Q X,P Y) -> (B,X,P P Y) in 28 moves.

For each middle rule below, (D,W X,U S Y) -> (B,Q X,P T Y) in m moves. Each is a literal Lean reduction with opaque tails, not a finite-instance inference.

| S | T | m |
|---|---|---:|
| S0 | S1 | 94 |
| S1 | S2 | 124 |
| S2 | S3 | 156 |
| S3 Z_A | P S0 Z_H | 324 |
| S3 Z_H | P S0 Z_A 0111 | 302 |

Each whole phase B(P^k S Y) -> B(P^k T Y) combines entry, k-2 forward pumps, middle, k-1 backward pumps. Its cost is 58k+m-43. The first three phases preserve Z_A or Z_H as part of the arbitrary suffix; the fourth changes it and adds one P. Summing yields the stated returns. The authentic family increases k by 2 and prefixes 0111 on each full epoch. Historical finite discovery and 280 regressions are retained in [OneREOneLDR58.py](OneREOneLDR58.py); no finite trace is used to infer the unbounded theorem.

## Other original manual rows

* Rows 45 and 46 query the sole unassigned F0 slot at 2110746 and 1411912 ordinary steps respectively. [OneREOneLDLate.py](OneREOneLDLate.py) reproduces these by direct exact zipper replay. The observed successive D0/blank-left, all-ones-right lengths are 5,20,60,162,434,1164,3106. For row45 epoch times 11,105,829,5877,41525,296445,2107637; for row46 11,89,617,4103,28193,199013,1408803. These are finite query witnesses, not standalone Covers. Receiving source checker must verify the exact witnesses and weighted bound; use a conservative bound above 2110746 plus delay, e.g. 24000000.
* Row 60 `1RB0LD1RC---0RD1RE1LB1LF1LD1RE0RF1RA` has B1 missing. For q=C or E, S(q,k,R) has nearest-first left tape 1^(k+5)01110 and right R. Exact reset S(q,k,0R) -> S(C,0,0^k1R) takes 22+3k steps: 2-step entry to D, a sweep of k+4 three-step loops moving ones to right zeros, then an eight-step rebuild. A right one is consumed in one step, increasing k by one. Strong induction applies each smaller return once in ascending order to the k zeros, then consumes the one. The exact return S(q,k,0R) -> S(E,k+1,R) has cost c(k)=23+3k+sum_(j<k)c(j)=26*2^k-3. Authentic seed at step 53 is S(E,1,empty); using zero-padding equivalence gives arbitrary positive returns, hence no B1 query. [Raw30OneREOneLDR60.lean](Raw30OneREOneLDR60.lean) original-source gate [47510169710](https://github.com/FlareZ123/bb6/actions/runs/47510169710) SUCCESS, source d9de11ef6dc5bbee089d2c2f14227740a9468513, standard axioms only.

## Receiving 1LD cut caveat

Of the original 73 residuals, 42 were finite query candidates, 27 block candidates and four manual unknowns. Two finite rows have **two holes** and must be split: row36 `1RB---1RC1RB0RD1RE1LB1LD1LD0RF---1RC` queries F0 at 64600; row48 `1RB---1RC1RB0RD1RE1LB1LD1LD1RF---0RC` queries F0 at 64312. Exact local replay confirms both. Row48 F0=0LA or 1LA queries A1 at 64313; the remaining moving descendants require exact source classification. The current row58 proof removes the final original manual nonhalting conjecture but does not close these descendants. No full child/global roster decrement claimed.
