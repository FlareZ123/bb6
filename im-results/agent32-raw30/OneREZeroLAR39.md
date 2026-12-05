# Raw30 / C1=1RE / E0=0LA / row39: a three-residue stack grammar

Exact table `1RB0LE1RC1LE0RD1RE1LB---0LA0RF1RD1RC`; D1 absent. **Original-source Lean accepted:** [run 47497516763](https://github.com/FlareZ123/bb6/actions/runs/47497516763), source 717acc7e7893016282e0b8689b36d224f13af594, artifact 15922969166 sha256:117910b28cccd7b71946d595d5f979a476b0f82e2c5218229f806e22c99eec6d. This is a local cylinder, not a parent Cover.

Write Z(q,L,R) for the nearest-first zipper, L includes the current cell. Trailing zero padding is implicit. Let P=110 and S(n,W)=Z(F,00W,01^(2n)). At primitive step 9 the authentic blank orbit reaches S(0,11).

## Exact macro rules
For every n,j>=0 and arbitrary untouched tail X, the following are exact in the zero-padded tape model.

| Input | Output | Cost |
|---|---|---:|
| S(n,11X) | S(n+1,X) | 6 |
| S(n,10110X) | S(n+1,111X) | 16 |
| S(3j,0X) | S(0,P^(2j)111X) | 8+6j |
| S(3j+1,0X) | S(0,0P^(2j)111X) | 13+6j |
| S(3j+2,0X) | S(0,10P^(2j+1)111X) | 19+6j |
| S(3j+1,1) | S(0,P^(2j+1)1111) | 16+6j |

The following opaque-tail kernels prove the table; their literal steps do not query D1.

| From | To | Cost |
|---|---|---:|
| F,0011X,0Y | F,00X,011Y | 6 |
| F,001011X,0Y | F,00X,00011Y | 8 |
| F,000X,00011Y | F,00111X,011Y | 8 |
| F,000X,0Y | C,111X,1Y | 6 |
| C,1L,111R | C,1101L,R | 3 |
| C,1L,10000Y | F,001L,000Y | 2 |
| C,1L,1110000Y | F,0001L,0000Y | 7 |
| C,1L,111110000Y | F,00101101L,00Y | 13 |
| F,00100X,0Y | C,1111X,11Y | 11 |

The C kernel repeats k times, consuming 3k right ones and replacing left 1L by 1(101)^k L = P^k 1L, by induction. After the zero entry there are 2n+1 right ones, so k=2j leaves 1,3,5 ones in the three residues; the three finish kernels give the listed words and costs. The terminal entry has 2n+2 right ones, hence k=2j+1 leaves one when n=3j+1; the first finish gives the terminal rule. Zero padding supplies the four zeros when required, without changing the physical tape.

## Closed invariant
For residues r modulo 3 define Safe(r,W) inductively by the following finite grammar.
- Safe(r,empty) for all r; Safe(1,1).
- Safe(r+1,X) implies Safe(r,11X).
- Safe(1,1X) implies Safe(0,0X).
- Safe(0,X) implies Safe(1,0X).
- Safe(1,X) implies Safe(2,0X).
- Safe(r+2,1X) implies Safe(r,10110X).

Use the invariant Safe(n mod 3,W). The pair and special rules preserve it directly; for the latter, apply the pair constructor to Safe(r+2,1X). Two closure lemmas follow:
1. Safe(0,W) implies Safe(0,PW), by the residue-one zero constructor followed by the residue-zero pair constructor.
2. Safe(r,1W) implies Safe(r,1P^2 W), since 1P^2 W=11(10110W); use the special constructor at r+1 and the pair constructor at r. Iterate for any number of copies of P^2.

For a zero at residue 0 the guard is Safe(1,1X), so the pair constructor gives Safe(0,111X), then lemma 1 gives the output. At residue 1 the guard is Safe(0,X); two pair constructors give Safe(1,1111X), lemma 2 gives Safe(1,1P^(2j)111X), and the residue-zero zero constructor gives Safe(0,0P^(2j)111X). At residue 2 the guard is Safe(1,X); two pair constructors give Safe(2,1111X), lemma 2 gives Safe(2,1P^(2j)111X), and the residue-zero special constructor gives Safe(0,10110P^(2j)111X)=Safe(0,10P^(2j+1)111X). The singleton terminal at residue 1 has Safe(0,1111) by two pairs, so lemma 1 gives its output. For the empty tail add an implicit zero: all three zero guards hold because Safe(1,1), Safe(0,empty), Safe(1,empty) are constructors.

The seed Safe(0,11) follows from Safe(1,empty). Every safe configuration therefore advances by a positive finite number of defined transitions to another safe configuration. Iteration gives arbitrarily long defined blank prefixes; D1 is never read, and every completion of that slot is nonhalting. No numerical extrapolation is needed.

The companion JS checker independently verifies the opaque kernels and 240 all-residue macro instances. It is a regression test, not the proof of the unbounded quantifier.
