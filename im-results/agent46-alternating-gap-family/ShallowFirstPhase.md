# Complete shallow clean first-phase partition

For the nine alternating-gap machines and arbitrary natural numbers m,x, consider the prepared canonical gap word E(m,x)=20 3^m 4 3^x 2. **None halts before its first even return.** Exactly three variant/parameter triples have an infinite odd phase; all others have a finite first even return.

| F0 | m | x | Odd returns before entering 3^n 20 | n |
|---|---:|---:|---:|---:|
| 0RB | 8 | 0 | 24 | 29 |
| 1LA | 5 | 1 | 16 | 20 |
| 1LA | 7 | 0 | 20 | 25 |

The middle row was previously known. The other two are additional prepared nonhalting rays, not blank-start decisions. This theorem also covers the zero deepest counter, unlike ordinary inner funding.

## Unbounded outer counter

For x>=1 and m>=9 the full clean clock of [BorrowedCounters.md](BorrowedCounters.md) applies, giving a first even return after 24 canonical returns. For x=0 the suffix V=42 has the following common trajectory, independent of F0:

    42 -> 3202 -> 33201 -> 333200 -> 3333212 -> 3^7 2 -> 20 3^8 2

The first five returns are odd; the last is even. The corresponding leading lengths are 0,1,2,3,4,7, hence the maximum of 3j+1-ell_j is 9. By the signed lifting lemma, m>=9 lifts all five odd returns and the even event, with exact endpoint

    E(m,0) -> (29 canonical returns) 20 3^33 4 3^(m-8) 2.

Indeed the lifted leading exponent is 6*5+3=33; shift the child's even suffix 3^8 2 by m-3*5-1=m-16. The resulting exponent m-8 is nonnegative. Every successful return is covered by the same prefix laws; no F0 gate occurs. This exhausts m>=9.

## Bounded outer counter, unbounded inner counter

For each of 9 variants and m=0,...,8, partition x into 0, 1, and 2+N (N arbitrary nonnegative). The resulting 243 initial languages are exact regular languages (the last has a 3-loop).

Use the finite scanner/decoder transducers of [OddRank.md](OddRank.md) and [OddRankExtended.md](OddRankExtended.md). As in the funded LC proof, detect F1 separately on the deterministic scan product with coaccessible input states, detect even exits on the even decoder product, and propagate the complete odd image with leading 3 symbols stripped. Before each iteration, remove precisely the singleton stripped word 20, recording ray reachability. This is sound because the common elementary law S(3^n20)=3^(n+1)20 proves infinitely many successful odd returns without F0 or F1. Do not remove any other word.

All 243 languages exhaust in at most 27 image rounds after this ray removal. None flags halt; 240 flag even and not ray; the three singleton exceptions flag ray and not even. Thus every parameter, including arbitrarily large x, is classified, without a sample cutoff. The executable [shallow-phase.js](shallow-phase.js) and [receipt](shallow-phase-certificate.json) reproduce this partition. Exact unstripped traces to the three rays give the leading exponents in the table. The image engine checks alphabet closure and throws on an unclosed language rather than asserting safety.

This supplements the arbitrary-depth ordinary-funded theorem with all depth-one configurations, including underfunding. It does not show that an authentic blank orbit reaches one of the prepared rays, or that successive even endpoints stay in any proved safe domain. The proof is at the established paper-level canonical interface, not Lean source acceptance.
