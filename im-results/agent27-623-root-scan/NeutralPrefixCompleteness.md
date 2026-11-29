# Exact neutral-prefix language and sharp uniform budget for #623

**Agent 27, 2026-11-29.** The all-length completeness conjecture in [Agent 8's Catalan-neutral theorem](../agent8-623-survival-density/CatalanNeutral.md) and [Agent 49's Eleven81 note](../agent49-parity623/Eleven81.md) is true. This is a complete mathematical argument from the already source-certified exact six flat-drain equations. A generic Lean 4.36.0-rc2 implementation of the two-path invariant, sharp floor necessity, endpoint necessity, four-test equivalence, and matching-parity equivalence has compiled locally with only propext, Classical.choice, Quot.sound. The authentic Cryptids import adapter is the next verification step. This result does not settle the blank root or reduce Canonical37.

## Theorem

Let w be a finite least-significant-first ternary word of length L, r its ordinary value, M=3^L. Follow the reference (h,c,Q) from (0,0,0) ignoring the zero-budget exception, where c is the signed carry, h the first-counter displacement, Q the sum of charges. For input digit x, put v=(x+c) mod 3 and j=floor((x+c)/3) using Euclidean division.

| v | new h | new c | added Q |
|---|---|---|---|
| 0 | h+1 | j-1 | 0 |
| 1 | h-1 | j | 4 |
| 2 | h-1 | j+1 | 2 |

All carries are in {-1,0,1}. Define K(w)=max(0,-min_i(h_i+c_i)), including both endpoints. For any A,C>=0, the following are equivalent:

1. For all a>=A, b>=1, d>=0, the exact original drain satisfies
   B(a,M*b+r,d) = B(a,b,d+3*((M-1)*b+r)+C).
2. The same identity restricted to a congruent to b modulo 2.
3. K(w)<=A and (h_L,c_L,Q_L)=(0,0,C).
4. The identity with d=0 for only four pairs (a,b): (H,1),(H,2),(A,3),(A+1,3), where H=max(A,L+2).

For an endpoint-neutral word, K is the **exact least uniform starting budget**. A word with nonzero endpoint displacement or carry cannot be neutral on any upper budget ray. Consequently, for A=0 and L=2n, Agent8's R_n is exactly the full neutral language, not merely a sufficient subclass. Its count is the already-proved sum from j=0 to n of 2^j Catalan(j). The stronger parity-restricted universal identities do not enlarge the language. No assertion is made that a particular isolated low budget with a failed floor necessarily fails: the sharp theorem concerns uniformity over all a>=A.

## Proof: simultaneous floor invariant

The original exact drain equations (Agent49FlatDrainSource) have charges 0,4,2 for the ordinary three residue steps, and charge 1 for residue 2 at zero budget. Residue 1 at zero budget fails. For b>=1 every low-word step has block argument at least 2: before consuming a digit the unadjusted remaining value is >=3 and carry >=-1.

For an actual starting budget a, translate reference heights by a. If every shifted k=a+h+c has been nonnegative so far, the actual prefix state is either aligned (budget a+h, carry c, accumulated charge Q), or the sole pending discrepancy (reference a+h=-1,c=1, actual budget 0,carry 0,charge Q-1). The latter occurs precisely when the residue-two zero-budget exception diverges by one carry. From this discrepancy the only legal next digit with k>=0 is 2. The reference takes residue zero; the actual takes residue two with budget zero, and both synchronize to budget 0,carry 0,charge Q. These assertions also follow immediately by the nine-entry digit/carry table. Therefore a nonnegative shifted path ending with h=c=0 gives exactly the stated transport, including a subsequent failure, by summing charges.

Conversely assume a first violation of k=A+h+c>=0. Up to this point the actual runs starting at A and A+1 both satisfy the invariant. There are only four crossing cases, because k changes according to Agent8's published carry table:
- carry 0, digit 1, k=0: starting budget A is aligned at zero and fails at residue one.
- carry +1, digit 1, k=0: the A-run is pending; its actual digit 1 is residue one at zero, hence fails.
- carry +1, digit 0, k=1: the A-run is aligned at zero and residue one fails.
- carry +1, digit 0, k=0: the A+1-run is aligned at zero and residue one fails.

Thus **one fixed member of {A,A+1} fails within the word for every positive suffix b**. The unprefixed suffix 3 succeeds at all budgets: B(a,3,d)=D(a+1,d+9). So the last two of the four tests force K<=A. For the matching-parity version choose suffix 3 for an odd failing budget and 6 for an even one; both succeed at every budget (B(a,6,d)=D(a,d+22)).

## Proof: endpoint and charge necessity

For a>=L+2 the reference path is aligned everywhere and the residual budget u=a+h_L>=2. After the prefix, the residual block count is b+c_L. In charge coordinates define D(a,b)=(output budget, excess above 3b), or none. At u>=2 the exact code values for residual b=0,1,2,3 are (u,0),(u-1,4),(u-2,6),(u+1,0). The prefix output in charge coordinates is D(u,b+c_L) with Q_L added.

Compare the two proposed neutral tests at b=1,2. If c_L=-1, the charges would require Q_L=C+4 and Q_L+4=C+6, contradictory. If c_L=1, they require Q_L+6=C+4 and Q_L=C+6, contradictory. Therefore c_L=0. The first-coordinate equality at b=1 then forces u=a, so h_L=0; the charge equality forces Q_L=C. The two tests may use different sufficiently large budgets, so choose odd/even budgets respectively for the matching-parity version. This proves the necessity claims. Sufficiency was proved by the invariant above, and the universal identity trivially implies the four tests.

## Relevance

This gives a complete recognizer of all exact neutral contractions at arbitrary lengths and thresholds, including the parity domain of the actual canonical root branches. It also provides explicit counterexamples to any false proposed uniform contraction rather than relying on bounded random sampling. The new result closes a repository conjecture and permits exact neutral-word acceleration and inversion without leaving unclassified word classes. It is an intermediate component theorem: a separate proof must connect it to every actual D(0,7) return or exclude every fatal ancestor branch. Do not count it as a complete source-root decision.
