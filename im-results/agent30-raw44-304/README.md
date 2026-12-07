# Raw44 leaf 304 — exact C-return reduction
Literal: `1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1RF_0RC1RA` (E0 unassigned). The objective is to prove that E0 is never queried on the authentic blank orbit. This is a new reduction, not a closed leaf, Cover, or global bound.

At state C let L exclude the scanned cell, R include it; both are near-first words with implicit zero padding. Entry after 2 primitive steps is (11, empty). Below juxtaposition concatenates words. For n>=2 unless stated otherwise:

| Input | Output | Cost |
|---|---|---|
| (L,01X) | (1L,1X) | 3 |
| (L,1^n 0 X), n even | (0 1^(n-1) 0 L,X) | n+1 |
| (L,1^n 00 X), n odd >=3 | (1^(n+1) 0 L,X) | n+2 |
| (L,1^n 01 X), n odd >=3 | (1L,0^(n+1) X) | 2n+3 |
| (0^k 1^m 0Y,00X), m>=1 | (1Y,0^(m-1) 1^(k+3) X) | k+m+4 |

A leading singleton (L,10X) enters E0 after one primitive step. The partial-machine run fails on the following query, not necessarily a halt in every completion. If R starts 00 and L is all zero, D0 runs forever. The latter is excluded by the left invariant below. These are exhaustive first-return alternatives modulo padding; each listed successful branch has no intermediate C. The Lean file proves the exact finite-word primitive-step equalities for arbitrary tails using SweepPumping, including entry and singleton. Original-source Lean 4.36.0-rc2 closure passed in [run 47893977135](https://github.com/FlareZ123/bb6/actions/runs/47893977135), at commit cb0cfd089d16cb86af2f47d2087e9f6a85605066; the workflow explicitly audited the doubleZero theorem. All seven identities compiled. Padding transport, invariant induction, and universal orbit avoidance remain separate obligations.

## Left invariant (mathematical proof)

Encode L as nonempty run tokens (g,m) for 0^g1^m, m>=1, ignoring trailing zeros. The first gap g is 0 or 1, and g=1 implies odd m. Subsequent gaps are 1 or 2, and g=2 implies odd m. Entry is (0,2). Pushing 1 either increments the first run with g=0 or prepends (0,1). The even branch prepends (1,n-1), odd, and increases the previous leading gap by one. The odd-00 branch prepends (0,n+1) and likewise increases the previous leading gap. The double-zero branch removes the first token and one zero of the next gap; if the next gap was 1, the new 1 merges with its run, otherwise its remaining gap is 1 and its run was odd. If no next run exists, the resulting L is a singleton. This proves closure at every successful C-return and nonemptiness. In particular k is always 0 or 1 in the double-zero rule; k=1 forces m odd. Therefore new right runs inserted by this rule have length 3 or 4, with the length-4 insertion preceded by an even number of zeros.

## Remaining safety problem

The only operation that can create a singleton right run from an initially singleton-free right tape is the odd-01 rule consuming the first bit of a following length-2 run. The new singleton is preceded by n+1 even zeros and may be repaired before the head reaches it. Thus singleton creation alone is not a verdict. A right-only grammar with nondeterministic left parameters respecting the leading invariant is not sufficient. A joint left/right invariant or a verified exact macro orbit certificate is required.

The initial 200,000 primitive steps yielded 28,534 C configurations and 28,533 successive return comparisons against an independent macro interpreter, with identical configurations and costs. No singleton anywhere in R was observed. This is a regression test, not the proof. Finite macro-level FAR searches with exact fixed-width summaries (up to 16 bits, cap 500,000) did not close. Do not mistake capped search for proof or disproof. Existing Agent16 prepared crossing families do not supply the missing authentic-orbit result.
