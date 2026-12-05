# Raw30 / C1=1RE / E0=0LA / row 17: mirrored binary counter

**Original-source Lean accepted:** [run 47496032104](https://github.com/FlareZ123/bb6/actions/runs/47496032104), source 0b906bcb730cd63cd463fe43f94763cdb0d7226f, artifact 15922278938 SHA256 1d24b5cf15c8ac1904f48b28a258508eb4b48df7f2cb83efced6ed966ef86df4. The exact discovery row is `1RB1LA1RC0RF0RD1RE1LB1RC0LA---0RF0LE` (E1 absent), from [0LA.json](discovery-onere-47467721478/0LA.json), row 17. Every completion is nonhalting. In particular this closes the mathematical obligation for this one-hole cylinder (25 completions under the current raw enumeration); no parent Cover or global representative decrement is claimed until the original-source proof is consumed.

## Exact return, with independent arbitrary tails

Write Z(q,L,R) for the zipper whose L includes the scanned cell, nearest-first, and R is the strict right tape, nearest-first. Each finite word has implicit zero padding. Write juxtaposition for concatenation. For every integer k>=0 and arbitrary finite binary words U,V,

    Z(F,0(01)^k00U,01(10)^k00V)
       -- 22+16k primitive transitions -->
    Z(F,0(00)^k01U,01(00)^k10V).

This is an arbitrary-tail theorem, not just a conjecture from the observed blank orbit.

Proof: the following finite local kernels can be read directly from the twelve slots. All unspecified tails X,Y are untouched:

| Initial zipper | Final zipper | Cost |
|---|---|---:|
| F,0X,01Y | C,011X,Y | 6 |
| C,0X,10Y | C,010X,Y | 2 |
| C,0X,00Y | A,11X,0Y | 5 |
| A,1X,Y | A,X,1Y | 1 |
| A,110X,Y | A,1X,00Y | 6 |
| A,1110X,Y | A,1X,001Y | 7 |
| A,10X,0Y | F,001X,Y | 3 |
| F,0X,0Y | F,00X,Y | 1 |

The fourth kernel may be read with a nonempty X; if X is empty the standard zero-padding convention applies. The sixth consists of three A1 moves and A0,B1,F1,E0; its right output is **001Y** (the two leading zeros are the erased center cells). The fifth consists of A1,A1,A0,B1,F1,E0. None of these kernels uses E1.

For completeness the exact composition is:

1. First kernel gives C,011(01)^k00U,(10)^k00V.
2. Repeat the second k times, giving C,0(10)^k11(01)^k00U,00V.
3. Third gives A,11(10)^k11(01)^k00U,0V.
4. Fourth once gives A,1(10)^k11(01)^k00U,10V.
5. Fifth k times gives A,111(01)^k00U,(00)^k10V.
6. Sixth gives A,1(10)^k0U,001(00)^k10V, using (01)^k00=0(10)^k0.
7. Fifth k times gives A,10U,(00)^k001(00)^k10V.
8. Seventh, reading the first zero on the right, followed by 2k applications of the eighth, gives F,0(00)^k01U,01(00)^k10V.

Costs are 6+2k+5+1+6k+7+6k+3+2k = 22+16k. Each repetition is justified by induction on its length; no finite truncation of k is assumed.

## Authentic blank start and all-time conclusion

Exactly 18 transitions from the blank tape reach F with scanned zero, left (including head) 001, and strict right 011, both zero-padded. Define the paired counter for an eventually-zero bit sequence b=(b0,b1,...) by L=0(0b0)(0b1)... and R=01(b0 0)(b1 0)... . The seed is b=(1,0,0,...). Every such sequence has a first zero at some finite index k. The return theorem replaces its first k ones by zero and that next zero by one, leaves all remaining bits unchanged, and returns to F at the same physical cell. This is ordinary binary increment and preserves eventual zero padding.

Inductively there are arbitrarily many successful primitive transitions from the authentic blank start, so E1 is never queried. All moving and halting fillings of E1 follow the same forever-defined trajectory. The exact epoch count gives the stronger time law: starting at counter value n>=1, the next epoch costs 22+16*v2(n+1); after reaching counter value N>=1 the elapsed time is 18+22(N-1)+16*sum_{m=2}^N v2(m) = 38N-4-16*popcount(N). (Use sum v2(m)=N-popcount(N).)

The accompanying checker verifies each finite opaque-tail kernel, the seed, and independent-tail return instances. The all-k argument is the induction above; the checker is not a replacement for that argument or for a kernel-accepted source bridge.

Lean implementation: `Raw30OneREZeroLAR17.lean` uses the existing zipper and zero-padding bridge, with a focused `OneREZeroLAR17` branch in the existing manual dispatcher. Local compilation is blocked by the truncated uploaded archive; the CI gate succeeded with ordinary axioms.
