# Raw132 LC/0LE residual 1106: synchronized two-sided binary increment

**Claim (paper proof against original transitions, Lean acceptance pending).** The literal `1RB1LF_1RC0RB_0RD1RA_0RE0LE_1LC---_1LA0LF` is nonhalting for every filling of E1. Its authentic orbit implements a synchronized binary counter on both sides of a fixed head. This supplies the remaining paper-level mathematical proof among the five D1=0LE hard audit residuals in LC-residuals.tsv; it does not yet supply a compiled child Cover.

## Exact authentic entry

After 52 transitions the head is A at physical cell -2. Take this as relative origin. The exact primitive queries, broken at times 16 and 26, are
```
A0 B0 C0 D0 E0 C0 D1 E0 C0 D1 E0 C1 A1 F1 F1 F0
A0 B1 B0 C0 D1 E0 C1 A1 F1 F0
A1 F0 A0 B1 B1 B1 B0 C1 A0 B0 C0 D0 E0 C0 D1 E0 C0 D1 E0 C1 A1 F1 F1 F1 F1 F0
```
The nonblank cells relative to the hub are exactly -2,1,6. No E1 query occurs.

For a finite nonnegative integer n, let b_j be its binary digits, least significant first and padded by zeros indefinitely. Define two configurations H(n), J(n), each in A at the hub:
- left tape nearest-first consists of pairs 0 b_j (ones at relative -2j-2 iff b_j=1);
- right tape including current cell begins with prefix 0100 for H, or 1101 for J, followed by triples 00 b_j (ones at relative 6+3j iff b_j=1).

The genuine entry is H(1).

## Exact arbitrary-width return theorem

For every n>=0, write k for the number of initial 1 bits in its binary expansion (finite due to blank padding). Then
```
H(n) --16--> J(n) --(26+10k)--> H(n+1).
```

H to J is the fixed 16-query trace
```
A0 B1 B0 C0 D0 E0 C0 D1 E0 C0 D1 E0 C1 A1 F1 F0
```
The right triples begin with two zeros, so this trace does not depend on b_0 or later digits; it only changes prefix 0100 to 1101 and leaves the left side untouched.

For J to H:

1. Starting with A1, repeat `A1 F0` exactly k+1 times. Each pair writes a 1 in the separator zero immediately to the left of the current digit and moves to the next digit two cells left. It ends at relative -2k-2, the first zero left digit b_k. The entire run immediately right of this zero, through relative 1, now consists of 2k+3 ones. Execute `A0 B1^(2k+3) B0 C1`. A0 sets b_k; B1 erases that whole run, resetting every lower left digit and its separator to 00. B0 C1 fills relative 2,3 and puts A at relative 4, with relative cells 0,1 blank. The left tape is already the encoding of n+1, the right triples still encode n. Total cost 2(k+1)+1+(2k+3)+2=4k+8.

2. At relative 4, repeat `A0 B0 C1` k times, replacing the k leading 001 triples with 111 and moving A three cells right each time. It ends at x=4+3k, the first zero triple. The next triple begins with two zeros, so the fixed trace
```
A0 B0 C0 D0 E0 C0 D1 E0 C0 D1 E0 C1 A1
```
ends in F at x+1, with x+2 set to 1. Every cell from relative 2 through x+1 is now 1. Run F1 exactly 4+3k times to clear that interval, reaching F at relative 1 (blank); F0 writes its 1 and moves left to A at relative 0. The lower k right triples are now 000, the next is 001, and all later triples were untouched. This exactly restores H(n+1), with cost 3k+13+(4+3k)+1=6k+18.

The two scans are through explicitly known bits, not approximated windows; the infinitely padded zero digits ensure termination of each individual carry. All E queries are E0. The return theorem works for every finite n and arbitrary higher binary digits. It implies arbitrarily long assigned-transition runs by induction, so the genuine blank-start machine never halts for any compatible filling.

## Closed authentic primitive clock

Let p(n) be the number of 1 bits of n. The 42+10k step increment cost implies
```
T_H(n)=52n+10-10p(n), n>=1
T_J(n)=T_H(n)+16.
```
Indeed T_H(1)=52 and k is the 2-adic valuation of n+1; incrementing flips k ones to zero and one zero to one, so p(n+1)-p(n)=1-k. The formula therefore satisfies the exact recurrence. In particular this orbit realizes every synchronized counter value n>=1, not a bounded simulation or a growth fit.

## Reproduction and assembly

`node check_dual_counter.cjs` checks the authentic 52-transition entry and both exact phase returns for 8,192 successive positive integers, including all carry depths 0..13. It also checks the primitive clock against the accumulated return costs. These finite checks are diagnostics; the arbitrary-width proof above establishes the theorem.

Together with PairCounter.md (2551), TernaryCounter.md (2485/2552) and OctalCounter923.md (923), all five D1=0LE ledger hard leaves have paper proofs. The next edge is original-source Lean acceptance and exact graft into the existing D1=0LE packed audit tree. Do not count a complete six-hole child, Raw132 parent or Canonical37 decrement until those proofs and receiving root are accepted.
