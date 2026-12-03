# Raw132 LC/0LE residual 923: exact octal-word nonhalting and fivefold growth

**Claim (paper proof against original literal transitions; Lean not yet accepted).** Every completion of residual 923, `1RB1LB_1RC0LF_0RD1RA_0RE0LE_1LC---_0RB1LF`, is nonhalting from blank tape. Its sole hole E1 is never queried. The exact unbounded return map below gives a regular-language inductive invariant and a closed primitive clock with growth factor five. This is a local audit leaf, not a community holdout decision or a full Raw132 parent Cover.

## Source entry and word encoding

After 28 primitive queries
```
A0 B0 C0 D0 E0 C0 D1 E0 C0 D1 E0 C1
A1 B1 F1 F0 B1 F0 B0 C0 D1 E0 C1 A1 B1 F0 B0 C1
```
the machine is in A at physical cell 2, with exactly cells 0 and 1 equal to 1. Take cell 2 as relative origin, and keep the two left markers at -2,-1; all further left cells are blank. Encode right tape including current cell in little-endian triples, each octal digit i having bits i mod 2, floor(i/2) mod 2, floor(i/4). Use a finite word followed by infinitely many 0 digits, ignoring terminal zero padding. For example 4 is 001 and 7 is 111. The initial word is empty.

## Exact positive return rules

Let k count the maximal initial run of digit 4. Each such digit is consumed by A0 B0 C1, replacing 001 by 111 and advancing three cells. Set x=3k, the relative head position after this scan. Immediately left are 3k ones plus the two markers.

| Input | Output | Cost |
|---|---|---|
| odd i at hub (k=0) followed by w | (i-1) w | 16 |
| 4^k i w, k>=1, i odd | 7^(k-1) 3 i w | 6k+8 |
| 4^k i w, i=2 or 6 | 7^k (i-1) w | 6k+10 |
| 4^k 0 i w, i odd | 7^k 5 (i-1) w | 6k+16 |
| 4^k 0 i w, i=0 or 4 | 7^k 5 i w | 6k+22 |

All five rows restore the original two markers and head A at the hub. The final row permits arbitrary suffix after i, not merely a completely blank right tape. The two missing i=2,6 in the final two rows would query E1 and are excluded by the invariant below.

**Primitive derivation.** Define the common finish F0 B1 F0 B0 C1 from F on the blank at relative -3. It restores the two markers and A at relative 0, without reading the right tape. The following traces after scanning are independent of untouched tails.

- Odd i at k=0: `A1 B1 F1 F0 B1 F0 B0 C0 D1 E0 C1 A1 B1 F0 B0 C1`. The current bit becomes 0, its next two bits and suffix untouched. This is a separate fixed-marker case.
- Odd i at k>=1: `A1 B1` clears the last bit of the preceding 111 triple. F is at x-2. The remaining 3k+1 ones are swept by F1, followed by the common finish. The current digit i stays unchanged. Total 3k+2+(3k+1)+5.
- i=2 or 6: `A0 B1` changes the first two bits 01 to 10 and F is at x. F1 sweeps 3k+3 ones; common finish follows. Total 3k+2+(3k+3)+5.
- Zero with odd i: `A0 B0 C0 D1 E0 C1 A1 B1` changes 000 1ab to 101 0ab; F is at x. F1 sweeps 3k+3 ones; common finish. Total 3k+8+(3k+3)+5.
- Zero with i=0 or 4: `A0 B0 C0 D0 E0 C0 D1 E0 C0 D1 E0 C1 A1 B1` changes 000 00a to 101 00a; F is at x. F1 sweeps 3k+3 ones; common finish. Total 3k+14+(3k+3)+5.

Only E0 queries occur in all these traces. The F sweeps move monotonically through the stated consecutive ones and cannot touch the arbitrary suffix.

## Inductive safety for every finite width

Trim trailing zero digits. Call a word Good iff every occurrence of 0,2,6 other than its first digit has immediate predecessor in {4,5}. There is no condition on terminal blank padding. The empty initial word is Good.

Take a maximal initial 4-run. The first non-4 digit exists in the infinite zero-padded tape. If it is 0, the following digit cannot be 2 or 6 (since 0 is not 4/5); a following 0 must be terminal padding, because a nonterminal 0 would likewise require predecessor 4/5. Thus the five rules are exhaustive for Good.

Closure:
- Odd at the hub decreases by 1. If its following digit is one of 0,2,6 in the trimmed word, the original odd digit must have been 5, and becomes 4. Otherwise changing the first digit introduces no constraint on a following good digit.
- Odd beyond the hub replaces the last scanned 4 by 3. Its next digit is odd, so it remains allowed; all preceding scanned digits become 7 and all later pairs are unchanged.
- For 2 or 6, the output 1 or 5 has no predecessor constraint; its former following digit cannot be a restricted digit because the old predecessor 2/6 was not 4/5.
- For 0 followed by odd i, the new 5 is allowed and provides a valid predecessor for i-1. If a restricted digit followed i, i was necessarily 5 and becomes 4, preserving that obligation.
- For 0 followed by 0 or 4, the new 5 satisfies the predecessor condition if needed. The next digit and all later digits are unchanged.

All newly scanned 7 digits impose no predecessor restriction, and no new forbidden pair arises at the end of that prefix. Trimming terminal zeros cannot invalidate an existing pair. Thus every return has positive length and Good output, giving unbounded assigned-transition execution from the genuine blank root. Consequently no completion halts.

## Exact fivefold clock (unbounded, not a fit)

The same return rules give exact recursive section lengths. Fix any suffix whose leading digit is not queried during the claimed section.

Let A_n denote the primitive cost to turn the prefix 7^n into 4^n, stopping at that first specified hub without touching its following suffix. Let O_n be the cost to go from prefix 4^n followed by an odd digit i to prefix 4^n followed by i-1, leaving all subsequent digits untouched. These sections exist for arbitrary suffixes by the following simultaneous induction. A_0=0 and O_0=16.

For n>=1, write a long prefix as n-1 lower digits plus one upper digit. To turn 7^n into 4^n:
1. Use A_(n-1) on the lower digits; upper digit remains 7.
2. Use O_(n-1) to decrement 7 to 6.
3. At 4^(n-1)6, the even rule of cost 6n+4 yields 7^(n-1)5. Apply A_(n-1).
4. Use O_(n-1) to decrement 5 to 4.

Hence A_n=2A_(n-1)+2O_(n-1)+6n+4.

For O_n with upper odd i, first apply the odd-beyond-hub rule of cost 6n+8, obtaining 7^(n-1)3 i. Use A_(n-1); then O_(n-1) decrements 3 to 2. Apply the even rule (cost 6n+4) and A_(n-1), yielding 4^(n-1)1 i; O_(n-1) gives 4^(n-1)0 i. The odd-feeder zero rule (cost 6n+10) gives 7^(n-1)5(i-1); use A_(n-1) and O_(n-1) to arrive at 4^n(i-1). Thus O_n=3A_(n-1)+3O_(n-1)+18n+22.

With R_n=A_n+O_n, R_0=16 and R_n=5R_(n-1)+24n+26, hence R_n=30*5^n-6n-14. The same induction with every individual hub return counted as one gives combined return count r_n=5r_(n-1)+4, r_0=1, so r_n=2*5^n-1.

From 4^n followed by blank tape the zero rule of cost 6n+22 gives 7^n5. Follow A_n and O_n to reach 4^(n+1). The total is exactly 30*5^n+8 primitive transitions and 2*5^n hub returns. Summing from the actual entry at t=28 gives the attained configurations
```
A at physical cell 2; left markers 11; right tape (001)^n followed by blank:
T(n) = 28 + 15*(5^n-1)/2 + 8n, n>=0.
macro returns since t=28: (5^n-1)/2.
```
The recurrences establish a concrete schedule of unbounded authentic configurations; no runtime bound or extrapolation assumption is used.

## Reproduction / receiving interface

`node check_octal_counter.cjs` checks the entry, 27,594 arbitrary finite-tail primitive return comparisons, 13,593 Good padded words through five digits, and the clock through n=8 (2,929,772 primitive time). These are diagnostics, while the symbolic proof supplies all-time closure and exact counts.

Port the primitive turns, arbitrary F sweep and Good induction into the existing original projected zipper bridge; then export the exact literal Cover for every weighted bound. The remaining D1=0LE hard leaf 1106 and compilation of the other local proofs remain separate obligations. No full child or global decrement claimed.
