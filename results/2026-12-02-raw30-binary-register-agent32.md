# Three Raw30/0RE binary-register machines: exact all-time recurrence

**Status:** all three literal nonhalting theorems and their arbitrary-length macro recurrence kernel accepted in [46859274903](https://github.com/FlareZ123/bb6/actions/runs/46859274903). Full child Covers are separate. The two exact F1-hole tables are
`1RB1LF1RC1LD0RD0RE1LB0LA0LD0RC0RB---` and
`1RB1LF1RC1LD0RD0RE1LB0LA0LD0RC1LB---`.
They are indices 11 and 12 in [zerore-zerold-hard.tsv](../im-results/agent32-raw30/zerore-zerold-hard.tsv), the only two unresolved discovery candidates for the six-hole 0RE/0LD child. The third exact F1-hole table is `1RB1LF1RC1LD0RD0RE1LB0LA0LF0RC1LB---` (0RE/0LF index 8). These are variants of a common exact binary counter, not independent long simulations.

## Induction

Use physical tape order, with an F0 return at head position -1, a right marker 10 followed by 2N ones and blank, N>=1. To the left, the binary digits of j=N-1 are stored least significant first, one zero separator between successive digits, and no trailing separator beyond the most significant digit. The left register is empty for j=0. All three machines enter this section after exactly 11 ordinary transitions.

The F0 transition followed by B1,D0 (variant ending 0RB), or F0 alone (1LB), enters B on the least significant left digit with right marker 110 followed by 2N ones. B1,D0 carries through a low one and its zero separator, filling both with ones. At the first zero digit (possibly implicit), B0 writes one; C/E clears the 2(k+1) contiguous ones, where k is the number of carried digits. C0,D1 enters A0 at the separator and erases the first right-unary one. The left register has been incremented and its separators restored. The left carry costs 4k+5 steps, in addition to the F-entry cost 3 or 1.

The right register uses the same binary-fill mechanism with reversed direction. In B, let the left stack (including the head) begin with n pairs 00 followed by an arbitrary untouched tail L, and let the right stack be a single 1 followed by blanks. The carry through these n zero pairs ends in B on L with 2n+1 right ones followed by blanks. For n+1, first carry through n lower pairs, set the upper zero with B0, sweep C/E through the 2n+1 contiguous right ones, and use E0,D0 to return to the lower register with all its n pairs reset to zero. Carry through the n pairs a second time and use B1,D0 to leave the upper pair as 11. Thus c(0)=0, c(n+1)=2c(n)+2n+6, so c(n)=8*2^n-2n-8. These statements use arbitrary left tails and a fixed blank right boundary; no extrapolation from finite samples.

At A0 followed by 0 and an odd unary run of length 2n+1, A0,B0 and the C/E sweep initialize n zero pairs plus a terminal pair 11. The carry and B1,D1 exit move A one cell left, leaving a separator 0 and 2n+2 ones, in 8*2^n-1 steps. At A0 followed by 0 and an even unary run of length 2n, the sweep instead ends C0,D0, creating a new right cell. Two lower carries around one reset and the B1,D1 exit leave A at the same cell, now scanning 1, with 0 followed by 2n+2 ones. Cost 16*2^n-6. Applied successively to the odd length 2N-1 and even length 2N after the left increment, these sweeps restore the F section with N increased by one. A1 enters F on a zero cell. Every described transition is assigned; F1 is never read. The induction therefore gives arbitrarily long live prefixes for every completion of all three tables.

For the third variant, E0 is redirected from D to F. The only E0 exit in the carry/reset and odd-turn rules lands on a zero, and F0=1LB duplicates D0=1LB. The same induction applies, with precisely the 1LB variant's step counts. The section must be distinguished from incidental F visits by its exact tape pattern.

## Exact time law

Let j>=0 count completed F-return epochs, and let k=v2(j+1), the trailing-one count of the left register. The epoch costs are
- variant 0RB: 40*2^j + 4*k + 2;
- variant 1LB: 40*2^j + 4*k.

Using sum_{i=1}^j v2(i)=j-popcount(j), the exact F-return times from blank are respectively
`40*2^j - 29 + 6*j - 4*popcount(j)` and
`40*2^j - 29 + 4*j - 4*popcount(j)`.
The initial return j=0 is at time 11. The full tape section and strictly positive epoch costs prove nonhalting; the formula alone is not being used as a simulation certificate.

## Verification and integration

[Raw30ZeroREZeroLDCounter.lean](../im-results/agent32-raw30/Raw30ZeroREZeroLDCounter.lean) encodes the arbitrary-tail finite rules, binary carry, left increment and blank-origin orbit using SweepPumping and original-source never_of_growth. Lean 4.36.0-rc2 accepted the first pair in [46858535004](https://github.com/FlareZ123/bb6/actions/runs/46858535004) and the generalized triple in [46859274903](https://github.com/FlareZ123/bb6/actions/runs/46859274903), source commit `0805894f8fdf7d3c71b93bc81c82bccd1d9b78ae`. The V0/V1/V2 aliases are attached to the exact literals by `check_remaining_blocks.sh`. Complete packed child builds 46859913762 and 46859922698 have been dispatched, but are not yet accepted. The immediate 0RE parent join passed 46859932290.
