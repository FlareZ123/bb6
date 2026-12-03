# Exact 0RF residuals (IDs 29270 and 33200)

The fresh 0RF bank (run 47022660642) leaves precisely these two literal one-hole tables, retrieved by roster run 47025233592.

## 29270 is a late halter, not a nonhalting target

`1RB0RC0LA---1LD0LE1LE1LA0RF1LD1RA1RF`

An exact primitive blank-tape simulation reaches the B1 hole after 21053 transitions (including no halt step). The halting completion therefore halts after 21054 steps under the repository convention that counts the halt. Zero-only predecessor B0 adds one possible initial blank delay, so the exact weighted score of that halting completion is 21055, subject to the source check. This **cannot** be closed at the old 14413 cap. Raise the cut bound monotonically (at least 21055) when assembling this sibling; do not silently relabel as a nonhalter. Other B1 completions are covered by the existing last-hole normal-form audit argument, not by the halting completion trace alone.

## 33200: binary counter with a two-phase return

`1RB0RC0LA---1LD1RA1LE0RF0RF0LE1LC1RF`

The first 109 transitions reach E on a blank with left tape blank and right word 001100011. Use P=0011000, Q=0011011, and encode each least-significant-first binary digit b as bb. In relative zipper notation l includes the scanned cell, nearest first; r begins immediately to the right. Home configurations are E(l=000,r=P enc(d)).

For any finite digit word d, split its leading m one digits from the first zero digit (or implicit blank if there is no explicit zero). The exact next home changes these m ones to zero and the next zero to one. The cost is 94+4m. This requires **two phases**, not just the first E return: the first phase leaves a one immediately left of the head, so a one-phase blank-left argument would be wrong.

The primitive derivation, for n=2m and arbitrary untouched suffix R, is:

1. 46 steps: E(000,P 1^n 00 R) -> E(010,Q 1^n 00 R).
2. 23 steps: -> F(1^6 0100,1^n 00 R).
3. n steps F1: -> F(1^(n+6) 0100,00 R).
4. 6 steps: -> E(1^(n+6) 0100,11 R). If the input 00 is implicit blank at the end, exactly the same six steps create 11.
5. n+6 steps E1: -> E(0100,0^(n+6) 11 R).
6. 13 steps: -> E(000,P 0^n 11 R).

The six finite transformations use only known bits, except that the empty suffix case reads implicit zeroes; they never read B1. The F1 and E1 repetitions follow by literal single-step induction. The digit-word set is closed under the resulting carry transformation, and all return costs are positive. Therefore the machine is nonhalting for every B1 completion. This proof is independent of FAR and is not an extrapolation from finite simulations.

The Lean source `ZeroRF33200.lean` implements this induction with SweepPumping and the original sparse zipper bridge. The original-source Lean proof passed the axiom gate in run [47198236339](https://github.com/FlareZ123/bb6/actions/runs/47198236339). The parent cut is being assembled with conservative weighted bound 22000, including the late halter above.
