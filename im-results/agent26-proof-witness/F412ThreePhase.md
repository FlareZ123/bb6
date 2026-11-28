# F412 three-phase triple-block nonhalter

Literal table 1RB1RE_1LC0RD_1RF0LD_0RE1LB_1RC---_1RA0RA (A1=1RE, trace [18,9]). E1 is the sole unspecified slot.

Let I=110110 and C(n,S) be the relative zipper in state C, empty left list, right word I^(n+2) S. The three suffixes are S0=101101101, S1=110101101101, S2=101101101101101101. For every n>=0 the following exact positive-duration rules hold:

- C(n,S0) -> C(n+3,S1) in 30n+477 moves.
- C(n,S1) -> C(n,S2) in 30n+165 moves.
- C(n,S2) -> C(n+5,S0) in 30n+609 moves.

A complete cycle therefore sends C(n,S0) to C(n+8,S0) in 90n+1431 moves, adding 48 cells. From authentic blank, t=1423 gives C(7,S0). At the nth complete cycle the configuration is C(8n+7,S0), with exact next duration 720n+2061.

Proof: identical arbitrary-tail block transfers to the two triple-sweep branches, with 22 right and 8 left moves per six-cell block, and a fixed 13-step finish. Each right boundary uses a different fixed end-turn, respectively 420,108,552 primitive moves. All three end-turns are exact arbitrary-left-tail identities; the left sweeps are independent of the suffix. The original-source growth-to-NeverHalts bridge is used in F412ThreePhase.lean. The core phase/entry/cycle proofs passed local Lean 4.36.0-rc2 with the copied original zipper and sweep definitions, propext and Quot.sound only. Original repository import audit pending. No parent closure claimed.
