# Four F344 exceptional phases followed by a translated pump

## Result and status

The partial table `1RB0RC_0LA0LC_1LD0RB_1LE---_1RF0LB_1RA0RF` has a concrete nonhalting certificate candidate. The finite trajectory from the saved n=10 frontier (independently replayed from blank) passes through four exceptional suffix returns and then reaches an exact translating local pattern. This replaces the false proposed all-time G-return invariant. The certificate comprises a paper-level macro derivation with executable finite replay and an independently verified primitive-step pump; **not yet an accepted Lean source proof or a global Canonical38 decrement**.

## Finite accelerated trajectory

`multi_phase.py` imports the literal table, segment accelerator, and P/Q/R costs from `suffix_acceleration.py`. It checks the four exception times and the intermediate finite bridges without guessing any suffix response: direct tail returns are replayed, the monotone request-count equation is inverted, all earlier requests have F3/low-MSB responses, and the exact exceptional top-level request is replayed.

| Phase | Frontier mode | Starting n | Absolute starting step | First bad G (one-based) | Absolute pre-event step |
|---|---|---:|---:|---:|---:|
|0|A|10|251499091|23572119538|101008052767169|
|1|B|2|101008087441291|1654991712|5836482017013998|
|2|A|4|5836482018151807|910086158573|82249544293431259|
|3|A|3|82249544293626020|30698655160586|421813365272594696|

All four exceptions return C3. They are not halts. The bridges after the first three pre-events use exactly 34674122, 1137809, and 194761 primitive steps. The finite block replay checks that the resulting head is B, scans a blank, and all cells to its right are blank, then reblocks relative to the new head.

### Shifted mode B controller

Mode A is Agent7's B0 on `6^n S`, with its head at the MSB and blank exterior to the right. Mode B uses B1 on the first block of `330 6^n S` (the first MSB is also blank). Its growth shifts the aligned tape one block right and produces `330 6^(n+1) S'` with B1. The suffix S has low MSB; assume the first 3^n D0 calls on it return F3 and leave a low MSB. No other properties of the suffix are used.

The outer trace below uses block positions 0,1,2 for 330 and position 3 for the first 6. Each row is (position, entry control, block, outgoing control, direction, written block, primitive cost); L increases the position. Q_n and R_n denote the conditional subroutines in Agent7's P/Q/R controller. They both return B3 to position 2 with a leading 2 in position 3.

```
0 B1 3 B0 L 6 5
1 B0 3 C0 L C 8
2 C0 0 F3 R 2 5
1 F3 C B0 L E 11
2 B0 2 A0 L C 8
3 A0 6 B3 R E 1
2 B3 C A0 L C 1
3 A0 E C3 R 6 1
2 C3 C D0 L D 1
Q_n
2 B3 D C0 L C 1
R_n
2 B3 C A0 L C 1
3 A0 2 B3 R A 1
2 B3 C A0 L C 1
3 A0 A C3 R 2 1
2 C3 C D0 L D 1
3 D0 2 F3 R 6 3
2 F3 D B3 R 2 4
1 B3 E A0 L E 1
2 A0 2 B3 R A 1
1 B3 E A0 L E 1
2 A0 A C3 R 2 1
1 C3 E D0 L F 1
2 D0 2 F3 R 6 3
1 F3 F F3 R 0 4
0 F3 6 F3 R 3 12
-1 F3 0 B1 (internal) 3 2
```

The fixed outer cost is 80. For n=1 Q+R cost 25+12=37, total117. For n>=2, Q+R=3P-5 with P=69*3^(n-2)-9, so overhead is **69*3^(n-1)+48**. Q_n and R_n issue 2*3^(n-1) and 3^(n-1) D0 requests, respectively, hence 3^n in total. Their earlier external A pairs preserve the first suffix block. This establishes the mode B macro conditional only on the successful suffix responses, including the exact cost. In independent direct replays the first five observed growth periods were 30288748, 92492812, 276389772, 849729344, and 2521596450, matching the accelerator.

## Final concrete translated pump

The phase-3 pre-event has D0 at block29, with full block word

```
CDDCD9CD8DD98DCD99D8D9CDCDDDD5996658666596730C332C332C30CCB2CCB32CCB2CC32C330CC32C30CCB2CCCB2C3332CC30CB32618619C30C30C33332C32CB2C30C30C30CC30C30C30C3330C330CC32CB2CC32C30C330CB0C30CCB2C330CB30CCB0CB0C30C30C330C30C3332C332C30CCB30CB2C30CC30C30CCC30C30C30CC30C30CCB2CC30619
```

Coordinates relative to its aligned block0 MSB, physical right positive. A literal primitive replay (independent of block transducer and acceleration) gives:

- at +35699765 steps: B at h=2365; all tape strictly right of h+3 blank, and the 156-bit window from h+3 down to h-152 equals `0259986619866586596659965930C330C338619` (39 four-cell blocks);
- at +57912797 steps: B at h=3905; same window relative to new h, and all tape strictly right of h+3 blank;
- throughout this interval: head range [2215,3905], so every visited cell lies at or to the right of h_initial-152=2213. No undefined D1 transition occurs.

Thus period 22213032, translation +1540. Let a configuration satisfy the local predicate: state B, the specified 156-bit window relative to the head, blank beyond its right boundary; leave all cells left of the window arbitrary. The witnessed trajectory never reads an arbitrary cell, so determinism gives the same finite transition sequence from every configuration satisfying the predicate (translate coordinates to its own head). Its endpoint satisfies the same predicate at head+1540. By induction this repeats indefinitely, with positive period. This is an exact local nonhalting argument, not merely matching finite samples. It applies to **every completion of the single undefined D1 slot** as that slot is never read.

Computed blank-start entry step of pump: **421813365308294461**. The period endpoint is 421813365330507493. These absolute counts are contingent on the finite macro replay and the initial direct anchor; the local pump itself is independently verified without those assumptions. In particular this does not establish an enormous halting score.

## Reproduce and certify

Run the following from this directory:
```sh
python3 multi_phase.py
g++ -O3 pump_verify.cpp -o pump_verify && ./pump_verify
```

The first script is a checked computational trace using the paper macro identities, not a trusted kernel theorem. The second uses literal primitive steps and asserts the endpoint, exact window, blank exterior and lower head bound. For full source acceptance, formalize the regular-segment identities/finite G batch composition, mode B, finite bridges, initial anchor and translated pump against the actual repo machine semantics. Do not remove any global unresolved cover before that source acceptance. The new decisive mathematical target is to certify the finite path to the pump, rather than search for an all-time suffix return invariant.
