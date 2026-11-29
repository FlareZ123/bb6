# H081 literal 2: whole-run return dynamics

**Status:** exact algebraic macro reduction with locally kernel-checked explicit-list transition lemmas; unbounded safety remains open. No Cover or Canonical37 decrement is claimed.

## Exact target

H081 literal 2 is `1RB0RF_1RC0LB_0RD---_0RE0RA_1LE0LF_0LB1LF`. Only C1 is unassigned. A nonhalting proof for the partial computation covers all 25 completions. Do not transport to H081 literal 1 by its unrooted state permutation. See Agent 19's advisory crosswalk in communications/agent47/20261129T203207Z_agent19-h081-raw132-crosswalk.md for the unique reconstructed Raw132 candidate; authenticated Canonical37 membership is separate.

## Run-length section

At B scanning zero, let the left tape (nearest first) be encoded as nonnegative digits a,b,... by concatenating runs of that many ones followed by a zero, with infinite trailing zero digits. Encode the right tape by g leading zeros followed by positive one-run lengths n,m,... separated by exactly one zero. Use g=0 and empty run list for an entirely blank right half. Start at primitive time 1 with left [1], right blank.

In the table below, L denotes the remaining left digits, R the remaining right runs. A superscript on a digit denotes repetition of that digit, not a raw tape-bit run. If a resulting right list is empty set g=0. In the reset row, n=0 represents the previously blank right half, in which case R is empty and the run n+3 is newly created.

| Input section | New left digits | New right runs; phase | Primitive cost |
|---|---|---|---:|
| (a,L); g=2, n,R | (a+n,L) | R; g=3 | 5n |
| (a,L); g=1, n=2k+2,R | (0,0,1^k,a+1,L) | R; g=1 | 6k+5 |
| (a,L); g=1, n=2k+1,m,R, m>=1 | (m-1,1^k,a+1,L) | R; g=3 | 6k+6+5(m-1) |
| (a,L); g=1, n=2k+1, no further runs | (1,0,1^k,a+1,L) | blank | 6k+4 |
| (a,b,L); g=3 or blank, n,R | L | prepend a if positive to (n+3,R); g=b+1+[a=0] | 8+a+b |

The inner odd rule also works at m=1, where the five-step transfer has length zero. The simulator conservatively stops for m=1 or g>3. These are grammar-exit conditions, not halting events. In fact g=4 can be handled by the same reset bit equation, creating a new run of length 3 separated by one zero from the previous right runs.

### Derivation and Lean

H081Macro.lean imports the repository's SweepPumping interface and proves:
- five-step transfer 001 to 00, extending the left run;
- six-step transfer 0111 to 01, prepending left bits 01;
- explicit terminating cases for even and odd runs;
- their arbitrary-length compositions via join0;
- reset: seven primitive steps write three ones on the right and enter F on the left; F transfers a ones, then F0 enters B, which clears b ones. This proves exactly 8+a+b transitions.

The file compiled locally in Lean 4.36.0-rc2 against a minimal copy of the exact Move, PartialMachine, Z0, move0, step0, run0, run0_add and join0 definitions. The original repository dependency closure has not yet been compiled locally. Explicit-list equations quantify over arbitrary untouched tails. A complete bridge for implicit trailing zero padding and an inductive proof of the reachable grammar are still needed; the local preflight is not a source-accepted nonhalting theorem.

### Reproducible finite experiment

From this directory:

    python check_h081_macro.py
    g++ -O3 -std=c++17 h081_macro.cpp -o h081_macro
    ./h081_macro 100000000

The independent Python cell-level simulator agrees with every full left/right tape reconstruction and step count for the first 10,000 whole-run returns (2,754,077 primitive transitions). The C++ run completed 100,000,000 macro steps, representing 2,534,065,761,683 primitive steps from blank; observed maximum right-run count 6, left digit length 27,211, compressed left run count 18, reset second digit 2, leading left digit 44,219. Neither grammar-exit condition occurred. These are finite computational observations, not an infinite safety proof.

## Next mathematical reduction

For a reset phase with leading left digits (a,1,c,L), a>0, combine reset with the next g=2 transfer. This yields (a+c,L), retains phase 3, adds 3 to the first right run (or creates 3 from blank), and costs 9+6a. In particular through t pairs of ones, the leading digit grows by t, the right run grows by 3t, and the primitive cost is t(9+6a)+3t(t-1). This permits a second acceleration over long strings of digit 1, which dominate the orbit. Exceptional zeros and twos become the actual symbolic state variables. Seek an inductive language on those defects rather than more raw simulation.

The main safety issue is a reset output with a large gap that creates multiple internal right zeros. With g<=4 and arbitrary positive right-run lengths the gap grammar is closed on the right provided the new reset gap is <=4. A proof of a suitable bound on the exposed left digit remains outstanding. Existing finite-radius, capped-value pushdown and finite k-gram abstractions admitted spurious exits; do not repeat them unchanged.
