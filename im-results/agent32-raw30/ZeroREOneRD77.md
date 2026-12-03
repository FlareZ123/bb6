# Row 77: arbitrary-tail fixed block growth

Literal: `1RB---1RC0LF0RD0RE1LB0LB1RD1RF1LD0RA`, with A1 unassigned. Use Z0's nearest-first left list (including scanned cell), nearest-first right list.

The blank run reaches state A with left P++T and right 00 at step 27745. Put

- P = `000010111100010111111100101111111000101111111111111101011111111101011111111101011110001011` (90 cells)
- W = `11111111111011111111111110111100011001011111110010111111000101111000111111110111111111111110111111111101111000` (110 cells)
- T = `111111111110111111111111101111000110010111111100101111110001011110001100101111111111110111111111111101111111111111011111111111110111111111` (138 cells).

The exact 16070-step transition maps (A, P++U, 00) to (A, P++W++U, 00) for every finite Boolean list U. This was discovered using an opaque sentinel after P; no transition reads that sentinel. Induction from the blank seed gives unbounded iteration, adding 110 cells each time, so every completion is nonhalting. The Lean source splits seed and symbolic period into literal 400-step kernels and joins them, then applies never_of_growth. Source status: accepted in [47054895171](https://github.com/FlareZ123/bb6/actions/runs/47054895171), source d24340b6ed5c98b9eb651d0f38a1d7721ba47fc2, standard axioms only. No parent Cover claim.

The recurrence is a proof of infinite evolution, not an extrapolation from sampled orbit repetitions.
