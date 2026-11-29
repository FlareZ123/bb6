# Raw133: six-hole E0=0RD / D1=0RF child

Independent continuation of the existing Agent1 Raw133 cut. Raw133 is still open; this is **local discovery**, not a Lean-certified Cover.

Parent (six holes): `1RB---1RC---0RD---1LE0RF0RD---------`, first query F0 at step 6, cut 6. Every ordinary split is exhaustive over 24 moves plus one halt. Using the side scanner, reachable-state mask and last-hole closure with cap 1000, the six-hole child has 129523 cycle/state leaves, 30793 last-hole leaves, 4572 scanner holdouts and 7169 splits. Maximum observed hole time 619; closed physical mass 243271525, open mass 869100, total 244140625=25^6. Discovery using existing `generate_slice.py` gram 1..10 and rle parameters 1..4, limit 20000, closes 4569/4572 holdouts. The remaining tables are:

- `1RB1LB1RC1LA0RD1RD1LE0RF0RD---1LA0LA`: candidate unary growth, B on fresh left zero, right 6(n+1) ones, entry 21, return 16n+38.
- `1RB0LB1RC0LA0RD---1LE0RF0RD0LF1RD1RA`: candidate periodic block growth, A on fresh right zero, left physical word (11011001)^(n+1), entry 54, return 84n+138.
- `1RB0LB1RC0LA0RD1RD1LE0RF0RD---1LF1RA`: exact scanner cap 1000000 reaches E1 at step 1333, sole hole; weighted bound <=1339.

The first two candidates are currently being proved using stable SweepPumping semantics; finite traces are not proofs. Need source certification of every leaf and composition. Reproduction: compile existing `im-results/agent1-multiparent-cut/discover.cpp` with include path `im-results/agent32-linear-side-cycle`; run with parent, cut 6, cap 1000, full depth 6, no external targets/cycles, then existing `generate_late_state_far.py` on emitted open list. The scanner census above counts split halt completions in the closed mass; it uses the existing canonical move convention.

Do not infer any global roster reduction from this experiment.
