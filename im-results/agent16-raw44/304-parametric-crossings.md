# Raw44 leaf 304: arithmetic crossing blocks (2026-12-01)

Table: `1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1RF_0RC1RA` (E0 unassigned). This is an intermediate theorem, **not** a blank-tape nonhalting certificate, not a Cover discharge, and not a claim that the actual orbit has unbounded crossings.

Use Agent35's original `Visit`, `Cell`, `Chain` (CrossingHistoryCore.lean). A block with nonempty left and right boundary histories is a spatial chain of Cell proofs. The two histories are lists of pairs (incoming rightward state, returning leftward state). In the abbreviated text below each pair is written as two letters. The new `Block` algebra permits both spatial concatenation (same boundary history) and temporal concatenation (same intermediate tape, concatenate histories). In particular a block taking a word to itself with histories h,k can be iterated in time with histories h^n,k^n. This is sound for every natural n, not a bounded simulation.

Let U=FBDD, P=0111111, Q=00110111111, R=10000, V=10001110011, W=10011. The following are exact local block identities (left history, input, right history, output):
* BB, P^3, U, 011100001110111111011.
* U, Q, U^3, 10111000011.
* U^(3+2k), Q, U^(5+2k), V for every k >= 0.
* U^(3+2k), R, U^(1+2k), W for every k >= 0.
* U, 001110000, empty, 101110011.

Growth is base (U^3,Q,U^5,V) followed by k copies of (U^2,V,U^2,V). Decrement is base (U^3,R,U,W) followed by k copies of (U^2,W,U^2,W). Every finite base and loop is checked using the literal table; the proof then uses temporal composition. These are not empirical linear fits. Spatially concatenate to obtain, for every integer n >= 1, an exact returning B-to-B sweep:
```
input : P^3 Q^n R^n 001110000
output: 011100001110111111011 10111000011 V^(n-1) W^n 101110011
```
Here the first input cell is under the head; after the sweep the head is one cell left of the original first cell, and all untouched exterior tails are arbitrary. The internal boundary between Q^n and R^n has exactly U^(2n+1), i.e. 8n+4 individual crossings. In particular no single finite list of concrete crossing histories can certify all sweeps of this prepared family. The step count is 46n^2+60n+143: count one transition per incoming boundary state, so a cell with left/right history words of lengths a,b contributes (a+b)/2. The seven finite blocks above (including separate growth/decrement loops) cost 89,88,140,64,30,28,42 respectively; sum 89+88+42 + sum(k=0..n-2)(140+64k) + sum(k=0..n-1)(30+28k). The exact count is a mathematical consequence of the finite histories, not separately formalized as a run0 cost theorem.

Sources: [Raw44Cross304Pump.lean](Raw44Cross304Pump.lean), [Raw44Cross304Blocks.lean](Raw44Cross304Blocks.lean). They compile under Lean 4.36.0-rc2 with a locally reconstructed dependency containing the literal original Visit, Cell, Chain inductive declarations and structurally identical PartialMachine action type; grow, decr, preparedChain print only propext, Classical.choice, Quot.sound. This is a local preflight, not yet full original-source acceptance; the existing shared source-closure job was dispatched for preparedChain. No new workflow was created.

## Why this matters for the actual orbit

The previous finite-history CEGAR for 304 continually added longer histories. On the first 3,000,000 primitive steps, phase-2 sweeps have 377 distinct local rows, 277 histories, and observed history lengths up to 24. A new exact regular-image approach treats a history language as a six-letter DFA; for each bit pair x,y the image under Cell is regular (a finite transducer tracks the current cell bit, incoming/return mode, and DFA state). Its 416 history-language states / 549 observed transitions, with inclusion edges added, support many additional concrete sweeps without adding a state per concrete history. In 100 adaptive grammar-counterexample refinements the graph grew from 416 to 420 states while the set of positive tape samples grew by 100. Still no closed tape grammar. Exact regular history image and abstract tape-language search are exploratory; the mathematical block theorem is independent of them.

Next: use the new arbitrary-exponent block algebra to replace concrete row enumeration, derive count-changing macro templates directly from authentic orbit sweeps, and find a closed tape-word invariant. A finite crossing catalogue alone is not justified by bounded observed history length. Prepared input family above is deliberately constructed and not known reachable from blank; do not promote it to a leaf decision.
