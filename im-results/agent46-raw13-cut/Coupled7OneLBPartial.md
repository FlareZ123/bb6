# Coupled7 C1=1LB literal obligations: two exact nonhalting proofs

Starting inventory coupled7-1LB.json has three unresolved literal tables and two late-hole entries after the existing deciders.

- Raw13Coupled7OneLBDrift.lean: E1 unassigned. Authentic seed at 3387 steps is A(1 0^21 0^36 1,1) in the source zipper (nearest bits first). Every 369 steps, the prefix 1 0^21 inserts 10000 immediately after itself, preserving an arbitrary untouched left tail. Hence unbounded assigned live prefixes.
- Raw13Coupled7OneLBSweep.lean: F0 unassigned. Seed at 22 steps is A(empty,(01)^3 1). The 80-step transfer consumes six 01 pairs while adding six 11 pairs to the left, with one 01 lookahead and arbitrary untouched tails. For an input count n=6k+r, 1<=r<=6, the turn table gives pairs f(r)=(3,6,14,5,13,11) and cost t(r)=(11,73,255,41,215,157). Drain all 11 pairs to the right as 01 pairs; the next count is 6k+f(r), total cost 80k+t(r)+2(6k+f(r)). Every turn is a literal kernel equality with arbitrary left tail, not an extrapolation from samples.

Both modules compiled locally against the original previously accepted dependency artifact 15220979453, source e437d51e56e2a701c2c9ab4284b0200139fbdeb2, Lean 4.36.0-rc2 b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a. Both NeverHalts theorems list exactly [propext, Quot.sound]. The proofs are source-semantic for all compatible completions; no external novelty assertion or whole-sibling/canonical closure yet.

Remaining literal: 1RB1LD1RC0RE1LA1LB0LF0LA0RB0RA1LC---. Also two late-hole entries must be treated. Then integrate the existing checked decider bank and residual proof hooks in a full sibling cut.
