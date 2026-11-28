# Two F412 alternating-sweep cylinders

The two formerly hard branches A1=1RD with trace indices [6,23] and [16,23] in the 28 November hard-branch communication have a shared exact unbounded recurrence. Their literal partial tables are

- fast: 1RB1RD_1LC---_1RF0LD_0RE1LB_1RC1RF_0RA0RA
- slow: 1RB1RD_1LC---_1RF0LD_0RE1LB_1RC1RF_1LE0RA

B1 is the only unspecified transition. The result is independent of that row and of the huge F412 clock.

In the source zipper convention (left list includes the scanned cell, both lists zero-padded), define C(n) = (C, [], 11(0101)^n010). From authentic blank, fast reaches C(2) in 86 steps and slow reaches C(2) in 90. The exact recurrence is C(n) → C(n+1) in 16n+32 steps for fast and 18n+34 for slow, for every n≥0. A positive-duration induction proves no completion can halt.

Proof: enter the right-going A section in 2 moves. Transfer n four-cell alternating blocks in 4n or 6n moves. The right turnaround takes 12 or 14 moves, leaving C on a one with n+1 four-cell blocks on the left and right word 110. Transfer the n+1 blocks leftwards at 12 moves per block, then take a fixed 6-move left turnaround. The resulting zipper is exactly C(n+1), including the explicit trailing zero. The four-cell transfer lemmas hold for arbitrary unexamined tails, not just simulated inputs.

[F412AlternatingSweep.lean](F412AlternatingSweep.lean) gives the full arbitrary-n macro proof and source-facing NeverHalts / WeightedBound adapters. The exact recurrence and all five primitive block equalities compiled in a local Lean 4.36.0-rc2 extraction of the actual partial-table and zipper definitions and sweepR/sweepL proofs; growth has axiom profile [propext, Quot.sound]. The full repository source closure and named axiom audit passed in [CI 46202086308](https://github.com/FlareZ123/bb6/actions/runs/46202086308) at head dc210e69da564064e75b9ba59c28e13546df0492. No accepted parent or global decrement is claimed. The earlier NGram failures through width 15 are superseded for these two cylinders by this explicit constructive argument, with source acceptance.
