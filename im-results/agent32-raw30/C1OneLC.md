# Raw30 / C1=1LC / D1=0LB: six-hole unary growth

Exact partial literal table: `1RB---1RC---0RD1LC1LB0LB------------`. Six assigned transitions, six unconstrained slots. In translated zipper notation C(L,R), L is nearest-first starting at the head, R nearest-first to the right; outside both finite lists the tape is blank. Define O(n)=1^n.

The authentic five-step entry is C(O(4),[]). For any n≥0, the following exact finite symbolic computations use only the six assigned moves:
- C(1L,R) → C(L,1R) in one step.
- C([],1R) → C(01,R) in three steps.
- C(0L,1R) → C(01L,R) in three steps.
- C(0L,[]) → C(11L,[]) in three steps.

By induction on n, C(O(n+1),[]) sweeps left in n+1 steps to C([],O(n+1)), takes the first three-step move to C(01,O(n)), executes n rightward three-step transfers to C(0 O(n+1),[]), then the final three-step move yields C(O(n+3),[]). Cost 4n+7. Thus the authentic family F(k)=C(O(2k+4),[]) has F(k)→F(k+1) in 8k+19 positive ordinary steps for every k. Every compatible completion is nonhalting, since all these prefixes use only assigned transitions. This argument excludes a literal cylinder of 25^6 = 244,140,625 raw completions (assuming the repository's 25 transition-choice alphabet), not one isolated complete machine.

The exact Lean proof draft [Raw30OneLCZeroLBGrowth.lean](Raw30OneLCZeroLBGrowth.lean) uses SweepPumping's universal sweep lemmas and original-source never_of_growth. Independent exact list execution verified the four arbitrary-tail macro patterns on finite sample tails, and the epoch for n=0..99; the mathematical induction above, not those samples, is the nonhalting proof. Lean source acceptance remains pending at this checkpoint.

C1=1LC first queries D1 at ordinary step 10. Candidate scan: nine canonical side-cycle choices (0LA,0LC,0LD,0RC,0RD,1LB,1LC,1LD,1RC), this nonhalting growth 0LB, and ten next-hole cases (0LE,0RA,0RB,0RE,1LA,1LE,1RA,1RB,1RD,1RE). The exact first-query join remains to be source checked. No top-level Raw30 or global roster removal claimed.
