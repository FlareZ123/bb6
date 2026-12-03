# Even-depth post-clean depletion for all nine variants

This extends [PostClean.md](PostClean.md) to all variants, with slightly stronger sufficient conditions for the two LC branches. It is an exact paper-level canonical-map result, not a proof of blank nonhalting. Let k>=2 be even, p=5^(k-1), x0=6p-3. Require xk>=1 and xi>=9*5^(k-i-1) for 1<=i<k. At i=1 require additional slack b=3 for 0LC, 2 for 1LC, 1 for every other variant. Write s_i=xi-9*5^(k-i-1) for 1<=i<k. Then each machine has exactly the transfer below; the vector tail after the displayed entries is s2,...,s_(k-1),xk. Exactly one F0 at t=3 occurs, and no F1.

| F0 | Canonical returns | Even outputs | Endpoint clean vector prefix |
|---|---:|---:|---|
|0RE/1LB|(55p+142)/3|4|22p+34, s1-1|
|0RA|(55p+142)/3|4|22p+33, s1|
|1LA/0LE|(55p-20)/3|1|22p-8, s1-1|
|0RB|(55p-20)/3|1|22p-9, s1|
|1LC|(55p-8)/3|1|22p-4, s1-2|
|0LC|(75p-9)/3|2|10p+1, 17p-5, s1-3|
|1RA|(75p-33)/3|2|10p-5, 17p-9, s1+1|

For clarity: the first five rows preserve depth k; the final two add one counter. Odd depth remains the all-nine transfer of PostClean.

## Proof

Use the same notation as the even-depth proof in PostClean: j=(10p-8)/3, n=6j, X=x1-6*5^(k-2)+1, N=n+7. Let U2 be the alternating dirty tail, and U=A0(X-2,U2). Thus the shared pre-gate configuration after 5j+4 returns is 3^(n+4)2121 3^X U2. It scans the continuation 212, then hits F0 with t=3. The four short returns before the gate cost 40n+10X+248. The following table is the exact canonical F0 return, obtained directly by the scan/decoder laws (for defect cases, section-1LC.md and section-defect.md). Gate cost equals 10n plus the constant shown.

| F0 | Gate cost constant | Output |
|---|---:|---|
|0RA|91|20 3^(N-1) 2 3^X U2|
|1RA|91|20 3^(N-1)202 3^(X-1) U2|
|1LA|85|3^N 21 3^(X-1) U2|
|1LB|95|20 3^N 2 3^(X-1) U2|
|0RE|93|20 3^N 2 3^(X-1) U2|
|0RB|83|3^N 4 3^(X-1) U2|
|1LC|99|3^N 4 20 3^(X-2) U2|
|0LC|113|3^N 20020 3^(X-2) U2|
|0LE|105|3^N 21 3^(X-1) U2|

The table needs only X>=2. No U2 symbol is read by this gate return. The following post-gate reductions use common no-gate rules.

* 0RA has the same normalizing 4+11 returns and synchronized double-wrapper removal as 0RE, replacing N with N-1 and adding one to the first U counter. Thus PostClean's cost formula and endpoint shift apply.
* 1LA and 0LE: one 21 countdown costs 10N+35 and leaves 3^(N+2) U. Apply the dirty clock and leading-run shift. 0RB: one 4 step costs 10N+21 and leaves 3^(N+1) A0(X-1,U2). In these three cases the residual dirty stack has r=(5p-1)/3 odd returns then one even return, even leading length 2p-1. Thus the endpoint and counts follow by adding the one prefix step and its leading-run surcharges.
* 1LC: one 4 step gives 3^(N+1)20 20 3^(X-2) U2. CounterCollision row 0 removes the redundant wrapper in four odd returns, yielding 3^(N+6) A0(X-3,U2), at total cost 50N+265. The extra initial slack ensures the lowered inner counter still meets the dirty budget. Apply the dirty clock.
* 0LC: three common steps from 3^N20020 3^(X-2) U2 leave 20 3^(N+5)20 3^(X-4) U2, with last output even and cost 30N+185. This follows by the 200 continuation and the remaining elementary common scan/decoder steps, or direct three-return scan. The extra two units of initial slack ensure the dirty clock applies to A0(N+5,A0(X-4,U2)). The outer counter is much greater than its signed deficit. Its odd count is 5r+3, even leading 6r+3. This gives the two-even row.
* 1RA: define A2(L,W)=202 3^L W. One countdown at cost 35 gives 3 A1(L,W). Thus the A2 event has one additional odd return and one additional leading 3 relative to A1, and its cost adds 35+10 times the number of returns of A1. Its endpoint second counter is the same as A1's. The gate output is A0(N-1,A2(X-1,U2)). The inner A2 odd count is r-1 and its even leading length 2p-2. The outer A0 budget is met (N-1=20p-10>=3p-1). The ordinary dirty clock yields 5(r-1)+4 returns, even leading 6(r-1)+3, second counter 17p-9, and residual s1+1. This yields the final row.

The return counts in the table are obtained by summing the common 5j+5 pre/gate returns with the subsequent events above. Cost arithmetic is implemented exactly in [post-clean-all.js](post-clean-all.js). [test-post-clean-all.js](test-post-clean-all.js) is a deterministic diagnostic: all 648 even-depth comparisons (depths 2..16, all nine variants, three slacks and three terminal counts) passed, including every lower bound allowed in this theorem, comparing full endpoints, successful primitive costs, total returns, and gate counts. The 648 odd-depth cases were already tested in PostClean. The executable works with zero residual counters and arbitrarily large nonnegative BigInts.

The insufficient-slack cases for 0LC/1LC are not silently included. For example k even with s1=1 in 1LC can yield a dirty even endpoint instead of the stated clean reset. New exact branches and a root-invariant argument are required. No Lean compilation or global Cover follows from this work.
