# Arbitrary outer-counter collision and first-even clock

**Paper-level exact theorem for all nine literal alternating-gap machines; not source-Lean accepted or a blank-root decision.** This generalizes the previous fixed generated outer counter in [PostClean.md](PostClean.md) and [PostCleanAll.md](PostCleanAll.md). The outer counter is arbitrary, including zero, and the number of inner clean counters is unbounded. It determines the first collision by division by nine and computes the exact first even output or first F0 query without iterating through the potentially enormous intervening return count.

## Statement

Write E(x)=20 3^x0 4 3^x1 ... 4 3^xk 2, k>=1, m=x0, p=5^(k-1). The ordinary inner budgets are xi>=9*5^(k-i-1) for 1<=i<k and xk>=1. Let D2=1 if k=1, and D2=9*5^(k-2) otherwise. Let s=x1-D2.

* If m>=9p, the full clean clock of [BorrowedCounters.md](BorrowedCounters.md) applies, with no F0 or F1.
* If m<9p and s>=1, [outer-collision.js](outer-collision.js) determines the first even output or the first F0 query exactly. There is no F1 before that event; any F0 query reached has second gap 3. This part is independent of the F0 instruction.
* If m<9p and s>=4, the same arithmetic computes the complete first even event for all nine variants, including the F0 returns. No F1 occurs; there are at most two F0 queries, both with second gap 3. Two occur only for m=1 mod9 with m>1 and variant 1LA or 0LE.

The output includes the exact canonical configuration, count of successful canonical returns, successful primitive cost, and gate counts. At a first gate stop the output is the canonical configuration *before* the gate-bearing return (not a primitive configuration at the query); its cost excludes that entire return. The theorem does not impose a numerical bound on m or any counter. It does not assert that the endpoint satisfies the same hypotheses. The zero-slack regime and deeper simultaneous deficits are not covered by this statement.

## 1. Exact signed collision time

Let V_i=4 3^xi ... 4 3^xk 2 and V_(k+1)=2. By the inner budgets, V_1 has R=5p-1 odd returns before its even return. Its leading run at t=0 is zero, and for t=1+5a+d, 0<=d<=4, it has ell_t=1+6a+d. Its signed before-step deficit is D(t)=3t+1-ell_t: D(0)=1 and D(t)=9a+3+2d. This is strictly increasing with increments one or two, and D(R)=9p. By the signed lifting lemma, the largest number j of complete outer five-blocks is the largest t<=R with D(t)<=m+1, except that j=0 if m=0. Indeed every earlier before-step condition D(t)<=m holds, and the last endpoint requires only D(j)<=m+1. The endpoint after 5j returns is

    3^n 20 shift_(m-3j)(V_1(j)), n=6j,

with cost C_1(j)+j(10m+254)+135j(j-1). The partial clock C_1 and V_1(j) are exactly those in PostClean, section 1. If m=0 or 1, j=0. Otherwise write m=9q+b, 0<=b<9. The following nine rows give j, remaining leading run L=m+1-D(j), and the word after stripping that leading run.

| b | j | L | phase tag |
|---:|---|---:|---|
|0|5q-1|1|200|
|1|5q|0|21|
|2|5q+1|0|20|
|3|5q+1|1|20|
|4|5q+2|0|202|
|5|5q+2|1|202|
|6|5q+3|0|201|
|7|5q+3|1|201|
|8|5q+4|0|200|

Thus the first collision configuration is 3^n 20 3^L tag 3^X W. To obtain X and W exactly, write j=1+5a+d. For d<=3 take t=a; for d=4 take t=a+1. Let V_2(t)=3^ell W, with W having no leading 3. Let r=5^(k-1)-1-t be the remaining odd count before the next even of W, and D=3r+1-(ell_final-ell) its signed budget. The maximum is at the endpoint because the original clean phase has leading increments at most two. The random-access partial formula yields

    X = x1 - 3a + ell - (2 if d=4, 1 if 1<=d<=3, 0 if d=0).

Equivalently X=D+s when d=0, X=D+s-1 when 1<=d<=3, and X=D+s+1 when d=4. In the m=0 or 1 case use t=0, X=x1, and tag 4. In particular with s>=1 the finite prefix table below is in its indicated domain. All suffix events used here are already known exactly, not hypothetical odd continuations.

## 2. Finite prefix collision table

For the common no-F0 scan, the following are exact local reductions, given at n=0. Each intermediate output is odd, except the last in rows marked E. The suffix W is untouched. For n>0 prepend 3^n to odd endpoints, insert it after 20 in even endpoints, and add 10n times the return count to the listed cost. All rows use X>=1; b=2,3 require X>=2, which follows from d=0 and s>=1. A gate row stops before the next canonical return.

| b | returns | endpoint at n=0 | cost | next action |
|---:|---:|---|---:|---|
|m=0|4|3^4 200 3^X W|200|200 clock|
|m=1|5|3^(7+X) W|289|lead clock|
|0|3|3^3 200200 3^X W|135|double 200|
|1|2|3^2 2001 3^X W|80|F0 t=3|
|2|7|3^8 200 3^(X-2) W|489|200 clock|
|3|6|20 3^8 20 3^(X-2) W|410|E|
|4|3|3^3 212 3^X W|139|lead clock +4|
|5|5|3^7 1 3^X W|303|F0 t=3|
|6|4|20 3^5 20 3^(X-1) W|220|E|
|7|6|3^(8+X) W|388|lead clock|
|8|4|20 3^4 202 3^(X-1) W|220|E|

This table is obtained by the common scan/decoder, not by extrapolating in X. Each row can be checked with the opaque-prefix affine step in [three-counter-affine.js](three-counter-affine.js), using X=2+u where required and X=1+u otherwise, with u>=0. Only nonnegative affine additions/subtractions and parity-independent fixed-prefix branches are used; no operation inspects W. The gate rows have the explicit first gap 3 after the gate symbol.

## 3. Completing the event

If W has r odd returns followed by even output 20 Q, total remaining successful cost K and signed budget D, a leading prefix 3^H adds 10H(r+1) to K and ends at 20 3^H Q. The continuation 212 emits four ones at scan cost12, which is exactly two leading 3 symbols at scan cost8 plus four successful steps on that return only. This proves the lead-clock rows.

For the 200 clock, start at 3^N 200 3^Z W, with N>=3, Z+1>=D. This is the result of the three initial countdowns of 3^(N-3)20 3^(Z+1)W. Subtract their cost and length from the signed full wrapper event. The remaining exact count is 5r+1 and cost

    K+r(50N+10Z+324)+135r(r-1)+10N+10Z+16,

with endpoint 20 3^(N+6r)4 shift_(Z-3r)(Q). For b=2, Z=X-2 and X=D+s, so s>=1 suffices. For m=0, Z=x1.

For b=0 the double 200 is a composition of two prefix substitutions. If W's next output is even, it gives 20 3^(n+3)44 3^X Q at cost c(W)+10(n+3+X)+32. If W's next output is odd Q1, the endpoint is 3^(n+4)2121 3^(X-1) Q1 at cost c(W)+10(n+3+X)+48. The next return has F0 at t=3: X>=1 and Q1 begins with at least one 3. In the actual b=0 short-budget row r>=1 (q<p), so the latter case is the one used. If Q1=3^ell1 W1, the updated suffix is W1 and gate counter Y=X-1+ell1=D_new+s+1. Here D_new=D-3+ell1. This also supplies the first-event result for b=0.

For computing K and Q with no large iteration, use the known full even event of V_2. Its cost is 21 plus the full clean cost of E(x2,...,xk) plus 10 per return of that clean event (leading 3). If V_2=2, use cost37 and output 2032. Subtract the partial cost C_2(t) and the constant leading-3 surcharge 10ell(r+1), and remove ell initial 3 symbols from the suffix of the even endpoint. This is exactly the event of W, since leading runs transmit every odd return and the final even.

## 4. Completing the gate-bearing branches

The base gate 1 3^Y W (Y>=2) has the following exact output and successful cost, from the gate laws in [PostCleanAll.md](PostCleanAll.md). The table gives no leading run before the input; E means even.

| F0 | output | cost | E |
|---|---|---:|---|
|0RA|202 3^Y W|27|yes|
|1RA|20202 3^(Y-1) W|27|yes|
|0RE/1LB|2032 3^(Y-1) W|29/31|yes|
|1LA/0LE|321 3^(Y-1) W|21/41|no|
|0RB|34 3^(Y-1) W|19|no|
|1LC|3420 3^(Y-2) W|35|no|
|0LC|320020 3^(Y-2) W|49|no|

For b=5 this is the direct gate with H=n+7 leading 3 symbols, Y=X. For b=0 use H=n+6, add four to gate cost for the 212 equivalence, and use W1,Y above. For b=1 it is enclosed in 200 with H=n+2 and Y=X. An even base output 20Q produces 20 3^H Q in the direct case, or 20 3^H4Q in the enclosed case, adding 10H to cost and another16 for the enclosure. An odd base output 3P produces 3^(H+1)P directly, or 3^(H+1)21P when enclosed, adding 10H and another24 for the enclosure. These are precisely the prior prefix substitution identities.

The following common post-gate reductions are from the resulting odd words. Costs are stated at H=0; each return adds 10H at general H. Y>=4 is sufficient for all branches (the slack conditions imply it for the direct b=5 gate, and for other cases as needed). The first column says whether the base gate was direct or enclosed.

| gate type | variant | returns | endpoint (H=0) | cost |
|---|---|---:|---|---:|
|direct|1LA/0LE|4|3^6 200 3^(Y-3) W|270|
|direct|0RB|4|3^5 200 3^(Y-2) W|226|
|direct|1LC|8|3^10 200 3^(Y-4) W|660|
|direct|0LC|3|20 3^6 20 3^(Y-4) W (E)|215|
|enclosed|1LA/0LE|0|32121 3^(Y-1) W (second F0)|0|
|enclosed|0RB|5|3^8 200 3^(Y-3) W|395|
|enclosed|1LC|2|3^(Y+4) W|114|
|enclosed|0LC|5|3^8 200 3^(Y-3) W|389|

As above these are fixed opaque-prefix common scan/decoder calculations. The enclosed 1LA/0LE row is a direct gate with H increased by three, Y decreased by one, and cost surcharge4 on that gate. Every 200 output uses the exact remaining event of W: in the direct branches the strongest budget requirement is Y-3>=D (1LC); for b=5 this follows from Y=D+s-1 with s>=4. For b=0 Y=D_new+s+1. The enclosed rows require at most Y-2>=D (including the second direct gate), and Y=D+s+1. All required run lengths are nonnegative. Thus these transfers close the first even event without another unknown suffix step, and there is no F1.

## Evidence and use

Run `node test-outer-collision.js` in this directory. The first-event formula was compared directly against the exact canonical 0RE map in 744 cases (depth 1..4, including every outer counter up to the threshold at depths 1..3 and edge ranges at depth4, two slack values). The full-event formula was compared in 2,304 cases across all nine literal variants, depth1..4, slack4 and11; 1,728 had no gate, 536 one gate, and 40 two gates. The comparisons checked no earlier even, no halt, gate gap, exact endpoint, successful primitive cost and return count. These are deterministic diagnostics of the symbolic derivation, not an original-source Lean check. No local shell/Python execution was available; the tests ran in tool JavaScript.

This supplies a complete first-event clock on a substantially larger unbounded family than the fixed post-clean recurrence. The next mathematical target is the bounded slack 0..3 exceptions and then collision propagation through multiple underfunded inner counters, retaining the actual root ancestry. It does not settle any of the nine blank roots or add a global Cover.


## Refined sufficient guards (2026-12-03)

The global four-unit slack assumption for a full event is sufficient but not necessary. The first-event formula with slack >=1 already handles every non-gate row. For a direct or enclosed gap-3 gate, let Y be its local run length, W its stripped child suffix, r its remaining odd count, and write its exact even output 20 Q. Its remaining signed budget is D=3r+1-leading3(Q). All these quantities are available from the existing partial clocks. The same full-event formulas remain valid under the following **sufficient**, not claimed necessary, guards:

| F0 variant | direct | enclosed |
|---|---|---|
|0RA,1RA,0RE,1LB|Y>=2|Y>=2|
|1LA,0LE|Y>=4 and Y-2>=D|Y>=5 and Y-3>=D (direct guard after the second gate)|
|0RB|Y>=3 and Y-1>=D|Y>=4 and Y-2>=D|
|1LC|Y>=4 and Y-3>=D|Y>=2|
|0LC|Y>=4|Y>=4 and Y-2>=D|

Derivation: the base gate rows need Y>=2. For each normalized odd 200 suffix, require Z+1>=D, where Z=Y-3 (direct 1LA/0LE), Y-2 (direct 0RB), Y-4 (direct 1LC), or Y-3 (enclosed 0RB/0LC). The stated lower limits on Y retain the exact finite-prefix domains in section 4, including terminal W=2; direct 1LA/0LE at Y=3 is not assumed to normalize by the same table. Enclosed 1LC finishes by lead transport; direct 0LC gives an even endpoint immediately after its three normalization returns. Enclosed 1LA/0LE makes a direct second gate with Y-1, so that guard must also hold. These are precisely the new checks in outer-collision.js, which returns null rather than silently extending a formula outside its proven regime. The four-unit global case always passes the guards by the earlier inequalities.

This strengthens the first-even coverage at slack 1..3 without invoking a new approximation. New regression test test-refined-guards.js checked 5,103 exact cases (all nine variants, depths 1..5, outer near both endpoints and midpoint): 4,805 accepted by the strengthened guard matched the independent signed driver exactly; 298 were deliberately left outside the formula. The separate [LowSlack1LC](LowSlack1LC.md) theorem covers a large unbounded class of the previously omitted 1LC residue-five cases.
