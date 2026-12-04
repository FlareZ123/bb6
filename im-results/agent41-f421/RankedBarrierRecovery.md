# Rank-budgeted recovery of arbitrary near P parity obstructions

**Status:** exact conditional source-word theorem with primitive clock, using the existing saturated carry and odd-return identities. This removes the need to treat an even terminal in a Q-scaled all-marked near block as a dead end. It does not prove that the resulting suspended suffix can always be resumed, does not evaluate the authentic lifetime endpoint, and is not new Lean acceptance or a F421 decision.

Use far-to-near order, P=10, Q=01, Z=00, E=011. The original source word is P^a Q^b M(N) U, where U is completely arbitrary. The marked rows N have p_i>=0 and q_i>=2^i (a farthest q_0=0 is allowed only if p_0>0). Require a>=1,b>=2. If any initial p_i=0, require b>=2^n+1, where n=|N|. Otherwise there is no width-dependent leader requirement.

## Exact recovery theorem

Perform the maximal ordinary-carry block of [event_carry.js](event_carry.js), including safe exhaustion; normalize clear zero-P ghosts by merging toward the nearer Q. The resulting leaders are A,D. If there are no marks left, return the clear list (do not claim a scan of U). Otherwise the nearest remaining mark is a zero-P barrier: before the first short Q, every nonfarthest initially marked row has q>=2; the optional farthest zero Q can only become short after its final hit, when no mark remains. A positive nearest mark would permit a further ordinary carry, contrary to maximality. Thus there is a clear positive near prefix C of width m, barrier (0,r,true), and suspended farther rows F.

The odd D crossing at this barrier gives leaders (1,A+1), marked rows J, terminal P^x E Q^(r-1) F U. Its exact word is the existing arbitrary-clear-prefix identity ([ArbitraryBarrier.md](ArbitraryBarrier.md)), with

    x = C_0.q if m>0, otherwise D
    J_i = (C_(i+1).q, C_i.p-1) for i<m-1
    J_(m-1) = (D,C_(m-1).p-1).

The new key bound is **x>=3 and J_i.p>=4*2^i+1**, with no requirement on J_i.q except nonnegativity. Indeed every positive retained C row was originally marked and has received an odd number of visits, hence at least one Q increment. Its original rank is at least i+1. Therefore C_0.q>=3, C_(i+1).q>=2^(i+2)+1. For the last J row: if the zero barrier was initially positive, it has exhausted a positive even P, with at least two incoming carries. For every surviving marked-to-clear row on its nearer side the incoming count is exactly twice the outgoing count plus one; deleted intervening rows can only increase the incoming count. With m survivors the total incoming carries k>=3*2^m-1. Thus D>=b+k>=3*2^m+1>=2^(m+1)+1. If the barrier was initially zero, m<=n-1 and D>=b>=2^n+1 suffice instead. The empty-C case uses x=D>=3 by the same alternatives.

## A closed second block and exact endpoint

Let z be the greatest index in J with q=0, if any. Because J_i.p>=4*2^i+1, no P exhausts even over the full 2^m-1 carries. With all q>=1 the ordinary marked drain is full. If q=0, the first hit gives a clear Q=1; the next borrow through that row would not be ordinary. The capacity fold resets to one at each zero Q. The greatest such index is the first short-Q boundary, and the exact maximal count is

    h = 2^(m-z)-1 if z exists, otherwise 2^m-1.

In the short case, only rows i>=z are visited (incoming visits 2^(i-z+1)-1, all these rows clear). In the full case all J clear. In both, every residual T_i.p>=2*2^i+2.

The next odd E return is therefore legal, with two cases.

* **Full:** all clear Q>=2 and the terminal is P^x E. The resulting marked list L has length m+1, farthest row (T_0.q,x-1) (use D2 in place of T_0.q if m=0), and subsequent rows (T_(i+1).q or D2,T_i.p-1). Its leaders are (1,2^(m+1)). The suffix is P Q^(r-1) F U. In particular the barrier became a clear unit separator.
* **Short:** the row z is clear with Q=1. Cross the positive clear nearer rows and this row, using the first bit of the next P, whose length T is at least two (the next unvisited J row, or x if z=0). The output marked L has length m-z, with rows (T_(i+1).q or D2,T_i.p-1) for i=z,...,m-1. Its leaders are (1,2^(m-z+1)). The suspended suffix begins P 0 P^(T-1), followed by the unchanged mark/Q of that next row and the remaining D-origin tail; for z=0 the suffix is P 0 P^(x-1) E Q^(r-1) F U. No bit of the arbitrary U is read.

Here D2 is the Q leader of the second carry block. In both cases **every new p>0, q_i>=2^i+1 and b>=2^|L|**. For the full case, the extra farthest row has q=x-1>=2, and row i+1 has q>=2*2^i+1. For short case the index shift is toward smaller ranks, so the stronger bound also holds. There are exactly two saturated blocks and two principal odd crossings in the barrier case. Their primitive clock is the sum of the two saturated-clock formulas and the two odd costs, 8A+sum_J(4p+8q+4)+4x+13 and 8A2+sum_L(4p+8q+4)+13. All operations are O(n) arbitrary-precision arithmetic, not a bit-complexity bound. The proof uses the prior source-word identities, not an assumption that an even-P terminal itself is an ordinary drain.

## Application and remaining work

This directly covers an arbitrary even-P terminal in the first marked drain of the first sandwich sweep, with no parity or magnitude restrictions on near P beyond positivity. It also covers a second-drain failure after an ordinary middle carry, including zero-P marked rows created by clear unit P, when the leader bound holds. In the first sweep that leader bound follows from the preceding drain and +1 leader increment: the old width is at least the new width, and the old b>=2^oldWidth. The Q scale budget survives the first drain and that carry. It is not necessary to compute a separate bespoke finite recovery for each such obstruction. The all-clear outcome still requires the appropriate suffix action.

The remaining key quantifier is **resumption of the suspended suffix**, especially the short-Q twisted branch. A Q-scaled local prefix is not an all-time safety invariant merely because this theorem restores it. The second-sweep failure uses a different strict-P/Q-only interface and needs its own recovery argument. We do not yet have an authentic astronomical F421 endpoint. A new arbitrary-prefix theorem that processes all suspension types without losing the source budgets would be materially stronger than this local recovery.

## Reproduction

Run python3 ranked_barrier.py (seed 421041). 2,000 constructed cases: 1,144 clear, 816 full barrier, 40 short barrier. 1,996 exact endpoint and primitive-clock comparisons against the literal six-state transition table, with a hostile opaque suffix beginning 111; 4 clocks exceed the test cap 500,000 and were not primitive-replayed. Maximum checked clock 478,608. This is separate from the proof. The test deliberately includes initial zero marks and optional farthest q=0, with the necessary p>0 restriction. No authentic blank-root computation is claimed.
