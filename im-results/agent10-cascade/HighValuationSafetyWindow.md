# Effective growing safety window following a high-valuation exit

**Status:** new paper theorem for the exact #746 reset equations, relying on effective logarithmic-form bounds of Yu and Matveev; not source-kernel-checked, not a blank-root decision. This extends the ternary regime of [ResonanceStreakLogarithmicBound.md](ResonanceStreakLogarithmicBound.md) to arbitrary prepared high-valuation entries and to intervening even exits.

## Theorem

Fix rational 0 <= theta < 1 and 0 < epsilon < (1-theta)/2. For every sufficiently large odd source level J, if its odd valuation t satisfies

    J-t <= J^theta,

its child is nonfatal, and no fatality can occur within the next

    floor(((1-theta)/2-epsilon) log J / log log J)

level exits, odd or even, including arbitrary same-level even resets. The threshold in J is effective (not numerically evaluated). More generally the envelope criterion below is uniform in the gap g=J-t, even for g not a power of J.

This is a forward safety window following a high-valuation reset, not an assertion that the high-valuation reset itself is authentic or that an infinite trajectory contains one. The fixed-distance non-effective result [SublinearFatalValuations.md](SublinearFatalValuations.md) covers a wider range t>=eta J, but does not give a growing window.

## 1. Initial envelope

With the source band 6*2^J+1 <= 2^t*d <= 8*2^J-1 and d positive odd, we have

    6*2^g+1 <= d <= 8*2^g-1,  g=J-t>=0,
    x=3^T*d, T=t+1.

Set K to the child level. For g=o(J), the established strict-growth and level-gap bounds imply J<K<=3J and J/2<=T<=2J for all large J. Set E0=max(g+3,ceil(10 log2(J+2))). The initial entry satisfies the ternary representation (II) from the two-regime note:

    2^H x=A*3^T+B*2^K+C,
    K<=k<=K+E, 0<=H<=E,
    A positive odd, B,C nonnegative,
    A,B,C<=2^E.

Initially A=d, B=C=H=0, k=K. Retain the same fixed T,K forever. Let v=2k+5 and Q=2^(k+4)+v. All arguments below are uniform once E log^2(J+2) is at most a sufficiently small absolute effective multiple of J. In particular k<=4J.

## 2. All same-level runs and even exits

The exact same-level even reset is x'=(Q+x)/2. With r>=0 same-level resets, the result is x_r=Q-(Q-x)/2^r. For an even level exit after these resets, put n=r+1. The child y has level k+1 and

    2^n*y=x+(2^n-1)*Q,
    Q-y=(Q-x)/2^n.

The second identity is positive because the source deficit is positive. Both Q and y are odd, so its right side is even, hence n+1<=v2(Q-x). The identical deficit calculation as in Section 3 of the two-regime note gives

    2^H*(Q-x)=(2^(H+k+4-K)-B)*2^K + (2^H*v-C)-A*3^T.

The second sum has nonzero value: |2^H*v-C|<=2^(2E+1), whereas A*3^T>=3^(J/2). Yu bounds its 2-adic valuation by c1 E log(J+2)<K, so H+v2(Q-x)<=c1 E log(J+2). Thus H+n<=c1 E log(J+2).

Consequently the even child has exact updated representation

    H'=H+n, A'=A,
    B'=B+(2^n-1)*2^(H+k+4-K),
    C'=C+(2^n-1)*2^H*v.

It preserves the sign and parity hypotheses. All new logarithmic coefficient sizes, H', and k+1-K are O(E log(J+2)), with absolute effective constants. This proof actually bounds any same-level run length r before either kind of level exit; there is no assumption on the depth of the run. A fatal state cannot arise during a same-level run from a nonfatal entry because the same-level reset strictly increases x and the unique fatal coordinate of that level is its lower endpoint G(k).

For a genuine odd level exit, Section 3 of the two-regime note gives the larger envelope bound O(E log^2(J+2)). It does not use the history of x before the initial ternary representation.

## 3. Uniform exclusion and growing window

Section 4 of that note excludes direct fatality and an adjacent even fatal tail whenever the envelope is small enough. In particular every representation (II) in the permitted range is nonfatal, including after an intervening even exit. Choose an absolute effective D large enough that a valid next envelope is

    E_next=ceil(D E log^2(J+2))

for either kind of exit. Choose an absolute effective c>0 small enough for the preceding estimates and fatal exclusions, and define E_i by this recurrence from E0. Then **all level entries through the first i exits are nonfatal whenever E_i log^2(J+2)<=c J**, for sufficiently large J. The estimates are monotone in E, so the condition covers every earlier entry too. This is the general gap-dependent effective criterion.

If g<=J^theta, then log E0 <= theta log J+O(log log J) (including theta=0). For i<=((1-theta)/2-epsilon) log J/log log J,

    log E_i <= (1-2epsilon+o(1))*log J.

In particular E_i log^2(J+2)=o(J), uniformly over all the intervening exit types. This proves the stated safety window. If the trajectory fails to reach another level because it halts, it would have to do so at the current entry or within the same-level run, both of which are already excluded; infinite nonhalting within a level would also satisfy the no-fatality conclusion.

## 4. Interpretation

A high-valuation event with t near its maximum J cannot serve as an immediate route to fatality, and creates a growing safe window even when the trajectory subsequently has low valuations or isolated even exits. The argument does not depend on the even-parent provenance of the high-valuation child. For t=J-O(log J), the lower bound is asymptotically (1/2-epsilon) log J/log log J. The non-effective sparse-dyadic theorem covers fixed fractional t/J more broadly, but for fixed suffix depth only. These complementary results do not solve the authentic blank-root problem, and the original-source 50,000 cutoff and Canonical37 count are unchanged.

The effective constants and all external theorem dependencies are those in ResonanceStreakLogarithmicBound.md. No CI or new numerical cutoff is claimed here.
