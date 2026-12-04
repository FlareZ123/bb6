# Parametric 15-terminal-event growth families for H041

This is a computer-assisted algebraic identity for unbounded families of configurations, not an unconditional nonhalting proof.

Let A=02, B=22, and define the odd-3 event word V_r(a)=B A^{a0} ... B A^{a(r-1)} 3. For each of r=8,9,10, the following theorem holds whenever the independent gap variables satisfy the componentwise lower bounds below.

After exactly 15 terminal events (including all their intervening zero-stop returns), the root word is V_r(a'), and no terminal halt occurs, with
    a'_0=3a_0+C_r,
    a'_i=a_i-15*4^{r-1-i}  (1<=i<r).
The complete segment takes 6a_0+R_r root returns and
    162 a_0^2 + sum_i Q_{r,i} a_i + K_r
defined primitive transitions.

r=8:
    bounds = [1000000000,131172,32868,8292,2148,612,228,132]
    C=405432596, R=1216052028, K=3284405948572333095
    Q=[43794978436,2211990,553110,138390,34710,8790,2310,690]
r=9:
    bounds = [1000000000000000,100000000,1000000,100000000,100000,100000,10000,10000,50]
    C=1611376916, R=4833147708, K=51940055122403325117
    Q=[174061737604,8847510,2211990,553110,138390,34710,8790,2310,690]
r=10:
    bounds = [1000000000000,2097252,524388,131172,32868,8292,2148,612,228,132]
    C=6435154196, R=19301530428, K=828613132236728104275
    Q=[695128774276,35389590,8847510,2211990,553110,138390,34710,8790,2310,690]

## Proof method

symbolic_cycle.py runs the exact return and deficit/cluster algorithms using formal integer polynomials in independent nonnegative variables z_i, substituting a_i=lower_i+z_i. Each branch comparison is justified only by a coefficientwise sign check; uncertain equality, inequality, floor division, or conversion to an index raises Indeterminate. Floor divisions are accepted only when every nonconstant coefficient is divisible. Exact unlimited subcalls may replace a symbolic finite budget only if the resulting count is within the budget. The crossing search starts with constant doubling when the upper bracket is symbolic. Every final word, return-count polynomial and clock polynomial is checked coefficientwise. The fifteen-step identities for all three dimensions were executed successfully in the local Python evaluator. The standalone checker shares the committed algorithms; a fresh standalone/Lean replay is not claimed.

This gives a direct proof from the finite prefix rewrites in FullReturnMap.md, Deficit.md and CollisionBlocks.md, not interpolation of a finite sample. Each numerical lower bound is sufficient rather than asserted minimal.

For repeated admissible cycles, write y=a0+C/2, d=C/2, p=3^n. Then x_j=y 3^j-d. The sums of x_j and x_j^2 for j=0,...,n-1 are
    S1=y(p-1)/2-nd,
    S2=y^2(p^2-1)/8-yd(p-1)+nd^2.
The other gaps are arithmetic progressions. Thus a jump of n cycles requires only exact integer exponentiation and a fixed number of polynomial operations, and accounts for every primitive step.

## Frontier and research direction

The authenticated computational path from event 38 used exact numeric normalization except for these certified jumps:
- event 496 -> 931: 29 cycles of r=9
- event 1021 -> 2656: 109 cycles of r=10
- event 2678 -> 6023: 223 cycles of r=8.
The terminal configurations at these endpoints are recorded in frontier.json (arbitrary precision integers, parse with Python or another lossless parser). Event 6023 is still odd-3. Its clock has 238 decimal digits. The leading gap has 118 digits. No actual F0 halt has been found.

A useful conjectural dimension-independent form is C_r=24535*4^{r-1}+3451156, R_r=73590*4^{r-1}+10353468, Q_{r,0}=2650284*4^{r-1}+372725380, Q_{r,i}=540*4^{r-1-i}+150 for i>0. These formulas agree with the three proved dimensions; general r is NOT proved. The remaining substantive obstruction is a global invariant covering collisions when a tail gap crosses its lower bound. The 15-cycle alone does not close an invariant because its tail gaps decrease. In particular neither this finite clock nor the exponential growth implies a weighted Cover or nonhalting.


## Final extension

Two more dimensions were checked by the same exact local polynomial execution, r=7 and r=11, now included in symbolic_cycle.py. Thus the proved family dimensions are 7 through 11 inclusive (not all r). For r=7 bounds [1000000000,32868,8292,2148,612,228,132], C=103946516, R=311778108, K=215032411661472657, Q=[11228288644,553110,138390,34710,8790,2310,690]. For r=11 bounds [10000000000000,8388708,2097252,524388,131172,32868,8292,2148,612,228,132], C=25730263316, R=77175061308, K=13248113127398040204777, Q=[2779396920964,141557910,35389590,8847510,2211990,553110,138390,34710,8790,2310,690]. The conjectural dimension-independent formulas agree here too.

The exact numeric continuation from event 6023 to 6073, followed by 531 admissible r=8 cycles, reaches event 14038, still odd-3, at a 529-digit primitive clock. See frontier14038.json for both jump endpoints. No verdict.

Conjectural clock constant, interpolated from the five proved dimensions: with h=4^(r-1), K_r=12046150044*h^2+3081104985506*h+311344384241527+150*r. This is only a fit, not a dimension-independent proof.

## Direct-index extension (2026-12-04)

[cycle15_general.py](cycle15_general.py) uses the candidate dimension-polynomial constants above and a uniform family of lower bounds: with h=4^(r-1), a0>=10^6 h and ai>=32*4^(r-1-i)+100 for i>0. It proves each requested dimension separately by exact coefficientwise polynomial execution, including the clock identity. New successful dimensions r=15,16,17,18,20,30, plus 7 and 8 with the new uniform lower bounds. **This is not a proof for every r.** The checker does not permit a jump until the actual dimension has passed its complete 15-event certificate.

The direct deficit index in [DirectDeficit.md](DirectDeficit.md) makes these checks practical. The actual trajectory reached event 160000, odd-3, 21 defects and a 17,067-bit defined-transition clock. From event 16000 the certified jumps were 16002→19242 (r17), 19306→31156 (r16), 31266→73026 (r16), 73058→153218 (r15), 153404→159989 (r16), with 405 ordinary event evaluations. The intervening stop3 at event 153350 returned to odd2 then odd3. Canonical JSON of the event-160000 frontier (keys event,word,clock,returns; sorted keys, compact separators) has SHA-256 `7237dddc9140415131cb01e0f71bff7e4a98f24080325cd4feaeb9fb7e418f3b`. Replay from frontier14038.json with the script rather than materializing its giant integers in a report. The resulting last gap is 1900914042. The trace is finite evidence, not a verdict. The [general collision lift identities](CollisionLifts.md) are an independent mathematical advance toward handling the next collision.
