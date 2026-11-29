# New normalized Cantor sector: leading base-four digits 11001

## Theorem (paper proof)

Let C be any integer with base-four digits 0 or 1 and leading digits 11001, including any further 0/1 tail. Set d=18+216C. Let k>=4 be its highest digit exponent, k=2h or 2h+1. For every m>=2^24*d, the authentic BB429 accelerator starting at prepared(m,d) successfully returns to section 0 or 11 within 16m+4h+15 macro steps.

This sector is outside both normalized bands in [SharpMidpoint.md](SharpMidpoint.md), and includes infinite odd-even-digit-parity obstructions: for odd k take the word 11001 followed by zeros; for even k>=6 add a low bit at position 0. The proof does not require deciding whether a third Cantor resonance exists: a split on the leading second-word digits gives a strict quantitative exit gap.

This is a new paper-level composition of the exact accelerator lemmas, not an integrated Lean-verified theorem or a genuine blank-root decision.

## 1. Sharp second-resonance parameters

Write X=16^m, H=4^i, P4=4^k, and let B>0 be the minimal positive Cantor word at a surviving ordinary second resonance. Then a=18+54B and 4^(i-1)<=B, 3B+1<=H<=4B. Take s=h+3; d<=16^s and m>=32(s+1), so the first-burst, separation and second-burst budgets of BB429ResonanceParityLarge apply. As in SharpMidpoint, either there is an early section return or there is an even midpoint with a%24=0 or 12. The 12 case uses the nonresonant exact-burst return lemma. The 0 case gives either an early return or the genuine second-resonance endpoint

    U=144X+x, V=216X+z, phase=true, u odd,
    Y=Y0+36m+27-18i, E=Y+42i,
    Y<=z<=E,
    (-2E+6)B<=x<=(-2Y+54)B,
    6delta=2z-3x-18.

Here delta=w-u-12, delta>=6, delta even and (u+1)%4=delta%4. These are the exact suffix bounds of odd_resonance_minimal_errors and the trace argument in BB429ResonanceOddSource.

The sharper first-midpoint envelopes from SharpMidpoint, with s<=d and d>=216, imply

    |3a-4dm|<=5d^2,
    |Y0-72m|<=36d.

Since 162B=3a-54 and m>=2^24 d, it follows that

    (9999/10000)*(2dm/81)<=B<=(10001/10000)*(2dm/81).    (1)

In particular 100000<=B<=m^2 and i>=3. Also i<=m/16384: for i>=32 use 4^(i-1)>=2^28 i^2 (induction, since (i+1)^2<=4i^2), and for smaller i use m>=2^24 d.

The physical endpoint bounds give delta>=(Y-27)B+6 and delta<=E B+E/3. Using d<=m/2^24 and i<=m/16384 gives

    (9999/10000)*108m B<=delta<=(10001/10000)*108m B.    (2)

For the lower bound, 36d+18i<=108m/10000; for the upper, E<=108m+36d+27+24i<=108m*(100004/100000), and B>=100000 implies (1+1/(3B))*(100004/100000)<=10001/10000.

## 2. Leading-word split

Define the rational q=P4*delta/H^2 and b=B/4^(i-1). The first leading digits 11001 give

    321/256 <= C/P4 <= 241/192
    321/256 <= d/(216P4) <= 3857/3072.

The second upper bound includes 18/(216P4)<=1/3072. Since b is a normalized Cantor word, either 1<=b<=49/48 (second and third digits both zero), or 17/16<=b<=4/3 (at least one of those digits is one). Equations (1),(2) give, with c=d/(216P4),

    (9999/10001)*(81/64)*b^2/c <= q <=
    (10001/9999)*(81/64)*b^2/c.

Direct rational comparison proves the following two disjoint cases:

    low b:   1 <= q <= 1053/1000;
    high b:  1137/1000 <= q <= 9/5.                    (3)

The exact rational extremal values are approximately 1.0078357, 1.0520504 and 1.1377520, 1.7947515 respectively. The proof uses the displayed rational bounds, not the decimal approximations.

## 3. Physical cycle normalization

For even k take J=m+h-i; for odd k take J=m+h+1-i. These are positive since i<=m/16384. At the second-resonance endpoint let D=delta*16^J, A=3u+delta+24J. Then D/X=q for even k and D/X=4q for odd k. The exact identity

    3A=216X+z-36+72J

gives 72X<=A<=(72001/1000)X. Indeed z<=109m, J<=2m, so A<=72X+85m, and X>=85000m for m>=5 (elementary induction). Also X>=10^6.

The high-b case immediately meets the three guards of LowReturnBand.return_test for even k, or OddBurstPump.cycle_one_test for odd k. In particular 64D>=72.768X (even) or 16D>=72.768X (odd), both exceed A+3. Upper guards follow from D<=1.8X or D<=7.2X. These give section return within 4J+6 or 4J+4, respectively.

In the low-b case there exists a natural v=(A-D)/3 because D=delta mod3 and A=delta mod3. From D<=4.212X, A>=72X we have 16D+21<=A, equivalent to 5D+7<=v. Therefore the exact LowReturnBand.cycles theorem executes J cycles to phase(v,D), and the same guard permits one more cycle, obtaining phase(v1,16D), with 3v1+16D=A+24.

For even k, D<=1.053X. Thus 4*(16D)+57<=A+24, so the exact Oe,F pair (LowBoundary.two_step) applies at phase(v1,16D). It gives an odd state (v2,w2) with rank R=2v2+w2=A+50 and 3(v2+3)=A+51-64D.

For odd k, D<=4.212X and after the extra cycle take (v2,w2)=phase(v1,16D), with rank R=A+36 and 3(v2+3)=A+33-16D. Both cases have

    72X<=R<=72.002X,
    3(v2+3)<=8.01X,
    16*3(v2+3)-(R+12)>= (1728/1000)X.

For the last inequality use 15A-1024D+754 in the even case and 15A-256D+480 in the odd case, and the upper bound q<=1.053. All these inequalities have strict margin at X>=10^6.

## 4. Finite escape through positive corridor

Starting at the odd state (v2,w2), the first three F steps are guaranteed: after t F steps the first counter plus three is 2^t*(v2+3) and rank is R+3t; the next F guard is 4*2^t*(v2+3)-9<=R+3t. For t=0,1,2 this follows from 3(v2+3)<=8.01X and R>=72X.

After three F steps w is even. If F is no longer available, next is a successful section return: every even branch below 2u+3 in BB429.next resets to 0 or 11, including the exact boundary rows. Otherwise take the fourth F. Its output p is odd, with U=6*16*(v2+3), V=3(R+12). In the notation of BB429CoarseExitExtended,

    corridorGap(p) = 6*(16*3(v2+3)-(R+12))-phaseDefect(phaseOf p)
                   >= 10X,
    360<=Vc(p)<=217X.

Thus 4^3*corridorGap(p)>Vc(p)+42*3+72 and the existing above_return theorem closes in at most six more transitions. No possible odd halt is skipped: the guaranteed F prefix and final above-corridor induction both exclude it.

The low-b exit costs at most 4J+16 steps (even k), or 4J+14 (odd k). Since i>=3, either is at most 4(m+h)+8. In combination with first midpoint 8m+4, F burst K, and ordinary prefix 2I, where K+2I=4m+3, this yields the stated 16m+4h+15 bound, including all earlier returns.

## Why this matters

This is a strict new full-leading-prefix family, not just a density argument or a fixed-word numerical check. The key new idea is to use a finite F escape into the positive corridor for a gap missed by the two geometric return bands. It establishes an extensible path: split normalized Cantor words by leading digits and use exact rational margins to obtain universal branch-word closures without inspecting the root numerically. It does not show that all possible first Cantor prefixes can be covered, nor prove an inductive closed family for the blank trajectory. The final exact BB(6) upper bound remains open.
