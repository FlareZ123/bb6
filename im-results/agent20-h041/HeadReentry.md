# H041: root-compatible odd two-gap reset and separated-cycle re-entry

**Status:** uniform exact symbolic word-model theorems under explicit sufficient conditions. Not an original-source Lean acceptance, machine decision, or Cover decrement. The [head_reentry.py](head_reentry.py) checker extends [tail_core.py](tail_core.py) and [all_dimension_cycle.py](all_dimension_cycle.py).

## A refinement of the 15-cycle hypotheses

The all-dimension proof in [Cycle15.md](Cycle15.md) exposes at most the first layer of the separated raw tail. The first nonleading gap must satisfy the strong bound used in the checker. For any deeper layer, only its separated-lift hypothesis is used. Thus for r>=8, with H=4^(r−1) and d_i=4^(r−1−i), one full cycle is also proved whenever
```
a0 >= 10^6 H,
a1 >= 32 d_1+100,
ai >= 15 d_i (2<=i<r).
```
At event e=0,...,14 each deeper gap has at least d_i left, exactly the loss of its child layer. Its entire F-profile is the same as in Cycle15.md, so all guard computations and clock cancellation are unchanged. The final output may have a zero gap. This removes a needless restriction near impending tail collisions; it does not permit jumping past one.

## Odd two-gap collision with arbitrarily large remaining last gap

Consider an odd-three root with r>=8 gaps, one leading gap x, r−3 middle gaps, and last two gaps (a,b). Write n=r−3, h=4^n, q=floor(a/4), m=a mod4, b'=b−q. Assume m in {1,3} and b'>=1000. The autonomous suffix theorem of [TailPop.md](TailPop.md) predicts q ordinary decrements followed by five events with types odd3, stop3, odd0, stop3, odd2, returning to odd3 and removing both final gaps. This section supplies a sufficient **root-compatibility theorem**, not merely an isolated suffix calculation.

Put H0=16h and Hc=(3b'+7)h if m=1, or (3b'+12)h if m=3. The starting root satisfies the following conditions:
* x>=10^6(H0+Hc).
* The first middle gap g1 is at least 4q h + 8(H0+Hc)+100.
* Each deeper middle gap g_j (j=2,...,n, counted from the left) is at least 4^(n−j) L, where L is the autonomous total loss, i.e. 3b+13q+14 for m=1, or 3b+13q+20 for m=3.

Apply floor(q/15) full cycles using the weakened cycle hypothesis above. The first middle gap has ample margin throughout; the deeper gaps can pay the exact accumulated losses, and the final two gaps remain separated during these q ordinary decrements. At the last full cycle endpoint denote the leading gap by X and first middle gap by G. The remaining p=q mod15 steps and the five collision/reset events are executed symbolically by odd_collision(m,p). The normalization scales, in units of h, are
```
16 (p ordinary events),
3b'+7 or 3b'+12,
2 or 3,
2,
2,
1.
```
These follow from the two-gap terminal-core loss table. The odd0 and odd2 events have J(2)=B at the root rather than K(2)=P, so the first gap is stable immediately; the suffix normalization is computed separately.

The symbolic domain takes h=4^5(1+3z0), Y=1000h+4^5 z3 (representing b'h), X=10^6(16h+3Y+(7 or 12)h)+z1, G=8(16h+3Y+(7 or 12)h)+100+z5. All zi are independent nonnegative integers. Every actual h=4^(r−3), b'>=1000 and admissible X,G lies in this domain. All 30 pairs (m,p) completed with exact coefficientwise guards; any unproved sign or floor would have raised.

The resulting root has a new leading block of either three or four gaps, explicitly affine in X,h,Y and calculated by the checker, followed by every surviving middle gap. The final two gaps are gone, and the terminal core is 3. In particular:
```
g_j' = g_j − 4^(n−j) L                (j>=2)
g_1' = g_1 − 4^(n−1) L + epsilon,
epsilon = 2 if q mod15 in {2,5,8}, else 0.
```
The +2 is a genuine head-interaction correction: an earlier rigid extraction expecting every gap to pay precisely the autonomous loss rejected those three phases. The flexible extraction checks a complete opaque child, preserves every deeper layer, and records the actual first-layer gap; it never assumes the autonomous gap formula when it is exposed.

The root thus executes q+5 terminal events without a halt. The exact number of root returns is obtained by the full-cycle geometric sum and the affine symbolic count returned by odd_collision. The residual primitive-transition clock is not claimed.

### The event-14038 reset

The recorded exact frontier has r=8, a=199, b=19415. Then q=49, m=3, b'=19366, h=1024, L=58902. Its leading gap is 264 digits and first middle gap 118 digits, much greater than the stated bounds. All deeper gaps satisfy the scaled loss bounds, including the nearest gap 198159. Therefore this root-compatibility theorem proves the full 54-event terminal reset to event 14092 (assuming the retained word-model frontier), not just an autonomous calculation. Since q mod15=4 the epsilon correction is zero; the predicted last middle gap is 139257 as previously observed. No longer finite frontier is claimed.

## Uniform re-entry after a single final-gap pop

Let a root satisfy the arbitrary-duration one-gap pop theorem in TailPop.md, with original dimension r. At its endpoint set h=4^(r−2), let t=b mod15, X be the post-countdown leading parameter used in the affine head-block table, and write the root as that head block followed by its surviving r−2 middle gaps and terminal 3.

Assume additionally:
```
X >= 10^14 h,
g_1 >= 10^12 h,
g_j >= (N+32) h/4^j+100  (j>=2),
```
where N=132 for all r>=22, or N=209 for r=8,9,10. Here the g_j are **post-pop** gaps, not the original gaps. During the re-entry segment all terminal events are odd-three; after at most N further events the whole root again satisfies the original full 15-cycle sufficient separation conditions in its new dimension. This is a true macro return to the separated growth region, not only a safe terminal marker.

The proof retains the r−2 middle layers as an opaque suffix of scale h. The head block is explicit; adjacent B defects are represented by zero gaps, rather than rejected. At most the first middle layer is exposed. After every event the opaque residual must be fully normalized, and all explicit pairs must form a normal B/A word. Every deeper gap decreases by h/4^j, so the stated guard is enough to preserve its separation and leave the final margin. The first middle gap is tracked exactly by flexible extraction. The checker returns the actual new head and first-gap difference. In particular it does not require the newly generated head to retain its old length or order.

For every exponent r−2>=20, write it as 20+j+9k, 0<=j<9. Since 4^9=1 mod27, h=4^(20+j)(1+27z0) with z0 a nonnegative integer. This handles the rational coefficients/floor guards that would be indeterminate in the coarser h=4^20(1+3z) domain. The driver uses independent x and g1 excess variables. All 135 symbolic cases (15 residues times 9 congruence classes) returned the same event count and head length table:

| t | Further events | New explicit head gaps |
|---:|---:|---:|
|0|72|4|
|1|80|4|
|2|132|12|
|3|67|3|
|4|95|6|
|5|62|9|
|6|42|4|
|7|83|4|
|8|79|7|
|9|45|2|
|10|26|2|
|11|52|3|
|12|48|2|
|13|0|1|
|14|77|3|

Fixed dimensions r=8,9,10 were also checked symbolically in X,g1, with maximum 209 events; their table differs in several cases and is stored in the checker. No claim for r=11,...,21 is made here. The exact numerical output vector/return count is available directly from the checker. The high-dimensional proof is an unbounded-dimension symbolic certificate, not a finite numerical roster.

## What this does and does not settle

The two new theorems close significant finite-phase gaps in the H041 analysis. In particular a terminal reset need not break the exact 15-cycle acceleration permanently, and a large odd penultimate collision can be passed independently of all deeper middle-gap magnitudes. They still do **not** close an all-time induction: a generated head can contain many moderate gaps and may collide before the next final-gap countdown ends. The head-compatible odd two-gap theorem requires a large residual last gap and substantial first-middle margin; it does not cover every even collision, small residual or simultaneous collision. Arbitrary heads can expose more than one protected layer. The next step is a closed collision/re-entry controller for these newly generated head blocks, with an invariant preventing the dangerous two-gap hyperplane and insufficiently protected terminal clusters on the actual orbit.

Reproduce: python head_reentry.py --collision; python head_reentry.py --high j (j=0,...,8); python head_reentry.py --fixed p (p=6,7,8). The 30 collision classes were locally executed with the final exact correction assertions. The re-entry cases were executed with the equivalent symbolic driver before packaging; the final script additionally asserts the first-middle final margin, which is not independently replayed across all 180 cases in this checkpoint. Source SHA256 b75088815411971e91a087c91a0ccfda0fd0fb17ff4399df997e9a81680bdb9e, Git blob e73e36fbc255edfa12db9d333c909c4ce234cbc3. No new Lean/source acceptance.
