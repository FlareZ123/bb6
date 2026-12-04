# H041: dimension-independent counted 15-event cycle

**Status: uniform mathematical identity in the exact paper-level return model; not an original-machine Lean certificate or a decision.** This supersedes the earlier dimension-by-dimension conjecture. The checker [all_dimension_cycle.py](all_dimension_cycle.py) executes a single symbolic separated-suffix proof for every dimension r≥8 and arbitrary independent nonnegative gap excesses. The r=7 case follows from the existing fixed-dimension [cycle15_general.py](cycle15_general.py) certificate (also checked with the opaque-suffix calculus by fixing H=4096). This is a genuine unbounded-dimension statement, not polynomial interpolation or a finite roster of r values.

## The identity

Use A=02, B=22, P=002. Write V_r(a)=B A^{a0} ... B A^{a(r−1)} 3 and H=4^{r−1}. For r≥7 assume
```
a0 ≥ 10^6 H,
ai ≥ 32*4^{r−1−i}+100  (1≤i<r).
```
Then the next 15 terminal events (including all their intervening zero-stop returns) are odd-three and return to V_r(a'), where
```
a0' = 3 a0 + C,              C=24535 H+3451156
ai' = ai−15*4^{r−1−i}       (i>0).
```
The exact number of root returns is 6 a0+R, R=73590 H+10353468. The exact number of **defined primitive transitions** is
```
162 a0^2 + Q0 a0 + Σ_{i=1}^{r−1} Qi ai + K
Q0 = 2650284 H+372725380
Qi = 540*4^{r−1−i}+150
K  = 12046150044 H^2+3081104985506 H+311344384241527+150 r.
```
The separate undefined halt query convention is irrelevant on these nonhalting segments.

## Why this proves all dimensions

Let W=P A^{b1} ... P A^{b(r−1)} C3 be the separated raw suffix after the first gap, with C=00 in this paragraph. By [Deficit.md](Deficit.md) and [CollisionLifts.md](CollisionLifts.md), its complete F-normalization has c=2H−1 calls, p=H stable leading A pairs, and residual B A^{b1−H/4} ... B A^{b(r−1)−1} 3. At intermediate call index k, the leading A count is ceil(k/2) and the deficit is floor(k/2). Instead of generating r−1 layers, retain the abstract stripped residual T(i,k) of the i-th separated layer after k of its F calls, with H_i=H/4^i, c_i=2H_i−1. For a budget j≤c_i−k, evaluating that residual yields exactly
```
A^(ceil((k+j)/2)−ceil(k/2)) T(i,k+j).
```
This follows by stripping stable A pairs; the abstract token is never treated as a literal digit.

When a collision actually inspects the token, expose one layer using the proved four-phase identity. Set q=floor(k/4), d=k mod 4, z=ceil(q/2), e=b−q+z, and child T(i+1,q). The residual T(i,k) is respectively
```
d=0: P A^e child
d=1: 2 A^e child
d=2: P 2 A^(e−1) child
d=3: B A^(e−1) child.
```
The guard b≥H_(i+1)+2 is explicitly checked. A lazy boundary marker distinguishes even alignment from a final unpaired explicit digit adjoining the opaque token; no terminal marker is guessed. In the actual symbolic certificate the first 14 events never expose the tail at all, and the 15th exposes only its first layer. The child remains opaque. After each event the tail is fully normalized; any exposed gap is checked against its exact expected decrement, and the unexposed residual is identified by its complete call index. Thus the reasoning is independent of every deeper layer, not just of the finitely many tested dimensions.

The symbolic variables are H=4^7(1+3z0), a0=10^6 H+z1, and b1=32(H/4)+100+z2 minus the exact event decrement, with independent nonnegative integers zi. Every H=4^{r−1}, r≥8 satisfies this divisibility and congruence. Every comparison is decided by coefficientwise sign; nonconstant floors require coefficient divisibility. Unproved branches, overexposure and wrong word identities raise. The proof uses the earlier exact alternating bulk, cluster and six-call rewrites, not samples of polynomial coefficients. For the r=7 exception run the original fixed-dimension checker at r=7; the variable-H branch at that boundary need not be the same.

## Exact clocks and proof of cancellation

If W=P A^b V, cumulative F scan and first-digit sums through k=4q+d calls are
```
L_W(k) = 7q(q−1)/2+(b+7)q+L_V(q)
          + [d≥1](2q+1)+[d≥2](2q+2)+[d≥3](2q+2)
S_W(k) = 4q+S_V(q)+2[d≥2].
```
Indeed the four calls of block q scan 2q+1, 2q+2, 2q+2, and q+b+2+L_(V,q) pairs respectively, with first-digit sum 4+S_(V,q). For T(i,k) stripped of its stable prefix the next j calls have scan count L_i(k+j)−L_i(k)−ceil(k/2) j and digit sum S_i(k+j)−S_i(k). **The subtraction is essential**; omitting it double-counts the stripped stable pairs.

Lower-layer partial clock symbols are kept as formal polynomial indeterminates. At the end of each event the checker subtracts the complete suffix L,S and requires that every partial-clock indeterminate cancel. Hence no assumptions about deeper partial times enter the result. For d_i=4^{r−1−i}, b_i=a_i−e d_i at event e, geometric sums give
```
D1=(H−1)/3; D2=(H^2−1)/15
L_W=1+14D2+5D1−(r−1)+2Σ d_i b_i−Σ b_i
S_W=8D1−2(r−1).
```
The terminal odd-three return costs 27+28(total pairs)+10(total B pairs). Its three special zero-stops cost 14, 52+18(first gap), and 24, and leave B 2 A^{first gap} F(remaining raw suffix). The subsequent stable-root F calls cost 24k+18L+5S. The proof driver sums these terms and checks the full quadratic clock identity with exact rational polynomial arithmetic. This is stronger than the original fitted constant.

Reproduce with Python 3 (standard library only):
```
python all_dimension_cycle.py
python cycle15_general.py --certify 7
```
The first file was executed locally on the full symbolic family; output reported all-r word, return-count and primitive-clock equality. Source SHA-256 f04b1e9922fdf7c3444062938d01114e4ac02b65c58579fcdf81bd69c8b530d5. Lean 4.36.0-rc2 was available, but this Python/paper identity is not yet a Lean theorem and the existing stack-to-source bridge still requires formal acceptance.

## Consequence for countdowns and the remaining barrier

For n consecutive admissible cycles set y=a0+C/2, d=C/2, p=3^n. The leading gap after j cycles is x_j=y 3^j−d, and
```
Σ x_j = y(p−1)/2−nd
Σ x_j^2 = y^2(p^2−1)/8−yd(p−1)+nd^2.
```
Other gaps are arithmetic progressions, so every primitive transition in the jump is accounted for by geometric sums. The exact arithmetic of [CompressedCountdowns.md](CompressedCountdowns.md) can represent nested exponents without materialization. A dimension-specific check is no longer mathematically necessary for r≥7, although the existing driver retains its independent guard until integrated with this result.

Earlier finite certificates for r=7–11, 13–22 at selected dimensions and r=30 remain historical cross-checks, not the proof. The actual recorded finite trajectory reached event 160000, and the compressed prototype reached a 118-digit event index; neither supplies a verdict. See [CompressedCountdowns.md](CompressedCountdowns.md), [TailPop.md](TailPop.md) and [CollisionShield.md](CollisionShield.md).

**Remaining quantifier:** the countdown ends when a trailing gap loses separation. A prepared odd-three word can halt after a tail collision. Prove a collision/reset invariant valid for the authentic blank orbit (or obtain an authentic halt), then connect it to the original source semantics and weighted leaf. No new Cover, no Canonical37 decrement, no exact BB(6) conclusion.
