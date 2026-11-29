# #429: uniform odd-leading-digit second-resonance evacuation

**New paper-level accelerator theorem (not yet Lean-compiled):** Let (T=16^h), (s=h+3). For all natural (h,m,d) with
```
864 T <= d <= 936 T,   d % 4 = 2,
m >= 8192(h+1),
m >= 4096(d+s+1)16^s,
```
the authentic accelerator starting at the *prepared* zero-section state `prepared m d = (0,72·16^m+d−12m−6)` successfully reaches a section (first counter 0 or 11) in at most (16m+4h+15) transitions. This includes the infinitely many previously untreated odd-even-digit-parity resonances (d=234+864·16^h) for (h≥1): their complementary Cantor word has exactly one even-power digit and its leading digit is in an odd power position. The existing normalized theorem covers 216–234 times a power of 16, not this interval. This is **not** an all-time blank-root decision. The large scale threshold is deliberately inherited unchanged rather than claimed sharp.

## New scalar lemma

Use the conventions of [BB429ResonanceOddBand.lean](BB429ResonanceOddBand.lean), [BB429ResonanceOddSource.lean](BB429ResonanceOddSource.lean) and [BB429OddBurstPump.lean](BB429OddBurstPump.lean). A surviving ordinary second resonance has coefficient (a=18+54B), (B>0). Strip its initial zero digits and let (i) be the remaining length, (H=4^i). Then
```
4^(i-1) <= B,     3B+1 <= H <= 4B.
Y = y+18(I-i),    E=Y+42i.
(-2E+6)B <= x <= (-2Y+54)B,   Y <= z <= E,
6 delta = 2z-3x-18.
```
Here (x,z) are the actual terminal coordinate errors and (delta=w-u-12) is the physical low-side deviation. The previous low-side evacuation used (T(Y-27)/B≈20); for the present interval the useful scale is instead (S=16T).

**Lemma.** If (B≥16, Y≥27, 74B≤S(Y-27), SE≤84B), then
```
delta >= 6,   37 H^2 <= 8 S delta,   S delta <= 10 H^2.
```
Proof: the lower bound on (-x) and (z≥Y≥27) give (delta≥(Y-27)B+6). The upper bound gives (6delta≤6EB+2E). Thus (Sdelta≥74B²≥(37/8)H²), and (Sdelta≤84B²+28B≤90B²≤10H²). All quantities are integers; no asymptotic approximation or word enumeration occurs in this implication.

## Physical exit

At the actual second-resonance boundary let (X=16^m); the exact coordinate formulas are
```
Uc(u,w)=144X+x,    Vc(u,w)=216X+z,
J=m+h+1-i,         16^J H^2 = S X.
```
As in `return_from_exact_burst_odd_band`, the source trace has true phase, u odd, delta even, and ((u+1) mod 4=deltamod4). Take (D=delta16^J, C=3u+delta+24J), so (3C=216X+z-36+72J). Assume (J≥1, X≥16), and (E+72J≤6X+27). Then (72X≤C≤74X-3) and
```
37X <= 8D,     D <= 10X,
4D+57 <= C,    C+3 <= 16D,    32D <= 5C+75.
```
The last three follow respectively from (40X+57≤72X), (C+3≤74X≤16D), and (320X≤360X+75). Consequently the already derived exact `OddBurstPump.cycle_one_test` (not the old eleven-section return test) gives
```
run (4J+4) (u,w) = some (0,3u+delta+24J+39).
```
This proves a real zero-section return for every surviving second-resonance word meeting the scalar conditions, rather than merely excluding a halting guard.

## Uniform discharge from first midpoint

Apply the existing `prepared_resonant_midpoint` using (s=h+3); the stated threshold supplies all of its scale conditions together with `parity_large_budgets` and `prepared_parity_cycle_data`. Specifically (d≤16^s), (36s≤3d+42), and (m≥32(s+1)). For the residue (d
otequiv18mod27), the earlier nonresonant argument already returns within (12m+31) (which is below the claimed bound for these m). For the remaining residue, either the midpoint theorem returns by (8m+15), or at time (8m+4) gives an even-rank midpoint with coefficient (a=Uc(q)), (Y_0=Vc(q)-216X), and
```
4dm-m <= 3a <= 4dm+m,   72m <= Y0 <= 73m.
a % 24 = 0 or 12.
```
Use the same second-burst construction as [BB429ResonanceNormalized.lean](BB429ResonanceNormalized.lean): set (q_0=lfloor m/4floor, j_2=m-q_0, I=2q_0+1, K=4j_2+1). Then (K+2I=4m+3), (4^I2^K=8X), and the exact burst error is (y=Y_0+36m+27-18I). Its separation and phase conditions are inherited from the existing budgets. If (aequiv12mod24), the exact-burst nonresonant return theorem applies. Otherwise (aequiv0mod24): the identical prefix argument in `return_from_exact_burst_odd_band` gives either an early return within (2(I+4)) or the true-phase endpoint and minimal-word data above. In the latter case (B=(a-18)/54) and (a>18) by the midpoint lower bound.

From the affine coefficient bounds and (864T≤d≤936T) we get (3455Tm≤3a≤3745Tm). Since (162B≤3a-54<162B+162), and (Tm≥8192), it follows that
```
21 Tm <= B,    4B <= 93 Tm,    B >= 16.
```
Indeed (3455Tm-216≥3402Tm) gives the first and (4·3745≤162·93) gives the second.

The minimal length satisfies (128i≤m). If (i≤2h+10) this follows directly from the scale threshold. Otherwise set (k=i-2h>10); using (4^{i-1}=T4^{k-1}≤B≤24Tm) and the elementary induction (4^{k-1}≥16384k) for (k≥10), we obtain (128k≤3m/16). Since (256h≤m/32), this implies the desired bound. The rank error then satisfies
```
Y-27 = Y0+36m-18i >= (431/4)m,
E = Y0+36m+27+24i <= 110m.
```
Thus (S(Y-27)≥1724Tm≥74B) (because (74·93/4=1720.5)), and (SE≤1760Tm≤84B) (because (84·21=1764)). Also (i<m), hence (J≥1); (E+72J≤183m≤6X+27), using (h+1≤m/8192) and (16^m≥64m) for (m≥2). This completes every scalar and physical guard.

The exact new zero-section suffix costs (4J+4≤4(m+h)+4) because (i≥1). Either early return or the suffix therefore fits the common second-burst allowance (2I+4(m+h)+8). Combining the first midpoint, F burst and second phase gives (8m+4+K+2I+4(m+h)+8=16m+4h+15).

## Evidence and next target

This is a paper derivation against the exact accelerator equations and earlier local-source theorem statements, not a newly kernel-checked theorem. The local container and Python calls failed at tool initialization (ClientError / TooManyActiveSessionsError), so no Lean execution was possible in this invocation. The existing normalized theorem and direct return lemma also have their previously documented full-source closure caveats. A sibling Lean adapter should reuse the existing manual resonance workflow, with no new workflow. The remaining high odd-leading sector (936T<d≤1152T) is not covered by this argument: the lower scaled physical deviation can drop below (4.625X), so the direct one-burst test no longer follows from these word-independent envelopes. Most importantly, the authentic blank orbit still needs an inductive return family or terminal exclusion; neither this extension nor the earlier normalized interval proves that root verdict.
