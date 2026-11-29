# #429: separated low-side excursion exit theorem

**Result.** A bounded-word theorem for all mixed ordinary words, with an actual accelerator section-return consequence. In the low-side scale regime below, deviations except residues 0 and 18 modulo 27 are guaranteed to return to a section in a number of accelerator steps linear in the scale exponent. For residue 0 the same short-prefix halt exclusion holds, but the bound on section return does not. This is a prepared-state result, not a genuine blank-root decision or BB(6) upper bound.

[BB429CoarseExit.lean](BB429CoarseExit.lean) proves the arithmetic over arbitrary words; [BB429CoarseExitSource.lean](BB429CoarseExitSource.lean) connects it to the exact BB429.next/run equations. Both passed local Lean 4.36.0-rc2 against exact relevant declarations of [BB429Rank](../agent5-429-rank/BB429Rank.lean), with printed axiom profiles for low_no_halt, low_no_full, return_from_separated all exactly [propext, Classical.choice, Quot.sound]. Full unchanged-file CI has not been run. No original raw-TM bridge is asserted here.

**New complementary direct-return band:** [OddBurstPump](OddBurstPump.md) gives exact zero-section translation and arbitrary repetition throughout the 5X–10X scaled deviation interval (with a wider exact guard), plus the all-odd-F-burst source criterion and authentic root applications. This complements the 1.5X–2.5X two-section band and second-resonance evacuation, but the remaining authentic root ancestry is open.

**Double-resonance continuation (29 November):** [DoubleResonance.md](DoubleResonance.md) eliminates the scale from two successive resonances and derives an exact third Cantor equation, with a formally proved low-digit rejection criterion and source-level section-return theorem. The original-source CI passed the exact reduction and third-return prefix criterion; the expanded run also checked the double-endpoint cycle theorem and budget arithmetic. The uniform integrated wrapper has a follow-up check pending. No unbounded exclusion or authentic root closure is claimed.

## Mechanism

Set U=6u+18, V=6u+3w. A two-step block from odd w, with neither output having first counter 0 or 11, is one of
```
U'=4U,       V'=V+18
U'=4U-2V+54, V'=V+42
U'=4U-2V+6,  V'=V+30
```
Let e=0 for the first kind, 1 otherwise. With U0=aP+x,V0=rP+y, x,y nonnegative, define a_i by a_(i+1)=4a_i-2e_i*r. For L blocks, B=x+2y+84L+54, M=5^L B, induction gives |U_i-a_i P|≤M, 0≤V_i-rP≤M. Separation P>3M+39 and natural-counter physical bounds 18≤U_i≤V_i+18 force 0≤a_i≤r. Halt at an odd-block boundary forces 2U_i=V_i+39, so 2a_i=r. At an intermediate even-w state halt is impossible.

For s≥0 set a=144*16^s-2d, r=216*16^s, L=2s+6. Since a mod27=(9-2d) mod27, and r=0 mod27, halt is impossible within L ordinary blocks whenever d≠18 mod27.

At i=2s+2, write H=8*16^s. The formula a_i=4^i*a+r*q gives a_i=H*z, z=2a+27q. Thus 0≤z≤27; later normalized steps are z'=4z or 4z-54. The only integers in [0,27] admitting four such steps within [0,27] are 0 and 18 (proved by omega). Since z mod27=(18-4d) mod27, either d=18 or d=0 mod27. For other deviations L complete ordinary blocks cannot exist. The source theorem return_from_separated proves a successful return to u=0 or u=11 within 2L=4s+12 macro steps: no return would imply a surviving full ordinary prefix by induction using halt exclusion, and that prefix is impossible.

## Prepared low-side section application (paper composition)

Use Agent6's [low-side cycles](../agent6-harmonic429/BB429LowReturnBand.lean). Let m=j+s, X=16^m, P=16^j, W=72X+d-12m-6, d≥6, d=2 mod4. The F^(4m+3) burst reaches (24X-3,24X+9+d). Assume the exact j-cycle endpoint u satisfies

    3u + dP = 72X-9+d+24j,     u≥5dP+7.

Then the existing cycles theorem reaches (u,u+12+dP) after another 4j steps. The scaled coordinates are exactly U=(144*16^s-2d)P+2d+48j and V=216*16^s P+3d+9+72j, so use x=2d+48j, y=3d+9+72j. If P>3*5^(2s+6)*(x+2y+84*(2s+6)+54)+39 and d mod27∉{0,18}, return_from_separated gives a safe section return within total 8m+15 accelerator steps from (0,W). These substitutions and composition are presently a paper corollary of the source theorem and Agent6's already checked cycles/zero_burst, not yet an integrated Lean statement.

For each fixed d in the 25 allowed classes, choose fixed s with d≤16^s; j=m-s sufficiently large ensures the cycle guard and separation. The endpoint u exists because P≡1 mod3, and exponential P eventually dominates the linear j-dependent budget. Thus this removes the unbounded word-length quantifier for each fixed admissible d at all sufficiently large scales, including genuinely mixed words. It does not establish that blank-root section deviations lie in this regime or avoid the two exceptional classes. For a trajectory-level induction, the returned section value and its deviation at the next scale are still needed.

## Reproduction

Compile unchanged BB429Rank.lean to BB429Rank.olean, then compile BB429CoarseExit.lean to BB429CoarseExit.olean and check BB429CoarseExitSource.lean with LEAN_PATH containing both module directories. No mathlib dependency. Relevant novelty relative to [the fixed-word low-side classification](../agent6-harmonic429/LowSideTerminalClassification.md) is the bounded-word/forced-return result for scale-separated deviations, not a stronger claim about all prepared states. External priority not established.


## Extension: all-class prefix safety and zero-residue exit

`BB429CoarseExitExtended.lean` formalizes the prepared-state composition, the stronger exact phase/error invariant, and the zero-residue escape. It supersedes the earlier exclusion of both 0 and 18 modulo 27. With phase baseline φ=-18 or +6, the defect 3ε−2η stays at least φ, and ordinary non-F blocks multiply the excess by four. F,F creates strict excess when η≥27. For y>153, a halt in the separated prefix is impossible, even for d=18 modulo 27. At the middle index a surviving d=0 modulo 27 trajectory has leading ratio 2/3 and strict positive actual corridor excess. The excess grows geometrically until a section return. `prepared_except18` proves safe return for every d≠18 modulo 27 with d≤16^s, j≥2, the cycle guard and stated separation, within 12m+31 accelerator steps. The other 25 residue classes retain the earlier tighter bound. These are prepared-section statements, not a blank-root proof. Exact relevant source declarations compiled locally with Lean 4.36.0-rc2; the new module's printed axiom audits contain only standard Lean axioms. Full unchanged dependency CI has not been run.


## Exact base-four resonance and complete smallest resonant family

`BB429Resonance.lean` sharpens the sole remaining first-burst exception. Define B_i recursively by B_0=0, B_{i+1}=4B_i+e_i, where e_i=0 for FF and 1 for OE/OO followed by F. Then lead_i=4^i a-2rB_i. For d=2 mod4, surviving leading zero at 2s+2 forces the final two digits 10, and d=18+216C, where C is the base-four complement word of length 2s. Thus the only exceptions to `prepared_nonresonant` (same scale hypotheses as before) lie in a sparse Cantor-type set, not all 18 mod27. The new source theorem bounds return by 12m+31 for every nonresonant d. 

For a second F burst U=aP, V=27*4^I*P+y with y>=27, ordinary U errors are nonpositive. Leading zero is physically impossible and leading ratio 2/3 at index I requires a=18+54B_I. Therefore `return_from_exact_burst` guarantees section return within 2(I+4) if this resonance is excluded and separation holds. In particular a=12 mod24 excludes it, because B_I=0 or 1 mod4.

**Uniform d=18 result:** `d18_all` proves that for every natural m, prepared(m,18) returns safely to a section in at most 12m+15 accelerator steps. For m>=2, after 8m+4 steps its state is exactly (4m+3,72*16^m+16m+26), from which a second F burst gives a=24m+36, hence 12 mod24. For m>=16 use s=floor(m/4), j=m-s; elementary growth bounds discharge all burst and separation conditions. Sixteen small m are explicit kernel-reduced source witnesses. Remaining nonzero Cantor resonances are not classified, and the actual blank-root section trajectory is not yet connected to a closed family. Local Lean 4.36.0-rc2 passed the whole new module with relevant exact source slices and standard axiom profiles; full unchanged dependency CI remains unrun.


## Global section-shell sparsity (all branch words, including arbitrarily late halts)

[BB429SectionEntropy.lean](BB429SectionEntropy.lean) proves a cardinal bound without truncating the possible halting time. For fixed first counter u and initial odd-rank phase after the maximal F burst, compare two starts x<=y in the second counter. On a shared ordinary two-step word e of length i, the rank difference is exactly 3(y-x) and the first-coordinate difference U_x-U_y is 6*word4(e,i)*(y-x). The first bit must be 1 since a double F from a non-F state violates physical bounds. Thus after k+1 blocks the slope magnitude is at least 6*4^k. At rank cap R the diameter of each surviving word fiber is at most floor((R+14(k+1))/(2*4^k)), and only 2^k signatures are possible. For a halting leaf the identical-word equation 2U=V+39 forces x=y; all leaves of depth less than k+1 contribute at most 2^k. The theorem `no_return_cardinality` bounds the entire bad set by 2^k*(floor((R+14(k+1))/(2*4^k))+2), because every failure to return within 2(k+1) transitions either halts before that time or survives the entire prefix. This includes every eventual first-excursion halt.

[BB429SectionShell.lean](BB429SectionShell.lean) gives a global source corollary, `section_shell_bad_bound`: for every n>=3 and fixed section a=0 or11 (in fact every a<=11), the number of W in [4^n,4^(n+1)) with no successful section return in 4n+5 transitions is at most **72*2^n**. The maximal initial F burst lies in an interval of nine integer lengths [2n-5,2n+3]. The two possible odd-rank phases give at most 18 fibers; each has at most 4*2^n bad starts by the postburst bound. Hence the fraction of exceptional inputs tends to zero at least as fast as O(2^-n). This is an unconditional theorem about the original accelerator, covering all possible mixed ordinary words and all future first-excursion halts. It does not give a blank-root decision, and a sparse exceptional set cannot simply be assumed to be avoided by the genuine orbit. The next objective is an exact enumeration of exceptional intervals and root-crossing arithmetic. Local Lean 4.36.0-rc2 compiled both files and all printed axiom profiles were standard; full original-source CI not run.


## Complete d=234 resonance closure, corrected doubled survivor set, and blank-root checkpoint

The doubled leading-coefficient edge calculation used by the d=234 program has been corrected. For four bounded steps with normalized subtraction 108 in the box `[0,54]`, the exact survivor set is `{0,9,27,36}`, rather than the earlier claimed `{0,36}`. This is formalized in `BB429ResonanceEven.lean` by the corrected `four_edges54` and `four_scaled54`. For `a=2496m+23808`, the extra values 9 and 27 are impossible because both `a` and `108*word4` are divisible by 12, so the only nonzero doubled resonance relevant to d=234 remains 36.

The chain `BB429Resonance234Close.lean` → `BB429Resonance234Evacuation.lean` → `BB429Resonance234Return.lean` → `BB429Resonance234Complete.lean` → `BB429Resonance234All.lean` removes the entire infinite d=234 prepared-state obstruction. A resonant word is stripped of all leading false digits until its first true digit; except for the concrete short scale m=35, the suffix has length `i≥7`, satisfies `5i+61≤m`, and inherits the sharp endpoint error band. That band is converted into the exact hypotheses of the existing geometric false-resonance evacuation theorem, yielding a later section. The intended all-scale theorem `d234_all` states that every `prepared m 234` reaches a section in at most `16m+17` accelerator steps. Independent exact-accelerator simulation found no counterexample for `m=0,…,200`.

The clean full-source audit is `.github/workflows/agent30-429-resonance234.yml`; run 46126210986 was pending when this synthesis was written. Until it succeeds, treat the composed all-scale theorem as pending full dependency verification.

`BB429BlankD234.lean` supplies a genuine root connection: `run 4389 (0,0)=some (prepared 2 234)`. The checkpoint kernel-reduces with ordinary `decide` in Lean 4.36.0-rc2. Composing it with `d234_all 2` gives an authentic later section within accelerator time 4438. This connects the blank orbit to the closed d=234 family, but does not decide the entire blank orbit.

## Next Cantor resonance d=882

`BB429Resonance882.lean` advances `d=882=18+216·4`. With `d882PhaseU(j)=98010·16^j+8j+291`, it derives the exact 13-step branch word `Oe F Oo F Oe F Oo F F F Oo F Oe` and transfer
`run (8j+28) (prepared (j+3) 882)=some (196j+7571,294912·16^j-368j-14182)`.

The post-transfer U-coordinate is `1176j+45444`. An ordinary second resonance is confined to `j≡1 (mod 9)` (total scale `m≡4 (mod 9)`), while a doubled second resonance is confined to `j≡4 (mod 9)` (`m≡7 (mod 9)`). The odd second-burst choice below removes this apparent obstruction.

These are intermediate #429 results. They remove one full positive resonance family and add an authentic blank-to-family checkpoint, while #429 and BB(6) remain globally open.


## Uniform even-digit parity closure of the first Cantor resonance

The exact transfer above is now composed in [BB429Resonance882All.lean](BB429Resonance882All.lean): theorem `d882_all` gives safe section return for every m, in at most 12m+15 accelerator transitions. At time 8m+4 the exact post state for m>=3 is (196m+6983, 72*16^m-368m-13078). Its Uc coefficient 1176m+41916 is 12 modulo 24. Choosing a second F burst of odd length 4j+1 yields the ordinary 27*4^I leading scale and makes the second Cantor resonance impossible. For m>=16 the analytic budget uses s=floor(m/4); m<16 are exact kernel-reduced witnesses.

This is not peculiar to d=882. The three modules [BB429ResonanceParity](BB429ResonanceParity.lean), [BB429ResonanceParitySource](BB429ResonanceParitySource.lean), and [BB429ResonanceParityLarge](BB429ResonanceParityLarge.lean) establish the uniform theorem `prepared_large_except_odd_digits`. For natural s,m,d with m>=32(s+1), 6<=d<=16^s and d%4=2, prepared(m,d) safely returns to a section within 12m+31 moves unless d=18+216C for a 2s-digit base-four 0/1 word C whose sum of digits at even power positions is odd. This is an unbounded two-parameter region, not an individual-word catalogue. The proof splits actual surviving prefixes via lead_middle: leading 2/3 exits by the positive error corridor, while leading zero forces the 10 suffix and a half-step cancellation. On paired phase blocks, U(2s)=0 mod12 and V(2s)=15+12*falseOddCount(e,s) mod24. The false count at odd temporal indices is exactly the sum of the even-power digits of the complement Cantor word. Even parity therefore gives U_mid=12 mod24, with a small U error and bounded V error; the generic odd second burst excludes a second resonance. Explicit power bounds discharge both separations and the cycle witness; there is no enumeration of words or scales in the theorem.

Validation: Lean 4.36.0-rc2 locally checked the exact relevant arithmetic/source declarations and the complete new composition with the existing source theorems supplied as explicit premises; all printed axiom profiles contain only propext, Classical.choice and Quot.sound (or subsets). The committed imports instantiate those premises directly. Full untouched-module CI has not yet run; the existing manual resonance workflow now includes both the d882 and parity targets. Neither theorem decides the authentic blank orbit, and no BB(6) upper bound follows.


## Both Cantor parities in a normalized interval

The remaining odd-parity sector is not intrinsically an obstruction. [BB429ResonanceNormalized.lean](BB429ResonanceNormalized.lean), theorem `prepared_normalized_large`, proves safe return for every natural h,m,d satisfying 216*16^h <= d <= 234*16^h, d%4=2, m>=8192*(h+1), and m>=4096*(d+h+3)*16^(h+2). Its bound is 16m+4h+15 accelerator transitions. This includes the infinite odd-parity single-digit family d=18+216*16^h (corollary `prepared_single_even_digit_large`). Unlike the earlier even-parity argument, a second Cantor resonance is allowed and evacuated by an exact low-side cycle.

Proof architecture: [MidEnvelope](BB429ResonanceMidEnvelope.lean) subtracts the homogeneous initial U error and proves the arbitrary-word first midpoint has affine slope 4d/3 and rank-error slope 72, with explicit constant envelopes. [MidSource](BB429ResonanceMidSource.lean) extracts that actual midpoint, or an earlier return, and discharges the envelopes. [OddBand](BB429ResonanceOddBand.lean) strips all leading false digits and obtains sharp error bounds for the minimal second Cantor word B of length i, H=4^i. If T=16^h, 37B<=2T(Y-27), TE<=22B, where Y is the initial minimal V error and E=Y+42i, the physical deviation delta obeys 37H^2<=32T*delta and 3T*delta<=8H^2. At the true-phase endpoint the existing low-side cycle return test applies after J=m+h-i cycles. [OddSource](BB429ResonanceOddSource.lean) composes the ordinary second-burst forced leading alternatives, residue, phase and physical exit; [OddAffine](BB429ResonanceOddAffine.lean) establishes the scalar band uniformly from the normalized d interval and midpoint envelopes. This is independent of the individual resonance words and does not enumerate scales. Threshold is intentionally conservative; reducing it or widening the band is open.

Local Lean 4.36.0-rc2 checked the new mathematical lemmas and the full normalized composition with pre-existing source theorems stated as explicit premises. The main theorem's local axiom profile is propext, Classical.choice, Quot.sound. The committed modules instantiate those premises by imports; the existing manual workflow includes all six new modules and prints the top-level axiom profiles. Full original-source CI remains pending. Three inherited proof errors in the shift/phase-error/first-digit support were repaired (c8f3397, 71a8c8d). The prepared-state classification still does not decide machine #429's true blank orbit. Next priority: use the actual section ancestry to close a forward-invariant family or exclude the residual halt guard, rather than expanding artificial families indefinitely.
