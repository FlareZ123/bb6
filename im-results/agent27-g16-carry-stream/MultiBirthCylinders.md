# G16: multi-birth affine cylinders and modular tangent propagation

**Claim and scope.** For a finite fixed lower input word and any finite safe base itinerary through a dynamically growing upper suffix, varying the odd part of an earlier birth by a sufficiently divisible nonnegative parameter gives an infinite family following the *same* itinerary through every intermediate birth. At the final event its gate Q is affine in that parameter. Its affine coefficient can be tested for divisibility by any odd modulus without constructing the coefficient, even if preserving the complete history needs a huge dyadic parameter exponent. The proof below is a paper-level theorem in the exact carry model; the computed authentic-word witnesses are not yet Lean certificates or raw-table decisions.

This extends Agent 8's one-birth full-suffix method (G16AffineSuffix, [dossier](../agent8-g16-stream/README.md#arithmetic-obstructions)) across multiple successive births. It does not claim priority for the earlier top-pair Mersenne obstruction or the finite affine-word semantics.

## The exact multi-birth cylinder theorem

Use the actual carry convention C(c) with c=r_prev/2, not the signed offset k=c-2. The ordinary equations are, for r=x+c-2:

- even: x' = r/2+2, carry c'=r/2;
- odd: x'=(r+9)/2, add a'=(r+3)/2 to the next level and stop.

The top gate Q=x+c+2 expands, when Q=2^v w and w≥3 is odd, into
`[2^(v-1)w,...,w,(w+5)/2,(w-1)/2]` (empty geometric chain when v=0).

Fix the lower prefix just before such a birth, and fix a finite word of signals from that prefix. Lower levels do not depend on the upper suffix (the causal factorization is the one in CarryStream/BlockFactorization). Start the base suffix at w=w0. Regard each value as a formal affine function of w, with nonnegative dyadic slope b and its actual base value at w0. At an ordinary carry propagate slopes by
`r_b=x_b+c_b`, halve this sum for both the updated digit and outgoing carry/add, and otherwise apply additions linearly. At a top gate let Q_b=x_b+c_b, then replace its digit by the geometric chain of slopes `2^(v-1)Q_b/2^v,...,Q_b/2^v` and two slopes `Q_b/2^(v+1)`. Fixed external inputs have slope zero.

For any finite itinerary with safe intermediate top events, choose E so large that:

1. the initial perturbation w=w0+2^E z preserves oddness;
2. every affine slope of an ordinary parity test, multiplied by 2^E, is divisible by 2;
3. at every intermediate top event of valuation v, its slope multiplied by 2^E is divisible by 2^(v+1).

All these requirements are finite dyadic divisibility conditions. A conservative explicit E is 2 plus the total number of ordinary halvings plus the sum of v+1 over intermediate births. This is exactly the bound used by the code (h starts at 1; E=h+1). Induct over the word. At a parity test, the even increment forces the base branch. At a top event the multiple of 2^(v+1) preserves v and oddness of w, and nonnegativity of slopes and z implies the oddpart is at least its base value ≥3. Thus every intermediate birth remains safe for **all z≥0**, even without finding a separate modular power exclusion for it. Natural-number subtraction never clips: the base ordinary digits are valid, and perturbations are nonnegative. The induction also proves every affine value is evaluated exactly. The final Q is therefore Q0+2^E Q_b z with integer nonnegative coefficient, for the same fixed word and all z≥0.

The sum of slopes of the dynamic suffix is exactly 2^v_initial throughout the safe itinerary. Indeed input mass has slope zero; ordinary carry/add transfers conserve the sum of slopes, and a nonhit top split preserves the slope of Q (the sum of new digits is Q+2). This proves every slope is bounded between zero and 2^v_initial before parameter scaling. It is a useful invariant and independent implementation check.

## Odd-modulus projection theorem

For any odd d, 2 is a unit modulo d. Every dyadic slope has a well-defined image under the ring homomorphism Z[1/2]→Z/dZ, taking 1/2 to the modular inverse of 2. Hence the actual integer final coefficient is zero modulo d iff the unscaled projected slope is zero modulo d: multiplication by 2^E does not affect this condition. This remains true for composite d, and does not require constructing 2^E or any giant coefficient.

If that slope is zero and Q0 modulo d lies outside the doubling cycle from 1, no member of the entire cylinder can hit. If Q0 is in the cycle, let e be its unique exponent class modulo the multiplicative order p of 2. Two such divisors with constraints e1 mod p1 and e2 mod p2 exclude powers when e1≠e2 modulo gcd(p1,p2). This is an exact necessary-condition contradiction, not a probabilistic filter. A successful CRT compatibility test is not evidence for a hit.

Compute all odd divisors up to D simultaneously by projecting into the odd modulus lcm(3,5,...,D). A modular half of b is (b+(b mod 2)*mod)/2, with b represented in [0,mod). The ring projection is independent of the chosen E. Unlike exact integer affine propagation, its arithmetic cost does not grow with the number of preserved parity bits.

## Root-word computation

[multi-birth.js](multi-birth.js) uses the pre-expansion lower input stream exposed by [sparse.js](sparse.js) and independently advances the upper suffix with exact BigInt base values and modular slopes. [multi-birth-35.json](multi-birth-35.json) is the actual receipt: 35 top events, 34 post-seed targets, spans at most eight births, maximum 300,000 incoming active groups per start, odd moduli through 4,095. It matched 223 independently computed event time/gate pairs and checked the slope-mass conservation identity on 4,716,477 completed symbolic input groups. Thirteen start positions hit the declared work cap, not a trap or proof failure.

- One-birth projection alone excluded 11 of 34 targets; multi-birth projection excluded **31 of 34**, precisely events 5–35. The three earlier events 2–4 are not excluded by this projection (event 4 already has Agent 8's separate even-modulus full-suffix obstruction).
- Event 5, Q=1292, from birth 3 across 21 active groups: final slope zero modulo 19 and Q≡0 modulo 19. The exact minimally rescaled progression in an independent direct coefficient calculation was Q=1292+24734409 z with w=w0+2^24 z. The conservative bound from the modular code is E=42; rescaling by another 2^18 does not change the obstruction.
- Event 7, Q=7148, from birth 5: exponent odd modulo 2 from d=3, but exponent 32 mod 36 from d=37; these are incompatible.
- Event 22, Q=853437117523135, from birth 15 across seven births: residue 5 modulo 7 excludes the whole cylinder. The sufficient exponent E=192205 makes a direct coefficient description expensive, but the modular computation does not depend on that magnitude.

The counts are compared under the **same odd-modulus cutoff**; Agent 8's earlier one-event tests include additional even-modulus and larger-factor checks. They are not superseded. The stronger coverage of finite targets is evidence that history-dependent modular tangent annihilation is useful, not an independent proof that every future event is covered. Even a universal statement for each prepared cylinder does not certify the lower input word at that birth.

Reproduce with Node.js: `node multi-birth.js 35 8 300000 4095 > reproduced.json`. The exact receipt deliberately stores compact modular witnesses rather than immense coefficients.

## Decisive next step

The important missing quantifier is an invariant forcing at least one of these tangent-annihilator contradictions in every sufficiently late *authentic* birth, not a larger finite tally. Track the slopes of several recent birth perturbations modulo small odd d in parallel on the native anchor stream; seek a finite certificate on the vector of gate residues and tangent values or show a concrete recurring obstruction to such a certificate. A formal source certificate should compose the exact fixed-word affine semantics across intermediate safe top expansions, then validate each modular projection with an odd-modulus ring lemma. Do not infer all-time G16 safety or a Canonical37 decrement from this work.
