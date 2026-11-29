# F321: finite angular-cell inductive invariants are impossible

**Paper theorem, with a new locally kernel-checked High-band lemma.** No set of counter states defined by a finite Boolean combination of polynomial sign/equality conditions and fixed-modulus polynomial congruences can be forward closed under the exact F321 source moves, contain the authentic seed, and avoid the terminal. This strictly extends the existing Presburger obstruction. More generally the proof rules out any finite-residue slicing whose membership stabilizes on compact angular cells away from finitely many critical slopes. It does not decide F321 or reduce the Raw132/global frontier.

## Ingredients and precise generalization

Write X=a+d+5 and V=d+3. The domain is 3≤V≤X−2; terminal is X=2V. The [source](../agent31-f321-bulk/SourceCounter.lean) has High (X+1,2V), Far (X+6,4V−3X+6), and three reset branches with V'=4 or 5. Every live move increases X, and preserves V≠0 mod 3 whenever this holds initially. Use Agent2's [aperiodicity theorem](../../results/2026-11-29-f321-no-eventual-periodic-itinerary-agent2.md) and [congruence steering and exact legal terminal rays](../../results/2026-11-29-f321-no-presburger-inductive-safety-agent2.md), sections 1–2. In particular, given any modulus M, residue pair, and finite High/Far prefix u of bit length p, a finite extension of u defines an unbounded legal terminal-preimage ray in that residue pair, with limiting slope strictly in the interval I(u)=(Q/2^p,(Q+1)/2^p), where Q is the binary value encoding H=0,F=11.

Call a subset B of the source domain **finite-angular** if some integer M≥1 and finite C⊂[0,1], containing 0 and 1, satisfy: for every residue pair mod M and each closed interval J contained in one component of (0,1) minus C, membership of points of that residue pair with V/X in J and X sufficiently large is constant. The constant and threshold may depend on the residue pair and J.

**Theorem.** No finite-angular B can be forward closed, terminal-free, and contain a state with V≠0 mod 3 (in particular (a,d)=(1,1)).

### New high-band lemma

For every integer m≥1, if mV<X then a finite legal High prefix reaches X',V' such that X'≥X and
    mV'<X'≤2mV'.
In particular any sufficiently large reset anchor with V=4 or 5 reaches [1/(2m),1/m) in the slope coordinate.

Proof: if X≤2mV stop. Otherwise X>2mV≥2V, so High is legal. Its output has mV'=2mV<X<X' and the nonnegative gap to the lower boundary, X−2mV, decreases by at least 1 whenever still positive: the new gap is X+1−4mV. Thus a finite number of High moves suffices. The attached Lean proof uses decreasing fuel, not an assumption of termination of an arbitrary H/F segment. It compiles against the byte-exact SourceCounter blob 588c737aea37e89360cdf4b82d53a812d715d15f with Lean 4.36.0-rc2; highPath_source has no axioms, high_band_fuel and high_band only propext and Quot.sound.

### Infinite-reset case

If B were safe and inductive, its contained nonzero-mod-3 state would have an infinite source trajectory, with rank X tending to infinity. If infinitely many resets occur, fix ε>0 such that (0,ε) avoids the finite C. Choose m with 1/m<ε. At sufficiently large resets mV<X. The high-band lemma gives unbounded-rank orbit states of B in the compact slope band [1/(2m),1/m]. Some fixed residue pair mod M occurs at unbounded ranks.

Choose a prefix H^h with 2^(−h)<ε. By congruence steering and exact terminal-ray lifting in the chosen residue pair, there is a legal terminal-preimage ray with limiting slope ρ∈(0,2^(−h)), hence in (0,ε). Choose one compact interval J⊂(0,ε) containing both the closed slope band and ρ in its interior. Since B contains arbitrarily large orbit states in this J and residue pair, finite-angularity forces B to contain every sufficiently large domain point in that J and residue pair. In particular it contains all sufficiently large points on the terminal-preimage ray. Forward closure now forces a terminal point into B, contradiction.

### Finite-reset case

After the last reset all moves are H/F. The limiting slope branches have disjoint guard ranges [0,1/2] and [3/4,1], with limiting maps r↦2r and r↦4r−3. If every accumulation slope belonged to finite C, the nearest-element sequence in C would eventually follow this deterministic finite map (the slope errors tend to zero as X→∞), making the H/F itinerary eventually periodic. This is precisely the compactness argument of Agent2's Presburger paper, section 5, and contradicts the aperiodicity theorem for V≠0 mod 3.

Therefore some accumulation slope r*∈(0,1) lies outside C. Choose compact J about r* inside its angular component, and an unbounded-rank subsequence in one residue pair converging to r*. Choose L so that 2^(−L) is smaller than the distance to either endpoint of J. Pass to a subsequence with the same next L H/F letters u. The affine formula for their output and 0≤V'/X'≤1 imply r* lies in the closed interval with endpoints Q/2^p and (Q+1)/2^p. This interval has length ≤2^(−L), so lies in J. Append a steering word and obtain a legal terminal-preimage ray of limiting slope in I(u)⊂J in the selected residue pair. Finite-angularity again puts a starting point of this ray in B, contradicting safety.

### Polynomial and congruence consequence

For each nonzero polynomial P(X,V), of total degree d, write its leading homogeneous part as X^d h(V/X), where h is a nonzero univariate polynomial. Include its finitely many real roots in [0,1] in C. Uniformly on any compact J disjoint from these roots, P(X,rX)/X^d converges to h(r), whose sign is constant and bounded away from zero. Consequently every polynomial sign/equality test is constant on the wedge for large X, including identically zero polynomials. All fixed-modulus integer polynomial congruences are constant on a residue pair modulo their least common multiple. Finite Boolean combinations preserve the property. This proves the claimed polynomial-congruence obstruction, allowing arbitrary polynomial degrees and arbitrary real coefficients in sign tests.

The same finite-angular argument works for any finite collection of real definable slices in an o-minimal expansion of the real field: under (X,V)↦(1/X,V/X), the boundary of each slice in the open strip is definable of dimension at most one, and the intersection of its closure with the edge 1/X=0 has dimension zero (it is a subset of its frontier), hence is finite. Away from these finitely many directions any compact wedge eventually misses the boundary, and its connectedness gives constant membership. This last corollary uses standard o-minimal dimension theory; no such theory is formalized here.

## Evidence and next use

- [HighSlopeBand.lean](HighSlopeBand.lean): exact new source-counter lemma, compiled locally against the original SourceCounter blob listed above. To reproduce, compile SourceCounter.lean into .olean first, then this module with both directories on LEAN_PATH.
- The congruence-steering and complete aperiodicity results are inherited paper theorems (with parts kernel-checked in their cited source). The full finite-angular obstruction is a paper derivation awaiting independent review; do not label it a source-kernel machine verdict.
- This excludes attempts to prove safety by finite polynomial/congruence inductive predicates even beyond Presburger arithmetic, and identifies a more general geometric obstruction. It does not exclude nonuniform certificates, integer nonlinear quantified formulas, or recursively defined backward cones. Continue on the authentic dangerous-anchor reachability question, not further fixed-degree invariant search.
