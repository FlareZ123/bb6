# Ternary cylinder intersection and context-free radix pumping

**New result:** for any fixed finite suffix w of the D return system and integer positional base b>=2 coprime to 3, no infinite context-free language of canonical base-b numerals can consist entirely of counters of nonhalting sections with suffix w. The arithmetic core is kernel-checked in Lean 4.36.0-rc2. The source-machine instantiation and pumping corollary below are paper proofs, not yet combined in Lean. No blank-root verdict or BB(6) bound is claimed.

## Local density of source halting cylinders

Use the uniform affine source recurrence of [Agent32](../../results/2026-11-24-d-global-affine-completeness-agent32.md): n=3k+d_r, d_0=3,d_1=4,d_2=2; the uniform live output is 8k+c, c>=3, with fixed output suffix, or there is a uniform halt. Fix any residue modulo 3^m. Pick its least representative n0>=2. For input n0+3^m q (q>=0), after j<=m live returns the counter is n_j+3^(m-j)8^j q, with exactly the same suffix as at q=0. This follows inductively by dividing the ternary shift by 3 at a step and multiplying by 8. If a terminal event occurs before m returns, the whole starting cylinder halts. Otherwise after m returns the counter is n_m+8^m q.

For the resulting fixed suffix use [HaltCylinders.lean](../agent26-d-halting-density/HaltCylinders.lean) and [DRouteDensity.lean](../agent26-d-halting-density/DRouteDensity.lean): a B-only flush into an existing pure-unary source-certified halting cylinder gives a full halting residue modulo a power of 3 for that suffix. Because 8^m is a ternary unit, choose q in a suitable residue modulo that power. The original residue has a halting subcylinder. Choosing the least representative >=2 ensures all valid integers in this refined residue are included. This proves CylinderDense for the halting predicate on each fixed suffix. No statistical density-one assumption is needed.

## Polynomial-power pumping theorem

Suppose canonical numerals include U V^j W X^j Y for all j>=1, with |VX|>0. Write p=|V|, q=|X|, [T] for the value of a word T, z=b^j. Their value is

    [U] b^(|W|+|Y|) z^(p+q)
    + [V] b^(|W|+|Y|) z^q (z^p-1)/(b^p-1)
    + [W] b^|Y| z^q
    + [X] b^|Y| (z^q-1)/(b^q-1)
    + [Y].

Empty repeated blocks contribute zero, not 0/0. This is P(z)/D for P in Z[z], D>0. P is nonconstant because canonical word lengths grow without bound. Restrict to j=2k, a=b^2=1+3^h v, h>=1, 3 not dividing v.

Powers of a fill 1+3^h Z modulo every 3^N, N>=h. Cubing 1+3^r u, r>=1, raises its exact ternary valuation by one when u is a unit. Thus a^(3^t)=1+3^(h+t)u_t with u_t a unit; choosing successive ternary exponent digits hits every residue in the subgroup. Exponents can be arbitrarily large by adding a period.

Choose k0 with P'(a^k0) nonzero (nonzero polynomial has finitely many roots). Set s=v3(P'(a^k0)). For m>=h, m>s, write x0=a^k0 and P'(x0)=3^s u with u a unit. Taylor expansion gives

    P(x0+3^m t)=P(x0)+3^(m+s)(u*t+3G(t))

for an integer polynomial G. The map u*t+3G(t) is surjective modulo every 3^d: replacing t by t+3^i e changes its output by 3^i u e mod 3^(i+1), allowing digit correction. The power subgroup realizes any required x0+3^m t to any finite precision, with arbitrarily large exponents. Factor D=3^v D0 with D0 a unit and take m large enough that m+s>=v. Divide the congruence by 3^v and cancel D0. F(k)=P(a^k)/D, which is integer-valued, hits every residue refining F(k0) mod 3^(m+s-v), at arbitrarily large k.

By local density, that ball has a halting subcylinder. Some sufficiently large k hits it, contradicting safety of the pumping family. The standard CFL pumping lemma supplies precisely such U V^j W X^j Y for any infinite CFL over a finite alphabet. Even j>=2 preserve canonical validity because the pumped words are in the language.

## Consequences and limits

In an N-state DFA or NFA accepting path reading a canonical base-b counter in a separate unchanged suffix field, >=N counter digits repeats a state. Pump that nonempty segment, keeping the suffix fixed. Thus a sound recognizer cannot accept any fixed-suffix counter with >=N digits. For a synchronous LSD-first padded representation, >=N high digits after the suffix ends similarly pump the high block, so every accepted section must have fewer than N overhang digits. Pump j>=1 to preserve the leading nonzero digit. This does not exclude arbitrary synchronously interleaved encodings with unbounded suffix lengths, or prove actual roots have unbounded overhang. A CFG with distinct finite fibers per suffix is not excluded solely by the fixed-suffix theorem.

Compared to [Agent3's regular-digit obstruction](../agent3-d-digit-invariant/README.md), even sparse infinite CFL subsets of one fiber are excluded, without Benford or growth hypotheses. Bases divisible by 3 are not covered.

## Explicit prepared halting family

[CountedReplay](../agent32-d-route-dag/CountedReplay.md) supplies a pure-unary halting cylinder with

    C = 1975700577069254261393123959451562008800234946348086 (mod 3^108).

Exact modular exponent lifting gives

    e = 314387804129756478494849591638689853978531153634087
    T = 3^107 = 1127130637840908780976740490797413723399509150616187.

Python integer pow(4,e,3**108)==C and pow(4,T,3**108)==1. Therefore every prepared empty-suffix I_(4^(e+T*t)), t>=0, halts. This is not a blank-tape halter or a BB(6) lower bound.

## Reproduce

    base64 -d RadixDigitLift.lean.xz.b64 | xz -d > /tmp/RadixDigitLift.lean
    sha256sum /tmp/RadixDigitLift.lean
    lean /tmp/RadixDigitLift.lean

SHA256 653a30db573331f370f51059688a41fb11468808ff324add72425242c301ffbb.

Checked declarations: taylor, poly_step, poly_ball_surjective, principal_cube, power_ball_surjective, exp_poly_ball, cancel_unit, exp_poly_hits_dense. The last assumes a factored derivative and denominator, eventual valid counters, a polynomial-power formula and CylinderDense; proves an arbitrarily late hit. Axiom output only propext, Classical.choice, Quot.sound, no sorryAx/native_decide. Grammar pumping, derivative existence and original-machine local density instantiation are paper arguments above. Further work: constructive modular witnesses for proposed families and a different arithmetic approach to the actual roots.
