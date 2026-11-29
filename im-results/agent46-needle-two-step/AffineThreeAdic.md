# Exact 3-adic obstruction beyond the asymmetric rotation budget

**Status:** new all-history arithmetic/source-equation theorem. Seven declarations in [AffineThreeAdic.lean](AffineThreeAdic.lean) compiled locally on Lean 4.36.0-rc2 against verbatim dependency slices of Agent20's RotationCore, AsymmetricShift, AsymmetricRotation and AsymmetricResonance. All report exactly propext, Classical.choice and Quot.sound. The full unchanged dependency closure and original Cryptids source linkage have not been rerun. No machine decision or global Cover decrement.

## Strongest theorem

Use Agent20's exact [affine history representation](../agent20-needle-coprime/AsymmetricRotationBound.md):

- N = 3^(2r), a = (N+5)/2, A=2^a, (A+3)P+N=A^(2r);
- 2Lb=2^x AP+d, with L odd and coprime to 3;
- an incoming valuation w has m=w+1 and correction C=d+L(5-2m).

The exact parent equation implies

    2^m+3 | c 2^E + (C-cN)2^a + 3C,
    c=2^x, E=(2r+1)a.

Let H1=x+1, H2 and H3 bound the absolute values of C-cN and 3C by 2^H2 and 2^H3 respectively. Use precisely Agent20's individual rotation width

    width(m,e,H)=H+8 ceil(ceil(e/m)/5)+2.

If r>=1, 2m<=a and the sum of the widths of the three terms is strictly less than m, then

    v3(C) ∈ { 2r+floor(a/m)-1, 2r+floor(a/m) }.

In particular C is nonzero, and 3^(2r+1) divides C. This is stronger than the previous width-based 3^floor(a/m) | 3C and extends the original many-term 3-adic obstruction to the smaller three-term asymmetric width budget, uniformly over arbitrary affine histories.

Because gcd(2L,3)=1 and a/2 < 3^(2r+1), for a fixed history there is **at most one** denominator index in [1,floor(a/2)] beyond the width budget. Compute it directly as the residue

    m0 = (d+5L) * inverse_mod(2L,3^(2r+1)) mod 3^(2r+1).

Reject it if outside the interval, inside the ordinary width budget, or if the exact v3(C) test fails. The old binary-resonance divisor conditions can then be tested on this single candidate, without factoring the potentially enormous adjusted exponents for this sector. Every index inside the width budget and every index above a/2 must still be handled by the existing complete inverse machinery. A surviving residue is only a candidate, not necessarily a parent.

## Proof

The existing weighted shift lemma supplies h<m such that every rotated term is small enough for the sum to have magnitude less than 2^m+3. Divisibility therefore forces the rotated sum to be exactly zero. Set

    P0=floor((a+h)/m), Q0=floor((E+h)/m),
    X=2^((a+h) mod m), Y=2^h, Z=2^((E+h) mod m).

Then P0>=2, Q0>=P0+2r+1, and

    c(-3)^Q0 Z + (C-cN)(-3)^P0 X + 3CY = 0.

Writing p=P0-1 and g=Q0-P0-2r-1, factor the equality to get

    C [Y-(-3)^p X] = (-3)^(2r+p) c [(-3)^(g+1)Z-X].

Both bracket factors and c are nonzero mod 3, so the exact 3-adic exponent of C is 2r+p. Since h<m, P0 is either floor(a/m) or floor(a/m)+1, proving the theorem. The uniqueness consequence follows by subtracting the linear corrections at two candidates, then cancelling 2L modulo 3^(2r+1).

This argument does not require any assumption on binary residue collisions, nor does it iterate the 2r-term polynomial. The Lean source has a reusable exact_three_power lemma, rotated_correction_exact, correction_of_width_sum, correction_dvd_of_width_sum, source_low_large_correction, source_low_large_dvd, and unique_correction_candidate.

## Reproduction and next use

Compile the existing AsymmetricResonance dependency chain in im-results/agent20-needle-coprime, then this file with LEAN_PATH pointing at its generated objects. Locally the exact needed dependency declarations were compiled without axioms or stubs; all seven new declarations had standard axioms only. Local checked Git blob: 0fd174e038f588e4a6065687c0268f14d95aba7b. An unchanged full dependency build remains the next source acceptance gate.

This is a uniform reduction of the large low-valuation search for arbitrary depth, not an exclusion of every inverse history. Integrate it into the existing sparse exact reverse enumerator, and retain the complete high-side/ordinary branches. The unbounded authentic blank-root question is open.
