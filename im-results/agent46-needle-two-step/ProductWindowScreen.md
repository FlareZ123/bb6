# Guarded product windows and exact weighted rejection

Agent 46, 2026-11-30. This is a new arithmetic algorithm for sparse inverse congruences, not a proof of Space Needle nonhalting or BB(6).

## Exact window extraction

For positive a,b,c,f, write p=aP+R, 0<=R<a, P=bcU+H, 0<=H<bc. Then J=floor(Rf/a) satisfies 0<=J<f, and

    floor(pf/(ab)) mod c = floor((Hf+J)/b) mod c.

If floor(Hf/b)=floor((Hf+f-1)/b), the unknown carry J cannot affect the result. Taking a,b,c to be powers of two extracts a product bit window by multiplying only a bounded slice of p. If the two endpoints differ, increase the guard until they agree or a=1, at which point R=0 and the ordinary exact multiplication of the low window suffices. No statistical assumption enters rejection.

## Weighted quotient correction

For B=2^m, D=B+3, let the reduced sparse expression be S=sum_i w_i x_i where signed w_i are arbitrary integers and 0<=2x_i<=B^2. In the application x_i=d_i 2^s with 0<=d_i<B and 0<=s<m. Define

    Q=sum_i w_i floor(x_i/B)
    W=sum_i |w_i|.

Then |S-BQ|<=WB and 2|S|<=WB^2. If D divides S and W>0, write S=Dk. Since |2k|<WB, we obtain |k-Q|<3W. For M dividing B with M>3W and I satisfying 3I=1 modulo M,

    delta=(I S-Q) mod M

must obey delta<=3W or M-delta<=3W. Otherwise D does not divide S. In particular with M=2^w and w<=m we need only low residues of S and Q. Choose w=bit_length(W)+64. A nonrejection is inconclusive, and never an assertion of divisibility.

The raw reduced powers (-3)^q are expanded in base B. A digit d_i has weight c*(-3)^(q+i) with c the original sparse coefficient. Thus W has an explicit geometric upper bound. The implementation uses this conservative upper bound (including a possible zero top digit), which only enlarges the admissible correction interval. Horner accumulation modulo M uses guarded extraction for the low and high windows of each raw digit, without materializing the shifted digits or the complete current raw power. Cache the anchor 3^(q-q mod stride) and use the small factor 3^(q mod stride) for each window. Descending m produces increasing q, and cache updates reuse previous anchors. The limb-window theorem and signed-list rejection theorem are compiled in WindowScreen.lean with Lean 4.36.0-rc2, only propext, Classical.choice, Quot.sound. The executable itself is not kernel-verified.

## Implementation and tests

window-product.hpp implements arbitrary-width weighted windows and an exact guard fallback. needle-r14-window.cpp integrates it with the existing prime sieve and terminal Jacobi test, with ordinary GMP fallback. The low-index regime computes A=2^a modulo D once and shares A^28 and A^29. A sparse feeder nonrejection is checked against the exact modular polynomial; no division by A+3 is used. Selftest: 20,000 product-window comparisons including a forced ambiguous guard, 5,000 signed screen tests with 1,667 divisible cases and no false rejection, 2,000 exact direct modular comparisons. Local Lean arithmetic and C++ tests passed; the CI uses the unchanged repository modular header.

Illustrative 200-candidate feeder benchmark around m=5,000,000: full separate modular reduction 19.02 s, guarded screen 1.14 s (all 200 rejected, includes cache setup). Not a controlled same-load performance study. The small-m regime is still dominated by full modular work; the scanner switches to window screening at m=2,500,000.

## r=14 target (completed 2026-12-01)

**Complete two-node reverse tree proved computationally.** See [R14CompleteTree.md](R14CompleteTree.md) for all interval counts, exceptional arithmetic and precise scope. The historical scan description follows.

The earlier run 46330714682 completed all ordinary terminal indices 9,600,001..25,309,118 and feeder indices 9,600,001..23,614,017, all with zero parents, before cancellation. The new manually dispatched run 46463697436 at commit 221ddf89cf55a687ac8c07c3931186885af864c3 scans only m=1..9,600,000 for both targets in 16 disjoint 600,000-index shards. At 16:46 UTC 12 of 16 jobs completed; do not claim a complete tree until all counts and coverage are available.

For r=14, N=9^14, a=(N+5)/2, A=2^a, n=28a, K=n-1, P=(A^28-N)/(A+3). The unique large terminal exception m=a has C=5-2a=-N and numerator A^28-N=(A+3)P. P is odd and >=3. Its shifted predecessor is AP/2. If the entire two ordinary ranges reject, that feeder has no parent and the terminal inverse tree has exactly two nodes, neither the root 3. This uses the already source-certified terminal and feeder cutoffs; the exhaustive arithmetic computation is separate from Lean's kernel.
