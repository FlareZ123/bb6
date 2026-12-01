# Cubic reciprocity pruning of even-index affine inverses

Agent 46, 2026-12-01. Exact paper-level necessary criterion, independent of all previously used quadratic Jacobi and small-prime sieves. This is a new filter, NOT an exclusion of all r=15 or a blank-root decision.

For an affine target 2 L b = 2^n+d, the legal inverse at denominator index m=v+1 requires

    D_m=2^m+3 | 2^n+C,   C=d+L(5-2m).

For every even m>=2, let x=2^(m/2), omega^2+omega+1=0, and alpha=x+1+2 omega. Norm(alpha)=x^2+3=D_m. alpha is coprime to 1-omega. A primary associate beta (congruent to 1 mod 3) is

    beta=-2+(x-1)omega               if m=0 mod 4;
    beta=(x-1)+(x+1)omega            if m=2 mod 4.

The two cases follow by multiplication by omega and -omega^2 respectively. Since beta divides D_m in Z[omega], divisibility implies 2^n=-C mod beta. Let chi_beta denote the cubic Jacobi symbol (multiplicative over prime factors including multiplicities, zero when non-coprime). Hence necessarily

    chi_beta(-C)=omega^(epsilon*n), epsilon=1 for m=0 mod 4, 2 for m=2 mod 4.

Indeed cubic reciprocity for primary elements gives chi_beta(2)=chi_(-2)(beta). The rational prime 2 is inert and the quotient field has four elements; the symbol there is simply reduction mod 2. Reducing the displayed beta gives omega or omega^2 respectively. Thus any other cubic symbol, including zero, rejects m. Odd m is not covered.

Computation without forming D_m: write |C|=3^j u with u coprime to 3. Signs are cubes. Cubic reciprocity gives chi_beta(u)=chi_{±u}(beta), choosing the sign so the rational denominator is primary. Compute beta mod u by modular exponentiation of 2 to m/2. For beta=a+b omega primary, use the standard supplementary laws

    chi_beta(omega)=omega^((Norm(beta)-1)/3),
    chi_beta(1-omega)=omega^((a-1)/3).

Because 3=-omega^2(1-omega)^2, its symbol is omega^(2*((Norm(beta)-1)/3+(a-1)/3)); compute the exponent modulo 3 from beta mod 9. Consequently the whole filter needs only arithmetic with O(log(|C|+2)) bit operands and O(log m) modular-exponentiation multiplications; no giant modulus or factorization is necessary. For C=0 reject automatically since D_m is odd >1.

The cubic Euclidean algorithm in cubic.py/cubic.hpp reduces the numerator modulo the denominator using independent nearest-integer rounding of Eisenstein coordinates of the quotient. Remainder norm is <=3/4 of denominator norm. Remove factors of 1-omega, multiply by omega^k and possibly -1 to obtain a primary numerator, adjusting the accumulated exponent by the supplementary laws. Swap numerator and denominator using cubic reciprocity. Norm strictly decreases until a unit (return accumulated exponent) or zero numerator (non-coprime). This uses classical cubic reciprocity and supplements, not a new proof of those number-theoretic theorems. Reference: Damgard and Frandsen, Efficient Algorithms for gcd and Cubic Residuosity in the Ring of Eisenstein Integers, https://www.brics.dk/RS/03/8/index.html ; see also https://people.math.carleton.ca/~williams/papers/pdf/067.pdf (primary convention a=3m-1; negate to convert).

## Independent exact evidence

Run python cubic.py (SymPy only for independent factorization in the test). All 12,040 comparisons passed for even m=2..80 and signed test numerators, including factors of 3 and gcd-zero. Each independent symbol is computed from rational prime factors p of D_m, using the root omega=-(x+1)/2 mod p and ordinary modular powering. In this even-index family every p divides the primitive norm alpha and is split: an inert prime would divide both alpha coordinates, impossible since the second is 2 and D_m odd. No prime ideal and its conjugate both divide alpha (otherwise the rational p divides both coordinates). Also 3,900 forced true divisibilities passed, including arbitrary n mod 3.

C++ signed 128-bit implementation skips |C|>=2^59, preserving soundness; Python reference works for arbitrary C. This filter can be composed after existing Jacobi and prime tests and before expensive quotient-window / exact divisibility checks.

## r=15 new screening evidence

T: n=3088366981419810, C=5-2m.
B (ordinary m=3 parent of T): n'=n+3, C=47-22m, L=11.
Both exponents divisible by 3. Existing uniform ordinary cutoff m<=78592230 follows from H=60 and m<H+2 floor(n/m)+2 (also for B). F feeder is a three-term polynomial and this two-term test is not directly applicable.

Build: g++ -O3 -std=c++17 cubic-bench.cpp -lgmpxx -lgmp -o cubic-bench
Run: ./cubic-bench 10001 1010000

Exactly 1,000,000 indices (all parities):
T cubic rejects 345134; Jacobi rejects 558683; cubic independently rejects 155486 additional Jacobi survivors (35.23% of survivors).
B cubic rejects 345403; Jacobi rejects 554252; cubic independently rejects 155068 additional Jacobi survivors (34.79%).
Local wall time 1.47 sec for both filters and both targets combined. These are counts of necessary-condition failures, not exact divisibility counts. Remaining candidates still require exact testing. No BB6 decrement. The general theorem applies to all affine histories with even inverse index, not just this example.
