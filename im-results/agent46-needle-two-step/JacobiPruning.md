# Allocation-free quadratic-character pruning for terminal inverse nodes

For the Space Needle inverse problem let D=2^m+3, m>=3 and suppose D divides 2^n+C. Since D is odd and 3 mod 8, the Jacobi symbol satisfies

    J(-C,D) = J(2^n,D) = J(2,D)^n = (-1)^n.

The first equality is residue invariance; the second multiplicativity; the third the supplementary law for 2. In particular gcd(C,D)=1 is necessary. The denominator-period theorem for Jacobi symbols gives

    J(-C,D mod (4|C|)) = (-1)^n.

When C=0 divisibility is impossible, since D>1 odd. Otherwise the expensive exponent D may be reduced by repeated squaring modulo 4|C| before the symbol calculation. This holds for arbitrary affine inverse corrections C, including signed corrections. It is a necessary test, not a sufficiency assertion.

For the pure-power terminal root, C=5-2m. Put u=2m-5>0. Quadratic reciprocity yields

    J((2^m+3) mod u,u) * (-1)^(m-3) = (-1)^n.

All intermediate values fit in unsigned 128-bit products for m in the 64-bit domain with 2m-5 representable. The header needle-jacobi.hpp implements this test and does not construct D. It was added after the r14 scan started, so the r14 scan does not use this filter.

Independent JS BigInt checks: among m=3..100000 there were exactly 11778 zero, 44110 positive, 44110 negative symbols; either fixed exponent parity rejects 55888/99998=55.8891%. The first 998 indices were independently compared with dense D and agreed; 23 actual small divisibility examples all passed. These counts are empirical for this finite interval, not an asymptotic density proof.

The Lean statement in TerminalJacobi.lean now proves the general relation, reduced denominator, pure terminal, and transport from the affine node equation. Pinned Cryptids/Mathlib CI [46332984041](https://github.com/FlareZ123/bb6/actions/runs/46332984041) succeeded at 27e8ecfaaa353486bcd633305702582ce43ee7d5, job 141566847959. All five declarations have only propext, Classical.choice, Quot.sound (den_mod8 omits choice). The initial failed elaboration run 46331880108 was repaired in 3194d1dfc90ff8ca38adae114fa755e211c36ef2. Header commit 89b3400c20c607abebd8e151d190231cc49c784e. No new BB6 bound or all-time nonhalting claim follows.
