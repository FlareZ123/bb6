# OneRE/1LF R36: four-packet regular invariant

Literal `1RB0LB1RC0LF0RD1RE1LB---1LF1RA0RE1LB` (D1 missing).

In finite zipper notation, A(b,k,r) has left b (1111)^k 10 and right r. The admissible right language is the concatenation of four-bit packets a1bc, followed by any of 0^n, 10^n, a1 or a1b. Empty tails are included, and all lengths of explicit terminal zero padding are allowed.

All A configurations in that language have a finite positive-cost live extension to another A configuration in the same language. Define Q^k=(0101)^k. The exact return equations are:
- A(1,0,r) -> A(0,0,r) in 6.
- A(1,k+1,r) -> A(1,0,Q^k 0100 r) in 10+4k.
- A(0,k,1r) -> A(1,0,Q^k 0r) in 8+4k.
- A(0,k,010r) -> A(1,0,Q^k 011r) in 12+4k; short 01 is the same with r empty.
- A(0,k,011br) -> A(b,k+1,r) in 4; short 011 gives b=0,r empty.
- A(0,k,0^n) -> A(1,0,1101 Q^k 1 0^max(n-4,0)) in 21+4k.

The B/F left sweep erases four ones and emits the packet 0101, with a fixed leading one on the right, and is proved by induction for arbitrary untouched tails. The above equations are composed exact finite runs. A case split on the admissible right language proves closure, including all short and all-zero cases. Blank entry is A(1,0,011) at step 15.

Local Lean 4.36.0-rc2 accepted extend, entry, orbitStep (only standard axioms) using copied original finite zipper definitions. Source never theorem uses existing never_of_growth and is gated in parallel workflow. Not a sampled exponential-return claim. No global decrement until receiving Cover.
