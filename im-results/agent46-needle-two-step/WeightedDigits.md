# Exact weighted digit windows — avoid copying folded coefficients

Let B=2^m (m>=64), D=B+3, and write raw 3^q=sum_i d_i B^i with 0<=d_i<B. For signed scalar a and shift 0<=s<m, the term a(-3)^q 2^s is congruent modulo D to

    sum_i w_i d_i 2^s,  w_i=a(-1)^q(-3)^i.

Take the sum S of these weighted digit terms across all exponentials and constants, define Q=sum_i w_i floor(d_i 2^s/B), and W=sum_i |w_i|. Then |S-QB|<WB and 2|S|<WB^2. If D divides S, integer k=S/D satisfies |k-Q|<3W by the same quotient bound as R14DyadicQuotient.md. Thus, for 6W<2^64, the residue

    (S mod 2^64)*0xAAAAAAAAAAAAAAAB - (Q mod 2^64)

must lie in the signed interval [-3W,3W] modulo 2^64. Outside that interval is an exact rejection. No dense folding or allocating a giant shifted term is required: S uses the low word of each raw digit (if s<64), Q uses its word starting at bit m-s, masked to s bits when s<64. Wraparound arithmetic is intentional. Any bound overflow or congruence survivor must fall back to the existing exact test. This is a rejection-only procedure.

Independent JS BigInt regression, seed 148230912: 24,000 generated cases, 8,000 forced divisibilities, 15,754 exact rejections and zero false rejections; 246 inconclusive nondivisibilities due to the bound or residue. C++ header weighted-digits.hpp (e8463c8107bd3b9d9dd118b070b47bdcb457dadc) and independent weighted-digits-test.cpp (9d99883f073ea38fc43b1e51b2764c95c73ae887); CI 46335508685 pending. The new fast path has been integrated for future use in needle-r14-fast.cpp at 777b8859fc4607938c703beb1aea11200ccd3387, plus the kernel-checked Jacobi terminal test. It only attempts raw digit windows in the existing raw-power cache regime q<=50,000,000 and q<=64m; other cases and all survivors use the original exact fold. The active r14 run 46330714682 is pinned to the older original scanner; its counts are unaffected. No speedup claim until measured.

The proof obligation is reduced to the generic bound and congruence in DyadicQuotient.lean; the raw digit inequalities follow directly from 0<=d_i<B and s<m. The current formal audit 46335222264 is pending; original algebraic derivation is unconditional.
