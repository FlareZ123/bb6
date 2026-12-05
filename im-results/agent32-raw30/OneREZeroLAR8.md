# Raw30 / C1=1RE / E0=0LA / row8: closed growing-prefix recurrence

**New all-time paper proof:** row8 table `1RB1LA1RC0LB0RD1RE1LB---0LA1RF1RB0RE` never queries D1, so every completion of its single hole is nonhalting. The previously accepted exact kernels in [Raw30OneREZeroLAR8.lean](Raw30OneREZeroLAR8.lean) (CI 47500770460) are the local proof ingredients. The unbounded composition below is a new paper derivation, not yet a source-accepted Lean `never` theorem. No parent/global decrement yet.

## Statement

Words are nearest-first, L includes the scanned bit; trailing zeros are implicit. Let S(R)=Z(F,11111,R), P=11100000, and Y an arbitrary finite binary word. Define

- I(p,Y)=0000 P^p 1110111 Y,
- J(p,Y)=0000 P^p 111 0^(4p+9) 11 Y,
- A(p,Y)=1111 (01111111)^p (0111)^(p+1) 011 Y,
- B(p,Y)=1111 (01111111)^p 0 1^(4p+12) Y.

For every p>=1 and arbitrary Y, the two exact returns are

    S(I(p,Y)) -> S(J(p,Y))                 in 42p^2+150p+135 steps
    S(J(p,Y)) -> S(I(p+1,V(p)Y))            in 42p^2+196p+237 steps

where V(p)=(0111)^p 01111 0^(4p+1) 11. The authentic blank orbit reaches S(I(1,01111)) after 298 primitive transitions (direct replay). Every return consists exclusively of defined transitions. Induction on the number of combined returns gives arbitrary long defined blank prefixes; no completion ever queries D1. No restriction on the suffix is necessary.

## Exact scan and reset calculus

Reuse the previously kernel-accepted pairK, gapK, enterA, enterA1, enterB, enterBfromA, sweepA, sweepB, recover, finish. In F1 a pair consumes right 1b and replaces left 1X by b10X; a gap consumes 011b and replaces it by b1111X. These have costs 2,6 and can finish in F0 when b=0.

Represent the chronological scan word by T (pair) and U (gap). If it has k T's and u U's, split it uniquely as U^u0 T U^u1 ... T U^uk. At the end in F0 the left remainder X is a list of k+1 one-runs, separated by single zeros, in **reverse** chronological order m_k,...,m_0, with m_0=4+4u0 and m_i=1+4u_i (i>0). This follows by induction on the scan word, as each T prepends 10 and each U prepends 1111. Its scan cost is 2k+6u and sum of run lengths M=4+k+4u.

If the remaining right word begins with 1, use enterB then alternate B erasing and A copying until the zero-padded left end; finish returns to S. In output order m_0,...,m_k, erased runs are zeros of length m_i; copied interior runs have length m_i+2; a copied leading m_0 has length m_0. The final m_k is erased, consuming the initial right 1 and prepending m_k zeros to the untouched remainder. To see the length accounting, enterB consumes one right 1, adds two zeros, sweepB adds m_i zeros, recover consumes three zeros and prepends one zero while adding three left ones. Thus the erased gap has length m_i, and the next copied interior run has m_i+3 ones before enterB consumes its first one. If the last processed run was erased, the three newly prepended left ones are swept and then finish consumes all three; if copied, finish consumes three of its m_0+3 ones. The total reset cost is M+12*ceil((k+1)/2)+9 (each erased run entails enterB 3, recover 6, and three extra A sweeps, with final finish 9). The first output is zeros if k is even, ones if k is odd.

If F0 instead has at least four leading right zeros, use enterA (7), adding four left ones and consuming three right zeros, then alternate A copying and B erasing, ending with finish. The same interior and leading rules hold, but the final m_k is copied with length m_k+3 for k>0. The total reset cost is M+20+12*floor((k+1)/2) (entry 7, four extra A sweeps, finish 9, and the same 12 for each erased run). The first output is ones if k is even, zeros if k is odd. These identities follow by induction on the list of left runs, and preserve the arbitrary untouched right suffix. The m_0>=4 terminal run ensures the finish guard; the erased-run guard always holds since enterB produced two zeros and m_i>=1. All kernels avoid the hole. No empirical residue invariant is used.

## Six exact word identities

For every p>=0 and arbitrary Y:

1. S(0000 111Y) -> S(11111 0 111Y) in 26. Use enterA1, sweep eight ones, finish.
2. S(11111 0 111Y) -> S(A(0,Y)) in 46. Scan T^3, ending F0 with right 111Y, then B reset.
3. S(A(p,00000Y)) -> S(B(p,0Y)) in 38p+62.
4. S(B(p,0 111Y)) -> S(A(p+1,Y)) in 46p+92.
5. S(A(p,0 111Y)) -> S(J(p,Y)) in 38p+63.
6. S(B(p,0^(4p+5)11Y)) -> S(I(p+1,V(p)Y)) in 46p+103 for p>=1.

For 3 and 5, the exact scan word is T^2 (UT^2)^p U^(p+2). Each leading run of four uses T^2, each 7 uses UT^2, each 3 uses U, and the final two ones with their preceding and following zeros use U with b=0. Thus k=2p+2,u=2p+2. The chronological run lengths are 4, followed by p pairs (1,5), then (1,4p+9). With A reset (3) the output is 1111 (0 1^7)^p 0 1^(4p+12), and the reset consumes three of the four remaining zeros. With B reset (5) the output is 0000 (111 00000)^p 111 0^(4p+9), followed by 11Y. The common scan cost is 16p+16, and M=10p+14, giving the asserted totals.

For 4 and 6, scan T^2 (UT^2)^p U T^(2p+5) (the final T uses b=0). Here k=4p+7,u=p+1. The chronological lengths are 4, then p+1 pairs (1,5), then 2p+5 entries 1 (check: total k+1=4p+8). B reset outputs 1111 (0 1^7)^(p+1) (0 111)^(p+2) 0 11Y, exactly A(p+1,Y). A reset outputs 0000 (111 00000)^(p+1) 111 (0 111)^(p+1) 0 1111, followed by 0^(4p+1)11Y (one zero consumed by scan, three by reset). This is I(p+1,V(p)Y). The scan cost is 14p+20, M=8p+15, giving the stated costs.

## Composition

From either I(p,Y) or J(p,Y), identities 1,2 followed by p repetitions of 3,4 (indices 0 through p-1) consume the p leading P blocks and produce A(p,tail), with common cost

    72 + sum_(j=0)^(p-1) (84j+154) = 42p^2+112p+72.

For I the tail is 0 111Y, so identity 5 gives J and total 42p^2+150p+135. For J the tail is 0^(4p+9)11Y, so identity 3 with its arbitrary suffix yields B(p,0^(4p+5)11Y); identity 6 gives I(p+1,V(p)Y) with total 42p^2+196p+237. Since p>=1 the finite zero gap in identity 6 is available. The combined cost 84p^2+346p+372 is positive. The blank seed follows by direct primitive replay and is independently checked by the companion script.

## Evidence boundary

[OneREZeroLAR8Returns.py](OneREZeroLAR8Returns.py) independently replays the literal machine for the exact seed and 150 return instances (p=1..15, five suffixes, two directions), matching both configuration and cost. The unbounded quantifier is proved by the scan/reset induction above, not the tests. Next: formalize the compositional run calculus against the already accepted source module, export the literal nonhalting cylinder Cover, then use the exact receiving 0LA cut. Row44 remains the other known hard 0LA row.

The original partial sweep discussion is retained in [OneREZeroLAR8SweepHistory.md](OneREZeroLAR8SweepHistory.md) for the kernel receipt and previous unsuccessful weaker invariant.


**Source acceptance (2026-12-05):** [CI 47506638655](https://github.com/FlareZ123/bb6/actions/runs/47506638655) succeeded on 28ea745b5152f68c4b1778956551bd76efdf0b8d. `Raw30OneREZeroLAR8Returns.lean` proves `BB6.Agent32Raw30OneREZeroLAR8Returns.never` for all compatible completions against original `SweepPumping`, with standard axioms only. Both arbitrary-suffix returns hold for all natural p, including p=0; the authentic recurrence starts p=1. This is a leaf proof, not a joined parent Cover.
