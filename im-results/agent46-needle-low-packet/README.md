# Space Needle recursive low-word packets

For the existing exact Space Needle high-level recurrence, write b=d+2, x=b-1, and v=v₂(b). The blank reaches b=6 in its first macro-update (b=3 initially); n below counts updates starting at b=6. Nonterminal b has unique b=2^v(2q+3), q≥0, and x'=x+v+3(q+1). The shift x=b−1 makes the affine coefficients nonnegative, including v=0,1:

    2^(v+1) x' = (2^(v+1)+3)x + ((2v−3)2^v+3).

An n-step packet stores (n,S,A,C,V), where S=sum(v+1), A is the product of multipliers, C is the accumulated nonnegative offset and V is the maximum valuation. Its relation is 2^S y=A x+C. Join packets a then b by

    (n_a+n_b, S_a+S_b, A_b A_a, A_b C_a+2^S_a C_b, max(V_a,V_b)).

If x is known mod 2^L and v+1≤L, the valuation of x+1 is exact whenever the retained low word reveals it. If 2^bound≤x+1 and v<bound, b cannot be a power of two. This lower magnitude bound stays valid throughout all certified successful steps because x strictly increases. The residue after a packet is ((A r+C)/2^S) mod 2^(L−S). Recursively truncate L to about 4n+64 and split the proposed length n into halves. Unknown valuation or insufficient magnitude proof truncates the packet; direct exact stepping handles the remainder. There is no empirical cutoff on the allowed valuations and no probabilistic arithmetic.

NeedleLowPacket.lean proves the exact affine relation, residue transport, nonterminal valuation recognition and recursively composed Boolean certificate checker. The generic checker theorem check_image produces an actual arithmetic Run with the exact endpoint. All printed axioms are propext, Classical.choice, Quot.sound only under local Lean 4.36.0-rc2; original-machine semantic import closure and concrete huge certificate emission remain separate work. The C++ implementation performs the same exact mathematical operations but is not itself verified by Lean.

## Reproduce

    g++ -std=c++17 -O3 needle-packet.cpp -lgmpxx -lgmp -lcrypto -o needle-packet
    ./needle-packet selftest
    ./needle-packet 100000000 10000000 64 4 - orbit.bin

The binary checkpoint stores a text header (n, S, maxv, halt) and exact b as minimal big-endian bytes. It is not a trusted source certificate; validate against the computation before resuming. Selftest compared 10,133 packet batches against direct exact stepping and included 10 terminal cases. The new implementation reproduced the independent 100M result documented in resources/2026-11-07-space-needle-100m.md, including the complete integer SHA-256:

    n=100000000 bits=94125050 maxv=25 S=199965228 halt=0 mod=596789511
    sha256=627e09c5bb1fbf93fe18ed3f2a2feaff45a16f139282364e07831337766acce1

Resume command (with existing verified checkpoint):

    ./needle-packet 1000000000 20000000 64 4 orbit.bin billion.bin

This is exact finite computational evidence, not nonhalting or a BB(6) decision. The intended advance is an efficient, lossless recurrence evaluator and kernel-checkable valuation-packet format that can extend the observed genuine orbit beyond the old 100M endpoint. No global coverage decrement is claimed.
