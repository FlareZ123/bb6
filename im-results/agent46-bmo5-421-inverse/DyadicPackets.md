# Balanced dyadic interval packets for BMO5

**Status:** exact computational accelerator and local kernel-checked generic checker; not a new verdict on any root, nor a new terminal-index exclusion beyond the existing inverse sieve (10^12). The source adapter has passed locally using a stand-alone reconstruction of the relevant arithmetic definitions and existing theorem bodies; full repository/source-closure checking remains pending.

## Algorithm and soundness

For a successful ordinary return at band k, q' = 3^a q + 3 - 10·2^k, where a≥1 is the first positive exponent with 3^a q>10·2^k-2. The ordinary gate requires q'≥k+7. An exact n-step packet (n,M,C,D) maps q to Mq+3D-10·2^k C. Identity=(0,1,0,0), single=(1,3^a,1,1). The join of A then B is

    (nA+nB, MB MA, MB CA + 2^nA CB, MB DA+DB).

Keep inclusive integer bounds l·2^s≤q≤u·2^s with s≤k. For s>0, the sufficient exact tests are 3^(a-1)u<T and 3^a l≥T+ceil((k+4)/2^s), T=10·2^(k-s). At s=0 use the original integer thresholds. To transport the interval through a packet, subtract B=10 C·2^(k-s) and add outward-rounded 3D/2^s to each corresponding M-scaled endpoint. To coarsen by d, floor l/2^d and ceil u/2^d, then increment s by d. These checks never assume a floating-point approximation or an exponent on an ambiguous interval.

Recursively split a proposed length in half, coarsening each local interval to about 3·length+64 leading bits. Use the first exact packet to transport the parent interval before solving the second half. If a rounded leaf cannot choose a branch, return the proven prefix and then use the exact signed first-return step; no failed interval test is evidence for an actual negative event. Balanced composition avoids repeated full-width arithmetic. In the successful case with O(n)-bit coefficients per length-n subblock and fast multiprecision multiplication, total work is near-quasilinear up to logarithmic factors; no unconditional worst-case complexity bound is asserted.

CapDyadicPacket.lean proves soundness of the arithmetic, including the executable certificate checker (arbitrary interval rounding, exact exponent leaves, and balanced joins). The bit-shift implementations avoid constructing huge powers of two merely to check a truncated interval. CapDyadicSource.lean proves that any accepted packet preserves every bandHaltBy query, even for a limit strictly within the block. The lemma check_prefix excludes a halt below the endpoint. All printed axiom sets are subsets of propext, Classical.choice, Quot.sound in local Lean 4.36.0-rc2; no sorryAx. The local source-adapter reconstruction is not an unchanged full dependency build. There is not yet a concrete large kernel-checked root packet or certificate exporter.

## Reproduction

    g++ -std=c++17 -O3 dyadic-packet.cpp -lgmpxx -lgmp -o dyadic-packet
    ./dyadic-packet selftest
    ./dyadic-packet 10000 64 421 verify
    ./dyadic-packet 10000000 64 252
    ./dyadic-packet 10000000 64 421
    ./dyadic-packet 10000000 64 754

Selftest: 5,060 exhaustive small positive-coordinate cases (7 halts, 20 negative excursions); 2,033 randomized packet comparisons with an independently implemented four-way band macro, and exact endpoint equality on the three authentic 10,000-band prefixes. The earlier prototype (same inference and recurrence arithmetic) reached the following endpoints, with zero ambiguities or signed exceptions, in one packet each:

| Root | Band | q bit length | q mod 1000000007 | q mod 1000000009 | Runtime seconds |
|---|---:|---:|---:|---:|---:|
| #252 | 10000000 | 10000002 | 709391160 | 277122265 | 5.04 |
| #421 | 10000000 | 10000004 | 869204105 | 848585691 | 6.01 |
| #754 | 10000000 | 10000000 | 559814233 | 740547474 | 4.86 |

For 300,000 #421 bands: direct arithmetic 2.21s; balanced inference 0.097s (approximately 23x on the same local runtime). These timings are platform-specific. All three 10-million-band results are exact computational evidence of no negative returns over these prefixes, not all-time nonhalting or a stronger finite terminal cutoff than the already available inverse sieve.

## Research value and next steps

Use this packet structure to compress exact high-bit-guarded affine recurrence certificates, especially where a direct big-integer trajectory is quadratic in the horizon. An important next step is applying the same method to other machine reductions with growing integer sizes and valuation-dependent affine branches, where a longer authentic orbit can potentially discover a halt. The BMO5 distinguished roots still need an all-time argument; do not extend the finite no-negative-return observation by induction without an invariant.
