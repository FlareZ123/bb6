# Exact divide-and-conquer root simulation of #746

**Status:** new exact algorithm and reproducible finite computational result. [AffineSplitCore.lean](AffineSplitCore.lean) kernel-checks eight central modular, affine and enclosure arithmetic lemmas locally in Lean 4.36.0-rc2, all standard axioms. The C++ implementation and finite output are not a kernel-certified trace. Original-source leaf bridge, recursive certificate theorem and proof-carrying executable are accepted in pinned CI. Concrete million-reset kernel evaluation remains unresolved.

## Algorithm

Write x=2h+5, G(k)=8*2^k-2k-3, Q(k)=16*2^k+2k+5. The genuine root is x=9,k=0. The exact source reset equations (FirstInverseComplete, PeriodicReset, SweepBitOutcome) give the unified reset

    2^(a+1) x' = 3^a (x+Q(k)),    a+1=v2(x+Q(k)),

provided G(k)<x<G(k+1). An equality x=G(k) is fatal. Every successful edge is a genuine first reset and no level decreases.

The expensive part of the naive simulation is copying the entire growing x at every transition. Instead represent a segment from level k0 to k1 by

    2^H x_end = p*x_start + b + 2^(k0+4)*c.

For a leaf, p=3^a, H=a+1, b=p*(2k+5), c=p. For consecutive left and right maps, the exact join is

    p=p_R*p_L
    H=H_L+H_R
    b=p_R*b_L+2^H_L*b_R
    c=p_R*c_L+2^(H_L+k_mid-k_start)*c_R.

Crucially the high coefficient c involves *relative* level differences; it has no absolute-level-sized leading zero block. The exact join theorem is kernel-checked.

For a balanced recursive split with n transitions and input low residue modulo 2^m, cap the left precision at min(m,4*n_left+128), execute the left subtree, and obtain its exact map (p_L,b_L,c_L,H_L). To obtain m_R=min(m-H_L,4*n_right+128) bits for the right subtree, use only H_L+m_R input bits:

    x_mid mod 2^m_R =
      ((p_L*x_lo+b_L+2^(k_start+4)*c_L)/2^H_L) mod 2^m_R.

The exact congruence is midpoint_residue in Lean; all high terms beyond needed precision may be omitted, and c_L may be truncated appropriately. In leaves, a nonzero low-bit sum determines the full trailing-zero count exactly (valuation_from_low). If the available precision is exhausted or the supported valuation cap exceeded, stop with an error; never guess the exponent.

Maintain integer outward-rounded bounds l*2^k <= 2^60*x <= u*2^k. Add 16*2^60 and the outward floor/ceiling of (2k+5)*2^60/2^k, multiply by 3^a and divide by 2^(a+1) with outward rounding. Determine the next level only when the entire interval lies inside its exact gate band (integer ceilings of exact scaled G(j) are enough). Rebase by 2^(k'-k) with outward rounding. If the interval cannot certify nonfatality or the precise level, stop rather than approximate. interval_step, interval_rebase, gate_nonfatal, gate_band prove the core enclosure reasoning. The implementation uses unsigned 128-bit integer endpoints, a<=37, normalized upper <=17*2^60, and scaled offset <=5*2^60; the largest product is strictly below 2^125. Level advance is explicitly guarded below 40 before shifts. n is limited to 10^9. GMP handles all growing affine coefficients and low-bit arithmetic.

At the end reconstruct the exact x from the total affine map and x_start=9, check integer divisibility, exact level, nonfatal endpoint and the final enclosure. This does not turn the run into a Lean kernel proof, but the algorithm does not use floating-point decisions, random guesses, or a probabilistic valuation heuristic. Optional --reference compares the entire final bigint with a direct exact simulator.

For total H and total level advance O(n), coefficient sizes on a segment are O(H_segment+level_advance+log n) bits; the root cap is O(n). Balanced GMP composition and truncated midpoint transport avoid the naive repeated O(n)-bit height copies. With quasilinear bigint multiplication the resulting bound is quasilinear up to logarithmic factors (conditional on linear total denominator/level advance and successful precision/interval checks, not a universal complexity claim).

## Reproduction (64-bit Linux, GMP and g++)

    g++ -O3 -std=c++20 root_affine_split.cpp -lgmpxx -lgmp -o root_affine_split
    ./root_affine_split 10000 --reference
    ./root_affine_split 100000000

Exact reference equality at 10,000 transitions. Earlier 100k reference count and level agree with ROOT-3ADIC-COVERAGE-100K.md. New local finite outputs (seconds are environment-specific):

| resets | level | x bits | odd exits | even level exits | max t | sum denominator bits | final x low64 | seconds |
|--:|--:|--:|--:|--:|--:|--:|--|--:|
| 100,000 | 77,220 | 77,224 | 49,713 | 3 | 16 | 198,988 | 2240aa155e1f65ef | 0.040 |
| 1,000,000 | 776,018 | 776,022 | 498,899 | 3 | 18 | 1,996,232 | da14656a0725c809 | 0.487 |
| 10,000,000 | 7,779,353 | 7,779,357 | 4,995,848 | 3 | 21 | 19,992,232 | 72811620b9f2c58f | 5.962 |
| 100,000,000 | 77,843,256 | 77,843,260 | 49,993,701 | 3 | 26 | 199,980,825 | 1de9a64eaaa98a11 | 62.243 |

These first four runs used the identical arithmetic with the final nonfatal endpoint check inferred from its exact reconstructed low64 (it differs from the exact gate's low64); the committed revision adds an explicit endpoint rejection and a pre-shift level-advance guard. The observed three even level exits are all the known initial exits. Since no future reset height or level can decrease, the exact run gives computational fatal-index exclusion below its final level; the existing separately kernel-certified 250,000 cutoff is unchanged. No claim of all-time nonhalt, no Cover, no canonical decrement. The 500m run below completed successfully.

## Next useful direction

Use the fast exact simulator to obtain a large authentic valuation/deficit history and design a compressed proof checker or a genuine all-time invariant. Do not treat the observed absence of even exits or finite valuation maximum as inductive facts. A source-adapted modular/interval leaf theorem and recursive checker can connect exact traces to the verified source equations; running C++ alone does not discharge that obligation.

## 500 million reset run

Completed locally with the guarded exact implementation on 2026-11-30:

```
steps=500000000 level=389267655 bits=389267659 odd=249985530 odd_level_exits=249985530 even_level_exits=3 max_t=29 total_denominator_bits=999981010 final_low64=0xe7fd8817b6179381 seconds=368.475
```

The finite computation still sees only the three initial even level exits. No all-time extrapolation is asserted. The exact source leaf bridge is in AffineSplitSource.lean; its original-source CI audit passed (46410650321). This run is not a kernel-checked certificate trace.

## Original-source certificate soundness (accepted)

- [AffineSplitSource.lean](AffineSplitSource.lean): unified reset, exact low-bit leaf and interval leaf, pinned source CI [46410650321](https://github.com/FlareZ123/bb6/actions/runs/46410650321).
- [AffineSplitCertificate.lean](AffineSplitCertificate.lean): inductive certificate tree, exact level-band invariant independent of rounded enclosure, low-residue midpoint and affine join, and `certificate_sound` for arbitrary finite length against CascadeFastReturn.runBit. Pinned full-source CI [46410996494](https://github.com/FlareZ123/bb6/actions/runs/46410996494) succeeded, standard axioms only.
- [AffineScaledBounds.lean](AffineScaledBounds.lean): local pinned Lean arithmetic for shift-based floor/ceil and rounded gate comparisons, avoiding huge powers during numerical checks; propext and Quot.sound only.

[AffineExecutable.lean](AffineExecutable.lean) implements a proof-carrying evaluator with truncated high-seam coefficients, scaled rounding, bounded low valuation search and logarithmic recursion depth. Its original-source theorems `rootLevel_sound` and `rootLevel_fatal_exclusion` passed pinned CI [46550585774](https://github.com/FlareZ123/bb6/actions/runs/46550585774) at a03a943ef0d2e4c05ec8650c793cb9e155a5a39d, with only propext, Classical.choice and Quot.sound. A concrete kernel equality is still required: the initial million-reset attempt [46550966482](https://github.com/FlareZ123/bb6/actions/runs/46550966482) failed at the concrete evaluation stage. The workflow now emits the actual Lean diagnostics and audits both concrete declarations. The 500m scan is reproducible exact external computation, not a formal update to the kernel-certified cutoff.

## Independent affine shards (1 December)

[AffineSharded.lean](AffineSharded.lean) adds independent kernel-checked segment summaries, fast midpoint transport, exact merge and source root-cutoff theorem. Pinned run [46642140985](https://github.com/FlareZ123/bb6/actions/runs/46642140985) compiled all four helper theorems and all generated 16,384-reset modules, including `sharded_root_cutoff_cert` at level 12,705 with only standard axioms. The job itself failed **after** the printed root theorem because of an overescaped Python audit regex, so no successful workflow/artifact is claimed. Commit dd99d2d82263389474148bdc6d59a455422bbbd8 replaces that regex with exact line parsing and runs independent shard modules concurrently. [generate_affine_sharded.cpp](generate_affine_sharded.cpp) uses the same exact arithmetic and never materializes full tape-height integers at shard boundaries. A one-million-reset test, expected level 776,018, is dispatched through the existing Agent7 #746 workflow. The accepted 250,000 fatal-index cutoff remains unchanged pending the completed root audit.
