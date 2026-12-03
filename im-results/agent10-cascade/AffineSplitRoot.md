# Exact divide-and-conquer root simulation of #746

**Status:** new exact algorithm and reproducible finite computational result. [AffineSplitCore.lean](AffineSplitCore.lean) kernel-checks eight central modular, affine and enclosure arithmetic lemmas locally in Lean 4.36.0-rc2, all standard axioms. The C++ implementation and finite output are not a kernel-certified trace. Original-source leaf bridge, recursive certificate theorem and proof-carrying executable are accepted in pinned CI. The accepted endpoint-stitched sharded proof excludes every source fatal index through 1,554,323 (2,000,000 resets); it removes the global affine-merge bottleneck.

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

These first four runs used the identical arithmetic with the final nonfatal endpoint check inferred from its exact reconstructed low64 (it differs from the exact gate's low64); the committed revision adds an explicit endpoint rejection and a pre-shift level-advance guard. The observed three even level exits are all the known initial exits. Since no future reset height or level can decrease, the exact run gives computational fatal-index exclusion below its final level; this external computation alone does not increase the separately kernel-certified cutoff. No claim of all-time nonhalt, no Cover, no canonical decrement. The 500m run below completed successfully.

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

## Independent high-only shards: accepted cutoff and remaining bottleneck

The [HighSharded.lean](HighSharded.lean) checker independently certifies every segment using an outward-rounded interval and an exact affine summary. One global odd-integrality congruence realizes the reset path, as in [BalancedAffineCertificate.md](BalancedAffineCertificate.md). This superseded the earlier low-residue-heavy sharding approach in [AffineSharded.lean](AffineSharded.lean), whose concrete 16,384-reset smoke test printed the correct theorem but failed its obsolete regex audit.

**Accepted certificate:** [CI 46646408894](https://github.com/FlareZ123/bb6/actions/runs/46646408894), source revision 74d9b0cd88128f1cf95751e50e71e8b2322cdcf4, manifest mode high-only, 524,288 resets, endpoint level 407,208, 64 shards plus root, 2,047 nodes, chunk 512, shard 8,192. The kernel accepted `BB6.Agent10.AffineSplit.Generated.sharded_root_cutoff_cert` with exactly propext, Classical.choice, Quot.sound. [Artifact 15487254731](https://github.com/FlareZ123/bb6/actions/runs/46646408894/artifacts/15487254731), SHA256 6ecc3385dce66b9b0fe2bf527c854f62f320eca23752b606bc29d5e1733e0228. The theorem excludes `CascadeSweep.ReachC (2,0) (4*2^j-j-4,0)` for every j≤407208. Combining it with the already proved [original-machine criterion](HighBound250000.md) leaves only j>407208 in the residue classes 4 and 5 modulo 6. No new Cover or all-time nonhalting conclusion follows.

**Observed bottleneck:** [four-job run 46647555846](https://github.com/FlareZ123/bb6/actions/runs/46647555846) successfully generated all shards and kernel-checked all four disjoint groups, but the root job timed out after ten minutes in its single giant affine merge. Merely rerunning that job would not resolve the scaling bottleneck.

### Endpoint stitching (accepted)

The new `endpoint_path_cert` theorem checks a shard's exact start and finish heights h,u, its initial high enclosure, and the shifted integer equation

    (2*u+5) << A = R*(2*h+5) + (S << k) + T.

The existing universal `Claim` produces a source reset path because 2*u+5 is odd. The final shard also proves the strict comparison between its end height and the fatal height at the final level. The root module imports only opaque path theorems and joins them in a balanced tree, with adjacent exact endpoint definitions definitionally equal. It performs no large affine multiplication or global congruence. This trades quadratic-in-number-of-shards boundary storage for independent arithmetic; choose longer shards to control that cost. All generated arithmetic is checked by Lean; C++ is not a trusted premise.

Use the existing manual Agent7 #746 workflow with `affine_chunk=parallel:512:32768` for endpoint mode (third number is resets per independent shard); plain `parallel:512` retains the old high-only global join. **Accepted:** [CI 46843859535](https://github.com/FlareZ123/bb6/actions/runs/46843859535), source 06d359420d8234cb5f6222cf459f9f8be7c3654d, 1,000,000 resets, endpoint level 776,018, 31 independent modules plus root, 3,937 nodes, chunk 512, shard 32,768. Root theorem `BB6.Agent10.AffineSplit.Generated.sharded_root_cutoff_cert` uses only propext, Classical.choice, Quot.sound. [Proof artifact 15585927686](https://github.com/FlareZ123/bb6/actions/runs/46843859535/artifacts/15585927686), SHA256 fc2ad5127da5d8501bfe058e453bda5690ddb9e55e1ef5eb0ee020ff5bcfbc5b. Total workflow elapsed 5m16s; final join (including Lean setup) took 16s. Thus all fatal indices j≤776018 are excluded, improving 407208. The infinite j>776018, j mod 6∈{4,5} sectors remain open. The ten-million-reset test with 65,536-reset shards ([run 46845008914](https://github.com/FlareZ123/bb6/actions/runs/46845008914)) generated its full certificate and common dependencies in 75 seconds, but all four shard checks reached the 25-minute timeout; no final join or new accepted bound resulted.

### Accepted certified-prefix extension (2,000,000 resets)

The next checker mode `parallel:512:32768:1000000` consumes the **already accepted** million-reset root path rather than checking its shards again. The exact prior artifact (15585927686, SHA-256 above) contains the generated source and compiled import closure. The preparation job downloads and digest-checks that immutable archive, verifies its manifest and complete generated module inventory, and uses those exact dependency objects. The C++ generator reconstructs the numerical state at the offset and generates only suffix certificate shards, in a disjoint namespace and module family. The final Lean module imports the prior root theorem and composes it with the suffix path using `CascadeResetShield.path_trans`. This requires definitional equality of the actual natural-number endpoint, not agreement of a level, hash, residue, or trajectory length. The new fatal exclusion is separately audited for transitive standard axioms. The original source pin of the accepted dependencies remains 06d359420d8234cb5f6222cf459f9f8be7c3654d.

This is an incremental proof architecture: the prefix is reused, not assumed, and the same exact mathematical edge is checked at the seam. Numerical regeneration of the prefix for the untrusted generator is cheap and is not another kernel replay. The first target is two million total resets (one million new). In [run 46887438115](https://github.com/FlareZ123/bb6/actions/runs/46887438115), preparation and all four independent check groups passed; the root Lean compilation exited successfully and printed `BB6.Agent10.AffineSplit.ExtensionMillion.sharded_root_cutoff_cert` with exactly `propext`, `Classical.choice`, `Quot.sound`. The subsequent Python audit failed because Lean wrapped its long axiom line. No root proof archive was uploaded. The repaired existing manual dispatcher adds `affine_join_resume=true` with `affine_sharded_steps=2000000`, restoring the five SHA-256-pinned artifacts of the original run and compiling only the root; it does not regenerate the trace or check the shards again. The corrected audit requires exactly one name-bound complete axiom list and rejects unapproved dependencies. [Recovery CI 47004168694](https://github.com/FlareZ123/bb6/actions/runs/47004168694) passed: `level=1554323`, `steps=2000000`, `offset=1000000`, `chunk=512`, `shard=32768`, `modules=32`, `nodes=3937`. The root axiom list is exactly `propext`, `Classical.choice`, `Quot.sound`. The complete [accepted proof closure 15671550421](https://github.com/FlareZ123/bb6/actions/runs/47004168694/artifacts/15671550421), SHA256 `13be3db7ce67395292494ac8721f58ee2ed032b92cee0381d07cfd1a728a7ca8`, expires 2027-03-03. Thus all fatal indices j≤1,554,323 are now excluded by the source root theorem. No infinite-sector decision or Cover follows.

