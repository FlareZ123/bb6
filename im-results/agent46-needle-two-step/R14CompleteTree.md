# Complete reverse tree for Space Needle cancellation terminal r=14

2026-12-01, Agent 46. **Exact computational exclusion of a single terminal.** The original-source formalized cutoffs and complete finite integer scans now establish the reverse component of the shifted terminal `2^320275094369523` consists of exactly two nodes, neither the blank seed 3.

## Arithmetic and proof

Use shifted counter b (blank seed 3), with forward rule
`2^v(2q+3) -> 2^v(2q+3)+v+3(q+1)` for v,q >= 0; a power of two is terminal. A legal predecessor at index m=v+1 has denominator D=2^m+3, quotient Q=(2b+5-2m)/D an odd integer >=3, and predecessor 2^(m-1) Q. Every predecessor strictly decreases b.

Put r=14, N=9^r=22876792454961, a=(N+5)/2=11438396227483, A=2^a, n=2ra=320275094369524, K=n-1, P=(A^(2r)-N)/(A+3). The terminal T=A^(2r)/2 has the exceptional predecessor F=AP/2. Indeed the quotient P is a positive odd integer >=3 by polynomial division and the displayed relation. This is the unique high-index cancellation exception: the exceptional equation is m|n, 2m=3^j+5 with positive even j=n/m; j(3^j+5)/2 is strictly increasing, and j=28 gives m=a.

The source-checked terminal rotation cutoff ([run 46220498664](https://github.com/FlareZ123/bb6/actions/runs/46220498664), TerminalAffineRotationSource.lean) reduces every other index to m < 50+2 floor(n/m)+2, hence 1..25309118. The cancellation feeder cutoff ([run 46114510013](https://github.com/FlareZ123/bb6/actions/runs/46114510013), CancellationNarrowSource.lean) reduces its entire predecessor test to 4m² < 13(r+1)a, hence 1..23614017. All these ordinary indices are rejected by exact arithmetic. Neither T nor F is 3. Thus no finite path from 3 reaches T; the r=14 terminal is excluded. No assumption about empirical distribution of valuations is needed.

## Complete finite coverage

The upper interval was completed in [46330714682](https://github.com/FlareZ123/bb6/actions/runs/46330714682) at f3763dae2b34d3bb5dacb4f92ad7a97c6d43f0b4. The lower interval used [46463697436](https://github.com/FlareZ123/bb6/actions/runs/46463697436) at 221ddf89cf55a687ac8c07c3931186885af864c3, except the canceled 1800001..2400000 shard, which was replaced by six disjoint successful 100000-index jobs in [46609158773](https://github.com/FlareZ123/bb6/actions/runs/46609158773), at c6a786eb882d7fcf303426c08761e43773a1a4f0. No repeated completed intervals. All jobs ran the scanner self-tests. Zero surviving ordinary indices for both targets.

Lower interval counts (all inclusive). Fields: job, lo, hi, T-prime, T-Jacobi, T-window, T-direct-reject, F-prime, F-window, F-direct-reject. Both parent counts zero; F has no Jacobi filter.

```
142006508801 1 600000 539434 29528 0 31038 533837 0 66163
142006508066 600001 1200000 539447 29762 0 30791 533864 0 66136
142006508739 1200001 1800000 539539 29773 0 30688 533911 0 66089
142509620974 1800001 1900000 89917 4994 0 5089 89019 0 10981
142509620092 1900001 2000000 89933 4886 0 5181 89015 0 10985
142509620582 2000001 2100000 89779 5026 0 5195 88858 0 11142
142509620509 2100001 2200000 89913 4936 0 5151 89010 0 10990
142509620490 2200001 2300000 89950 5017 0 5033 88963 0 11037
142509620707 2300001 2400000 89943 4972 0 5085 89003 0 10997
142006508573 2400001 3000000 539477 29880 25526 5117 533927 55071 11002
142006508672 3000001 3600000 539487 29615 30898 0 534003 65997 0
142006508766 3600001 4200000 539457 29521 31022 0 533863 66137 0
142006508844 4200001 4800000 539580 29887 30533 0 534111 65889 0
142006508590 4800001 5400000 539696 29631 30673 0 534207 65793 0
142006508685 5400001 6000000 539566 29918 30516 0 534077 65923 0
142006508769 6000001 6600000 539353 29817 30830 0 533771 66229 0
142006508883 6600001 7200000 539700 29643 30657 0 534105 65895 0
142006508602 7200001 7800000 539558 30045 30397 0 534053 65947 0
142006508731 7800001 8400000 539359 29923 30718 0 533938 66062 0
142006508897 8400001 9000000 539449 29834 30717 0 533929 66071 0
142006508631 9000001 9600000 539283 29745 30972 0 533721 66279 0
```

Total lower T: 8631820, 476353, 363459, 128368; F: 8543185, 781293, 275522. Each totals 9600000.

Upper interval counts (from [R14DyadicQuotient.md](R14DyadicQuotient.md)): target, lo, hi, prime, rotation, low-word, exact sparse equality, original reject. Parent counts zero.

```
T 9600001 12800000 2877212 0 322788 0 0
F 9600001 12800000 2847767 0 352233 0 0
T 12800001 16000000 2877290 0 322710 0 0
F 12800001 16000000 2847584 0 352416 0 0
T 16000001 19200000 2877155 0 322845 0 0
F 16000001 19200000 2847586 0 352414 0 0
T 19200001 22400000 2877251 0 322749 0 0
F 19200001 22400000 2847655 0 352345 0 0
T 22400001 25309118 2615744 269424 23950 0 0
F 22400001 23614017 1080431 62544 71042 0 0
```

Each row sums to its inclusive interval size; the interval endpoints join exactly. Totals: 25309118 terminal and 23614017 feeder indices (48923135 combined). Arithmetic was done using exact GMP modular reduction and the necessary rejection identities in [ProductWindowScreen.md](ProductWindowScreen.md), [R14DyadicQuotient.md](R14DyadicQuotient.md), and the source files `needle-r14-window.cpp` and `needle-r14-fast.cpp`. The finite computation is reproducible and exact, but is not a Lean-kernel-checked enumeration.

## Scope

This is a finite root exclusion, not a proof of Space Needle divergence, not a decision of the corresponding complete machine, and not a change to the global verified BB(6) cover. The unresolved task is a proof covering *all* terminal exponents. The six gap artifacts are 15469280044, 15467049673, 15468885069, 15467549164, 15468400684, 15468406485 (run 46609158773).
