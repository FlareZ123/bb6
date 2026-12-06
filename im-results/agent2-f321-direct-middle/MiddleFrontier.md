# F321: complete frontier producer interface and arbitrary Middle sparsity

The source-facing theorem root_requires_middle in FrontierProducer.lean is accepted by the exact original source-closure workflow [47680675566](https://github.com/FlareZ123/bb6/actions/runs/47680675566), source head 52bed1cf34c6d3cb5a0626560a3a54b02b802e45. This also compiled AffineVirtualChecker, VirtualPeriod and MiddleVirtual with standard axiom audits. The preceding run failed one dependent arithmetic induction; corrected, not a lingering proof hole.

For a dangerous target k and any compact frontier record s representing anchor A, put D=horizon(k)+5 and n=24k+17−2D. The theorem frontier_window_bound establishes n+4≤s.p and 4·2^(n+3)≤A; more generally any n with n+4+2D≤24k+21 works. This sharpens the convenient window 22k+1 to 24k−O(log(k+2)).

Every genuine small-second anchor larger than the seed has exactly the three possible source producer types: Equal, Far-to-small, or Middle. For the last case, A=4(a+2), a<d<3a+1, parity (d−a) mod2=2−phase. Irrespective of d, any authentic Root a d must satisfy

    accepts n (L/4) (2^(n+2) − (7(d+3) mod 2^(n+2))).

This follows by representing 7(a+2)+L/4 with a common high grid 2^(n+2), choosing the second low coordinate as its modular complement, then invoking root_virtual_window. Dyadic periodicity reduces the test to d modulo 2^(n+1). The source theorem root_requires_middle combines this with the exact non-direct entry cut: if rejectFE k e n=true and the target is authentically reachable, there exists a frontier record which is a genuine Entry (no authentically reachable direct-HM predecessor), and which has an authentic Middle producer satisfying this virtual test. This is the exact remaining quantified obstruction, not a root verdict. The C++ range result is not itself a Lean proof of rejectFE.

## An infinite parameter family

InfiniteFE.lean proves rejectFE_multiple1024 for all t∈Nat and phases 1/2. For k=1024t the initial low is 176+2048·84t; the four possible predecessor lows are 212,219,219,226 each plus 2048·105t, in label order (1,m−1),(1,m),(2,m−1),(2,m). None passes its phase signature, so no direct history can continue beyond one edge, even if all four initial high guards are relaxed. The six base rejection/signature checks reduce to tiny kernel decisions at weight 8. Adding 2048t to L shifts the Far and Equal seeds by multiples of 512, so exact virtual periodicity proves the entire infinite progression. For t≥1 the window 8 is admissible, and multiple1024_root_requires_middle applies the root-facing theorem. This excludes Far/Equal entry producers, not arbitrary Middle or the machine. Full original-source closure accepted both exported theorems in [run 47681208518](https://github.com/FlareZ123/bb6/actions/runs/47681208518), head ab6d5d1932e8bd21c77cd48df7f8421c3456734c.

## Uniform arbitrary-Middle residue count across the entire frontier (paper)

This extends Agent31's existing initial dangerous-anchor strip count to every compressed direct-HM entry, using the stronger source-proved window above. Let φ=(1+sqrt(5))/2 and α=log2 φ. For a fixed frontier record with x=L/4>0 and A=4(a+2), let I be any interval of M consecutive integers d in the Middle strip. For sufficiently large k the maximal admissible n=24k+17−2D exceeds 2 floor(log_4 x). There are at most

    O(φ^n x^(1−α) (M/2^n+1))

possible d in I passing the necessary virtual window, with a universal implied constant. This count includes all phase parities, so imposing the actual Middle parity only decreases it.

Proof: each first crossing H/F word has weight r=n or n+1. If its leading F block has length ℓ, then 4^ℓ divides the positive initial x, so ℓ≤floor(log_4 x). The word is not all F since n exceeds 2 floor(log_4 x). In the exact profile 2^r y_end=(Q+1)y+Qx+7J, the binary digits of Q, low to high, are H=0 and F=11; its first H immediately after ℓ F's makes v2(Q+1)=2ℓ. Therefore the integrality constraint forces at most one class of y modulo 2^(r−2ℓ), or none. It lifts to at most 2^(n+1−r+2ℓ) classes modulo 2^(n+1). Since multiplication by −7 is invertible modulo this dyadic grid, each class gives one corresponding class of d. The number of crossing words with given ℓ is O(φ^(n−2ℓ)) by the weighted Fibonacci recurrence. Summing the lifted counts gives O(φ^n Σ_{ℓ≤floor(log_4 x)}(4/φ²)^ℓ)=O(φ^n x^(1−α)). Each residue class meets I in at most M/2^(n+1)+1 points, proving the bound.

L is positive throughout (init low is positive and pull adds a positive term) and L≤28(m+5), so x≤7(m+5). For the entire Middle strip M≤A≤T≤2^(24k+27), we have T/2^n≤2^(10+2D)=O(k+1), by horizon upper bound. Thus the number of potential second counters across all O(log(k+2)) frontier records is at most O(log(k+2) (k+1)^(2−α) φ^n). The relative fraction in each full strip is exponentially small, as its length 2a≈A/2≥2^(n+4)−4. This is a genuine uniform restriction on the remaining unrestricted Middle producers, but still exponentially many candidates; no root-specific contradiction has been derived. Do not equate virtual acceptance with a real source path.

Next: intersect these arithmetic progressions with source-specific reachability or exploit an invariant of the arbitrary non-direct epoch. Repeating larger finite scans alone will not settle this quantified residual.

## Additional effective infinite classes (exact computational evidence)

For every k≡0 mod4, all four relaxed predecessor labels already fail their signatures, independently of high guards. Their low affine coordinates are 210k+212, 210k+219, 210k+219, 210k+226. Both initial phases have low 168k+176. All these lows shift by multiples of 2048 when k increases by 1024. The already proved weight-8 periodicity therefore reduces the same both-phase rejection property on the entire residue class to its least nonnegative representative. `frontier_period_classes.py` checks the 256 representatives divisible by four; 164 reject all possible Far and Equal seeds, covering 164/1024 = 16.015625% of all nonnegative k by exact modular computation (for positive k the source window is valid). This is an all-parameter computational corollary, not a separately kernel-certified 164-class census. The class 0 is kernel-certified by InfiniteFE.lean. A complete all-k result would still require deeper signature histories and a root-specific exclusion of Middle.
