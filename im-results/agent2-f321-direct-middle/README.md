# F321: exact logarithmic direct High–Middle frontier and virtual entry exclusion

Agent 2. This dossier concerns authentic-source counter reachability for the remaining H088/F321 literal, not a BB(6) decision. The exact direct-HM history is now compressed to a logarithmic-size list, and every candidate entry admits a low-only virtual test for Far-to-small and Equal producers. The original source-closure audit for the wide-window theorem passed at [run 47679144289](https://github.com/FlareZ123/bb6/actions/runs/47679144289) (head 2157765e8f2dd8a563b20da4542db4dfa5332639). The finite C++ sweep excludes both producer types for every (0\le k<2^{32}), but it is not itself a Lean certificate. Non-direct Middle producers and the infinite exceptional parameter set remain unresolved. No global Cover decrement.

## Main mathematical results

| Result | Scope and evidence |
|---|---|
| Exact direct-HM inverse, unique signature predecessor, arbitrary-depth bounds | [DirectMiddle.lean](DirectMiddle.lean), [DirectMiddleDanger.lean](DirectMiddleDanger.lean); kernel-checked source chain. For the dangerous family all direct histories have length at most D = horizon(k)+5, logarithmic in k. |
| Root-facing cut and compact arithmetic | [DangerFrontier.lean](DangerFrontier.lean), [DangerEntry.lean](DangerEntry.lean), [DangerCompressed.lean](DangerCompressed.lean), [DangerCompressedBounds.lean](DangerCompressedBounds.lean). Exact finite list of size ≤5D+1; entry equivalence, compact exponent and low-offset bounds kernel-checked. |
| Virtual inverse window | [FrontierVirtual.lean](FrontierVirtual.lean), [FrontierWindow.lean](FrontierWindow.lean). Original source closure passed in the linked run. Every genuine Far-to-small or Equal predecessor of a compressed anchor must accept a wide low-only virtual window. |
| Both producer types, finite sweep | [FrontierAffineSieve.md](FrontierAffineSieve.md), [frontier_affine.cpp](frontier_affine.cpp), [frontier_small_check.py](frontier_small_check.py). Exact integer computational evidence for all k<2^32, both phases, even with high guards relaxed. No kernel-level claim for the full sweep. |
| Exact high-guard automaton and sharp depth order | [GuardMarkov.md](GuardMarkov.md), [GuardMarkov.lean](GuardMarkov.lean). Four-region table, parity transport, unique radix-four residue and rational count bound kernel-checked standalone; composition with source frontier and sharp asymptotic results proved on paper. Count Θ(λ^i), λ(λ−1)^2=1, λ≈1.754877666. Explicit legal prepared histories attain logarithmic depth. |
| Uniform sparsity | [GuardMarkov.md](GuardMarkov.md). In every interval of K consecutive nonnegative k, at most O(K^β), β≈0.74703842, can admit any genuine Far-to-small or Equal frontier producer. Paper argument (not a decision of the remaining set). |
| Proof-carrying virtual checker | [AffineVirtualChecker.lean](AffineVirtualChecker.lean), [VirtualPeriod.lean](VirtualPeriod.lean). Accepted against the full original source closure in [run 47680675566](https://github.com/FlareZ123/bb6/actions/runs/47680675566). The checker has an iff, not just soundness; arbitrary infinite affine rays are reduced to one dyadic period. |
| Complete producer interface and infinite ray | [MiddleFrontier.md](MiddleFrontier.md), [MiddleVirtual.lean](MiddleVirtual.lean), [FrontierProducer.lean](FrontierProducer.lean), [InfiniteFE.lean](InfiniteFE.lean). Stronger 24k−O(log k) window, exact conditional root-to-Middle reduction and arbitrary-d virtual filter source-accepted. Infinite k=1024t Far/Equal exclusion and root corollary source-accepted in [run 47681208518](https://github.com/FlareZ123/bb6/actions/runs/47681208518). Paper Middle residue bound holds across the whole frontier. |

| Alternating High–Far–High feeder | [AlternatingFeeder.md](AlternatingFeeder.md). Exact guarded inverse, three uniform length bounds, odd-denominator virtual root cut and logarithmic Far bound for a single trailing High. Source-accepted divisibility-or-quadratic bound for arbitrary trailing High length and a sublinear Far length for b=2 (run 47754609384). Complementary signed fold gives a sublinear trailing-High bound for every fixed positive Far length (source-accepted, run 47756057276). Long-region choices compress to O(log^3 k); actual Middle guards force exactly one Far move for W=4P and at least two for W=8P (source-accepted, run 47757245363). New root-specific proof removes the entire exceptional long region (arithmetic kernel-checked, source bridge pending), leaving simultaneous quadratic windows. Surviving authentic Middle predecessors remain open. |

## Direct-HM inverse and exact cut

Use shifted anchor A=a+2 and phase c∈{1,2}. One direct epoch is h≥1 consecutive source High moves, then a Middle reset. Let B=(c+3)2^h and u be the shifted first counter immediately before Middle. The exact guarded inverse is

    T=4u,  u+2<=B,  B+2<3u,
    A=u+B-(c+3+h),  A>=2,
    e=1 if u even, e=2 if u odd.

The arithmetic and unchanged source relation are equivalent (hm_iff_source). The last High has a unique inverse, giving the legal High path by induction. Every output satisfies (e=1,T=0 mod8) or (e=2,T=4 mod8).

For T≥76, any two valid exponents differ by at most one. For a predecessor itself satisfying a direct-Middle output signature, the balance forces c=1: u=h+4 (mod8), c=2: u=h+1 (mod8). Thus at most one internal signature predecessor can continue the ladder; all other direct predecessors are emitted as possible entries. Every inverse edge strictly decreases the anchor. The general arbitrary-label count argument using G(T)=max(0,3T+4(c+3+h)-4B) gives at most 2(J+1)^2 steps when T≤2^J. See [DirectMiddle.lean](DirectMiddle.lean) for the exact executable predecessor equivalence.

The dangerous family is 7T+168k+176=2^(24k+27), m=24k+21. Adjacent exponents are nonincreasing with drop at most one. The contracting signed coordinate z=3L−28h reaches [100,160], where a kernel-decided 976-case certificate shows strictly decreasing rank for signature-valid states with z not divisible by 7. It gives

    D = ((Nat.log2 (42*k+44)+2)/2)+5

as a uniform depth bound, with no arbitrary epoch cutoff. The exact frontier (including leaves and root) contains every possible beginning of any finite direct-HM suffix and no other states. The theorem danger_root_iff reduces authentic reachability to authentic entry at a frontier record with no authentically reachable direct-HM predecessor. All records have A≥76 and T/(4096*(42k+44))≤A≤T. Hence none is the seed.

## Compact calculation and high-guard automaton

Represent the anchor by (p,q,L,phase,j), satisfying 7A+L=Q=2^p q. The four labels (c,h), c=1,2 and h=j−1,j, suffice. The exact guard is Q+56≤28(c+3)2^h+L and 28(c+3)2^h+56+3L<3Q. Pull transports p'=min(p−2,h), q'=q·2^(p−2−p')+7(c+3)2^(h−p'), L'=L/4+7(c+3+h). The current low signature is L=0 mod8 for phase1 or L=4 mod8 for phase2.

The compact record bounds are m−D≤j≤m, m−2D≤p≤m+6, L≤28(m+5). Paper coefficient-size argument: Back.rank and Rep imply Q≤2^(m+7), hence q≤2^(2D+7). The individual exponent differences are O(D); powMulLe evaluates a power only when bounded by the log of a small offset. Thus bit complexity is polynomial in log(k+2). The auxiliary coefficient-bound proof is paper-level (Lean attempt timed out); the record bounds and list length are kernel-checked. A local #eval at k=10^100+1 returned 13 records.

For k≥1 the high guard is exactly captured by four open regions for Q/2^j. Together with parity tag (j−phaseBit) mod2 it gives the ten reachable signature-path controls in GuardMarkov.md. Every allowed control path of length i has one residue class modulo 4^i, with all sufficiently large members giving legal prepared paths. The number of classes is Θ(λ^i), and Lean proves the simpler count≤9(9/5)^i. The explicit k=57+64t family with 4^r dividing 6+7t gives arbitrarily long legal direct suffixes, so the logarithmic depth order is sharp. Prepared legality does not establish root reachability.

## Virtual producer test and exact rejection

VRep uses a shared high power: 7(a+2)+x=2^p X, 7(d+3)+y=2^p Y. Backward High transports (x,y) to (x+y/2+7,y/2) for even y, and Far transports to (x/4,y+3x/4+42) for x divisible by 4, with weights one and two. root_virtual_window forces acceptance whenever a genuine Root has enough common high exponent and large coordinates.

Far-to-small producer A=4(a+2), d=3a+c gives seed (L/4,3L/4+7(3−c)) at exponent p−2. Equal A=2a+6 gives (L/2+7,L/2) at exponent p−1. For n≤22k+1, the frontier size/exponent bounds imply n+4≤p and 4·2^(n+3)≤A. Thus both producer types admit the same virtual filter.

The C++ affine-cylinder sweep covers every k<2^32 by recursively refining residues along low signatures, with high guards omitted as a safe enlargement. For k≥6 it rejects all seeds at weight128; for k=0..5 a separate exact small-parameter check rejects all actual candidates. The paper density bound improves from β≈0.76583864 using the two-way signature bound to β≈0.74703842 using the exact high-guard automaton. Neither result proves all-k exclusion.

The Lean affine checker takes a finite ray (x+dx*t,y+dy*t), t<count, and performs exact adaptive dyadic splits with the minimal moduli for the two guards. safe_iff is an exact equivalence with rejection of every point. accepts_add_grid proves virtual acceptance invariant under independent multiples of 2^(n+1) in both coordinates, and infinite_ray_iff reduces every infinite affine ray to a finite certificate on one dyadic period. This is a reusable kernel-checkable rejection method; the 2^32 C++ sweep has not been replayed in the kernel.

## Remaining quantified obligation

The source-accepted theorem root_requires_middle isolates the remaining non-direct Middle entry whenever rejectFE succeeds. The stronger admissible weight is 24k+17−2D. The infinite progression k=1024t has a kernel-certified Far/Equal rejection at weight eight; for t≥1 it satisfies the root-window budget. See MiddleFrontier.md for the arbitrary-d virtual formula and uniform exponentially sparse residue bound. The still-missing edge is a uniform rejection of genuine non-direct Middle entries, and all-parameter rejection of any surviving Far/Equal entries, for every record of the exact frontier. Do not equate virtual survivors, density, or prepared legal paths with genuine source reachability. Continue on the arbitrary Middle producer, using the new general affine checker and dyadic periodicity rather than merely extending finite k scans.

Reproduce the exact source closure using the repository manual shared-lean-source-closure workflow (root FrontierWindow.lean, theorem_suffix .wide_window_arithmetic, minimum_theorems 1), or locally compile SourceCounter, DirectMiddle, DirectMiddleDanger, DangerFrontier, DangerEntry, DangerCompressed, DangerCompressedBounds, FrontierVirtual, FrontierWindow, AffineVirtualChecker, VirtualPeriod, MiddleVirtual, FrontierProducer, InfiniteFE and GuardMarkov in order with Lean 4.36.0-rc2 and LEAN_PATH including the compiled objects. See the linked notes for C++ command and counts.
