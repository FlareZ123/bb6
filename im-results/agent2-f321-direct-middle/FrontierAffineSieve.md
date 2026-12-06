# F321: affine-cylinder exclusion of Far-to-small and Equal entries

**Scope.** This addresses the exact logarithmic direct-High/Middle frontier of the single-Far dangerous family of H088/F321. For every integer 0≤k<2^32, both phases, all possible Far-to-small and Equal producers of every compressed frontier record fail the necessary authentic-root virtual test. The result combines an all-parameter mathematical reduction with an exhaustive integer C++ computation, plus the small-k Python boundary check. It is not a kernel-certified finite census, not a decision for F321, and not a Raw132 Cover. Non-direct Middle producers and parameters beyond the finite range remain open. The stronger asymptotic result below applies to all k.

## 1. Both producers and a uniform window

Write m=24k+21, D=horizon(k)+5, and 7T+168k+176=2^(24k+27). Every frontier anchor A is represented by 7A+L=2^p q. The earlier exact direct-history lemmas give p≥m-2D, T≤4^D A and D≤k+8. Hence p≥22k+5. Also 168k+176≤2^(24k+23), so T≥2^(24k+23) and A≥2^(22k+7). Consequently for every n≤22k+1 we have n+4≤p and 4·2^(n+3)≤A.

A Far-to-small producer at phase c=1 or 2 has A=4(a+2), d=3a+c. Its virtual seed is (L/4,3L/4+7(3-c)) at exponent p-2. An Equal producer has c=1, A=2a+6, d=a. Its seed is (L/2+7,L/2) at exponent p-1: divide the high/low relation by 2, using L even, to get 7(a+3)+L/2=2^(p-1)q and hence 7(a+2)+L/2+7=2^(p-1)q. In either case both real shifted counters are at least A/4 (Equal uses A≥4). The root_virtual_window theorem then forces virtual acceptance to weight n under the same high/low budget. In particular n=128 is valid for k≥6. This is a necessary test, not a sufficient one.

FrontierWindow.lean proves the Equal transport and wide-window arithmetic. Local Lean 4.36.0-rc2 accepted the new declarations with only standard axioms, against byte-exact SourceCounter.lean (588c737aea37e89360cdf4b82d53a812d715d15f), byte-exact FrontierVirtual.lean (4575cbfd63fa95def8af2512866e47b122ec67cd), and a minimal dependency module reproducing the exact Small, Rep and Root declarations. The full original DangerCompressedBounds import closure was not reconstructed in this invocation (local git DNS unavailable), so this is a local minimal-dependency check, not original-closure acceptance. The displayed substitution of previous exact frontier theorems is paper-level.

## 2. Sound relaxed affine enumeration

The initial low coordinate is L=168k+176, phase e. At an internal node the signature requires L=0 mod8 for phase 1 or L=4 mod8 for phase 2. Every true predecessor has h=j or j-1, where the preceding exponent j=m-d for a nonnegative accumulated drop d. For each of the four labels (c,drop) in {1,2}×{0,1}, the next low coordinate is exactly

    L' = L/4 + 7(c+3+m-d-drop).

Emit this as a possible entry (even if it lacks signature), then recurse only on its signature-compatible parameters. Intentionally discard the high comparison guard: this enlarges the set, so rejection of all relaxed entries is sufficient. Initial phase 2 has no direct-HM predecessor because L=0 mod8; still test the initial record for Far-to-small. D is bounded uniformly on the finite interval by horizon(hi)+5. No direct-history or virtual path is pruned by heuristic cutoffs.

Represent the parameter set and low coordinates by affine integer functions of t on a finite interval 0≤t<count. For every guard f(t)=b+s*t=r mod M, the solutions are empty or exactly one residue class modulo M/gcd(s,M). Restrict by substitution t=t0+M' u, adjusting all intercepts, slopes and count. When the remaining set is a singleton, reset all slopes to zero. This makes division of affine expressions exact even on singleton leaves. Test Far seed only if L=0 mod4 and Equal seed only if c=1 and L=0 mod2. In the virtual search branch over both H and F, imposing y=0 mod2 or x=0 mod4 respectively and applying their exact affine updates. Stop only at an empty cylinder or a path whose accumulated weight is ≥128; report the latter as a surviving path, including an overshooting F at weight 129. This is exactly the existential accepts threshold, with high guards omitted only in the direct frontier.

All used arithmetic fits in unsigned 64-bit integers for hi≤2^40 and threshold≤128. For any nonempty cylinder, the direct low coordinate is bounded by 28(m+5) (the same bound follows by the relaxed recurrence with h≤m), and each virtual rank is at most that scale doubled plus 42·129+42. More explicitly the Far seed rank is L+7(3-c) and Equal seed rank L+7, and all subsequent virtual ranks ≤L+14+42·129. On a cylinder with at least two points, its slopes are at most the maximum coordinates, since the functions are nonnegative and increasing. Substitution computes a slope only when a second point remains; products forming a new slope therefore fit the same bound. The parameter step is at most hi. The counters for the reported run fit 64 bits as shown by their counts. No floating-point arithmetic, physical astronomical high part, or probabilistic guard is used.

## 3. Finite computation

Compile and run (without NDEBUG):

    g++ -std=c++17 -O3 -Wall -Wextra frontier_affine.cpp -o sieve
    ./sieve 6 4294967295 128 far
    ./sieve 6 4294967295 128 equal
    python3 frontier_small_check.py

Exact observed C++ outputs, with D=24 in both runs:

| mode | stems | affine seeds | seed occurrences | virtual nodes | maximum weight | threshold survivors |
|---|---:|---:|---:|---:|---:|---:|
| Far | 189005 | 242539 | 17179849558 | 179197268 | 118 | 0 |
| Equal | 189005 | 189006 | 12884894270 | 140309208 | 111 | 0 |

Counts of occurrences include duplicates and relaxed spurious histories. The small-k exact high-guard check covers k=0..5 with both phases, using the largest admissible window up to 128, and rejects all 26 tested producer/record occurrences. This is exact finite computational evidence for the stated interval, independent of the earlier individual-k sample; it is not a count of community machines. The C++ checker is not itself a kernel proof.

## 4. Uniform sublinear density for both producer types

Let phi=(1+sqrt(5))/2, alpha=log2(phi), beta=1/(2-alpha)≈0.76583864. For any interval I of K consecutive nonnegative integers, the number of k in I for which **any** direct-HM frontier anchor has an authentically reachable Far-to-small or Equal predecessor is O(K^beta), with an absolute constant uniform in the starting point of I. This is a new paper theorem; it does not assert absence of such k.

At depth i of an internal signature path, its parameters lie in a residue class mod 4^i, and L has affine slope 224·4^i-56 on that class. This is true at i=0, where the slope is 168, and is preserved by substituting the next radix-four residue and using the recurrence. The slope has 2-adic valuation 3. Thus L/4 as the parameter varies covers exactly the four residues modulo 8 of its fixed parity. The next signature tests for c=1 and c=2 require respectively L/4=h+4 or h+1 mod8. For h=j or j-1 these are four distinct residues, precisely two of the current parity. Therefore there are at most two signature extensions per internal path, each in a distinct radix-four subclass; after i steps at most 2^i classes mod4^i survive. The h offset is constant modulo 8 on each class because 24k=0 mod8. Omitting high guards only strengthens the upper bound.

For an emitted leaf from a depth-i internal node, there are at most four labels. Its L' slope before further residue restrictions is 224·4^i-14, with 2-adic valuation 1. The Far divisibility test selects one residue class mod2 of the local parameter, if any, leaving the seed x=L'/4 with odd slope. Equal requires phase 1 and L' even, so the seed y=L'/2 likewise has odd slope. At the two initial records the corresponding seed slopes have valuation at most 2. Each leaf thus uses a parameter progression of modulus ≥4^i.

For a virtual word of weight r, the exact formula 2^r y_end=y+Q(x+y)+7J holds, with the binary code H=0,F=11 (low-to-high), and J depending only on the word. For Far y=3x+C, the coefficient of x is 3+4Q, odd. For Equal x=y+7, the coefficient of y is 1+2Q, also odd. Thus each word forces at most one progression of the local parameter modulo 2^r (modulo 2^(r-2) at the initial records), or none. A crossing to weight W has a first crossing word of weight W or W+1, giving at most F_(W+3)=O(phi^W) words. For the leaves through depth d, summing over at most 4·2^i labels at each internal depth i<d, the number of possible k is

    O(K (phi/2)^W + 2^d phi^W).

The initial record bound has the same form. Any deeper leaf must pass through an internal prefix of depth d, and hence contributes at most K/2^d+2^d candidates. Finally W≤22k+1 is guaranteed outside O(W) small k; count those separately. Choose W=floor(log2(K)/(2-alpha)) and d=floor((1-alpha)W), and handle K≤2 by enlarging the constant. Then all three terms are O(K^beta); rounding changes only constants. The argument is uniform in the interval origin because a residue class modulo M intersects any K-consecutive interval at most K/M+1 times.

The analytic result depends only on the previous exact frontier/virtual source theorems and elementary congruence and Fibonacci counting. It avoids any scan over k. It cannot alone rule out an exceptional sparse set or arbitrary Middle producers.

## 5. Next edge

Use the all-depth affine relaxation for certificate generation (prove checker soundness in Lean rather than trusting the C++ traversal), and focus on non-direct Middle producers, which retain a second-coordinate interval rather than one affine ray. The current finite and density exclusions do not justify promoting the dangerous family to a root nonreachability theorem. Do not expand the finite range merely to increase the parameter census unless needed by a stronger reduction.
