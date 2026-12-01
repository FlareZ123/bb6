# Exact recursive valuation-budget forward acceleration

## Scope and main result

Space Needle is the unresolved original six-state machine
`1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD`.
The original-source reduction in [SpaceNeedleClosed.lean](../agent48-space-needle/SpaceNeedleClosed.lean) starts at shifted counter (b=3); its first update gives 6. Here, consistent with Seiji's published 100M checkpoint, **index 0 denotes b=6**. For nonterminal positive b, put v=nu_2(b), m=v+1. The unique successful update is
```
b' = b + v + 3*floor(b/2^m)
    = ((2^m+3)*b + 2^(m-1)*(2m-5))/2^m.
```
Terminal counters are powers of two. The existing external [block-affine solver](https://github.com/oohzaim1-afk/space-needle-100M/blob/96e50a6ad829fa43e4ecfdf881b6679e599ef0b4/code/bb6blocks.py) uses a fixed-size sequential low-bit computation and sequential affine composition. Our recursive computation is exact, with a different asymptotic complexity, and does not replay the published 100M prefix.

## Algorithm and proof

Define an *extended* step for every positive integer x, including powers of two, by the displayed arithmetic formula with m=nu_2(x)+1. This is purely an arithmetic device; the machine itself must stop at a power of two. The formula is integral, positive, and increasing whenever x>=2. Its numerator has odd multiplicative coefficient D_m=2^m+3. If x congruent to b modulo 2^h and x != 0 as an h-bit residue, then m<=h and their valuations coincide. The next values are congruent modulo 2^(h-m). This follows by subtracting the two numerator equations and cancelling 2^m. A zero residue leaves the next valuation unknown.

Represent a word of successful extended transitions by (A,C,S,k), with image (A*x+C)/2^S, total consumed bit budget S=sum m and k transitions. The empty map is (1,0,0,0). Composition of f followed by g is
```
(A_g A_f, A_g C_f + 2^S_f C_g, S_f+S_g, k_f+k_g).
```
For x in [0,2^h), segment(x,h,limit) returns the maximal prefix of at most limit transitions with known valuations, namely the prefix stopping when the residual is zero or the step limit is reached. The following recurrence computes it:

1. At h<=48, perform the small-window arithmetic directly. At h=0, x=0, or limit=0, return the empty map.
2. Set l=floor(h/2) and recursively compute f on x mod 2^l with budget l. If the limit is reached, return f.
3. Compute y=(A_f*x+C_f)/2^S_f mod 2^(h-S_f). If y=0, return f.
4. Let m=nu_2(y)+1. The maximality of f within the lower budget implies S_f+m>l: otherwise another step was already known there. Take the crossing edge of weight m, and recurse on its new residue with budget h-S_f-m and remaining step limit. Compose f, this edge, and the right result.

Induction on h proves that this is exactly the same word and affine map as sequential truncation. Both recursive subproblems have budgets <=ceil(h/2). The arithmetic in the small window need not decide whether a prepared residue represents a real terminal.

For the real counter b choose h=floor(log2 b). If b mod 2^h=0, then b=2^h and the machine has reached its terminal. Otherwise each accepted edge has m<=remaining budget<=h. All extended intermediate counters are >=b>=2^h. A terminal with valuation m-1<h would have value 2^(m-1)<2^h, a contradiction. Thus **every accepted edge is a genuine nonterminal step** and no exact per-candidate terminal retest is needed. Apply the full affine map once and repeat. If a positive step limit ends the computation, separately test the final full value for a power of two, as the implementation does.

## Complexity

For a word of total weight S, each D_m<=5^m and D_m>=2^m. Thus A<=5^S. Also |2^(m-1)(2m-5)|<=m D_m. Expanding the normalized correction C/A as a sum over steps shows |C|<=S A: each local correction divided by its D_m has magnitude <=m, and the earlier 2^prefixS/A_prefix factor is <=1. Therefore A,C have O(S+log(S+1)) bits. The 48-bit leaf fits unsigned/signed 128-bit arithmetic: A<=5^48<2^112, |C|<=48 A<2^118; the same bounds on the sum of absolute contributions protect intermediate updates.

Let M(h) denote the cost of multiplying h-bit integers, with M(h)/h nondecreasing. All node arithmetic costs O(M(h)), including composition and residue recovery; the subproblem budgets sum to <=h and each is <=ceil(h/2). Hence a segment costs O(M(h) log(h+1)) bit operations by the level-sum recurrence. Peak storage is O(h) bits (plus the multiplication implementation's workspace): live input/coefficient sizes on a root-to-leaf stack form a geometric series. The real counter has h+1 bits, so its affine update costs O(M(h)).

For a run with total weight T, let the window budgets be h_i and consumption S_i. Except for the final limit or terminal, a maximal window either consumes S_i>=h_i/2, or its next undetermined valuation requires a following edge of weight >=h_i-S_i>h_i/2. If that following state is terminal, the run stops. Otherwise the next window's first edge pays this weight. Thus each S_i is charged at most twice, and the sum of all nonfinal budgets is O(T), with a final budget O(h_initial+T). The latter follows since a successful transition increases b by at most a constant factor (e.g. 3): for v=0 this is immediate; for v>=1 use v<=b/2 and floor(b/2^m)<=b/4. Consequently the entire run costs O(M(h_initial+T) log(h_initial+T+1)) and linear peak storage, subject to the multiplication workspace. This is near-linear in the **actual consumed valuation bits**, not an unconditional near-linear-in-step-count bound: T can be much larger than the number of steps for other seeds. For the measured authentic continuation T is approximately twice the step count. The algorithm therefore improves the sequential O(block_size^2) low-window/composition bottleneck and permits blocks comparable to the entire current value's bit length.

## Exact computational evidence

Implementation: [needle-recursive-forward.cpp](needle-recursive-forward.cpp), initial commit 95d6925aad3ad70b49cf1056609a1e058a72e8ba. Existing manual workflow `agent46-needle-three.yml` target `needle-forward-recursive`, source 61d7b5ec0a94d1a526f577a8b9aa0dc7a7948c8f. Independent JavaScript BigInt recursion compared the full valuation word and coefficients against a sequential reference on 10,000 random segment cases (1,488,601 transitions), and reproduced the published 250k checkpoint. C++ CI selftest compared 10,000 segment cases (2,929,846 transitions), 2,000 prepared full trajectories, and 512 powers of two, reproducing the external 250k bit length 235,224, maximum valuation 17 and FNV 03d5d5032e47181a.

The published 100M binary is pinned to [Seiji's commit 96e50a6](https://github.com/oohzaim1-afk/space-needle-100M/tree/96e50a6ad829fa43e4ecfdf881b6679e599ef0b4), SHA-256 627e09c5bb1fbf93fe18ed3f2a2feaff45a16f139282364e07831337766acce1. See [source note](../../resources/2026-11-07-space-needle-100m.md). CI verified that exact binary before starting.

| Index after updates from 6 | Bit length | Final valuation | FNV | SHA-256 of canonical big-endian value |
|---:|---:|---:|---|---|
| 100,000,000 (external) | 94,125,050 | 0 | fd4332e892cc1fab | 627e09c5bb1fbf93fe18ed3f2a2feaff45a16f139282364e07831337766acce1 |
| **200,000,000** | **188,235,466** | **3** | 809807925293187c | 97effddd06204d83ceae290cf9fc48f876356b030f96f399a5e431f6d7e5946b |

[Successful run 46652175134](https://github.com/FlareZ123/bb6/actions/runs/46652175134), [artifact 15490935326](https://github.com/FlareZ123/bb6/actions/runs/46652175134/artifacts/15490935326), contains the canonical 200M integer, full log/histogram, and SHA-256 file. 100M new updates used only two full-counter blocks (47,053,714 and 52,946,286 steps), consuming 200,020,647 valuation bits. No power of two was encountered, including the final value; extension maximum v=25. Computation took 26.57 seconds wall, 327,672 KiB peak RSS on one GitHub-hosted runner. This is a measured execution time, not a controlled comparison with the external hardware. The external prefix is independently published computational evidence, not a kernel-checked certificate; this new extension is exact integer computation conditional on that authenticated prefix.

Reproduction:
```
g++ -O3 -std=c++17 -Wall -Wextra needle-recursive-forward.cpp -lgmpxx -lgmp -o needle-recursive
./needle-recursive --selftest
# verify the pinned checkpoint digest above before continuing
./needle-recursive --run 100000000 final_term_100M.bin term.bin 100000000 25
sha256sum term.bin
```
The arithmetic argument proves the algorithm, not a verified C++ implementation. The full machine is still undecided. Larger finite prefixes do not bound all future valuations, prove nonhalting, or consume a Canonical37 hypothesis.

## Continuation to one billion updates (2026-12-01)

| Index after updates from 6 | Bit length | Final valuation | FNV | SHA-256 of canonical value |
|---:|---:|---:|---|---|
| 700,000,000 | 658,809,226 | 1 | 60f927444c5ba7d7 | 2c2f778be16a9a1fecfdf55db3921114d86357bbdb3024b572ac6d789e6742f7 |
| 1,000,000,000 | 941,155,704 | 3 | 4cfe8f73bc280fd9 | 9ce0c7b1a78e8b4b6e02cff3e7fcecfd00cded07411e2a2bd3d0f0f5549acbfb |

- 200M–700M: [run 46652582333](https://github.com/FlareZ123/bb6/actions/runs/46652582333), [artifact 15491340971](https://github.com/FlareZ123/bb6/actions/runs/46652582333/artifacts/15491340971), 178.09s wall, 941800 KiB RSS, total S=1,000,016,501. New record v=26 at input index 204266298, v=27 at 245963948.
- 700M–1B: [run 46653623501](https://github.com/FlareZ123/bb6/actions/runs/46653623501), [artifact 15490383069](https://github.com/FlareZ123/bb6/actions/runs/46653623501/artifacts/15490383069), 119.36s wall, 1209540 KiB RSS, total S=600,005,999, one full-counter block. New record v=28 at input index 788473435. Final counter is not a power of two. Artifact ZIP SHA-256 7d05143f4afbd845836842c8f549de0f1ff123c055e84acfa3f11fa1ef189913. Both jobs independently authenticated their previous endpoint and reran the C++ selftests before continuation.

## Kernel-checked endpoint certificate

[NeedleEndpointCertificate.lean](NeedleEndpointCertificate.lean), accepted [CI 46653645293](https://github.com/FlareZ123/bb6/actions/runs/46653645293), proves a stronger converse than bit-budget sufficiency: for valuation word w, if every v in w has 2^(v+1)<=p, a natural endpoint c is reached by that exact successful word iff 2^S(w)*c=L(w)*p+C(w). Here C is the signed affine correction. Oddness of the suffix multiplier lets the final divisibility force the first edge's exact valuation; strict growth propagates the initial guard. The weaker convenient guard 2^S(w)<=p suffices. This theorem checks the arithmetic semantics, not the billion-step C++ run. No claim of global nonhalting or exact BB6.
