# F321 virtual inverse paths: common-factor obstruction and superlinear complexity

**Status:** new all-parameter mathematical theorem, using the previously established [quantitative repetition obstruction](VirtualAperiodicity.md), which contains a finite exact denominator check. No whole-root decision or universal time bound is claimed.

Let H,F be the positive-integer virtual inverse maps

    H(x,y)=(x+y/2+7,y/2),      2|y,
    F(x,y)=(x/4,y+3x/4+42),    4|x,

with optional virtual phase restriction. Assume y is nonzero modulo 3 at the start; this property is preserved by both moves. Let N_i=x_i+y_i at letter boundary i. Every H raises N by 7 and every F by 42.

## Theorem (common-factor bound)

Suppose two length-n H/F factors at positions i<j on the same admissible path are equal. Set L=N_j-N_i>0, write L=2^v q with q odd, and put m=ceil(log2 q). Let F_r denote Fibonacci numbers F_0=0,F_1=1. Then

    n <= ceil(log2(N_j+1)) + ceil(log2 L)
         + 24 F_(m+1) + log2(2(N_j+126n)).

In particular, with phi=(1+sqrt(5))/2 and alpha=log2(phi),

    n <= 24 phi q^alpha + O(log(N_j+n)).

This depends on the odd part q of the *rank difference*, not just on the index gap. Since L<=42(j-i), it bounds the possible early recurrence of long factors.

### 1. A common word induces a homogeneous integer difference path

Write delta_t=y_(j+t)-y_(i+t). The common letter at position t produces

    H: 2 delta_(t+1)=delta_t,
    F: 4 delta_(t+1)=delta_t+3L.

The rank difference stays L throughout the common word, because each letter adds a fixed amount to rank. Both formulas are exact, including when delta is negative. The distance of delta from the real interval [0,L] contracts by at least 1/2 per letter. Initially this distance is at most N_j: a negative delta has magnitude at most y_i, while delta-L=x_i-x_j has positive part at most x_i. After a=ceil(log2(N_j+1)) letters, the distance is strictly below 1. Since delta is an integer, delta lies in [0,L] and remains there.

For any suffix of the common word of weighted length p (H weight 1,F weight 2), iteration gives

    2^p delta_end = delta_start + Q L,

where Q is the low-to-high binary word obtained by encoding H as 0 and F as 11. Thus if the remaining weighted length is at least v, 2^v divides delta_start. In particular this holds at every position t<=n-v. On the trimmed common word all normalized differences z_t=delta_t/2^v are integers in [0,q], with

    H: z'=z/2,       requiring z even;
    F: z'=(z+3q)/4,  requiring z= q mod 4.

As q is odd, the two guards are disjoint. The normalized transition and its letter are therefore deterministic wherever a next normalized state exists.

### 2. The normalized differences occupy at most 8 Fibonacci grid states

At any position t>=a+m and t<=n-v, take the shortest suffix of past letters ending at t having weighted length at least m. Its start is at least a and its length ell is m or m+1 (use the empty suffix when m=0). If its starting normalized difference is u, the endpoint fraction satisfies

    z_t/q = (u/q+Q)/2^ell,   0<=u/q<=1.

Consequently z_t/q lies in the *closed* dyadic interval of length 2^-m corresponding to the first m high-to-low bits of Q. These bits form a binary string with every interior run of ones of even length: the 0/11 encoding has that property, and truncation can only affect the final boundary. Any such string is an optional leading 1, then a concatenation of tiles 0 and 11, then an optional trailing 1. This gives at most 4 F_(m+1) strings, including the empty string for m=0. (The number of tile strings of length r is F_(r+1), increasing in r.)

Since 2^m>=q, each closed interval contains at most two points of the grid {z/q:0<=z<=q}. Hence throughout the core segment [a+m,n-v] at most B=8F_(m+1) distinct normalized states occur.

### 3. Pigeonhole plus quantitative affine repetition

If the core segment has at most B transitions, the asserted bound is immediate. Otherwise among its first B+1 states there is a repeat at positions r<s with s-(a+m)<=B. Let d=s-r, and let W be the common subword from r through s-1. By deterministic normalized evolution, the actual H/F letters from r onward repeat W until the end of the core segment.

Write c for the number of full copies, d for the letter length, p for the weighted length, and S for the rank cost in units of seven of W. If c>=2, the quantitative repetition theorem of VirtualAperiodicity.md gives

    2^[p(c-2)] <= 2(N_(i+r)+14S)
                 <= 2(N_j+126n),

because N_(i+r)<=N_j+42n and S<=6d<=6n. Therefore d(c-2)<=log2(2(N_j+126n)). Including the final incomplete copy, the number of core letters following r is less than 3d+log2(2(N_j+126n)). The same bound trivially holds when c<2. The initial core segment before r adds r-(a+m) letters, and r-(a+m)+d<=B. Thus the whole core has at most 3B+log2(2(N_j+126n)) transitions.

Restore the two trimmed parts. Since m+v=ceil(log2 L), the stated common-factor bound follows. If any trim exhausts the original word, the bound already holds without the core argument. Finally F_(m+1)<=phi^m<=phi q^alpha.

## Corollary: no linear-complexity infinite virtual itinerary

For an infinite admissible path with starting rank N_0, let P(n) be the number of distinct length-n H/F factors. There is an absolute c>0 such that, for all sufficiently large n (threshold may depend on N_0),

    P(n) >= c n^(1/alpha),  1/alpha=log_phi(2) approximately 1.44042.

Indeed choose M=floor(c n^(1/alpha)) with c so small that 24 phi (42c)^alpha<1/2. If two length-n factors among the first M positions agreed, then L<=42M, N_j<=N_0+42M and the common-factor theorem would yield

    n <= 24 phi (42M)^alpha + O(log(N_0+M+n))
      < n

for sufficiently large n. Hence those M factors are all distinct. Adjust c by an absolute factor for rounding.

In particular an infinite virtual itinerary cannot be eventually periodic, Sturmian, automatic, or any other word of O(n) factor complexity. This is strictly stronger than merely excluding a fixed repeating word. The statement applies to any hypothetical infinite continuation from the authentic moving-target virtual start, where y=126k+146+14s is nonzero modulo 3 for s=0 mod3.

## Limits and reuse

The result is an all-parameter restriction on candidate virtual infinite paths and finite word recurrences. It also supplies a quantitative check for proposed shared subword accelerators: an identical long block at two ranks with small odd-part difference cannot be arbitrarily extended. It does NOT prove that infinite high-complexity virtual paths exist or are impossible; nor does it bound the full root orbit or exclude every dangerous k,s pair. It uses no finite scan over the moving-target parameter space. The only computation-assisted input is the prior general periodic-word exclusion in VirtualAperiodicity.md.

The main formalization interfaces are the homogeneous difference formula, suffix divisibility by 2^v, deterministic odd-denominator transition, Fibonacci dyadic-grid capacity, and the existing quantitative repetition bound. The proof is analogous in spirit to the repository's #429 common-factor programme, but the variable weights, 0/11 language and odd part of rank difference are specific to this F321 virtual system.
