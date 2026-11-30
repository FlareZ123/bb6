# Finite classification of all newborn-pair power gates under an ultimately periodic driver

**New paper-level theorem.** For any fixed ultimately periodic grouped input word, *all* possible first-even indices at which an arbitrarily large prepared pair `(x,x-3)` can produce a power-of-two top gate lie in an explicit finite computable set. The finite set has a logarithmic-in-amplitude cutoff plus at most one exceptional position per period phase. For a purely periodic word there are no late exceptions. This is a family result over **all initial x>=4**, not just the observed orbit or one parity cylinder. It is not an all-time decision of G16: a new lower driver is created at every authentic birth.

The necessary Mersenne condition for a specified finite top-pair itinerary is due to [Agent 8](../agent8-g16-stream/README.md#arithmetic-obstructions). The advance here is the exact converse and a finite bound on all admissible itinerary lengths despite an unbounded, ultimately periodic input and unbounded prepared x.

## 1. Grouped input and exact first-even congruence

Use CarryStream's natural c convention. Combine additions before a carry into a>=0, and let u=a+c+4>=4 be the mass of the grouped input. For the first (ordinary) digit x the parity test is x+u modulo 2, since r=x+a+c-2=x+u-6. If odd then

    x'=(x+u+3)/2,
    y'=y+(x+u-3)/2.

If even, the ordinary digit becomes (x+u-2)/2 and the carry reaches the top. Starting from y=x-3, validity holds for x>=4 and every odd update preserves positivity. Define

    F_k = sum_(i=1..k) u_i,
    W_k = sum_(i=1..k) 2^(i-1) u_i,
    D = 2^k, M = 2D-1.

All first k inputs are odd iff x + W_k + 3(D-1) ≡ 0 mod D. Indeed the affine odd update gives this numerator divided by D, and its divisibility by D implies every earlier divisibility by truncation modulo 2^i. The first even input is precisely at k iff

    x ≡ -W_k - 3(D-1) + D/2  (mod D).

Equivalently replace the last odd constant u_k+3 by the even constant u_k-2; their difference 5 at weight D/2 changes exactly the required parity. Every residue class has arbitrarily large valid x, so this specifies the exact set of x with that itinerary.

A separate consequence for a purely periodic word of N groups, H=2^N-1 and W=W_N: the first even index equals

    1 + v2(H(x-3)-W)

unless the integer inside v2 is zero, in which case no carry ever reaches the top. Proof: the infinite 2-adic weighted sum of u is -W/H; the first k odd condition is exactly H(x-3)-W ≡ 0 mod 2^k. H is odd. This strengthens the previous complete-period divisibility bound to the exact carry position.

## 2. Exact Mersenne equivalence, not just obstruction

At the final even input the next top parameter Q=P+2 satisfies

    D Q = (2D-1)x + D(F_k-4) - W_k - 3(D/2-1).

To see this, conservation over the first k-1 odd steps gives y_{k-1}=y+x+F_{k-1}-x_{k-1}. The top gate is y_{k-1}+(x_{k-1}+u_k-2)/2. Substitute y=x-3 and the odd affine solution for x_{k-1}. Reducing modulo M, with inverse of D equal to 2, gives

    Q ≡ F_k + 1 - 2W_k - D (mod M).                 (1)

As x increases by D within the exact first-even residue class, Q increases by M. Since the order of 2 modulo M is precisely k+1, a power-of-two Q is possible for some valid x iff the least nonnegative residue in (1) belongs to {1,2,4,...,2^k}. In that case there are infinitely many such x: take exponent j plus arbitrarily large multiples of k+1, and solve the affine progression for x. This is an exact equivalence. No final gate valuation is assumed.

## 3. Uniform bound for an ultimately periodic grouped word

Let the fixed input word be U followed by W repeated forever. Use p=length(U), N=length(W)>0, H=2^N-1; let B>=4 bound every mass u_i. Write F_U,W_U for the ordinary and weighted sums of U, S,W_W for those of one period, and F_r,W_r for those of its first r entries (0<=r<N). Every k>=max(1,p) has a unique decomposition

    k=p+qN+r, b=p+qN, q>=0, 0<=r<N,
    F_k=F_U+qS+F_r,
    H W_k = H W_U - 2^p W_W + 2^b (W_W+H W_r).

Assume the Mersenne condition holds at k. There exist integers 0<=j<=k and l such that

    F_k + 1 - 2W_k - 2^k = 2^j + l(2^(k+1)-1).

Since W_k>=F_k and W_k<=B(2^k-1), the left side is negative, and comparison with 2^j<=2^k gives

    -(B+1) <= l <= -1.

Multiplying by H and rearranging gives

    L = H 2^j + 2^b A,                               (2)
    L = H(F_k+1-2W_U+l) + 2^(p+1) W_W,
    A = 2(W_W+H W_r) + H 2^r + l H 2^(r+1).

The key is **A is never zero** for any phase r and any integer l. If A=0, reducing mod H forces H | W_W (H odd). Put z=W_W/H. Because W_W≡W_r mod 2^r and H≡-1 mod 2^r, z+W_r is divisible by 2^r. But then A/H is 2^r times an odd integer, not zero. This includes r=0 and N=1.

The explicit upper bound

    |L| <= H B (k + 2^(p+2) + 2)

follows from F_k<=kB, W_U<=B(2^p-1), W_W<=HB and |l|<=B+1.

Choose any integer K>=max(1,p,N-1) such that

    2^(K-N+1) > 2^(2N) B (K + 2^(p+2) + 2).        (3)

Such K exists and the inequality holds for every k>=K, because the ratio of its left to right side strictly increases with k. Since b>=k-N+1 and (H+1)H<2^(2N), (3) implies

    (H+1)|L| < 2^b.

Suppose L≠0 in (2). Reducing (2) modulo 2^b forces j<b (otherwise L would be a nonzero multiple of 2^b with magnitude less than 2^b). Since H is odd, v2(|L|)=j, hence 2^j<=|L|. Consequently

    |L-H 2^j| <= (H+1)|L| < 2^b.

By (2) this forces A=0, contradiction. Therefore **every admissible k>=K must have L=0**. The cutoff is linear in period and transient lengths up to logarithmic terms, and logarithmic in mass bound B; it is not proportional to B.

## 4. Exact late exceptions and their finite number

If L=0, reduction mod H forces H | W_W. When this divisibility fails there are no exceptions. Otherwise set z=W_W/H, and for each phase define the positive integer

    y_r=(z+W_r)/2^r.

The divisibility above proves this is an integer. Equation (2) now reads 0=H 2^j+2^(b+r)H(2y_r+1+2l). Since 0<=j<=k=b+r, it requires j=k and 2y_r+1+2l=-1, that is l=-y_r-1. Substitution into L=0 yields exactly

    q S = 2W_U - 2^(p+1) z + y_r - F_U - F_r.       (4)

Since S>0, for each r there is at most one nonnegative integer q satisfying (4). Conversely, such a q with k>=1 gives L=0, l=-y_r-1, A=-H2^r and hence the exact Mersenne equality with j=k. No appeal to asymptotics is needed for this converse. The original l bound follows from y_r being a convex weighted average of masses in [4,B], though it is unnecessary for the converse.

When p=0, the right hand side of (4) is -2z+y_r-F_r<=-z<0, since y_r <= z+F_r. Thus there are **no late exceptions for a purely periodic word**.

The complete algorithm: test (1) for k=1,...,K-1; if H|W_W, also test the at most N exact candidates (4) (the converse already certifies them). If the resulting finite set is empty, no prepared newborn pair with x>=4 ever hits under this fixed input word; pairs with no first even input also cannot hit. If nonempty, each k describes infinitely many explicit hitting prepared pairs. This is stronger than deciding one given x or running a finite prefix.

## 5. Reproducible check, limitations and next use

[periodic-pair.js](periodic-pair.js) implements (1), (3), (4) and reconstructs exact first-even residue classes. It checks 1,000 deterministic generated ultimately periodic words, 44,944 first-even itineraries and exact forward two-digit gate computations. A concrete late exception is U=[33,20,27,38], W=[16,7], K=17, k=51, j=51. Thus dropping the transient term or assuming all late indices impossible would be false. This is an arithmetic prepared-family example, not a G16 root counterexample.

The theorem is useful for classifying potential hits of each fixed lower driver, rather than attempting unbounded search over pair sizes or first-carry delays. The root problem still requires the actual relation of the lower driver and the freshly born top digit: lower words vary as the stack grows. The present theorem does not establish such a relation, permanent silence, raw-table transport, a new Cover, or the value of BB(6).

## 6. Linear bit-stream implementation and authentic driver families

Directly constructing every W_k costs quadratic bit work when the period is large. [periodic-pair-fast.js](periodic-pair-fast.js) avoids that. Write W_k=2^k h_k+l_k, 0<=l_k<2^k. Appending input u produces h_{k+1}=floor((h_k+u)/2) and appends the bit (h_k+u) mod2 at position k in l_k. No previous bit changes. Since 2^(k+1)≡1 mod M, the test is

    Q ≡ F_k+1-h_k-2l_k-2^k (mod M).

Let S=F_k-h_k. Since each u>=4 and h_k<=F_k/2, S>=2k. Choose a fixed bit cutoff h with 2^h>K B+1, so S<2^h for k<K. For k>=h, the Mersenne test reduces exactly to

    2^k+S-2l_k = 2^j,   0<=j<=k.

Indeed the unreduced residue F+1-h_k-2l_k-2^k is negative and >-3*2^k; adding two Mersenne moduli would produce a value >2^k, so any power residue must come from adding just one modulus. The low h bits of 2l_k are fixed. If j>=h, they must equal S; the high part (excluding the current top bit) must have a low-to-high pattern 0*1*, with exactly k-j ones and a zero top bit. If j<h, the high part is either 2^(k-h) (top bit one, all lower high bits zero) or 2^(k-h)-1 (top bit zero, all lower high bits one); the candidate small power is respectively S-low or 2^h+S-low. Track only the count of ones and count of 1-to-0 transitions in the high part, and the current bit. Every k now needs constant bounded-size arithmetic, rather than a growing weighted integer. The prefix test is linear in the number of groups, with arithmetic size O(log(KB)). For exceptions build the complete W_U,W_W once by concatenating the frozen low bits in reverse and the final high quotient. After one large division by S_period, each phase uses only a small correction. The fast implementation's conservative cutoff avoids materializing 2^p and 2^N merely to compare (3): it suffices to take K>=3N+p+1+bitlen(B)+bitlen(K+1).

It agreed on the complete candidate lists for 3,000 generated words (245,174 total conservative cutoff positions), including the k=51 late exception. [periodic-pair-root.js](periodic-pair-root.js) reconstructs the exact prepared pair driver after the geometric birth digits have been absorbed into the lower transducer, and then classifies *every possible prepared pair* for that fixed lower driver. [Receipt](periodic-pair-root-35.json): 34 drivers, 3,648,459 total cutoff positions; largest period 360,479 active groups, largest cutoff 1,447,642. At births **19, 26, 34 the complete candidate set is empty**: for each of these three particular infinite drivers, no initial pair (x,x-3), x>=4, can ever have a power-of-two gate at its next carry, regardless of its magnitude or delay. On 14 of 34 drivers the authentic first-even index is not in the complete candidate set; 20 remain possible at their actual index as expected from earlier single-pair experiments. The other prepared hits are possibilities, not actual hits. Run `node periodic-pair-root.js 35 5000000` from this directory to regenerate the receipt.

This is a stronger universal-in-x conclusion at the three listed birth phases than a local residue exclusion along the observed trajectory. It does not close G16 globally: after the next safe split the lower driver is changed. A future invariant must account for that change, not infer global closure from the three empty candidate sets.

## 7. Sharper dyadic factor and short certificates

The periodic coefficient A in (2) has exact 2-adic valuation r, not merely A≠0. In fact W_W≡W_r mod 2^r and H≡-1 mod 2^r, so

    t_r=(W_W+H W_r)/2^r

is always integral. Hence A=2^r C_r with C_r=2t_r+H(1+2l) odd. Equation (2) is therefore exactly

    L=H 2^j+2^k C_r, C_r odd.

The separation proof works with exponent k rather than b, so the sufficient cutoff can be tightened to 2^K>2^(2N) B(K+2^(p+2)+2). For L≠0, a general dyadic separation lemma suffices: if |L|(H+1)<2^k and L=H2^j+2^k C, then j<k, 2^j divides L, and |2^k C|<=|L|+H 2^j<2^k, forcing C=0. This does not even require H odd. Here C_r is odd, contradiction. The older conservative cutoff (3) remains valid and is used in the existing saved root receipt.

Two independent short certificates avoid scanning a potentially huge number of groups:

1. In the bit-stream algorithm of section 6, after the first 1-to-0 transition entirely in the high bit segment, all future prefixes through the declared K are impossible: the high segment contains both bits, is not 0*1*, and can never satisfy any of the three required patterns. The current top bit must first be moved into the lower high segment, so test its current position before stopping. Only the prefix up to this witness needs inspection.
2. Let B bound the period masses, and suppose N>bitlen(B). If H divides W_W then W_W=(2^N-1)z with 4<=z<=B, and its N low bits are those of 2^N-z. Every bit at position >=bitlen(B) and <N is one. Thus a single zero bit at such a position, computed from the first few period masses by the weighted-bit recurrence, certifies H does not divide W_W. This rules out *all* late exceptions without constructing the full weighted sum or inspecting the entire period.

Together these yield finite certificates for the empty candidate set in which the numeric evidence can be only O(log(KB)) groups of the start and period, plus the certified periodic-driver description and mass bound. The method does not remove the requirement to establish the authentic periodic-driver description itself.

## 8. Important non-inductivity counterexamples

Do not try to close G16 merely by showing the current pair driver's candidate set is empty. This property is **not preserved under the new ordinary level after a safe birth**, even for a constant driver and even if the first birth is odd (no geometric runs).

For a constant mass u, the condition reduces to (k+1)u+1−2^k modulo 2^(k+1)−1. When 2^k>(k+1)u+1, its positive residue is 2^k+(k+1)u, strictly greater than 2^k and below the modulus, so it cannot be a power residue. This inequality persists for larger k. Exact finite checks give empty candidate sets for u=5,8,23,26,50,65,71,113,128,131,170,173,176 (within 4<=u<200). Nevertheless:

- Constant u=128, pair (10,7): first gate Q=75 (safe, odd) at group 1, then a hit Q=256 at group 4. The source states after groups 1,2,3 are [68,40,37], [97,71,105], [114,182,105]. This driver even has a compatible periodic flux total 128=8*16.
- Constant u=65, pair (66,63): Q=192 at group 2 (oddpart 3, safe), then Q=8 at group 3. The second hit follows a six-geometric-run expansion.
- Constant u=8, pair (5,2): Q=14,13,219,267 at groups 2,5,34,57, then Q=256 at group 62. The base mass 8 alone is not an all-prepared-pair global invariant.

The first two are independently represented by literal source arithmetic in [PairClosureCounterexamples.lean](PairClosureCounterexamples.lean). None claims a G16 authentic root counterexample. These demonstrate that a successful inductive theorem must exploit genuine reachability constraints relating the born pair, its lower prefix and future driver, not merely a local all-x exclusion or conserved flux.
