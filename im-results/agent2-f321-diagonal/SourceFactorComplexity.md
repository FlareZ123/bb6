# F321 source H/F epochs: common-factor obstruction without a finite denominator check

Agent 2, 2026-11-30. This strengthens the source aperiodicity theorem
[`2026-11-29-f321-no-eventual-periodic-itinerary-agent2.md`](../../results/2026-11-29-f321-no-eventual-periodic-itinerary-agent2.md)
using the common-word difference mechanism of [VirtualFactorComplexity.md](VirtualFactorComplexity.md).
Unlike the virtual inverse version, the proof below is entirely arithmetic and does not rely on a finite denominator search.

## Statement

In source coordinates X=a+d+5, V=d+3, a legal High/Far segment satisfies

    H: X'=X+1, V'=2V,
    F: X'=X+6, V'=4V-3X+6,
    3<=V<=X-2, V != 0 mod 3.

Suppose identical H/F words of length n begin at positions i<j in one H/F-only epoch. Let L=X_j-X_i=2^v q>0 with q odd, m=ceil(log2 q), and T=X_(j+n). Let F_r be Fibonacci numbers (F_0=0,F_1=1). Then

    n <= ceil(log2(T+1)) + ceil(log2 L)
         + 24 F_(m+1) + log2(2T).

In particular, any infinite authentic source H/F-only tail has factor complexity
P(n) >= c n^(log_phi 2) for some absolute c>0 and all sufficiently large n.
This rules out eventually automatic, Sturmian and all O(n)-factor-complexity itineraries of such tails.

The statement is local to H/F-only epochs. It does not assert that resets cease, that an infinite H/F-only tail exists, or that F321 is nonhalting.

## 1. Finite source repetition bound

Let a nonempty word w of letter length d, weighted length p and rank increment S occur c>=2 times consecutively. Put P=2^p and let Q be its binary code H=0,F=11 (chronological MSB-first). At cycle boundaries X_r=X_0+r S and

    V_(r+1)=P V_r-Q X_r+K,
    E_r=V_(r+2)-2 V_(r+1)+V_r,
    E_(r+1)=P E_r.

We claim E_0 != 0. For a primitive word with both letters, the arithmetic argument in the source aperiodicity theorem applies to just two consecutive copies if E_0=0: the first difference D is integral, (P-1)D=QS, and the denominator q of Q/(P-1) divides S. If p is even, the proof using the doubling orbit and its negative shows q|p, contradicting ord_q(2)=p and q>=p+1. If p is odd, the two copies give V_1=2 V_0 mod3 and V_2=V_0 mod3, so E_0=4 V_0 mod3 !=0. Pure High has E_0=(P-1)^2 V_0>0. Pure Far has E_0=-(P-1)^2(X_0-V_0)<0, since X-V is multiplied by P at each block.

For a nonprimitive w=u^r, take the shortest primitive root u with weighted multiplier P0 and rank increment S0. Set D_i=V_(i+1)-V_i at u-boundaries and E_i=D_(i+1)-D_i. Then E_i=P0^i E_0. The second difference at w-boundaries is

    (V_(2r)-V_r)-(V_r-V_0)
       = sum_(a=0)^(r-1) sum_(b=0)^(r-1) E_(a+b)
       = E_0 (1+P0+...+P0^(r-1))^2.

Thus it is also nonzero. No infinite extension or guard preservation is needed for this finite result.

As 0<V_r<X_r<=T_end, the last second difference has absolute value <=2T_end, where T_end is the rank at the end of the repeated segment. Consequently

    2^[p(c-2)] <= 2 T_end.

This is a finite repeated-block bound for the actual source, including arbitrary starting ranks and nonprimitive words.

## 2. Backward difference dynamics

Two occurrences of the same word preserve the same rank gap L at corresponding boundaries. Read the common word in reverse, starting at its two endpoints. Write delta_t=V_(j+n-t)-V_(i+n-t). The source equations give

    H: 2 delta_(t+1)=delta_t,
    F: 4 delta_(t+1)=delta_t+3L.

These are precisely the virtual homogeneous difference maps, without the virtual inhomogeneous drift. Their interval [0,L] is invariant, and the excess outside it contracts by at least 1/2 per letter. Initially the excess is at most T. After a=ceil(log2(T+1)) letters every remaining difference is an integer in [0,L].

For any suffix of the reversed word of weighted length p', the relation
2^p' delta_end=delta_start+Q' L forces 2^v|delta_start if p'>=v. Hence on the part ending at reverse position n-v the normalized z=delta/2^v is integral. It lies in [0,q] once the first a letters have been discarded. Its successor is determined uniquely by z because q is odd: High requires z even; Far requires z=q mod4.

## 3. Small grid capacity and repeated blocks

As in the virtual common-factor proof, after m more reversed letters, the normalized difference lies in a union of at most 4 F_(m+1) closed dyadic intervals of length 2^-m. These arise by truncating the 0/11 binary code of the shortest past weighted suffix of length >=m, whose length is m or m+1. An interval contains at most two points of the grid z/q. Thus there are at most B=8F_(m+1) possible normalized difference states in the core of the reversed word.

If the core has more than B transitions, some state repeats within its first B+1 states. Since the successor and letter are determined by z, the reversed word is periodic from that repetition until the end of the core. Reversing this repeated portion gives a consecutive repeated source word (the reverse of the difference-period word), so the finite source repetition bound applies, with T_end<=T. If the period has d letters, the number of core letters following the first repeated state is less than 3d+log2(2T); the same estimate holds when fewer than two full copies occur. The transient length plus d is <=B. Therefore the core length is <=3B+log2(2T).

Restore the trimmed a+m initial and v terminal letters. This proves the claimed bound because m+v=ceil(log2 L). The argument is also valid if the trimming exhausts the original word.

## 4. Consequences

For an infinite H/F-only source tail with starting rank X0, consider the first M=floor(c n^(1/alpha)) positions with alpha=log2(phi). Any repeated length-n factor there would have L<=6M and T<=X0+6(M+n). Since F_(m+1)<=phi q^alpha<=phi(6M)^alpha, choosing c small enough that 24 phi (6c)^alpha<1/2 contradicts the common-factor bound for sufficiently large n.

Thus P(n)>=M, giving the stated superlinear lower bound. Unlike a generic exponential growth observation, the common-word bound also detects exceptionally small odd parts of rank gaps: if L=2^v, the Fibonacci term is constant, and a repeated factor can extend only O(log T) letters.

The same argument applies to two occurrences in separate H/F epochs when their starting ranks differ by L, since the rank difference is constant within both words. In that case the numerical bound holds but the global factor-complexity conclusion requires an unbounded pure H/F tail or sufficiently many long epochs.

## 5. Formalization interface and limitations

The core difference relation is expressed in [VirtualDifference.lean](VirtualDifference.lean) over signed integers and therefore reusable for this source proof after reversing a common H/F word. The nonzero second-difference argument uses the existing source period obstruction, not the virtual finite-denominator check. The full common-factor theorem is a paper proof; the finite repetition and grid-counting portions still need Lean formalization. No complete source decision, raw-parent coverage or canonical roster decrement follows.
