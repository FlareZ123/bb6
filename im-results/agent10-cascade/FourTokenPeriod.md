# No full four-token periodic successful #746 reset itinerary

**Result (3 Dec 2026).** Every infinite successful reset trajectory with an eventually periodic full token word of length four is impossible, with no bound on valuations, increments, or initial level. Together with [TwoTokenPeriod.md](TwoTokenPeriod.md), [ThreeTokenPeriodCompact.md](ThreeTokenPeriodCompact.md), and [GroupedPositiveGaps.md](GroupedPositiveGaps.md), this excludes every full period of length at most four. [FourTokenPeriod.lean](FourTokenPeriod.lean) kernel-checks the new pair divisibility inequality, four-phase combinatorial lower bound, unbounded arithmetic cutoffs, aggregate cap checks, and final 50,625-token check under Lean 4.36.0-rc2, only standard axioms. The rational-cycle/source bridge and modular inverse gcd bound below are paper proofs. No authentic blank-root classification or Cover is claimed.

## 1. Common setup

Use the exact source/rational periodic rigidity in PeriodicRigidity.md and PeriodicBetaSearch.md. For a full period of four tokens (a_i,delta_i), write A=sum a_i, D=sum delta_i>0, P=2^(A+4), R=3^A, H=2^D-1, Q=P*2^D-R. Its reduced normalized-slope denominator q>1 divides Q and H^2, and the reduced beta denominator r>0 satisfies r | D*H. Also D<=A and

    3^A < 2^(A+D),    2^(A+4+D) < 3^(A+4).

The primitive valuation period divides four. Constant valuation was already ruled out by the grouped positive-gap theorem, so only primitive valuation lengths four and two need consideration.

## 2. New two-prime separation of beta phase numerators

For a primitive valuation word of length four and A>=9, R>=2P. The second coordinate y'=3^a(y+1)/2^(a+1) has a negative rational cycle y_i=-u_i/r, with all u_i>r. Put e_i=a_i, subscripts cyclic. Its inverse equations are

    3^e_i (u_i-r) = 2^(e_i+1) u_(i+1).

The cyclic formula and 2^(e_i+1)/3^e_i<=2 show u_i<=2*(1+2+4+8)*r=30r. In particular 3^e_(i-1) divides u_i and 2^(e_i+1) divides u_i-r. The four numerators are distinct, since equal y values force equal future valuation words under the deterministic beta update.

For any distinct phases i,j, put m=min(e_i,e_j) and n=min(e_(i-1),e_(j-1)). The difference of their numerators is divisible by both 2^(m+1) and 3^n. These moduli are coprime, so its nonzero magnitude is at least 2^(m+1)*3^n. On the other hand both deviations from r are positive and

    u_i-r <= 60r*(2/3)^e_i.

Thus their difference has magnitude at most 60r*(2/3)^m, giving

    3^(m+n) <= 30r.                                      (1)

This is stronger than using ternary divisibility alone: the entire binary factor cancels. The integer proof pair_bound in Lean is valid for any phase count, whenever the indicated upper bound and distinctness hold.

Every individual e_i also satisfies 3^e_i<=30r. Let T be the maximum of the individual exponents and the six pair exponents m+n. The exact combinatorial inequality 2A<=5T is proved by four_cycle_budget. A short written proof: sort the four exponents a>=b>=c>=d. If the two greatest are adjacent on the cycle, some pair of directed edges gives exponent b+c (regardless of the order of c,d). Then A=a+(b+c)+d<=T+T+T/2. If the greatest two are opposite, the edges give exponents b+d and 2c; hence A=a+(b+d)+c<=T+T+T/2. Ties cause no difficulty. Therefore

    3^(2A) <= (30r)^5.                                   (2)

This proof uses all four distinct beta phases; a repeated two-phase valuation word must instead use the next argument.

## 3. Effective gcd bound for primitive two-valuation words

Suppose the full valuation word is the two-entry word (u,v) repeated twice. Take u<v, s=u+v, d=v-u>0; A=2s. Let V=|2^(s+2)-3^s|. The reduced beta denominator r divides V, and its cancellation factor g=V/r is odd and coprime to 3. The two cyclic numerators show

    g | 3^u+2^(u+1),    g | 3^v+2^(v+1).

In particular g<=3*3^u. We prove the independent bound g^2<=25*2^d; the case g=1 is immediate. Work modulo g, where both 2 and 3 are invertible. Let x=3/2. Then x^u=x^v=-2 and x^d=1. Put c=gcd(u,d).

* If c>=2, (-2)^(d/c)=x^(u*d/c)=1, so g<=2^(d/c)+1<=2^(d/2)+1.
* If c=1, choose j with 0<=j<d and u*j=1 mod d. Then x=(-2)^j. If j<=d/2, g divides the nonzero integer 3-2*(-2)^j, of magnitude at most 3+2*2^(d/2). Otherwise use j'=d-j<d/2, so x^(-1)=(-2)^j' and g divides the nonzero integer 2-3*(-2)^j', of magnitude at most 2+3*2^(d/2). This also works for d=1 with j=0.

Thus g<=5*2^(d/2), as claimed. This bound is uniform in both valuations and uses no ineffective S-unit theorem. It is also valid for u=0 (though the one-positive primitive family is separately excluded).

For s>=6, 3^s>=2*2^(s+2), hence 3^s<=2rg. Cubing the squared gcd bound and using 2^3<=3^2 gives g^6<=25^3*3^(2d). Also g^4<=3^4*3^(4u), so g^10<=3^4*25^3*3^(2s). Combine with (3^s)^10<=(2rg)^10 and 2^10*3^4*25^3<=9^10 to obtain

    3^(8s) <= (9r)^10.                                   (3)

The arithmetic bridge repeat_two_lower is kernel-checked. The modular inverse argument producing the two gcd bounds is the separate written step.

## 4. Unbounded cutoffs

The common upper bound r<=D*H<A*2^D and the slope product give

    16*2^A*r < 81*A*3^A.

For primitive valuation length four, (2) implies

    32^A < (152*A)^5*27^A.

The reverse inequality holds at A=318 and propagates because 100(A+1)<=101A and 27*101^5<=32*100^5. Thus A<318, including A<9 automatically. For a repeated two-phase word, A=2s and (3) imply

    (4^10)^s < (92*s)^10*(3^12)^s.

The reverse holds at s=140 and propagates by the same argument. Thus s<140, including s<6. Lean theorems four_cutoff and repeat_cutoff check both reductions.

## 5. Exact finite conclusion

Set dmin(A)=floor(log2(3^A))+1-A. Both strict slope inequalities force D in {dmin(A),dmin(A)+1,dmin(A)+2}, since 3^4<2^7. The common slope cap gcd(Q,H^2) must exceed one. For primitive valuation length four, r divides gcd(|2^(A+4)-3^A|,D*H); for the repeat-two case it divides gcd(|2^(s+2)-3^s|,D*H). Thus replace r in (2) or (3) by these larger caps. The kernel-computed cap_four_checked (318*3 checks) and cap_repeat_checked (140*3 checks) leave only the common aggregate list

    (A,D) in {(4,3),(4,4),(6,4),(10,6),(10,8)}.

In particular A<=10. Each token satisfies delta<=a and the strict inequalities 3*3^a<2^(a+2+delta), 2^(a+delta)<2*3^a. There are exactly 15 admissible tokens with 0<=a<=10. The final checker visits all 15^4=50,625 ordered quadruples, excluding constant valuation (already impossible by the previous grouped-gap result), imposing the aggregate list, all four strict cyclic slope bands, q>1, q|H^2. The checker uses the exact affine composition of z↦3^a*(z+1)/2^(a+1+delta), no real arithmetic. No quadruple survives. small_checked is axiom-free; no_small_candidate transports the check to arbitrary tokens satisfying its hypotheses.

The resulting all-period-length-four exclusion is rigorous paper mathematics with substantial kernel-checked arithmetic. It does not impose a period bound on the actual root or rule out aperiodic trajectories. The previous all-time constant-valuation and finite run-length results remain separate. The two-prime separation and effective modular gcd argument are reusable in further period work.
