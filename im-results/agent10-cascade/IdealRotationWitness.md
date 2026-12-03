# Monotone-lift rationality criterion for periodic valuation forcing

**Subsequent advance (3 December 2026):** [RationalIdealRotation.md](RationalIdealRotation.md) proves on paper that every nonzero periodic valuation word has rational ideal rotation. The irrational case left open in this earlier checkpoint is now excluded by a positive translated exponential floor-series lemma using the p-adic Subspace Theorem. The constructive criterion, finite witnesses and robust transfer below remain useful; the witness search now terminates in principle for any fixed word. No root decision follows.

**New paper theorem (3 December 2026).** For any fixed nonzero periodic valuation word W of the exact #746 reset recurrence, the ideal phase return has a well-defined monotone degree-one lift and rotation number rho. The following are equivalent: rho is rational; there exists a single strict periodic ideal phase orbit; every ideal closed-relation path is eventually attracted to a finite union of strict cycles; and every sufficiently high genuine W-block is eventually forced to follow a periodic full-token word, provided it lasts long enough (the latter implication refers to a finite ideal trapping certificate, not a vacuous assertion about nonexistence of long genuine blocks). In particular, **one exact strict ideal cycle suffices** for a global robust trapping proof; a complete component-graph census is unnecessary. The rationality-to-trapping and single-witness implications are the new useful directions; the equivalence with a finite strict ideal trapping certificate is proved below.

For every hypothetical infinite genuine orbit with eventual valuation word W, whether or not rho is rational, the asymptotic mean level increase per primitive word is exactly sum floor(log2((3/2)^a))+rho. Thus a surviving two-positive word (arbitrary zero runs) would necessarily have irrational ideal rotation number, by [TwoPositiveAbsoluteGamma.md](TwoPositiveAbsoluteGamma.md). We give explicit, unbounded same-side seam families for **every** pair of zero-run lengths, and an exact symbolic witness finder with linearly many affine pieces. This removes additional infinite classes beyond the 4096 bounded-positive census, but does not prove rationality for all two-seam maps. No blank-root decision, new fatal-index cutoff, Lean certification or unconditional Cover.

## 1. Exact lifts and boundary conventions

The exact centered normalized source recurrence is as in [GroupedSeamTrapping.md](GroupedSeamTrapping.md): z in (1/2,1), and for valuation a and level increment delta,

    z'=3^a(z+1)/2^(a+1+delta)+e,

with e tending uniformly to zero on bounded-valuation blocks at levels tending to infinity. Put x=2z-1, d_a=floor(log2((3/2)^a)), c_a=3^a/2^(a+1+d_a), tau_a=2/c_a-3. For a=0, d=0,c=1/2,tau=1. For a>0, 1/2<c<1 and tau<1; tau=0 is impossible. In the closed limiting relation the only increments are d or d+1, the latter at x=1 for a=0, and a uniform positive token uses d+1. To see the increment bound, delta<=d-1 gives z'>=3c>1 (including c=1/2), and delta>=d+2 gives z'<=c/2<1/2.

Define the right-continuous lift l_a on the real line by l_a(y+j)=l_a(y)+j for j in Z and 0<=y<1, with

    l_a(y)=1+c_a(y-tau_a)           if y<tau_a,
    l_a(y)=1+(c_a/2)(y-tau_a)       if y>=tau_a.

The integer part advances by the high bit delta-d_a (for the ordinary ideal map), and the fractional part is the new x. The two formulas coincide at an interior seam. For an interior seam c<2/3 and the integer-boundary jump is 1-c(1+tau)/2>0; a uniform branch has positive jump 1-slope, and the zero token has jump 1/2. Thus l_a is strictly increasing and commutes with integer translation. All affine slopes are positive and <1.

For W=(a_0,...,a_(L-1)), let F=l_(a_(L-1)) o ... o l_(a_0). It is strictly increasing and F(y+1)=F(y)+1. Every path of the phase-labeled **closed relation** admits a real lift: start at Y_0=x_0, put J_i=sum_(j<i)(delta_j-d_(a_j)), and Y_i=x_i+J_i. Each Y_(i+1) lies between the left and right limits of l_(a_i) at Y_i. At an interior seam the two choices give the same lift value (x'=1 with low bit, x'=0 with high bit). At an integer boundary x=1 uses the left limit, x=0 the right limit; the zero-token exceptional endpoint choice also gives the left-limit lift value. This accounts for boundary paths without identifying the two original source endpoints.

As established in [EventuallyConstantValuation.md](EventuallyConstantValuation.md), no closed-relation cycle traversing a positive valuation can meet any phase singularity. For clarity, composition yields (2^B-3^A)z=M with integer M and A>0 at every cycle phase; every reduced denominator is odd and coprime to 3. Thus z=1/2 is impossible. A z=1 after a positive token contradicts the preceding denominator coprime to 3 by the exact equation modulo 3; if preceded by zeros, trace backwards through z=1 until a positive token. An interior seam sends a coordinate to an endpoint. There are finitely many singularities in a phase period, and a second visit to the same phase-labeled singularity would be a forbidden cycle. Consequently every infinite closed-relation path eventually follows ordinary ideal branches.

## 2. Rotation number, rationality and robust trapping

For n>=1 set a_n=inf_y(F^n(y)-y), b_n=sup_y(F^n(y)-y). These are finite by translation invariance and monotonicity. For x<=y<=x+1, F^n(x)<=F^n(y)<=F^n(x)+1, so b_n-a_n<=1. Also a_(n+m)>=a_n+a_m and b_(n+m)<=b_n+b_m. The superadditive/subadditive lemma (or division into fixed-size blocks) gives a common limit rho=lim a_n/n=lim b_n/n, and

    a_n <= n rho <= b_n,    |F^n(y)-y-n rho|<=1.        (1)

If F^q(y_*)=y_*+p for integer p and q>=1, (1) gives rho=p/q. Conversely suppose rho=p/q, and let G=F^q-p. This lift has zero rotation number and commutes with integer translations. Its iterates of any y are monotone, because the sign of G(y)-y is preserved by monotonicity. They stay between y-1 and y+1: if G^n(y)>=y+1, then G^(nk)(y)>=y+k by induction, contradicting zero rotation; the negative case is identical. Therefore G^n(y) converges. For each of the qL intermediate individual-token phases, apply the corresponding prefix lift to G^n(y); the resulting bounded monotone sequence also converges. Fractional coordinates converge in the closed interval [0,1] (at an integer approached from below use endpoint 1). The limit at the last phase agrees with that at the first because G^n(y) is monotone and the integer translation p does not change fractional coordinates. After selecting the finitely many branch choices on a subsequence, the phase limits form a closed-relation cycle.

The boundary-cycle arithmetic of section 1 makes this cycle strict at all individual-token phases. In particular the limiting fixed point is an ordinary one, and its group-return period divides q. Since there are finitely many branch words of qL tokens and each has a strictly contracting affine composition, there are only finitely many such strict cycles. Every ordinary ideal trajectory approaches one of them by the same monotone argument. Every infinite closed-relation path eventually follows ordinary branches by section 1, so the same conclusion applies to it.

Choose small disjoint neighborhoods of the finite strict cycle points, within their correct branch interiors and separated from every wrong branch output. Each correct normalized affine branch is a strict contraction. For sufficiently small independent additive errors, the neighborhoods trap genuine paths and force the correct periodic tokens. A compactness argument gives a uniform finite entrance time into this union for all closed-relation paths: otherwise there would be arbitrarily long paths outside the open union and hence an infinite such path by diagonal subsequences. For arbitrarily high genuine paths, bounded increments and vanishing errors give the same finite entrance bound (enlarge the time by one if necessary). This is the robust transfer used in GroupedSeamTrapping.md. Conversely any such nonempty finite ideal cycle trap gives a strict cycle and hence rational rho. In particular the deterministic interval-graph certificates of earlier work imply rationality; they are not required to establish it.

For a word whose strict full-token periods are all excluded by integer arithmetic, this gives a genuine all-time exclusion of the eventual W itinerary whenever a single strict ideal cycle is found. The sharp finite-block length argument in GroupedSeamTrapping.md section 4 also applies with exactly these finite strict trap cycles, so the maximum prepared W-block length is L*k/(sum a+L)+O_W(log(k+2)), with upper additive error O_W(1), under the same full-token exclusion premise.

## 3. Exact asymptotic mean even in the irrational case

The lift argument also controls *all* closed-relation blocks, not just ordinary trajectories. For any phase-aligned path of qL tokens with lift Y_i, bracket it by the ordinary lift paths starting from x_0-1 and x_0+1. Strict monotonicity ensures strict bracketing at each step even if the intervening path uses a one-sided limit at an integer. Translation invariance yields

    F^q(x_0)-1 <= Y_(qL) <= F^q(x_0)+1.

Since Y_(qL)=x_(qL)+sum high bits and |x_(qL)-x_0|<=1, (1) implies

    |sum_(i<qL)(delta_i-d_(a_i)) - q rho| <= 3.           (2)

Fix q. All sufficiently high genuine blocks with valuation word W^q satisfy (2) as well. If not, take a sequence of counterexample blocks with initial level tending to infinity; by the source increment cap there are finitely many increment words, so pass to a constant one and then to a convergent subsequence of all normalized coordinates. The limiting block is a closed-relation block, with the same integer sum and the same violated strict inequality, contradiction. No uniformity in q of the threshold level is claimed.

An infinite genuine eventual-W orbit has levels tending to infinity. Partition its sufficiently late suffix into q-word blocks; (2) gives mean level advance per W within 3/q of D_0+rho, where D_0=sum d_a. The finite prefix and last incomplete block have zero contribution to the limiting mean. Letting q tend to infinity proves the exact asymptotic mean. This does not assume that irrational forcing is attainable by genuine integers. For two-positive W, the existing all-full-period exclusion and section 2 imply rho must be irrational if such a genuine eventual valuation word exists.

## 4. Linear-piece exact cycle witness search

Group each positive valuation a with its preceding m zeros. Write R=3^a, E=a+m+1+d_a, c=R/2^E and tau=2/c-(2^(m+2)-1). In x-coordinates the grouped ordinary map has the same two branches as above with seam tau (uniform if tau<0). The grouped lift agrees with the composition of the ordinary zero lifts and the final positive lift. Each group lift has at most two break classes modulo 1: the integer and its interior seam. A composition of strictly increasing degree-one lifts on an open fundamental interval has image width <=1. Each break class of the next map thus has at most one preimage in the existing open affine pieces (if a jump crosses the break there is no new cut). Retaining all earlier cuts, even where affine formulas agree, proves that after n groups there are at most 1+2n affine pieces.

For each candidate return period b, compose the exact lift through b copies of the group list on (0,1), splitting the open affine intervals at the preimages just described. On a piece (l,h) with F^b(x)=A*x+B, 0<A<1, a strict periodic witness exists on that piece precisely when an integer p lies strictly between (A-1)*h+B and (A-1)*l+B. There is at most one such integer per piece, and the witness is x=(B-p)/(1-A). Earlier cuts correspond to phase singularities and cannot contain a strict periodic orbit. Thus this algorithm exhausts every possible strict cycle of that return period with **linearly many pieces**, without enumerating exponentially many branch words or requiring a global component graph. Searching b=1,2,... semidecides rational rotation; no termination is asserted if rho is irrational.

The accompanying [ideal_rotation_witness.mjs](ideal_rotation_witness.mjs) uses exact BigInt dyadic coefficients, rational cuts represented by numerator/denominator pairs (no costly full gcd reduction), and a separate verifier which composes the returned high-bit word in the fractional maps, solves its affine fixed point and checks every strict branch inequality and closure. A finite search cap with no witness is not an exclusion. Run e.g. `node ideal_rotation_witness.mjs 8 5548:0 15376:0`. The no-argument examples use floating-point logs only to *choose* candidate a,m parameters; exact BigInt inequalities and exact verification determine acceptance. The five recorded [examples](ideal_rotation_witness.json) all have valuations >4096. In particular (5548,15376) with no zeros has both seams near the lower endpoint, the first return's middle image crosses the second breakpoint, and has a strict ideal cycle of return period 5, shift 7, bit word 0110110111. The source eventual two-positive word is excluded by the existing integer periodic obstruction. The other four examples have return period 3, including groups with up to four zeros; the largest positive valuation is 22687. These are demonstrations of the new method, not a new bounded census.

## 5. Explicit unbounded same-side families for every zero-run pair

Here is a non-computational application excluding infinite families beyond the 4096 cap. Use seam coordinates x in (0,1) and write a,b for the two seam locations, not valuations. In the lower/lower case the group maps are

    f_1(x)=1+L_1(x-a) if x<a, H_1(x-a) if x>a,
    f_2(x)=1+L_2(x-b) if x<b, H_2(x-b) if x>b,

with H_1=r,H_2=s,L_i=2H_i. In the upper/upper case reflect x to 1-x and use the same formulas with a,b the reflected seam distances, H_1=r,H_2=s,L_i=H_i/2. Assume b<r(1-a), a<s(1-b), precisely the strict same-side conditions. Let t=a+b/r, A=s(1-b), P=L_1 s, Q=r L_2, D=rs, J=1-L_2 b, C=D(1-t). The two-group return is exactly

    F(x)=A+P(x-a)        on (0,a),
         1+Q(x-t)        on (a,t),
         D(x-t)          on (t,1).

The first formula follows because the first group's top image lies above b, the other formulas by splitting its bottom image at b. In the parameter boxes below this is also immediate from A-Pa>a and J>t. The sufficient conditions

    A-Pa>a,    A<t,    J>t,    C<a                       (3)

send the three successive open intervals cyclically into each other with strict endpoint separation. The third iterate is an affine contraction on the closure of the first interval, maps it strictly into itself, and has a fixed point there. This is a strict period-three return cycle, hence sufficient by section 2.

**Lower/lower box.** For arbitrary zero-run lengths m,n>=0 let R_m=1/(2^(m+2)-1), S_n=1/(2^(n+2)-1). Suppose

    S_n/3 <= a <= S_n/2,   R_m/3 <= b <= R_m/2.

The slopes are r=1/(2^(m+2)-1+a), s=1/(2^(n+2)-1+b). Put R=R_m,S=S_n. Since R,S<=1/3 and a,b<=1/6, r in [18R/19,R] and s in [18S/19,S]. This gives both strict same-side inequalities. Moreover

    1/3+a <= t <= 25/36,
    (15/19)S <= A <= S <= 1/3,
    Pa <= R*S^2 <= S/9,
    J >= 8/9,
    C <= 2S/9.

These imply (3): A-Pa >= (15/19-1/9)S>S/2>=a, A<t, J>t and C<a.

**Upper/upper reflected box.** Put R=2^(-m-1), S=2^(-n-1). Suppose

    S/2 <= a <= 7S/12,   R/2 <= b <= 7R/12.

Now r=2/(2^(m+2)-a), s=2/(2^(n+2)-b), so R<=r<=96R/89 and S<=s<=96S/89 (R,S<=1/2, a,b<=7/24). Both strict same-side inequalities follow from 1-a,1-b>=17/24>7/12. Also

    S/2+89/192 <= t <= 7/8,
    17S/24 <= A <= (96/89)S,
    Pa <= (1/2)*(96/89)^2 * (7/12) * R*S^2
       <= (7/96)*(96/89)^2*S,
    J >= 1-7/89,
    C <= (96/89)^2*(1/2)*(1-89/192)*S.

Here 17/24-(7/96)*(96/89)^2>7/12, (96/89-1/2)/2<89/192, 1-7/89>7/8, and (96/89)^2*(1/2)*(1-89/192)<1/2. These give (3).

For every fixed m, the original interior seam tau equals 2^(m+2-theta)-2^(m+2)+1, where theta is the fractional part of a_pos log2(3), with a_pos the positive integer valuation. Irrationality of log2(3) implies these fractional parts are dense, and each open subinterval is visited infinitely often. Therefore for **every fixed pair m,n**, both boxes contain infinitely many choices of arbitrarily large positive valuations, with distinct groups and hence primitive two-positive word. These are genuine same-side pairs not covered by the separated-seam or uniform-group analytic tests. Section 2 and TwoPositiveAbsoluteGamma.md exclude the entire eventual valuation class for each such word. The remaining same-side parameter regions outside these boxes may still have rational rotation, as the period-five example illustrates; no universal rationality theorem for the three-piece return map is assumed.

## Status and next useful mathematical edge

This paper proof and exact witness algorithm improve the all-time periodic-itinerary analysis and give an intrinsic obstruction (irrational rotation) rather than a bounded enumeration. The actual #746 blank root has not been proved eventually periodic in valuations, nor is the whole irrational-rotation regime excluded. The source-accepted finite fatal-index cutoff remains 1,554,323. The weighted maximality objective still requires the late-fatal reachability obstruction of [ChampionScoreWindow.md](ChampionScoreWindow.md). Local shell and Python execution returned ClientError before running; the exact JavaScript examples were executed in the connector runtime. No Lean theorem is claimed. The next mathematical target is the irrational-rotation obstruction (or a root-specific late-tail invariant), not another large bounded same-side census.
