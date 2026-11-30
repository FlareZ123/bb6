# Bounded-valuation large precision losses cannot cluster (#746)

**Status:** new exact paper refinement of [DepthFreePrecision.md](DepthFreePrecision.md). The central signed elimination, small-residue vanishing, full ternary-power divisibility and valuation acceleration are kernel-checked in [HighLossTriple.lean](HighLossTriple.lean) locally in Lean 4.36.0-rc2. The real-ratio bounds and aggregate combinatorial conclusion below are paper mathematics. No blank-root decision or Cover.

## Finite theorem

Use the same genuine even entry J>=32, first odd child and r further odd level exits, with cumulative valuation V and last level L, as the accepted depth-free theorem. Write U=2L+5, v_0=2k_0+5 for the first odd child's seam; assume U<=2v_0. Fix any nonnegative integer T, set

    S=3^(T+1), M=2U+1,
    H=64 S^2 (ceil(sqrt(U))+T+2), H*=min(H,M).

Define e_0=0, e_(j+1)=3^(e_j+1)-2, and let B_T=2+min{j>=1 : e_j>T}. Thus B_0=3, B_1=...=B_6=4, B_7=...=B_6558=5. Let b be any upper bound for the number of additional exits with t_i>T (in particular b=floor(V/(T+1))); put

    z=max(0,floor(r/B_T)-b),
    C=3^(V+r) M^(r-z) (H*)^z.

If the final entry is directly fatal or admits a fatal adjacent even exit after any same-level block, then the stronger necessary inequality is

    2^J <= 4(J+2)^4 (U+1) C.                          (HL)

The same successful closing-even dichotomy holds with C in place of the old product: either 2^J<=4(J+2)^4 M C or 2^J<=4(J+2)^4 2^n C, where n is the closing same-level-plus-even depth.

For uniformly bounded outgoing valuations t_i<=T choose b=0. In the limit J->infinity, any such fatal history satisfies

    r >= (2 B_T/(2 B_T-1)-o(1)) J/log_2 J.

In particular zero-valuation odd streaks require (6/5-o(1)) J/log_2 J additional odd exits, rather than the previous (1-o(1)) bound. For an arbitrary bounded mean V/r<=mu, choose fixed T with rho=1/B_T-mu/(T+1)>0; then r >= (1/(1-rho/2)-o(1)) J/log_2 J. No uniform bounded mean is asserted for the authentic root.

## 1. Exact normalized precision loss

Use signed representation x_i=A_i C_i+b_i, A_i=2^a_i, B_i=|b_i|+v_i as in the source-accepted depth-free theorem. Where B_i(v_i+1)<A_i, the exact ordinary/primary/secondary construction applies. Write s_i=3^(t_i+1), a_i^*=2^(t_i+1), and for a represented transition define

    g_i=(A_i B_(i+1))/(s_i A_(i+1) B_i)>0.

The already-proved coarse bound is g_i<=M for all these transitions. In a primary restart b_i=v_i, the sharper restart inequality gives

    g_i <= (s_i+v_(i+1))/(s_i B_i) <= 1,

because B_i=2v_i, v_i>=5, and v_(i+1)<=v_i+2t_i+4<=s_i v_i. (The last elementary bound follows by induction on t_i.) Thus a primary restart is never a large normalized loss. A secondary cancellation instead forces A_i<=B_i s_i, which will be excluded by the global budget in section 3.

In an ordinary transition put q_i=(b_i-v_i)/2^w_i, a nonzero signed integer. The exact residue formula of DepthFreePrecision simplifies to

    b_(i+1) = (s_i/a_i^*)(v_i+q_i),
    A_i/A_(i+1)=2^(w_i+t_i+1).

Consequently

    g_i = 2^w_i (|v_i+q_i|+(a_i^*/s_i)v_(i+1))/B_i
         <= 1+2U/|q_i|,

where the inequality uses B_i>=|b_i-v_i|=2^w_i |q_i| and a_i^*<=s_i. Call g_i>H a large loss. Such a loss requires |q_i|<4U/H (as H>=2). Also B_i>=v_i>=U/2, |q_i|<U, and v_i,v_(i+1)<=U, so g_i<=6*2^w_i. In particular

    2^w_i > H/8.                                    (1)

This criterion needs neither a bound on the residue b_i itself nor a sign assumption; huge signed residues after primary restarts are allowed.

## 2. Three successive large losses force valuation acceleration

Suppose i,i+1,i+2 are all large losses, with t_i,t_(i+1)<=T. All are ordinary. Abbreviate a=2^(t_i+1), s=3^(t_i+1), a'=2^(t_(i+1)+1), s'=3^(t_(i+1)+1), c=s-a, c'=s'-a'. Write q=q_i, q'=q_(i+1), q''=q_(i+2), W'=2^w_(i+1), W''=2^w_(i+2), d=k_(i+1)-k_i and d'=k_(i+2)-k_(i+1). The source cap gives 1<=d<=t_i+2, 1<=d'<=t_(i+1)+2. Two residue recurrences give

    a W' q' = c v_i + s q - 2d a,
    a' W'' q'' = c'(v_i+2d) + s' q' - 2d' a'.

Eliminating v_i yields the exact identity

    c a' W'' q'' - c' a W' q' =
    R := c s' q' - c' s q + 2d s c' - 2d' a' c.

The left side is divisible by P=min(W',W''), a power of two exceeding H/8 by (1). On the right, |q|,|q'|<4U/H, a,a',s,s',c,c'<=S and d,d'<=T+2, so

    |R| <= S^2 (8U/H+4(T+2)) < H/8 < P.

The strict bound follows directly from H=64 S^2(ceil(sqrt(U))+T+2), since 8 S^2 U/H <= sqrt(U)/8 and H/8=8 S^2(ceil(sqrt(U))+T+2). Hence R=0. The first three summands of R are divisible by 3^(min(t_i,t_(i+1))+1); the remaining coefficient 2a'c is a 3-adic unit. Therefore

    3^(min(t_i,t_(i+1))+1) divides d'.

As d' is positive and <=t_(i+1)+2<3^(t_(i+1)+1), necessarily

    t_i<t_(i+1),   3^(t_i+1)<=t_(i+1)+2.              (2)

This is much stronger than monotonicity: the least possible successive valuations are 0,1,7,6559,... . Thus in any B_T consecutive represented transitions with all t_i<=T, at least one has g_i<=H. A run with all g_i>H would have B_T-2 successive comparisons (2), forcing t_(B_T-2)>=e_(B_T-2)>T.

The exact elimination, zero test, power cancellation and acceleration in this section are the four standard-axiom theorems in HighLossTriple.lean. This does not assume probabilistic independence of the depths or valuations.

## 3. Arbitrary-length budget, including all primary restarts

For a represented prefix of p<=r transitions, partition into floor(p/B_T) disjoint B_T-blocks, leaving a remainder. At most b blocks can contain a valuation >T; every remaining block has a g_i<=H, and all g_i<=M. Thus

    product_(i<p) g_i <= M^(p-z_p) (H*)^z_p,
    z_p=max(0,floor(p/B_T)-b).

This expression is nondecreasing in p: at each increment z_p either stays fixed or increases by one, and the multiplier is M or H*, both >=1. Since V_p<=V, the full product of actual losses s_i g_i along any represented prefix is at most C. More precisely it is <=3^(V_p+p) M^(p-z_p)(H*)^z_p, which permits charging one additional s_i if the next transition is a secondary cancellation.

Assume A_0>B_0 (U+1) C. Inductively choose the signed representation on every prefix using the exact ordinary or primary construction. The ratio identity A_0 B_p/(A_p B_0)=product_(i<p)(s_i g_i) gives B_p(v_p+1)<A_p, so the guarded step theorem is available. A secondary cancellation A_p<=B_p s_p would imply A_0<=B_0 C by the sharper prefix bound (the extra s_p is included in 3^(V+r)); this is impossible. Therefore the entire prefix is represented, and the final signed terminal obstruction excludes both fatal shapes. The first-odd inequalities A_0>=2^J/(J+2)^2 and B_0<=4(J+2)^2 now give (HL).

For a successful closing even exit, the identical reasoning with A_0>B_0 M C establishes B_r(2U+1)<A_r. The signed even-return lemma forces b_r=U and A_r<=2^n*2U; cancellation with the product ratio yields A_0<=2^n B_0 C. This proves the stated dichotomy.

## 4. Asymptotic consequences and scope

Under bounded mean V/r<=mu, it suffices to analyze subsequences r=O(J/log J), since otherwise the stated lower bound is automatic on the unbounded subsequences. Then L=J+O(log J+V+r)=J+o(J) by the source level cap and k_0<=J+log_2(J+2)+2. Thus U<=2v_0 eventually, log_2 M=log_2 J+O(1), log_2 H*=0.5 log_2 J+O_T(1). Also 3^(V+r) contributes O(r) to log_2 C. For fixed T with all valuations <=T, z=floor(r/B_T), giving

    J <= (1-1/(2B_T)) r log_2 J + O_T(r+log J).

With V/r<=mu instead choose T for which rho=1/B_T-mu/(T+1)>0. Such a T exists since B_T grows more slowly than T. Then z>=rho r-1 and the same argument replaces 1/(2B_T) by rho/2.

This result strengthens the original accepted depth-free obstruction in a regime where no large valuation budget is present. It still allows long stretches, does not prove bounded mean on the root, does not decide whether #746 halts, and does not decrease the canonical roster. The core large-loss acceleration is new; no assumption about the distribution of odd valuations or same-level depths enters it.
