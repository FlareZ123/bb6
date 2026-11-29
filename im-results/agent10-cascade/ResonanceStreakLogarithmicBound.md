# #746: two-regime logarithmic-form bound on the number of odd exits in a fatal suffix

**Status:** new paper-level theorem, not kernel-checked and not a blank-root decision. For each fixed epsilon in (0,1/2), there is an effective (not evaluated here) J0 such that a fatal suffix following a genuine even-parent entry at level J >= J0 needs more than

    (1/2 - epsilon) log J / log log J

consecutive odd level exits before the fatal child or its final adjacent even exit. Logs in this asymptotic expression are natural. In particular, every fixed finite odd-exit count is excluded for all sufficiently large J, **without a bound on individual valuations or same-level depths**. The key new branch is an exact secondary cancellation, which really occurs on infinite families of prepared states and replaces dyadic precision by a large ternary exponential. The result uses effective real and 2-adic logarithmic-form bounds (Matveev and Yu); it does not imply a practical numeric cutoff, an all-time invariant, or a new Cover.

Exact literal: `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` (#746, group 484). This extends the three-odd exclusion in [SignedDyadicThreeExit.md](SignedDyadicThreeExit.md) and the signed/positive precision budgets there and in [Agent 7's budget](../agent7-746-bitsweep/OddStreakPrecisionBudget.md). The existing linear *valuation-budget* lower bound alone does not give a growing lower bound on the number of exits because one secondary cancellation can consume nearly all dyadic precision in one exit.

## 1. Source equations and analytic tools

Use the exact reset coordinate x=2h+5, current level k, v=2k+5, and A0=2^(k+4)+v. Set G(k)=2^(k+3)-2k-3. Level k means G(k)<=x<G(k+1). For k>=2, G(k)>=4*2^k. For a genuine next odd exit following m same-level even resets write w=m+1, t=v2(P), P=2^t*d, d positive odd, and hExp=w+t+1. Then its child y satisfies

    A0-x=2^w D,      D odd, D>=v+2,
    2^(w+t+1)*d=x+(2^w-1)*A0,
    y=3^(t+1)*d.                                      (1)

The new level k' strictly exceeds k and satisfies k'<=k+t+2, since y<24*2^k*2^t. The two fatal possibilities at an entry x of level k are

    x=2^(k+3)-2k-3                                  (F1)
    x+2^w*v=2^(k+4)+v, w>=2.                        (F2)

The latter includes any same-level resets before the next adjacent even fatal exit. These are the existing exact reset equations, not an approximation of the Turing machine. The no-consecutive-even-level-exits theorem in Agent 7's source CI 42564354336 explains why a last-even-entry fatal history has at most one even level exit at the end.

Two established number-theoretic estimates suffice (absolute constants, no dependence on the varying small coefficients):
* **Yu:** for a positive odd integer A, an integer U, a positive integer T<=2J, and A*3^T != U, if A and |U| are <=2^S with S>=1, then v2(A*3^T-U)<=c (S+1) log(J+2). If U=0 or even the valuation is zero. If U is odd, apply the p-adic logarithmic-form theorem over Q with p=2, bases 3 and A/U, exponents T and 1. The logarithmic height of A/U is <=S log 2, and the denominator U is a 2-adic unit. If A/U=1 or -1 one may use the one-base estimate or retain the factor in the general theorem. The estimate applies to negative U as well. Reference: K. Yu, *p-adic logarithmic forms and group varieties II*, Acta Arith. 89 (1999), 337–378; the needed explicit product-of-heights/log-exponent version is reproduced as Lemma 3.1 of Bérczes et al., [Additive Diophantine Equations with Binary Recurrences, S-Units and Several Factorials](https://doi.org/10.1007/s00025-023-01871-0).
* **Matveev:** for positive integers A,D<=2^S and 1<=T,K<=3J, if Lambda=(A/D)*3^T*2^(-K)-1 !=0, then log|Lambda| >= -c' (S+1) log(J+2). This follows from the real logarithmic-form bound in degree one with the three positive rational bases A/D,3,2; omit any unit factor. Reference: E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in logarithms of algebraic numbers II*, Izv. Math. 64 (2000), 1217–1269. A standard product-minus-one version is stated as Theorem 2.1 in [On the equation sum F_j = F_n^q](https://doi.org/10.1016/j.jnt.2020.05.005).

Only the uniform dependence on the logarithmic heights is needed. Neither estimate is being asserted as a Lean theorem here.

## 2. Dyadic regime: propagation, including primary restart

Let J be the initial genuine even-parent entry. Write Z=log2(J+2). The first odd child is covered by the exact even-entry decomposition of Agent 7:

    x=2^a C+b,  C positive odd, 3|C,b,
    0<b<=3(J+2)^2, 2^a>=2^J/(J+2)^2,
    a<=J+1, J+1<=k<=J+s+2, 2^s<=J+2.

Also C<=24(J+2)^3 by x<=24*2^J*(J+2) and the lower bound on 2^a. Consequently the initial envelope below holds with E=ceil(10Z):

    J<=k<=J+E, J-E<=a<=k+3,
    0<C<=2^E, |b|<=2^E, C odd, 3|C,b.               (I)

Take E>=ceil(10Z) and E=o(J), with E<=J/10 sufficient for the elementary dyadic estimates. Put M=2^(k+4-a), so M is even and M<=2^(2E+4). Also v<=2^E for large J. In (1) the exact divisibility identity becomes

    2^hExp d = 2^a H + R,
    H=(2^w-1)M+C positive odd,
    R=(2^w-1)v+b.                                  (2)

Every state satisfying (I) is nonfatal in both senses by the signed residue lemma in SignedDyadicThreeExit: (|b|+v)(v+1)<2^a follows from 3E+2<J. This includes b=0 and negative b.

There are three exhaustive branches for the next genuine odd exit.

**Ordinary:** b != v and R !=0. Since A0-x=2^a(M-C)+v-b and |v-b|<=2^(E+1)<2^a, w=v2(v-b)<=E+1. Thus |R|<=2^(2E+2)<2^a, and (2) gives hExp=v2(R)<=2E+2. The new representation is

    a'=a-hExp,
    C'=3^(t+1)H,
    b'=3^(t+1)R/2^hExp.

All are integral; C' is positive odd, and 3 divides C',b'. The upper bounds H<=2^(3E+6), t<=2E+2, and k'<=k+t+2 show that (I) holds again with E'=16E (for E>=10). In particular a'>=J-3E-2 and a'<=k'+3.

**Primary resonance:** b=v. The positivity and oddness of D in (1), together with M-C odd, imply w=a and D=M-C. Put q=(D-v)/2, so 1<=q<M/2. Then P=2^(k+3)-q and q<=2^(2E+3). Its exact valuation is t=v2(q)<=2E+3<k+3. The new representation is

    a'=k+3-t,
    C'=3^(t+1),
    b'=-3^(t+1)q/2^t.

This also satisfies (I) with E'=16E, including |b'|<=2^(6E+11), and k'<=J+3E+5. Thus primary resonance is a genuine restart, not a loss of the large dyadic exponent.

**Secondary resonance:** b != v and R=0. The preceding bound w<=E+1 still holds, but H is odd, so hExp=a exactly. Therefore

    y=3^T A,    T=a-w,    A=H,
    J-2E-1<=T<=J+E+3,  0<A<=2^(3E+6), A odd.      (3)

This branch cannot be discarded. It causes a large valuation t=T-1, but produces a single large ternary exponential with a small coefficient. For sufficiently large J with E=o(J), T lies in [J/2,2J]. The child level K satisfies J<=K<=3J: strict level growth gives the lower bound, and G(K)>=4*2^K together with (3) gives the upper bound. We now change representation permanently, retaining T,K as fixed bases for subsequent steps.

## 3. Ternary regime: Yu controls every later valuation

After (3), and for subsequent odd children, maintain

    2^Hden x = A*3^T + B*2^K + C,
    K<=k<=K+E, 0<=Hden<=E,
    A positive odd, B,C nonnegative,
    A,B,C<=2^E, J/2<=T<=2J, J<=K<=3J.             (II)

At the switch choose Hden=B=C=0 and increase the previous envelope to 16E. The constants T,K are then fixed. All large-exponent growth in the future odd recurrence is additive in the fixed dyadic mode 2^K; no new independent exponential base enters.

Suppose E>=ceil(10Z) and E*(log(J+2))^2=o(J). As k<=4J for large J, v<=2^E. For the next odd exit, the deficit equation gives

    2^Hden(A0-x)
      = (2^(Hden+k+4-K)-B)*2^K + U - A*3^T,
    U=2^Hden*v-C, |U|<=2^(2E+1).

Since A*3^T>=3^(J/2) and |U| is subexponential in J, U-A*3^T is nonzero. Yu implies v2(U-A*3^T)<=c1 E log(J+2)<K. The dyadic summand cannot change that valuation, hence

    Hden+w <= c1 E log(J+2).                       (4)

For the odd-parameter identity in (1), write

    2^(Hden+hExp)*d
      = A*3^T + [B+(2^w-1)*2^(Hden+k+4-K)]*2^K + U2,
    U2=C+(2^w-1)*2^Hden*v.

Here 0<U2<=2^(w+2E+1). Yu applied with -U2 in place of U gives

    v2(A*3^T+U2)<=c2 (w+E+1) log(J+2)
                  <=c3 E (log(J+2))^2 < K.

Again the multiple of 2^K does not change the valuation, and d is odd. Thus Hden+hExp is exactly that bounded valuation. In particular t,w,Hden+hExp are all O(E log^2(J+2)), uniformly in the exact branch.

Multiplying the exact equation by 3^(t+1) now gives the next representation (II), with

    Hden'=Hden+hExp,
    A'=3^(t+1)A,
    B'=3^(t+1)[B+(2^w-1)*2^(Hden+k+4-K)],
    C'=3^(t+1)[C+(2^w-1)*2^Hden*v].

A' remains positive odd; B',C' are nonnegative. Their binary logarithms are bounded by a constant times E log^2(J+2), as are Hden' and k'-K by k'<=k+t+2. Consequently there is an absolute effective constant D>=16 such that

    E' = ceil(D E (log(J+2))^2)                    (5)

is a valid envelope for *each* further odd exit. The proof makes no assumption about its actual valuation beyond the exact equations. In particular further cancellation of two small signed residues in a dyadic representation is no longer an obstacle.

## 4. Ternary regime: Matveev excludes both fatal tails

In (II) assume E log^2(J+2)=o(J).

For direct fatality (F1), rearrange to

    A*3^T = D1*2^K - U1,
    D1=2^(Hden+k+3-K)-B,
    U1=C+2^Hden*(2k+3)>0.

The equation forces D1>0. We have D1<=2^(2E+3) and U1<=2^(2E+2). Thus the nonzero product-minus-one expression Lambda=(A/D1)*3^T*2^(-K)-1 satisfies |Lambda|<=2^(2E+2-K). Matveev gives log|Lambda| >= -O(E log(J+2)), incompatible with K>=J and E log(J+2)=o(J).

For final-even fatality (F2), the identical deficit calculation used for (4) applies with A0-x=2^w*v, v odd, and again yields w<=c1 E log(J+2). Rearranging gives

    A*3^T = D2*2^K - U2,
    D2=2^(Hden+k+4-K)-B,
    U2=C+(2^w-1)*2^Hden*v>0.

The equation forces D2>0, with D2<=2^(2E+4) and U2<=2^(w+2E+1). Therefore the nonzero Lambda=(A/D2)*3^T*2^(-K)-1 satisfies log|Lambda| <= -(K-w-2E-1)log 2 = -Omega(J), whereas Matveev gives log|Lambda| >= -O(E log(J+2))=-o(J). Contradiction.

This is why the real estimate alone is not sufficient for final-even fatality: Yu is needed first to bound the arbitrarily large dyadic exponent w. The strictly positive corrections also ensure that Matveev's nonzero hypothesis is met.

## 5. Growing lower bound on odd-exit count

Use (5) in both regimes (it dominates 16E for large J), starting from E0=ceil(10 log2(J+2)). For any fixed epsilon>0 and any number of subsequent exits r<=(1/2-epsilon) log J/log log J,

    log E_r <= O(log log J) + r*(2 log log J+O(1))
             <= (1-2epsilon+o(1))*log J.

Thus E_r=J^(1-2epsilon+o(1)) and E_r log^2(J+2)=o(J) uniformly for this entire prefix. This justifies, simultaneously and inductively, every small-envelope assumption in sections 2–4. Counting the first exit as well only weakens the asserted bound. For every sufficiently large J, all of the first floor((1/2-epsilon) log J/log log J) genuine odd exits after the even-parent entry exclude both fatal forms. If an intervening even exit occurs, the theorem applies to the shorter odd streak or restarts at the new even entry. The conclusion is uniform over all admissible even-entry deficits; no blank-root distribution assumption is used.

The constants in both logarithmic-form theorems are effective. The proof therefore provides an effective J0 for any rational epsilon>0, though evaluating the resulting huge bound and addressing all J below it remain separate tasks. It is an asymptotic necessary condition, not a complete decision procedure for #746.

## 6. Secondary resonance really exists: an explicit infinite family

The switch in section 2 is not an artificial overapproximation. Fix any even w>=2 with w not divisible by 6 (w=2 is the simplest). Let k=2 mod 3 tend to infinity, p=2^k, v=2k+5, v'=v+2, and

    q=(2^w-1)*v'/3, D=v+2q.

The numerator is divisible by 3; q is positive odd and prime to 3, since v' is a 3-adic unit and v3(2^w-1)=1 for the specified w. Thus D is odd and prime to 3. Choose the smallest exponent e>=1 such that M=2^e>=2D and M=D mod 3 (one of each two consecutive exponents qualifies). Then M<8D, e=O_w(log k), a=k+4-e, C=M-D positive odd divisible by 3. The prepared entry

    x=2^a C+v =16p-2^a D+v

is at level k: M>=2D gives x>=8p+v>G(k), and 2^a D>2v for large k gives x<G(k+1). Moreover a=k-O_w(log k), C=O_w(k), and (|b|+v)(v+1)<2^a with b=v. The initial deficit is 2^(a-1)D; D>=v+2, so the genuine same-level even sequence has length a-1 and ends in an odd exit. The first odd parameter is P=8p-q, odd for large k. Its child is

    x1=24p-3q=24p-(2^w-1)*v',

at level k+1 for large k. This is precisely the primary-resonance restart with coefficient 3 and negative b1=-(2^w-1)*v'. The next deficit obeys

    2^(k+5)+v'-x1 = 8p+2^w*v'
                  = 2^w*(2^(k+3-w)+v').

For k>w, the bracket is odd and at least v'+2. Consequently the next genuine odd exit follows exactly w-1 same-level even resets and has

    P2=16p-2^(k+2-w)=2^(k+2-w)*(2^(w+2)-1),
    x2=3^(k+3-w)*(2^(w+2)-1).

Here R=0 exactly, and the outgoing valuation is k+2-w, arbitrarily large. For w=2, x2=5*3^(k+2) and t=k. The family has arbitrarily good initial dyadic precision yet loses it in two odd exits. These are prepared configurations, NOT proven reachable from the blank start or from an even-parent entry. They disprove a universal secondary-resonance exclusion based only on (I). The algebraic family, not a finite simulation, establishes the counterexample.

The companion [exact regression](resonance_streak_family.mjs) checks the equations and source bands on a bounded selection of k,w values. It is a sanity check only.

## 7. Next mathematical problem

The original-source cutoff of 50,000 and accepted global Canonical37 frontier are unchanged. The new mechanism gives a genuinely growing lower bound on the *number* of odd exits, including the troublesome high-valuation secondary branch. A decision still needs a global authentic-root constraint on long odd streaks, or a renewed precision method valid after an unbounded number of ternary-regime exits. Source-level formalization of (I)/(II) and proof review of the analytic dependencies are needed before promoting this paper result. No new CI was started, and the local shell/Python returned ClientError before a Lean command could execute in this invocation.
