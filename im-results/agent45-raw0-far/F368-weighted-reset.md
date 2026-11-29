# F368: weighted reset and asymptotically full prepared-prefix halting density

Agent 45, 2026-11-29. **Two-step negative drift, exponential prepared-prefix survival bound, and deterministic phase normality obstruction. One-step bounds and the two-step rise-protection theorem are source-accepted in Lean; the probabilistic and asymptotic corollaries are paper proofs using those bounds. No genuine blank-start verdict.** Uses [F368-return-grammar.md](F368-return-grammar.md), the exact source local transitions (CI 46291433324), [F368PhaseCylinder.lean](F368PhaseCylinder.lean), and the concrete 328-phase fatal word in [F368-short-hazard.md](F368-short-hazard.md).

## 1. Weighted anomalies

For a grammar token word w, define

    W(w) = #B(w) + #C(w) + 2#b(w).

U,V,Z carry weight zero. This weight is unchanged by stripping a leading U/V run. For every successful evaluation of the four-call grammar, simultaneously

    W(D(w)) <= W(w)+1
    W(P(w)) <= W(w)+1
    W(E(w)) <= W(w)
    W(M_k(w)) <= W(w)+1.

Here the notation denotes the output word, and no output is assigned to a halt. Moreover, at a *normalized nonempty suffix* s (first token B,C,b), a clean D call decreases weight by **at least one**.

Proof: induct on the finite evaluation tree (all trees are finite by the lexicographic anomaly/mark/length rank proof). The terminal outputs D/E(Z)=VZ have weight zero, P(Z)=UBZ and M_k(Z)=V^(k+2)CZ have weight one. The U/V cases either preserve weight or delegate to D/P/E/M with unchanged weight. For the anomaly cases, use the table:

- D(Bw)=V E(w), so weight <=W(w)=W(Bw)-1. D(Cw)=Uw deletes one unit; D(bw)=Cw deletes one unit.
- E(Bw)=VCw preserves weight. E(Cw)=M_0(w) has weight <=W(w)+1=W(Cw). E(bw)=P(w) has weight <=W(w)+1<W(bw).
- P(Bw)=UB D(w) and P(bw)=Ub D(w) preserve the anomaly and add at most one unit through D(w). P(Cw) first calls E(w), then D, then applies F(g)=a^4g. On the leading b-delimiter, F changes V to B, B to b, or b to V; the corresponding weight changes are +1,+1,-2. Thus this nested row adds at most two units to W(w), i.e. at most one to W(Cw).
- M_k(Bw) calls P(w), then E, restoring only V blocks: weight <=W(w)+1=W(Bw). M_k(bw) calls E twice and restores only V blocks, weight <=W(w). M_k(Cw) halts.

This completes the simultaneous proof. The choice of double weight for b, rather than merely counting anomalies, is crucial: b->C now has strictly negative drift under clean phase.

## 2. Rise protection: consecutive increases are impossible

Write D,P for the two phase calls. Define Q(g) to mean that every successful D(g) has weight <=W(g), and H(g) to mean the same for both D(g) and P(g). H is unchanged by adding or deleting a leading U/V word: each initial phase is either retained or swapped by scanning this word, a bijection on the two possible phases, and only zero-weight tokens are restored.

**Theorem.** If D(w) or P(w) succeeds with output g of weight W(w)+1, then H(g) holds and g=U^j x t for some x in {V,B,b} and Q(t). Here x is the first non-U token, possibly V.

Proof by induction on the finite successful evaluation tree. First, if Q(t) and x=B or b, then H(U^j x t): D(x t) decreases weight by at least one, and P(x t) restores U x and D(t), which is nonincreasing. Also Q(empty) holds because D(empty)=V.

- D(empty) cannot rise; D(Bw), D(Cw), D(bw) decrease. D(Uw)=V D(w) rises only if its child does. Its rising output g0 satisfies H and therefore V g0 satisfies H and Q(g0) after the first V. D(Vw)=P(w) inherits both assertions.
- P(empty)=UB has H by the elementary lemma and Q(empty). P(Uw)=U P(w) inherits both assertions. P(Vw)=UV D(w) restores regular tokens; its tail after V satisfies Q by induction, and H survives the prefix.
- P(Bw)=UB D(w), P(bw)=Ub D(w) rise only if the D child rises. Q of its output follows by induction, and the elementary lemma proves H of the restored output.
- P(Cw)=F(g0), with h=E(w), g0=D(h), F=addFour. The inequalities W(h)<=W(w), W(g0)<=W(h)+1 and W(F(g0))<=W(g0)+1 must all be equalities for a total rise of one from W(Cw)=W(w)+1. Apply induction to the successful second child D(h). Its output is U^j x t with Q(t). F changes the first delimiter V->B, B->b, or b->V, with weight differences +1,+1,-2. Equality requires x=V or B, so F(g0) is a U run followed by B or b with the same Q(t). The elementary lemma proves H(F(g0)).

All calls used in the induction are proper subtrees, including the second nested child with possibly longer input. E/M need only the earlier weight bound, not a rise assertion. This completes the proof.

**Corollary.** In the normalized phase process (strip the leading U/V run after each output), a successful +1 weight transition prevents the next successful transition from raising weight, regardless of its phase. Any two consecutive successful decisions increase weight by at most one, including decisions crossing AA. In particular, an all-pending run of length k adds at most ceil(k/2) weight.

## 3. Deterministic pair drift and a necessary root condition

For disjoint phase pairs away from AA, upper increments Y are DD:-2, DP:0, PD:0, PP:+1. The first three follow from the one-step bounds, and PP from section 2. A pair crossing AA is handled by adding one correction for each clean decision initiated at AA (the only exception to clean strict decrease). Thus for any successful sequence of 2N decisions,

    W(s_2N) <= W(s_0) + N_PP - 2 N_DD + C_AA,

where N_PP,N_DD count disjoint pairs, C_AA counts clean decisions initiated at AA. In particular any prefix of an infinite successful excursion avoiding AA satisfies N_PP >= 2 N_DD - W(s_0). The one-step clean surplus bound still holds: W(s) consecutive clean decisions force AA or halt. Following that reset by the established 328-phase fatal AA word yields a fatal unrestricted continuation of length <=W(s)+328 from any suffix.

**Normality obstruction:** no infinite successful phase stream can be binary-normal (all finite binary words have limiting frequency 2^(-length)). Apply the pair inequality to the even and odd pairings of the first n decisions, add, and use nonnegativity of terminal weights. Each clean AA decision is counted at most twice, and the summed pair counts are the overlapping counts up to O(1) endpoints. Hence

    2 C_AA(n) >= 2 #DD(n) - #PP(n) - O(1).

For a normal sequence, liminf C_AA(n)/n >=1/8. On the other hand for each fixed L, every AA visit on a surviving infinite orbit is followed by a word in Safe_L, the finite set of length-L phase words surviving from AA. Normality gives limiting occurrence frequency |Safe_L|/2^L for this set; therefore limsup C_AA(n)/n <= |Safe_L|/2^L. Section 5 proves this fraction tends to zero, a contradiction. It suffices to find a fixed L with |Safe_L|/2^L<1/8 and establish the corresponding frequency inequality for the authentic phase stream. This is a deterministic necessary condition, without any independence assumption for the authentic orbit.

## 4. Exponentially fast fair-phase reset

For independent fair phases, the pair increments Y are iid, with probabilities 1/4,1/2,1/4 at -2,0,+1, respectively. Their mean is -1/4. Start at normalized weight w>0. Let S_k be the unrestricted random walk from w with these increments, and tau its first entrance into (-infinity,0]. Until AA or halt, the grammar weight is positive and dominated by S_k at pair endpoints; the reset time T in decisions is <=2 tau, including resets in midpair.

For t>1 set rho(t)=(t^(-2)+2+t)/4. For 1<t<(1+sqrt(5))/2, rho<1, since t^3-2t^2+1=(t-1)(t^2-t-1). Markov's inequality applied to t^S_k gives

    Pr(T>2k) <= Pr(tau>k) <= t^(w-1) rho(t)^k.

In particular resets finish almost surely. The nonnegative martingale t^S_k rho^(-k), stopped at tau or k, gives E[rho^(-tau)]<=t^(w+1): the overshoot S_tau is either -1 or 0, so restrict to tau<=k and take increasing limits. Thus

    E[exp(theta T)] <= t^(w+1)  whenever exp(2 theta)<=1/rho(t).

The minimizing t=2^(1/3) gives an explicit exponential single-reset tail. This supersedes the symmetric-walk polynomial-tail comparison.

## 5. Exponential fair-phase absorption

Set h=328 and q=2^(-h), the probability of the established AA fatal word. At every AA visit run a trial of up to h decisions. It halts in that trial with probability at least q. After failure, the weight is at most h/2=164 by section 2, even if AA was revisited within the trial. Reset to AA or halt, then repeat. Fresh independent bits at stopping times give almost-sure absorption, since resets are almost surely finite and survival of m completed trials has probability <=(1-q)^m.

For an explicit exponential moment bound set epsilon=q/(4h), t=1+epsilon, theta=epsilon/16=q/(64h). Since epsilon<=1/8,

    1-rho(t) = (epsilon-epsilon^2-epsilon^3)/(4(1+epsilon)^2)
             >= epsilon/8.

Hence exp(2theta)<=1/rho and each conditional reset moment is at most b=t^(h/2+1). Let a=exp(theta h). A bound M>=1 for the remaining halting time moment from AA is preserved by one trial plus reset if

    M >= a [q + (1-q)b M].

Indeed for trial halting probability p>=q the contribution is at most a[p+(1-p)bM], maximal at p=q, even when a reset itself halts (its future contribution is then 1<=M). Apply this recursively with a finite cap on trials (truncating after the final reset), then use monotone convergence. Since h>=3,

    ab <= exp(epsilon(h/16+h/2+1)) <= exp(q/4) <= 1+q/3,
    a <= exp(q/64) <= 64/63.

The last bounds use exp(x)<=1/(1-x) for 0<=x<1. Therefore 1-(1-q)ab>=2q/3 and M=aq/[1-(1-q)ab]<=32/21<2 is admissible. For every n>=0, with H the fair-phase halting time,

    Pr(H>n | AA) <= 2 exp(-n/(64*328*2^328)).

For any fixed normalized nonempty starting suffix of weight w, an initial reset contributes at most the factor t^(w+1). The scale is enormous and the constants conservative; the asymptotic bound is exponential, improving the earlier O(328*2^328/sqrt(n)) estimate.

## 6. Prepared finite tapes and X-adic survivor dimension

The exact phase-cylinder theorem associates each surviving length-n phase word with one residue modulo X^n (X=1+z), and the same holds for histories ending in failure at the final decision. For uniform monic degree-d polynomial prefixes, the lower d coefficients in X are uniform by invertible triangular substitution z=X+1. The first n<=d decisions therefore have the fair-phase law. For each fixed grammar suffix s the nonhalting proportion among its monic degree-d prepared prefixes is at most

    2 t^(W(s)+1) exp(-theta d),

with the extra factor omitted at AA. These are genuine finite physical tapes. A fixed regular prefix of s can be absorbed into P by a unit affine X-adic transform without changing the uniform low-coefficient argument.

Condition on any fixed X-adic residue cylinder: its determined history either halts or ends at a fixed suffix, with the higher coefficients transported by a monomial unit. The same exponential conclusion holds with that suffix's fixed prefactor and remaining degree. In F2[[X]] the infinite survivor set is closed (failure has a finite witness), nowhere dense (every surviving cylinder has a fatal extension within W(current suffix)+328 decisions), and Haar-null. Its Hausdorff dimension in the standard ultrametric |X|=1/2 is at most 1-theta/log(2)<1: at depth n, at most 2 t^(W(s)+1) 2^n exp(-theta n) surviving cylinders of diameter <=2^(-n) cover it. The successful phase-history set has the same dimension bound via the cylinder correspondence.

## 7. Evidence and authentic-root boundary

The one-step bounds in F368GrammarWeighted.lean (weightedCertify, clean_decreases) compiled in [CI 46293994551](https://github.com/FlareZ123/bb6/actions/runs/46293994551), head f3dcfff61291d35f997afcaad601195ec3b94faa. The total grammar and uniform 328-phase prepared hazard are source-accepted in [CI 46293633752](https://github.com/FlareZ123/bb6/actions/runs/46293633752). The rise-protection and normalized pair inequality in section 2 are formalized in [F368GrammarRise.lean](F368GrammarRise.lean): `rise_protect`, `pair_bound`, `evalCert_out`, and the source-evaluator corollary `makeRule_pair_bound`. The original-source closure passed [CI 46296122783](https://github.com/FlareZ123/bb6/actions/runs/46296122783), head 2cb1179c228c8c829d3ffd1217b578c7d85d147e. Sections 3–6 are unbounded paper consequences. Local exact finite tests found no consecutive rises for arbitrary full D/P compositions through grammar words of length <=7, but the induction supplies the unbounded result.

The genuine blank-start polynomial code P=1 may still be exceptional; no normality assumption about its deterministic sequence is warranted. A new concrete route is to prove an appropriate deterministic frequency constraint on that sequence incompatible with section 3, or find a fatal cylinder hit. No F368 verdict, parent Cover, or global roster decrement follows here.
