# F368: weighted reset and asymptotically full prepared-prefix halting density

Agent 45, 2026-11-29. **Unbounded mathematical result about the exact F368 return grammar, not the genuine blank-start verdict.** Uses [F368-return-grammar.md](F368-return-grammar.md), the exact source local transitions (CI 46291433324), [F368PhaseCylinder.lean](F368PhaseCylinder.lean), and the concrete 328-phase fatal word in [F368-short-hazard.md](F368-short-hazard.md).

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

## 2. Deterministic consequences

Write s_j for normalized suffixes of successful phase decisions, p_j=0 clean, p_j=1 pending. If s_0 is nonempty, then until the first return to AA (the empty normalized suffix) or halt,

    W(s_n) <= W(s_0) + (# pending decisions) - (# clean decisions).

Consequently a clean surplus >=W(s_0) forces a return to AA or halt by that time. In particular W(s_0) consecutive clean decisions reset every normalized suffix to AA or halt. This is an exact unbounded synchronization result, independent of the lengths of all U/V runs.

Since the concrete AA suffix admits the fatal phase word h=1110 1^15 0 1^307 0 (length 328), every normalized suffix has some fatal unrestricted phase continuation of length <=W(s)+328: first use at most W(s) clean decisions until AA, then h, unless the reset already halted. Every such finite phase history is realizable by a nonzero polynomial prefix using the phase cylinder theorem. There can be no nonempty reachable suffix set closed under all phase decisions and excluding failure.

## 3. Fair-phase absorption theorem

Consider independent fair phase bits and the deterministic normalized suffix transducer, stopping at the first halt. Starting from any nonempty normalized suffix with weight w, couple its weight with a simple symmetric integer walk starting at w, taking increment +1 for pending and -1 for clean. Until the first AA or halt, the actual weight is positive and <= the walk, by section 1. The simple symmetric walk hits zero almost surely. Therefore the suffix process reaches AA or halts almost surely, from every finite suffix.

At each AA visit, inspect the next 328 phase bits. They equal h with conditional probability q=2^(-328), so the probability of avoiding a halt during this attempt is at most 1-q. If the attempt survives, the suffix is finite and has weight <=328 (even from zero, each successful transition adds at most one). By the reset argument it returns to AA or halts almost surely. The next attempt begins at this stopping time, and future independent bits are fresh. The probability of surviving m completed attempts is <=(1-q)^m. A path surviving forever would almost surely complete infinitely many attempts, so its probability is zero.

**The fair-phase suffix process halts almost surely, starting from every finite grammar suffix.** This is not an assumption of random behavior of the genuine blank-start orbit; the theorem concerns an explicitly randomized phase input.

A finite quantitative version: from AA, allocate m attempts of length 328 and m-1 reset windows of length L. Let T_328 be the hitting time of zero of a symmetric walk started at 328. Then

    Pr(survive m*328 + (m-1)*L decisions)
      <= (1-2^(-328))^m + (m-1) Pr(T_328 > L).

The bound is mathematically useful but not a practical numerical estimate for the authentic orbit. For fixed m, the second term tends to zero as L tends to infinity.

## 4. Transfer to finite prepared tapes

The exact phase-cylinder identities imply that a successful length-n phase history, or a length-n history whose final decision halts, determines exactly one residue modulo X^n, X=1+z. Conversely each such residue gives precisely that history up to failure. This includes all arbitrary suffixes, since the grammar is total between returns.

For a monic polynomial P of degree d in z, choosing its d lower coefficients uniformly is equivalent to choosing its d lower X-adic coefficients uniformly: substitution z=X+1 is an invertible triangular linear map preserving the leading coefficient. For n<=d, the residue mod X^n is uniform. Therefore the behavior through the first n decisions (or earlier halt) agrees in law with the fair-phase process above.

For fixed starting suffix s, let H_d(s) be the proportion of monic degree-d prefix codes for which the actual F368 prepared tape A(word(P) s, blank) eventually queries D1. For d>=n,

    H_d(s) >= Pr_fair(halts within n decisions starting from s).

Every such code represents a finite physical U/V prefix (the leading 1 is the sentinel); no infinite tape is required. The right-hand side tends to 1 as n tends to infinity by section 3. Since H_d(s)<=1, we have

    lim_{d -> infinity} H_d(s) = 1

for every finite grammar suffix s, including AA. Equivalently the subset of nonhalting monic degree-d prepared prefixes has asymptotic density zero. This is a genuine conclusion about finite F368 configurations, not a simulation or a heuristic randomness claim.

For a fixed grammar suffix that itself begins with a regular U/V word v, normalize it by absorbing v into the polynomial code, i.e. replace P by z^|v|P+code(v). Since z is invertible modulo every power of X, this is a bijection on X-adic residues. Thus the same density statement applies without requiring the initial suffix to be normalized.

## 5. Explicit asymptotic rate

The preceding renewal argument also gives a quantitative asymptotic bound. Set h=328 and q=2^(-h). Let G have the geometric distribution on 1,2,... with success probability q, and let T_i be independent hitting times of zero for fair symmetric walks started at h, also independent of G. The actual fair-phase halting time from AA is stochastically dominated by

    Z = h G + sum_{i=1}^{G-1} T_i.

Indeed every h-bit attempt has conditional failure probability at most 1-q; a failed attempt that survives leaves weight <=h, and the reset time is dominated by T_h even conditional on the entire past. Fresh independent bits at each stopping time give the stated domination by coupling each failure and reset with independent uniform variables. Extra earlier halts only shorten the time.

For 0<r<1, the hitting-time generating function of a symmetric walk started at h is f(r)^h, where f(r)=(1-sqrt(1-r^2))/r. This follows by solving the bounded difference equation F_j=(r/2)(F_{j-1}+F_{j+1}), F_0=1. Summing the geometric series gives

    E[r^Z] = q r^h / (1-(1-q)r^h f(r)^h).

Since 1-r^Z >= (1-r^(n+1)) 1_{Z>n}, the probability of surviving n decisions is at most

    [1 - q r^h/(1-(1-q)r^h f(r)^h)] / (1-r^(n+1)).

Taking r=1-1/n for n>=2 yields O(h/(q sqrt(n))). Hence for uniform degree-d monic prepared prefixes from AA, the nonhalting proportion is O(h 2^h / sqrt(d)), with h=328 fixed. This is an asymptotic upper bound, not a practical root prediction. An analogous estimate for a fixed nonempty suffix includes its initial walk reset from weight W(s).

## 6. Scope and next work

The actual blank-start machine is one fixed, highly correlated orbit. A density-zero exceptional set can still contain it; none of the probability or density statements supplies a blank-root halt, BB(6) upper bound, or Cover. This result shifts the nonhalting research target: any authentic infinite orbit must avoid a full-measure basin of prepared-state halts, while keeping exact constraints on phase surplus and resets. Prove or refute that exceptional orbit using actual polynomial arithmetic, rather than postulating independent bits.

The weighted induction is a paper proof from the exact grammar; the separate Lean totality closure is being checked. The existing kernel-accepted local transition rules, exact phase-cylinder algebra, and source-level trace-perturbation theorem (CI 46292813276) are the building blocks. The finite 328-phase witness has been independently replayed, with its full uniform source-certificate instance submitted separately.

**Source update:** `F368GrammarWeighted.lean`, theorems `F368.Grammar.weightedCertify` and `F368.Grammar.clean_decreases`, compiled successfully in [CI 46293994551](https://github.com/FlareZ123/bb6/actions/runs/46293994551), head `f3dcfff61291d35f997afcaad601195ec3b94faa`. The source-level weighted return inequalities are kernel-accepted; the random walk/density argument remains the paper proof above.


## 7. Local density in every X-adic cylinder

Fix any residue P mod X^m and any fixed grammar suffix. The first m phase decisions (or an earlier halt) are identical throughout this cylinder. If already fatal, every member halts. Otherwise the resulting normalized suffix is fixed, and the future code varies by the affine transport P_m ^ X^0 z^E H, with H the unspecified higher X-adic part. Since z^E is a unit in the X-adic topology, uniform independent higher coefficients give uniform future phase decisions. Applying the weighted reset argument to the resulting suffix proves that the limiting halting density is one **within every fixed nonempty residue cylinder**, not merely globally. For finite degree-d monic codes conditioned on the m low X-adic coefficients, this follows by the same triangular uniformity argument as before, for d sufficiently large.

Equivalently, in the completion F2[[X]], the set of infinite input series whose phase process never halts is closed, nowhere dense, and Haar-null. Closedness follows since any halt is witnessed by finitely many decisions; empty interior follows because every surviving cylinder has a fatal extension in at most W(current suffix)+328 additional decisions. Haar-nullity is section 3. This topological observation is about formal input series, while the density conclusion applies to finite prepared tapes. It gives no proof that the fixed genuine blank-start code lies outside that exceptional closed set.
