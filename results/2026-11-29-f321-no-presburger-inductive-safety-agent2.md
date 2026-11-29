# F321: no Presburger inductive safety invariant contains the authentic seed

**Theorem (29 November 2026).** For the exact F321 source counter map, no quantifier-free Boolean combination of integer-affine inequalities, equalities, and fixed-modulus congruences can define a forward-closed set of natural counter states containing (1,1) and disjoint from the terminal gate a=d+1. The same holds with any starting point whose shifted second counter V=d+3 is nonzero mod 3. By the usual quantifier-elimination characterization of Presburger arithmetic, this also excludes Presburger-definable (semilinear) inductive safety invariants.

The proof below is a mathematical proof, not yet a complete Lean theorem. **Section 2 is now source-kernel checked** in [TerminalRay.lean](../im-results/agent2-f321-anchor-chart/TerminalRay.lean): `terminal_residue_ray` constructs every sufficiently large point of an exact terminal-reaching ray in the given residue class, and `prefix_direction_bounds` proves the strict prefix interval by clearing denominators. `terminal_base_lift` includes a constructive odd-multiplier dyadic solver. All five exported axiom profiles are standard only (Lean 4.36.0-rc2; blob `b034a1d4efa142d593ea0613b795c963c89dcda9`). It uses the [previous aperiodicity theorem](2026-11-29-f321-no-eventual-periodic-itinerary-agent2.md) and the exact source word matrices checked in [PeriodicGrowth.lean](../im-results/agent2-f321-anchor-chart/PeriodicGrowth.lean). This is an obstruction to a class of proof methods, not a nonhalting verdict. In particular, the exact [Presburger pullback](../im-results/agent2-f321-anchor-chart/PresburgerPullback.lean) remains useful for finite target exclusions and nonuniform or non-Presburger invariant constructions, but searching for a single Presburger inductive safety invariant is provably futile.

## 1. The congruence steering lemma

Use coordinates X=a+d+5, V=d+3. The two nonreset live moves are

    H(X,V) = (X+1, 2V)
    F(X,V) = (X+6, 4V-3X+6).

For every modulus M>=1 and every integer residue pair (x,v) mod M, there exists a finite positive H/F word whose *algebraic* output (ignoring guards) satisfies X'=2V' mod M.

Proof: factor M=2^k m, m odd. Work first on the finite mixed quotient (X mod M,V mod m). Both H and F are permutations here (2 and 4 invertible mod m), so their inverses are expressible as positive powers. Composition below acts right to left. Put G=F H^(-2). Direct calculation gives

    G(x,v)=(x+4,v-3x+12).
    T=(H G H^(-1)) G^(-1): (x,v) -> (x,v-3x+30).
    (H T H^(-1)) T^(-2): (x,v) -> (x,v+6).

These identities are valid in the mixed quotient; the last permutation leaves X unchanged mod M. Thus a positive H/F word realizes any vertical shift V -> V+6t mod m, leaving X unchanged mod M.

Choose n>=k, with n=-x mod 2^k when k>0. Also fix its parity (already forced for k>0; choose even if k=0). If 3|m, additionally require x+n=2^(n+1)v mod 3; the right side depends only on the fixed parity, and this congruence is compatible by the Chinese remainder theorem. The linear congruence

    2^(n+1) (v+6t) = x+n mod m

now has a solution t, since gcd(2^(n+1)*6,m)=gcd(6,m) is 1 or 3 and the required compatibility mod 3 holds. Realize the vertical shift in the mixed quotient, then apply H^n. The odd-modulus part of the terminal congruence holds by construction; modulo 2^k the new X and V both vanish. This proves the lemma for every modulus, with no dependence on the starting residues or their guards.

## 2. Exact terminal rays and real guard feasibility

For a finite word w, use H=0/F=11, bit length p, P=2^p, code value Q, rank shift S and affine constant K. Its algebraic output is

    X'=X+S, V'=PV-QX+K.

The exact terminal equation is

    (2Q+1) X - 2P V = 2K-S.

Suppose a starting residue pair (x,v) mod M is steered by w to the terminal congruence. The displayed equation has an integer solution in that residue class: substitute X=x+M u, V=v+M z; the right-side constant is divisible by M by the congruence, and gcd(2Q+1,2P)=1. Every such solution can be shifted by an arbitrary positive integer multiple of (2PM,(2Q+1)M). This is an unbounded terminal-preimage ray of limiting slope

    rho(w)=(2Q+1)/(2P).

It consists eventually of **genuine legal paths** to the terminal gate, not merely algebraic paths. To see this, follow the inverse slopes backwards from the terminal slope 1/2. The inverse H map is r -> r/2 and the inverse F map is r -> (r+3)/4. Every intermediate slope stays in (0,1); a pre-High slope is strictly below 1/2, a pre-Far slope strictly above 3/4. At sufficiently large ray parameter, the exact natural-domain inequalities V>=3, X-V>=2 and guards X>=2V+1 (H), 4V>=3X-2 (F) therefore hold strictly wherever required. The final affine equality is exact for every parameter. Since the word is finite, one common parameter threshold suffices.

If w begins with prefix u (profile P_u,Q_u), then rho(w) belongs to the open interval

    I(u)=(Q_u/P_u,(Q_u+1)/P_u).

This follows either from code concatenation or from the inverse slope formula. Its length is 1/P_u<=2^(-length(u)). In particular a prefix H^j forces rho(w)<2^(-j). Given any prefix u and any initial residue pair, apply the steering lemma to its algebraic output residues, append the resulting steering word, and obtain an exact legal terminal ray in the original residue pair with limiting slope inside I(u).

## 3. Finite affine descriptions have open slope cells

Let B be a Boolean combination of finitely many linear affine sign/equality tests and congruence tests in X,V. Fix M the least common multiple of all positive moduli (or 1). Modulus zero, if allowed, is simply an equality test; negative moduli can be replaced by absolute moduli. Fix one residue pair mod M. Every congruence test is constant on this class. For each nonconstant affine test L=alpha X+beta V+gamma, away from the finitely many critical slopes r with alpha+beta*r=0, the sign of L for large X is the sign of alpha+beta*r. Thus on any closed slope interval avoiding the critical slopes, there is a common rank threshold above which membership in B is constant for this residue pair. Constants are harmless. Include 0 and 1 among the critical slopes.

Assume B is forward-closed under all five live source moves, avoids the terminal, and contains a state with V nonzero mod 3. The exact source map is deterministic and total off the gate. Therefore its trajectory is infinite and stays in B. The rank X grows strictly and tends to infinity, and the nonzero-mod-3 condition persists. We use the two possible reset behaviors.

## 4. Infinitely many resets force an open safe cone near zero

Equal and either Middle reset produce V=4 or 5. Infinitely many resets give infinitely many outputs with one fixed V=c+3 and unbounded X. For any fixed j, all of the first j High moves are legal for sufficiently large such X, giving states in B with V_j=(c+3)2^j fixed and X unbounded.

Choose j large enough that V_j exceeds every threshold needed to fix the sign of all nonconstant affine tests having alpha=0. Among the infinitely many resulting states select one residue class mod M occurring at unbounded X. For tests with alpha nonzero, the sign for these states eventually is the sign of alpha. There is an epsilon>0 small enough that this sign remains the same for all slopes 0<r<epsilon, once X is sufficiently large; for alpha=0 tests it remains the same whenever V exceeds the fixed threshold. Consequently B contains every sufficiently large (X,V) of this residue class with 0<V/X<epsilon and V sufficiently large.

Choose prefix H^j' with 2^(-j')<epsilon and append the steering word from section 2. The resulting genuine terminal ray lies eventually in that safe cone, in the chosen residue class, with X,V both unbounded. A starting point in B therefore reaches the terminal, contradicting forward closure and safety.

## 5. Finitely many resets force an interior slope accumulation point

After the last reset all moves are H/F. Write r_n=V_n/X_n. The two closed limiting guard ranges are [0,1/2] and [3/4,1]. The corresponding limiting maps are r -> 2r and r -> 4r-3, with errors tending to zero as X_n grows. The ranges are disjoint, so the limiting branch is determined by its slope.

Suppose every accumulation point of r_n lies in the finite critical set C of section 3. Compactness of [0,1] then implies dist(r_n,C)->0. For large n choose the uniquely nearest c_n in C. Discard the finitely many visits to elements of C that occur only finitely often. Each remaining c lies in one of the two limiting guard ranges; for sufficiently large n the actual branch is the one determined by c_n, since the two ranges have positive separation. The limiting map property gives

    c_(n+1) - T(c_n) -> 0,

where T(c)=2c or 4c-3 according to this branch. As C and T(C) are finite, the difference must be exactly zero from some point onwards. The sequence c_n thus follows a deterministic finite map, and the actual H/F branch itinerary is eventually periodic. This contradicts the aperiodicity theorem (valid for every starting state with V nonzero mod 3).

There is therefore an accumulation point r* outside C. Choose a closed interval J around r* contained in one open component of [0,1]\C. On a subsequence with r_n->r*, the residue pair mod M is constant (finite pigeonhole). Since all these states belong to B, section 3 implies every sufficiently large state of that class with slope in J belongs to B.

Choose L so large that 2^(-L) is smaller than the distance from r* to both ends of J. Pass to a further infinite subsequence on which the next L H/F letters form the same prefix u (finitely many choices). Since the end states have slopes in [0,1], their exact affine word formula implies, on taking the limit,

    P_u r* - Q_u in [0,1],

hence r* lies in the closed interval with endpoints Q_u/P_u and (Q_u+1)/P_u. That entire interval lies in J. Append a steering word to u as in section 2. The resulting genuine terminal ray has slope in I(u) subset J and the chosen starting residues. All sufficiently large points on it are in B, yet reach the terminal. This again contradicts closure and safety.

The infinite-reset and finite-reset cases exhaust the possibilities. This proves the theorem.

## 6. Consequences and limits

- Even a congruence invariant valid only beyond a finite cutoff is impossible for the root. Section 1 alone proves that every nonempty residue-tail set closed under H/F must contain a terminal residue, since arbitrary large legal H/F input lifts exist for each residue pair.
- Allowing finitely many linear guard inequalities, arbitrary Boolean operations, or arbitrary fixed congruence refinements does not fix this; the full theorem covers them.
- Finite-depth symbolic pullback and rank-bounded exact exclusion remain valid. The theorem only excludes **one fixed finite Presburger inductive set** as a complete safety proof.
- This does not prove the authentic orbit halts or never halts, nor does it establish a complexity lower bound for all forms of formal proof. A non-Presburger invariant, an unbounded recursively defined family of target exclusions, or an exact terminating witness remains possible.
- No change to Canonical38 or Raw132 global coverage follows from this result.
