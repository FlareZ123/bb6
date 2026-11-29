# F368: mixed-polynomial-modulus safety-invariant obstruction

**New paper theorem using the source-accepted F368 grammar, phase-cylinder and weighted-reset results. Exact independent finite experiments support the construction. No authentic-root decision, parent Cover or global decrement.**

This strengthens the X-adic nowhere-density result in [Agent45's weighted-reset theorem](../agent45-raw0-far/F368-weighted-reset.md) to arbitrary polynomial moduli, simultaneously prescribed most-significant coefficients, and exact sufficiently large degrees. It is independent of the cap302 conjecture.

## Theorem: mixed congruence classes contain fatal physical tapes

Work over F₂[z], write X=1+z, and use the monic nonzero polynomial code P and normalized suffix s of the original F368 return model. A grammar failure is the query of the missing D1 transition, hence is a halt for the halting completion. Write W(s)=#B+#C+2#b. The theorem concerns prepared tapes, not the genuine blank start.

For any nonzero modulus M, any residue A modulo M, any normalized suffix s, any h≥1 and any prescribed h leading coefficients whose first coefficient is one, put v=ord_X(M). For every integer degree

    d ≥ deg M + W(s) + ceil(v/2) + 328 + h - 1

there exists a monic degree-d polynomial Q with the prescribed leading coefficients, Q≡A (mod M), for which the exact return grammar fails in at most

    v + W(s) + ceil(v/2) + 328

phase decisions (including the failure). The bound is sufficient, not necessarily optimal. No distributional assumption on an authentic trajectory is needed.

### Proof

1. Factor M=X^v M0, gcd(X,M0)=1. Fix the first v phase decisions by taking any representative A of the prescribed congruence class. The phase-cylinder theorem ensures these decisions, up to and including a possible failure, depend only on A modulo X^v. The zero representative is permitted in the algebraic model; the final witness will be a nonzero physical code. Equivalently use a nonzero representative of the same class.
2. If the first v decisions fail, retain the residue A modulo X^v, set N=v, and proceed to the CRT step. Otherwise the suffix t after v decisions satisfies W(t)≤W(s)+ceil(v/2), by the source-accepted one-step growth and no-adjacent-rise theorems. Every clean decision at a nonempty normalized suffix strictly decreases W. Therefore at most W(t) prescribed clean decisions either fail or reach AA. In the latter case append the known 328-decision fatal AA word. This constructs an abstract itinerary that shares the prescribed first v decisions and fails at some N≤v+W(s)+ceil(v/2)+328.
3. By the source-accepted phase-realization theorem the extended fatal word determines one residue R modulo X^N. The uniqueness theorem gives R≡A (mod X^v), because the first v decisions agree; the perturbation theorem preserves failure throughout the cylinder. These statements also hold if the initial v-decision prefix fails early, using N=v and R=A.
4. The polynomial Chinese remainder theorem combines Q≡A (mod M) with Q≡R (mod X^N), since the shared X^v congruence agrees. The common solution class is modulo L=X^N M0, with deg L=deg M+N-v. If T is the polynomial whose h specified top coefficients are placed at degrees d,d-1,...,d-h+1, choose a representative C of the common class and put Q=T+((C-T) mod L). The remainder has degree strictly below deg L≤d-h+1, hence does not change any prescribed top coefficient. Thus Q is nonzero and has degree d. Its residue modulo X^N gives exactly the fatal itinerary.

The degree and failure-length bounds follow. The proof applies to the exact normalized grammar, not an approximate finite-state tape projection. The physical interpretation is via the existing total source grammar and nonzero polynomial-word encoding. No claim is made that arbitrary ordinary fills of D1 halt.

## Consequences for proof search

- **No fixed congruence invariant:** any nonempty subset of normalized prepared configurations whose membership, for each fixed suffix s, depends only on P modulo a fixed nonzero M (even a different fixed M for each suffix) contains a failing configuration. In particular it cannot be a return-closed nonhalting invariant containing the blank root. Any finite list of moduli is handled by their product.
- **Finite head/tail windows with degree tests:** allow membership to depend also on a fixed finite number of leading coefficients, exact comparisons of degree to finitely many constants, and degree modulo finitely many positive integers. If such an invariant contains the authentic root and establishes infinite successful returns, the source-accepted degree rank guarantees an arbitrarily large degree. Select one state above all degree cutoffs and choose a sufficiently large degree with the same degree residues. The theorem produces a failing state with precisely the same features. Thus this broader finite-feature abstraction is also impossible. This is not an obstruction to arbitrary regular languages or predicates on the complete polynomial.
- **Exact degree on bounded-anomaly survivors:** suppose an infinite successful path has bounded W(s), e.g. an infinite cap302 path. With fixed M and fixed h, eventually its degree exceeds the threshold of the theorem, by the source-accepted degree rank. The construction then works at the *same exact degree*, so even an arbitrary degree-dependent membership test of those features cannot certify that path. No claim of bounded W on the authentic uncapped path is made.

## Uniform conditional halting density

The same CRT argument gives an exact counting statement. Put D=d-h+1 (the number of free lower coefficients). For any n≥v with D≥deg M0+n, every X^n residue compatible with the prescribed X^v residue occurs equally often among monic degree-d codes with fixed h leading coefficients and Q≡A (mod M). Indeed the combined modulus has degree deg M0+n, and reduction of the D-dimensional free coefficient vector onto that quotient is surjective; each fiber has exactly 2^(D-deg M0-n) elements. Hence the first v decisions are fixed (or already fail), and the subsequent n-v abstract decisions have exactly the independent fair-bit law until failure. This is an exact finite counting argument, not a claim that the deterministic authentic phases are random.

Apply Agent45's exponential bound from the fixed suffix t after the first v decisions. With q=2^(-328), epsilon=q/(4*328), a=1+epsilon and theta=q/(64*328), the fraction surviving n decisions is at most

    2 a^(W(s)+ceil(v/2)+1) exp(-theta*(n-v)).

If the first v decisions fail, it is zero. Take n=D-deg M0. In every fixed nonzero polynomial congruence class, the prepared nonhalting fraction therefore tends to zero exponentially in the number of unprescribed middle coefficients. This conclusion is uniform over the prescribed top pattern, even when h grows with d, as long as D→∞. It strictly extends the previously stated X-adic-only conditional density to arbitrary mixed moduli and simultaneous top constraints.

## Independent capped reset computation

The 457-state cap302 clean-boundary graph has the following additional exact structural property: every clean-boundary suffix can reach AA in at most **four phase decisions**, with the path ending clean and never using more than three consecutive pending decisions. Exactly 13 clean-boundary states require four decisions for this shortest reset. This was found by reverse weighted shortest paths on the complete 138,471-edge block graph, and the reconstructed paths were replayed.

Consecutive clean decisions alone reset every clean-boundary state in at most five decisions, and every one of the 100,010 distinct capped normalized suffixes (including mid-run states) in at most six:

| Number of consecutive clean decisions until AA | Clean boundaries | All capped suffixes |
|---:|---:|---:|
| 0 | 1 | 1 |
| 1 | 152 | 39,740 |
| 2 | 199 | 47,044 |
| 3 | 90 | 11,714 |
| 4 | 14 | 1,441 |
| 5 | 1 | 69 |
| 6 | 0 | 1 |

This finite result is not needed for the arbitrary-modulus theorem, which uses the unbounded weighted reset argument. It confirms particularly short fatal continuations after a capped prefix.

## Reproducibility and proof status

- [F368PhaseCylinder.lean](../agent45-raw0-far/F368PhaseCylinder.lean): phase realization, uniqueness, perturbation, and nonzero witnesses; original-source CI 46293633752 also checks the 328-phase prepared hazard.
- [F368GrammarWeighted.lean](../agent45-raw0-far/F368GrammarWeighted.lean) and [F368GrammarRise.lean](../agent45-raw0-far/F368GrammarRise.lean): original-source CI 46293994551 and 46296122783, respectively; supply clean decrease and no adjacent weight increases.
- [F368DegreeTotal.lean](F368DegreeTotal.lean): original-source CI 46302952828 supplies unbounded degree on an infinite blank-root path.
- [mixed_modulus.py](mixed_modulus.py) gives an explicit polynomial witness constructor and the capped reset audit. It uses the existing normalized grammar rather than generating a new simulator. An equivalent JavaScript implementation was executed in the current invocation on 280 mixed-modulus/suffix cases: v∈{0,1,2,5,13,32,64,127}, five odd X-coordinate cofactor codes, and seven suffixes. Each constructed monic code matched the prescribed residue and leading pattern and failed at the intended decision; longest failure decision was 457. The cap reset census above was also executed using a direct JavaScript port of the existing grammar.
- The local shell and Python tools returned ClientError before executing a command, so the committed Python reproducer was not itself executed and the new CRT theorem is a paper proof, not a new Lean kernel acceptance. No new workflow was created.

The remaining decisive problem is a genuinely nonlocal, root-specific arithmetic certificate (or an authentic finite halt). Do not spend additional work on fixed polynomial congruence or finite head/tail feature invariants of the ruled-out kinds.
