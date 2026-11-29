# F368: sharp bounded-pending-run criterion

Let X=1+z over F₂. The exact normalized suffix grammar is developed in [Agent45's total grammar](../agent45-raw0-far/F368GrammarTotal.lean), [computable certificates](../agent45-raw0-far/F368GrammarEval.lean), [normalization](../agent45-raw0-far/F368GrammarRules.lean), and [polynomial dynamics](../agent45-raw0-far/F368PolyDynamics.lean). The actual blank-start pair is P=1, empty suffix. Phase 1 is pending; phase 0 is clean. The polynomial selects the phases, but the suffix output and success of each return depend only on the current suffix and phase.

**Conditional nonhalting criterion (sharp for unrestricted phase histories):** every phase history starting at the empty suffix with no run of 303 consecutive pending phases has only successful returns. The bound 302 is sharp: the phase word 1^3 0 1^222 0 1^303 0 fails on its final clean return. This is a finite exhaustive computation of an inductive invariant, not an assertion that the authentic polynomial trajectory satisfies the run bound.

## Exact finite closure

Let f_p(s) be the normalized output of the grammar for phase p (undefined on failure). A clean-boundary state is the suffix just after a clean phase, or the initial empty suffix. Enumerate the least set C containing the empty suffix and closed under f_0(f_1^r(s)) for 0≤r≤302, checking every intermediate pending return and every clean return. The queue empties with **457 clean-boundary suffixes**, 114,949 distinct (suffix, consecutive pending count) pairs and 276,485 checked transitions. Maximum normalized suffix length is 579 tokens, maximum weighted anomaly count 6 (B,C weight1, b weight2). The sorted clean-state JSON, with compact separators, has SHA256 05e879763d27e9dcca7d2d337830da6b18b28938cceeab2743b562376a976cc5.

The proof from this finite check is induction on completed clean-delimited runs: the empty suffix belongs to C; from any member all at-most-302 pending prefixes succeed, the following clean return succeeds and its output is again in C. An unfinished final run also succeeds. Consequently every finite prefix of an infinite bounded-run phase history succeeds. With the source-certified grammar/return simulation, this implies nonhalting whenever the authentic orbit satisfies the bound. The finite closure was independently found by Agent45 during the same investigation; see [the concurrent bounded-pending analysis](../agent45-raw0-far/F368-bounded-pending.md). The generic checker and its exact 457-state data were compiled from original source; the 29 numeric group checks were interrupted by a runner shutdown (CI 46297948572), so the full closure is not yet independently kernel-certified.

Increasing the permitted run length to 303 produces the stated 531-phase fatal word (530 successful returns followed by failure). Its terminal suffix has form B (U|V)* C (U|V)* C, covered by Agent22's existing BCC fatal theorem. The phase-cylinder theorem gives prepared polynomial realizations of such a history; these are not blank-start witnesses.

Reproduce: run `python excursions.py` in this directory. No depth cap or sampling is used.

## Batched polynomial trajectory

The existing perturbation theorem implies that n returns transport a difference X^n H into z^E H, with E the sum of output exponents. The prior dyadic implementation is Agent22's [f368_dyadic.py](../agent45-raw0-far/f368_dyadic.py). Here a separate X-coordinate implementation splits low bits directly, restores the higher perturbation by binary exponent multiplication, and memoizes short leaves. The z-coordinate implementation uses sparse dyadic division; both handle partial failure. Tested against direct z-coordinate recurrence on 500 seeded random cases and the existing 328-phase prepared hazard. The new [Lean batch algebra](F368Batch.lean) formalizes composition and sparse quotient/remainder; original-source CI [46296264674](https://github.com/FlareZ123/bb6/actions/runs/46296264674) passed with standard axioms.

An authentic computation from P=1 through 150,000,000 successful returns ends at degree 144,418,455, suffix B, E=294,418,455. X-coordinate low256 = b2940cbc4fbebe19469abab9207b30c19a7dd59f49811d17d8958685d7ad431c. SHA256 of little-endian X coefficient bytes followed by ASCII | and suffix B: 48686a96c7c833852b28d48fd6cc45cbc570f08281196d56ed351a1913074f71. This extends Agent22's 125,829,120-return checkpoint, not an unbounded decision.

## Uniform valuation criterion and backward hazard cylinders

A distinct strengthening of the concurrent 302-run criterion is that every pending return out of any of the 457 clean-boundary suffixes, at pending depth 0 through 302, appends **only zero blocks**. Across the 138,471 checked pending returns the appended block lengths are 1 (138,054), 2 (416), and 3 (1). Thus on each of the first 302 pending transitions P is replaced by z^m P/X, and multiplication by z^m cannot alter the X-adic valuation. A 303-pending run is triggered precisely by the single residue P=0 mod X^303 at a clean boundary, independently of the suffix. The 303rd decision is forced by the preceding 302 successful pending returns; no assumption about later transitions is needed.

The strengthened checker [BoundedExcursion.lean](BoundedExcursion.lean) proves generic closure and zero-output preservation from row certificates. [F368ExcursionData.lean](F368ExcursionData.lean) contains the exact clean states; [F368Excursion302.lean](F368Excursion302.lean) combines 29 group checks (pending full kernel evaluation). [F368ValuationBridge.lean](F368ValuationBridge.lean) proves cancellation of the monomial shift and preservation of the remaining valuation allowance. [F368ValuationRoot.lean](F368ValuationRoot.lean) connects the invariant to the actual return semantics and completion nonhalting, conditional on the finite closure H and on the following root-specific statement B: every successful finite polynomial orbit prefix ending at a clean boundary has P not divisible by X^303. This is a finite-prefix predicate and does not assume that an infinite successful orbit already exists. The conditional root-level original-source gate passed in CI [46299294086](https://github.com/FlareZ123/bb6/actions/runs/46299294086), including valuation_completion and its standard axiom audit. The numerical closure and the root-specific premise B remain to be discharged.

There is also a concrete backward hazard test: after r pending returns let M be their cumulative output length, and let (m,V) denote the clean return's appended polynomial data. For P of valuation r at the previous clean boundary, the next clean-boundary polynomial is

    P_next = z^m (z^(M+1) P / X^r + 1) / X + V.

Therefore P_next divisible by X^303 iff

    P / X^r = z^(-M-1) (1 + X z^(-m) V) mod X^304.

All inverses exist in the truncated ring since z=1+X. The finite closure gives 67,958 distinct tuples (r,M,m,V), 62,814 distinct pairs (r, forbidden quotient residue), and M-r in {0,1,2}. The quotient residue is always a unit. This exact computation is reproduced by the valuation_certificate function in excursions.py; these are candidate forbidden cylinders and not a proof of their avoidance by the blank-start orbit.

## Mixed-modulus proof-method obstruction

[MixedModulusBarrier.md](MixedModulusBarrier.md) proves that every nonzero polynomial congruence class and normalized suffix admits fatal prepared polynomials of every sufficiently large degree, even with arbitrary prescribed leading coefficients. Thus fixed polynomial congruences, finite leading windows and finite degree-feature safety invariants cannot close the authentic orbit; for bounded-anomaly survivors the obstruction even allows arbitrary exact-degree dependence. The proof combines the source-accepted phase cylinders, weighted resets and polynomial CRT; it also extends exponential prepared halting density to mixed-modulus classes with prescribed top bits. An independent exact implementation checked 280 witness constructions. The capped graph has short resets (four phases for each clean boundary); these are computational observations. The new CRT consequences are paper-level, not a Lean-accepted decision. See the linked constructive reproducer and exact scope.

## Remaining mathematical obligation

Prove the clean-boundary valuation bound B (equivalently exclude 303 consecutive pending decisions along the authentic orbit), or decide the authentic orbit by another invariant. By [Agent22's exact group equivalence](../agent22-f368-equivalence/README.md), an authentic nonhalting proof would eliminate 15 literal machines (one group). The current work establishes a sharp phase-language reduction, not that arithmetic claim or any accepted global-cover decrement.

## Unbounded normalized-degree growth (source accepted)

For a normalized return configuration, let w be the regular block word, s the suffix, d=|w|, Z(w) the number of trailing zero (U) blocks, and b(s)=1 iff s starts with the lowercase b anomaly. Define

    R(w,s)=d(d+1)+Z(w)+(d+1)(1-b(s)).

Every successful normalized return satisfies d' >= d and R'>R. The proof does not assume the 302 cap, a bounded suffix length, a particular phase distribution, or a bound on grammar evaluation fuel. The block scanner has output length d-p for input phase result p (0 clean,1 pending). A pending suffix rule always emits at least one regular block; if exactly one, it emits U and the new leading-b flag cannot exceed its predecessor. The scanner's trailing zeros do not decrease in pending phase, hence at equal degree Z rises by at least one. A clean suffix rule emits zero regular blocks only when consuming a leading b into C, decreasing the flag from 1 to 0. This contributes d+1 to the rank, more than any loss of trailing zeros. A degree increase strictly raises the base term even if the entire credit (at most 2d+1) is lost.

Consequences: a fixed degree plateau has at most 2d+1 transitions, every positive-length normalized path changes its exact pair, and from the empty word/suffix any k successful returns end at degree d with k<=d^2+3d. Thus d exceeds D by section D^2+3D+1 on every sufficiently long successful blank-root path. This excludes periodic complete normalized configurations; combined with the periodic-itinerary algebra of [Agent45](../agent45-raw0-far/F368-AA-return-algebra.md), it also excludes an ultimately periodic complete phase/suffix itinerary for an infinite successful orbit. The degree theorem does not rely on the periodic-itinerary result.

[F368Degree.lean](F368Degree.lean) proves the abstract rank and its connection to every successful fuelled source evaluator, source-accepted [CI 46301985415](https://github.com/FlareZ123/bb6/actions/runs/46301985415). [F368DegreeTotal.lean](F368DegreeTotal.lean) lifts the rank through the total, fuel-free grammar certificate to primitive source transitions. Its theorem `blank_unbounded_degree` says that if every primitive blank-start run remains defined, then for every D some actual return has |w|>D. It uses an exact 11-step blank initialization and the full halt-or-return dichotomy. Original-source [CI 46302952828](https://github.com/FlareZ123/bb6/actions/runs/46302952828) passed after explicitly specializing the lifting indices and splitting the Boolean phase. No new F368 verdict or global roster decrement is asserted.
