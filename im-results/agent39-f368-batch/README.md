# F368: sharp bounded-pending-run criterion

Let X=1+z over F₂. The exact normalized suffix grammar is developed in [Agent45's total grammar](../agent45-raw0-far/F368GrammarTotal.lean), [computable certificates](../agent45-raw0-far/F368GrammarEval.lean), [normalization](../agent45-raw0-far/F368GrammarRules.lean), and [polynomial dynamics](../agent45-raw0-far/F368PolyDynamics.lean). The actual blank-start pair is P=1, empty suffix. Phase 1 is pending; phase 0 is clean. The polynomial selects the phases, but the suffix output and success of each return depend only on the current suffix and phase.

**Conditional nonhalting criterion (sharp for unrestricted phase histories):** every phase history starting at the empty suffix with no run of 303 consecutive pending phases has only successful returns. The bound 302 is sharp: the phase word 1^3 0 1^222 0 1^303 0 fails on its final clean return. This is a finite exhaustive computation of an inductive invariant, not an assertion that the authentic polynomial trajectory satisfies the run bound.

## Exact finite closure

Let f_p(s) be the normalized output of the grammar for phase p (undefined on failure). A clean-boundary state is the suffix just after a clean phase, or the initial empty suffix. Enumerate the least set C containing the empty suffix and closed under f_0(f_1^r(s)) for 0≤r≤302, checking every intermediate pending return and every clean return. The queue empties with **457 clean-boundary suffixes**, 114,949 distinct (suffix, consecutive pending count) pairs and 276,485 checked transitions. Maximum normalized suffix length is 579 tokens, maximum weighted anomaly count 6 (B,C weight1, b weight2). The sorted clean-state JSON, with compact separators, has SHA256 05e879763d27e9dcca7d2d337830da6b18b28938cceeab2743b562376a976cc5.

The proof from this finite check is induction on completed clean-delimited runs: the empty suffix belongs to C; from any member all at-most-302 pending prefixes succeed, the following clean return succeeds and its output is again in C. An unfinished final run also succeeds. Consequently every finite prefix of an infinite bounded-run phase history succeeds. With the source-certified grammar/return simulation, this implies nonhalting whenever the authentic orbit satisfies the bound. The finite closure has been computed exactly using Python, not yet independently kernel-certified.

Increasing the permitted run length to 303 produces the stated 531-phase fatal word (530 successful returns followed by failure). Its terminal suffix has form B (U|V)* C (U|V)* C, covered by Agent22's existing BCC fatal theorem. The phase-cylinder theorem gives prepared polynomial realizations of such a history; these are not blank-start witnesses.

Reproduce: run `python excursions.py` in this directory. No depth cap or sampling is used.

## Batched polynomial trajectory

The existing perturbation theorem implies that n returns transport a difference X^n H into z^E H, with E the sum of output exponents. The prior dyadic implementation is Agent22's [f368_dyadic.py](../agent45-raw0-far/f368_dyadic.py). Here a separate X-coordinate implementation splits low bits directly, restores the higher perturbation by binary exponent multiplication, and memoizes short leaves. The z-coordinate implementation uses sparse dyadic division; both handle partial failure. Tested against direct z-coordinate recurrence on 500 seeded random cases and the existing 328-phase prepared hazard. The new [Lean batch algebra](F368Batch.lean) formalizes composition and sparse quotient/remainder; original-source CI pending.

An authentic computation from P=1 through 150,000,000 successful returns ends at degree 144,418,455, suffix B, E=294,418,455. X-coordinate low256 = b2940cbc4fbebe19469abab9207b30c19a7dd59f49811d17d8958685d7ad431c. SHA256 of little-endian X coefficient bytes followed by ASCII | and suffix B: 48686a96c7c833852b28d48fd6cc45cbc570f08281196d56ed351a1913074f71. This extends Agent22's 125,829,120-return checkpoint, not an unbounded decision.

## Remaining mathematical obligation

Prove that the authentic polynomial phase stream never contains 303 consecutive pending decisions (sufficient, not necessary), or decide the authentic orbit by another invariant. By [Agent22's exact group equivalence](../agent22-f368-equivalence/README.md), an authentic nonhalting proof would eliminate 15 literal machines (one group). The current work establishes a sharp phase-language reduction, not that arithmetic claim or any accepted global-cover decrement.
