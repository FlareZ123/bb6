# Holdout representative 11: exact D0 return calculus

**Decision status: open.** The exact community representative is `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB` (line 11 of [the 515 roster](../../resources/11-29-2026-BB6_holdouts_515.txt)), absent from the nine pending-decision overlay. No blank-start nonhalting or halting theorem is asserted.

## Exact decision reduction

Let (q,L,R) encode the tape using nearest-first low bits, with R including the head. Three primitive steps from blank reach (D,7,0). [Holdout11.lean](Holdout11.lean) gives a total positive-cost macro on D and a restricted B section. The unique failing macro is D with R congruent to 22 modulo 32: four successful primitive transitions followed by the C1 halt query. The original-source closure was accepted in [run 46298033334](https://github.com/FlareZ123/bb6/actions/runs/46298033334), compiled artifact 15324159047.

The further D0-only section uses `d0 L r`, with r strictly to the right of the scanned zero. [D0Return.lean](D0Return.lean) gives seven exact successful arithmetic branches; [D0Decision.lean](D0Decision.lean) proves their totality on the inductive domain `r % 2 = 1 ∨ L % 4 = 3`, with the sole failure `r % 16 = 11`. The theorem `avoid_d0_hazard_iff` reduces all-time primitive liveness to absence of that residue on `D0Reach` from (7,0). In particular, a D0 return with arbitrarily long sweeps does not assume that the machine survived unexamined intermediate transitions.

## Unbounded return families at the empty-left section

Use `pre n a` for n nearest-first ones; `push110` and `push111100` for the indicated repeated bit words. The first empty-left section is (0,127), at primitive time 23. The following formulas are positive exact primitive runs between empty-left sections.

- [D0Block.lean](D0Block.lean): arbitrary 7 mod 6 initial run with two following zeros, including an all-zero tail.
- [D0Carry.lean](D0Carry.lean): a marker of five ones, arbitrary ordinary carries (runs of length 6k+2 with two-zero gaps), and a resolving run 6m+4 with two-zero gap and arbitrary suffix; result marker seven.
- [D0End.lean](D0End.lean): the ordinary carry chain can instead terminate in the blank tail with run 6m+2 or 6m+6; result marker thirteen.
- [D0ZeroTwo.lean](D0ZeroTwo.lean) and [D0Mixed.lean](D0Mixed.lean): a carry block can also be a 6i+6 run followed across two zeros by a 6j+8 run and another two zeros. Arbitrarily many such special blocks can interleave with ordinary carries before the resolving run 6m+4. The original-source closure is accepted in [run 46315297759](https://github.com/FlareZ123/bb6/actions/runs/46315297759), compiled artifact 15331497282 (SHA256 67ceb03a184342b5fb140c19920c2defbb3c3572647e088af627f147452174d2). This closure includes the D0 decision calculus.
- [D0MixedEnd.lean](D0MixedEnd.lean): **both mixed block types can now also occur arbitrarily often before either blank-terminal residue**. Let `ks` be the mixed carry list; `z` selects terminal 6m+2 (true) or 6m+6 (false). The exact positive clock is `mixedEndCost ks + 34*m + (if z then 175 else 141)`, with additive costs 34k+34 for ordinary blocks and 34i+34j+140 for special blocks. The result is `d0 0 (pre 13 (mixedEndOut ks (4*push111100 m 15)))`. The output map is an explicit composition of arithmetic restorations. The new frame lemma `flushSpecial` works with arbitrary left and right continuations. This file was locally kernel-checked with Lean 4.36.0-rc2 against the exact compiled original-source artifact 15331497282; all three exported theorem axiom reports contain only propext, Classical.choice, Quot.sound. Source blob 4e4d843c3b9586df687c4cd2a44a73cef649ca05.

## Remaining decision edge

The return families above are exact for their stated domains, but have not been proved closed on the authentic empty-left orbit. In particular, a five marker can encounter runs separated by gaps other than two, and a zero-residue carry can meet a short or resolving even run. Temporary hazardous-looking one-zero gaps can be protected by earlier blocks and later repaired. The next mathematical task is a complete return grammar with an inductive invariant or an exact finite halt; a finite replay or a list of successful macro families cannot discharge the all-time quantifier. The global BB(6) upper bound is unchanged.
